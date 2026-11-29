//go:build unix

package testrunner

import (
	"bytes"
	"encoding/json"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// The tests of the starvation rule (docs/spec/110-testing.md, "Timeouts and
// starvation"): a case the watchdog ended is a timeout at once when it
// consumed its share of processor time; one that consumed almost none is
// executed again, alone, and is a timeout only if it times out every time.

// runConfig runs the packages with cfg and decodes the JSON results; it is
// runCLI for a configuration the command line cannot spell (the starve
// hook).
func runConfig(t *testing.T, cfg Config, paths ...string) (int, []Result, string) {
	t.Helper()
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("requires cc")
	}
	cfg.JSON = true
	cfg.BuildTimeout = 10 * time.Minute
	var stdout, stderr bytes.Buffer
	code := Run(cfg, paths, &stdout, &stderr)
	var results []Result
	for _, line := range strings.Split(strings.TrimSpace(stdout.String()), "\n") {
		if line == "" {
			continue
		}
		var r Result
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			t.Fatalf("invalid JSON: %v\n%s", err, line)
		}
		results = append(results, r)
	}
	return code, results, stderr.String()
}

// starveExecution answers the starve hook: the nth execution the runner
// starts (counted from 1) is stopped before it can run its case, and no
// other.
func starveExecution(n int32) func(int) bool {
	var count atomic.Int32
	return func(int) bool { return count.Add(1) == n }
}

// isolationModes are the two ways a case gets its process: a fork of a
// resident worker, and a process of its own.
var isolationModes = map[string]bool{"resident": true, "process": false}

// The budgets of these tests. The machine that runs them may be the loaded
// one the rule exists for, so no assertion may depend on its not starving
// a case for real. A run with no simulated starvation gets quietTimeout,
// which load does not reach, and must show no re-execution. A run with a
// simulated starvation waits out its whole budget once, so it gets the
// shorter starvedTimeout with spareRetries: a real starvation on top of
// the simulated one is absorbed by another re-execution, and what is
// asserted is at least one.
const (
	quietTimeout   = 60 * time.Second
	starvedTimeout = 5 * time.Second
	spareRetries   = 4
)

func TestStarvationClassification(t *testing.T) {
	timeout := 2 * time.Second
	used := usedBudget(timeout, false)
	if used != 31250*time.Microsecond || usedBudget(timeout, true) != sanitizedStartup || usedBudget(64*time.Second, true) != time.Second || usedBudget(64*time.Second, false) != time.Second {
		t.Fatalf("usedBudget: %s plain, %s sanitized at 2s; %s sanitized at 64s", used, usedBudget(timeout, true), usedBudget(64*time.Second, true))
	}
	for _, c := range []struct {
		name string
		out  outcome
		want bool
	}{
		{"completed", outcome{cpuKnown: true}, false},
		{"completed with unknown time", outcome{}, false},
		{"no processor time", outcome{timedOut: true, cpuKnown: true}, true},
		{"a millisecond", outcome{timedOut: true, cpuKnown: true, cpu: time.Millisecond}, true},
		{"just under the share", outcome{timedOut: true, cpuKnown: true, cpu: timeout/starvedShare - 1}, true},
		{"the share", outcome{timedOut: true, cpuKnown: true, cpu: timeout / starvedShare}, false},
		{"the whole budget", outcome{timedOut: true, cpuKnown: true, cpu: timeout}, false},
		{"unmeasured", outcome{timedOut: true}, true},
	} {
		if got := suspectedStarved(c.out, used); got != c.want {
			t.Errorf("%s: suspectedStarved = %v, want %v", c.name, got, c.want)
		}
	}
}

// A case that spins consumed its budget running: it is a timeout, reported
// with the processor time it used, and an execution that received its
// share of the processor is never followed by another. Whether a spinning
// case receives that share is the machine's doing, so the test observes
// every execution and holds the runner to the rule on what was measured:
// each execution but the last was suspected of starvation, and the last
// one was not, unless the re-executions ran out.
func TestSpinningTimeoutIsNotRetried(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": "import(testing)\nTestSpins: (): () { while true {} }\n"})
	for name, resident := range isolationModes {
		t.Run(name, func(t *testing.T) {
			var mu sync.Mutex
			var executions []outcome
			cfg := Defaults()
			cfg.Timeout, cfg.Resident = 2*time.Second, resident
			cfg.observe = func(out outcome) {
				mu.Lock()
				defer mu.Unlock()
				executions = append(executions, out)
			}
			code, results, stderr := runConfig(t, cfg, dir)
			if code != 1 || len(results) != 1 {
				t.Fatalf("exit %d results %+v: %s", code, results, stderr)
			}
			r := results[0]
			if r.Status != "fail" || r.Failure != "timeout" || r.Class != "liveness" || r.Artifact == "" {
				t.Fatalf("a spinning case must time out: %+v", r)
			}
			if len(executions) != 1+r.TimeoutRetries || r.TimeoutRetries > cfg.TimeoutRetries {
				t.Fatalf("%d executions for %d recorded retries: %+v", len(executions), r.TimeoutRetries, r)
			}
			for i, out := range executions {
				last := i == len(executions)-1
				if !out.timedOut {
					t.Fatalf("execution %d of a spinning case ended by itself: %+v", i, out)
				}
				if !last && !suspectedStarved(out, usedBudget(cfg.Timeout, false)) {
					t.Fatalf("execution %d used %s of processor time and was executed again", i, out.cpu)
				}
				if last && suspectedStarved(out, usedBudget(cfg.Timeout, false)) && r.TimeoutRetries != cfg.TimeoutRetries {
					t.Fatalf("execution %d was suspected of starvation and not executed again: %+v", i, out)
				}
			}
			if r.TimeoutRetries != 0 {
				// Not a failure of the runner: the machine did not give a
				// spinning process a sixty-fourth of a processor.
				t.Logf("the machine starved a spinning case: %d re-executions", r.TimeoutRetries)
			}
		})
	}
}

// blockingFixture is a package whose TestBlocks waits in the operating
// system forever (pause in a linked C function): no processor time, by its
// own doing.
func blockingFixture(t *testing.T) string {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("requires cc")
	}
	ar, err := exec.LookPath("ar")
	if err != nil {
		t.Skip("requires ar")
	}
	dir := fixture(t, map[string]string{
		"oak.mod":        "module example.com/app\nlink native/libblock.a\n",
		"native/block.c": "#include <unistd.h>\nvoid oak_test_block(void) { for (;;) pause(); }\n",
		"hang/hang.oak":  "package hang\n\nblock_native: (): () = c.extern(\"oak_test_block\")\n\npub block: (): () { block_native() }\n",
		"hang/hang_test.oak": `package hang

import(testing)

TestBlocks: (): () { block() }
`,
	})
	object := filepath.Join(dir, "native", "block.o")
	if out, err := exec.Command(cc, "-c", "-o", object, filepath.Join(dir, "native", "block.c")).CombinedOutput(); err != nil {
		t.Fatalf("cc -c: %v\n%s", err, out)
	}
	if out, err := exec.Command(ar, "rcs", filepath.Join(dir, "native", "libblock.a"), object).CombinedOutput(); err != nil {
		t.Fatalf("ar: %v\n%s", err, out)
	}
	return filepath.Join(dir, "hang")
}

// A case that blocks forever uses no processor time, exactly as a starved
// one: it is executed again the bounded number of times, times out each
// time, and is reported as the timeout it is. --timeout-retries 0 reports
// it at once, and its artifact replays as a timeout.
func TestBlockedTimeoutIsReportedAfterRetries(t *testing.T) {
	dir := blockingFixture(t)
	for name, resident := range isolationModes {
		t.Run(name, func(t *testing.T) {
			cfg := Defaults()
			cfg.Timeout, cfg.Resident = time.Second, resident
			code, results, stderr := runConfig(t, cfg, dir)
			if code != 1 || len(results) != 1 {
				t.Fatalf("exit %d results %+v: %s", code, results, stderr)
			}
			r := results[0]
			if r.Status != "fail" || r.Failure != "timeout" || r.Class != "liveness" || r.Artifact == "" {
				t.Fatalf("a blocked case must time out: %+v", r)
			}
			if r.TimeoutRetries != cfg.TimeoutRetries {
				t.Fatalf("a blocked case is re-executed %d times, got %d: %+v", cfg.TimeoutRetries, r.TimeoutRetries, r)
			}
			if r.TimeoutCPUNanos == nil || time.Duration(*r.TimeoutCPUNanos) >= usedBudget(cfg.Timeout, false) {
				t.Fatalf("a blocked case uses next to no processor time: %+v", r)
			}
			artifact := r.Artifact

			cfg.TimeoutRetries = 0
			code, results, stderr = runConfig(t, cfg, dir)
			if code != 1 || len(results) != 1 || results[0].Failure != "timeout" || results[0].TimeoutRetries != 0 {
				t.Fatalf("--timeout-retries 0: exit %d results %+v: %s", code, results, stderr)
			}

			cfg = Defaults()
			cfg.Replay, cfg.Resident = artifact, resident
			code, results, stderr = runConfig(t, cfg, dir)
			if code != 1 || len(results) != 1 || results[0].Failure != "reproduced timeout" {
				t.Fatalf("replay: exit %d results %+v: %s", code, results, stderr)
			}
		})
	}
}

// A case the machine did not schedule within the budget — its process is
// stopped before it can run, on its first execution only — is executed
// again and reports what it does: the test passes, and the result and the
// summary line say that a timeout was retried. With --timeout-retries 0
// the same run is the timeout it used to be.
func TestStarvedCaseIsRetriedAndPasses(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": "import(testing)\nTestQuick: (): () { test_check(true, u32(1)) }\n"})
	for name, resident := range isolationModes {
		t.Run(name, func(t *testing.T) {
			cfg := Defaults()
			cfg.Timeout, cfg.TimeoutRetries, cfg.Resident = starvedTimeout, spareRetries, resident
			cfg.starve = starveExecution(1)
			code, results, stderr := runConfig(t, cfg, dir)
			if code != 0 || len(results) != 1 {
				t.Fatalf("exit %d results %+v: %s", code, results, stderr)
			}
			if r := results[0]; r.Status != "pass" || r.Cases != 1 || r.TimeoutRetries < 1 || r.Failure != "" || r.Artifact != "" || r.TimeoutCPUNanos != nil {
				t.Fatalf("a starved case must pass with its retry recorded: %+v", r)
			}

			var stdout, errors bytes.Buffer
			cfg.starve = starveExecution(1)
			cfg.BuildTimeout = 10 * time.Minute
			if code := Run(cfg, []string{dir}, &stdout, &errors); code != 0 || !regexp.MustCompile(`(?m)^PASS .*/TestQuick \(1 cases, 0 discarded, seed 1, [1-4] timeout retries\)$`).MatchString(stdout.String()) {
				t.Fatalf("summary line: exit %d\n%s%s", code, stdout.String(), errors.String())
			}

			cfg.TimeoutRetries = 0
			cfg.starve = starveExecution(1)
			code, results, stderr = runConfig(t, cfg, dir)
			if code != 1 || len(results) != 1 || results[0].Failure != "timeout" || results[0].Class != "liveness" || results[0].TimeoutRetries != 0 {
				t.Fatalf("--timeout-retries 0: exit %d results %+v: %s", code, results, stderr)
			}
		})
	}
}

// Starvation in the middle of a generated run changes nothing but the
// retry count: the cases, the attempts consumed and the classes are those
// of the undisturbed run, for one worker and for several.
func TestStarvedAttemptKeepsTheRunDeterministic(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)
PropertyClasses: (data: []u8): () {
 test_assume(len(data) > u32(0))
 testing_classify(u32(data[0]) % u32(3))
}
`})
	for _, workers := range []int{1, 4} {
		cfg := Defaults()
		cfg.Timeout, cfg.Runs, cfg.Workers = quietTimeout, 24, workers
		code, results, stderr := runConfig(t, cfg, dir)
		if code != 0 || len(results) != 1 || results[0].TimeoutRetries != 0 {
			t.Fatalf("workers %d: exit %d results %+v: %s", workers, code, results, stderr)
		}
		want := results[0]
		cfg.Timeout, cfg.TimeoutRetries = starvedTimeout, spareRetries
		cfg.starve = starveExecution(7)
		code, results, stderr = runConfig(t, cfg, dir)
		if code != 0 || len(results) != 1 {
			t.Fatalf("workers %d starved: exit %d results %+v: %s", workers, code, results, stderr)
		}
		got := results[0]
		if got.TimeoutRetries < 1 {
			t.Fatalf("workers %d: no retry recorded: %+v", workers, got)
		}
		got.TimeoutRetries = 0
		a, _ := json.Marshal(want)
		b, _ := json.Marshal(got)
		if !bytes.Equal(a, b) {
			t.Fatalf("workers %d: starvation changed the result\n%s\n%s", workers, a, b)
		}
	}
}

// A real failure is what it was: no retry, the same minimized input and
// artifact whatever --timeout-retries says. When starvation hits the
// execution that confirms the failure, the failure is still confirmed and
// reduced instead of being called non-reproducible; and a starved first
// execution of a failing test reports the failure, not a timeout.
func TestRealFailureIsUnchangedByRetries(t *testing.T) {
	// Every run gets its own copy of the package: a saved failure joins the
	// corpus and would be replayed first by the next run.
	run := func(timeout time.Duration, retries int, starve func(int) bool, pattern string) Result {
		t.Helper()
		dir := fixture(t, map[string]string{"a_test.oak": `import(testing)
PropertyShort: (data: []u8): () { test_check(len(data) < u32(3), u32(7)) }
TestFails: (): () { test_check(false, u32(9)) }
`})
		cfg := Defaults()
		cfg.Timeout, cfg.TimeoutRetries, cfg.Run, cfg.starve = timeout, retries, pattern, starve
		code, results, stderr := runConfig(t, cfg, dir)
		if code != 1 || len(results) != 1 {
			t.Fatalf("exit %d results %+v: %s", code, results, stderr)
		}
		return results[0]
	}
	// The saved artifact apart from the build identity, which covers the
	// package directory and so differs between the copies, and from the
	// configured timeout, which the runs below choose differently.
	saved := func(r Result) string {
		t.Helper()
		a, err := readArtifact(r.Artifact, 256)
		if err != nil {
			t.Fatal(err)
		}
		a.Build, a.TimeoutNanos = "", 0
		data, err := json.Marshal(a)
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	same := func(a, b Result) bool {
		return a.Failure == b.Failure && a.Class == b.Class && a.Attempts == b.Attempts && a.Cases == b.Cases && saved(a) == saved(b)
	}
	plain := run(quietTimeout, 0, nil, "^PropertyShort$")
	if a, err := readArtifact(plain.Artifact, 256); err != nil || plain.Failure != "invariant:7" || len(a.Input) != 3 {
		t.Fatalf("fixture: %+v %v", plain, err)
	}
	withRetries := run(quietTimeout, 2, nil, "^PropertyShort$")
	if withRetries.TimeoutRetries != 0 || !same(withRetries, plain) {
		t.Fatalf("retries changed a real failure:\n%+v\n%+v", plain, withRetries)
	}
	// The failing attempt is execution Cases; its confirmation is the next.
	confirmation := run(starvedTimeout, spareRetries, starveExecution(int32(plain.Cases)+1), "^PropertyShort$")
	if confirmation.TimeoutRetries < 1 || !same(confirmation, plain) {
		t.Fatalf("a starved confirmation changed the failure:\n%+v\n%+v", plain, confirmation)
	}
	unit := run(starvedTimeout, spareRetries, starveExecution(1), "^TestFails$")
	if unit.Failure != "invariant:9" || unit.Class != "correctness" || unit.TimeoutRetries < 1 || unit.Artifact == "" || unit.TimeoutCPUNanos != nil {
		t.Fatalf("a starved failing test must report its failure: %+v", unit)
	}
}
