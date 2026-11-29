//go:build unix

package testrunner

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// sanitizedFixture is a package for the starvation rule under --sanitize
// (docs/spec/110-testing.md, "Timeouts and starvation";
// docs/spec/115-tooling.md section 1a): a test that passes, one that spins,
// one that blocks in a linked C function, and one that reads past a 4-byte
// allocation it claimed 8 bytes of — which Oak's bounds check accepts and
// only AddressSanitizer reports (the probe of sanitize_cli_test.go).
func sanitizedFixture(t *testing.T) string {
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
		"hang/hang.oak": `package hang

block_native: (): () = c.extern("oak_test_block")
malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")

pub block: (): () { block_native() }

read_at: (v: []u8, i: u32): u8 = v[i]

pub peek_past: (claimed: u32, i: u32): u8 {
  p: c.Ptr = malloc(c.Size(u32(4)))
  r: u8 = 0
  unsafe {
    b: Buffer[u8] = c.own[u8](p, claimed)
    r = read_at(view(&b), i)
    free(c.disown(b))
  }
  r
}
`,
		"hang/hang_test.oak": `package hang

import(testing)

TestQuick: (): () { test_check(peek_past(u32(4), u32(3)) != u8(1) || true, u32(1)) }
TestClaimsTooMuch: (): () { test_check(peek_past(u32(8), u32(6)) != u8(1) || true, u32(2)) }
TestSpins: (): () { while true {} }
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

// The starvation rule under every sanitizer set the host offers, in both
// isolation modes. A sanitized harness is a different process to watch: the
// runtime starts with it (and is inherited by a resident worker's fork),
// costs processor time before the case runs, and writes its report to
// standard error as the process dies. What must still hold: a starved case
// passes with its retry recorded; a spinning case is never re-executed once
// it had its share; a blocked case — whose only processor time is the
// runtime's start-up — is still suspected, re-executed and reported as a
// timeout; and a sanitizer's finding is reported as that finding, with its
// report, whether or not its first execution was starved.
func TestSanitizedStarvationRule(t *testing.T) {
	for _, list := range []string{"address,undefined", "address", "undefined", "thread", "memory", "leak", "hwaddress"} {
		t.Run(list, func(t *testing.T) {
			set, err := toolchain.ParseSanitizers(list)
			if err != nil {
				t.Fatal(err)
			}
			if err := set.Check(target.Host()); err != nil {
				t.Skip(err)
			}
			dir := sanitizedFixture(t)
			base := func(pattern string, timeout time.Duration, resident bool) Config {
				cfg := Defaults()
				cfg.Sanitize, cfg.Sanitizers = true, set
				cfg.Run, cfg.Timeout, cfg.Resident = pattern, timeout, resident
				return cfg
			}
			// The runtime must build and run here at all.
			code, results, stderr := runConfig(t, base("^TestQuick$", quietTimeout, true), dir)
			if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].TimeoutRetries != 0 {
				if os.Getenv("OAK_REQUIRE_SANITIZERS") == "1" {
					t.Fatalf("the host C compiler cannot run a test under %s: exit %d %+v\n%s", list, code, results, stderr)
				}
				t.Skipf("the host C compiler cannot run a test under %s: exit %d %+v", list, code, results)
			}
			for name, resident := range isolationModes {
				t.Run(name, func(t *testing.T) {
					// Starved once, then passes.
					cfg := base("^TestQuick$", starvedTimeout, resident)
					cfg.TimeoutRetries, cfg.starve = spareRetries, starveExecution(1)
					code, results, stderr := runConfig(t, cfg, dir)
					if code != 0 || len(results) != 1 || results[0].Status != "pass" || results[0].TimeoutRetries < 1 {
						t.Fatalf("a starved sanitized case must pass with its retry recorded: exit %d %+v\n%s", code, results, stderr)
					}

					// Spins: no execution that had its share is repeated.
					var mu sync.Mutex
					var executions []outcome
					cfg = base("^TestSpins$", 3*time.Second, resident)
					cfg.observe = func(out outcome) {
						mu.Lock()
						defer mu.Unlock()
						executions = append(executions, out)
					}
					code, results, stderr = runConfig(t, cfg, dir)
					if code != 1 || len(results) != 1 || results[0].Failure != "timeout" || results[0].Class != "liveness" {
						t.Fatalf("a spinning sanitized case must time out: exit %d %+v\n%s", code, results, stderr)
					}
					if len(executions) != 1+results[0].TimeoutRetries {
						t.Fatalf("%d executions for %d recorded retries", len(executions), results[0].TimeoutRetries)
					}
					for i, out := range executions {
						last := i == len(executions)-1
						if !last && !suspectedStarved(out, usedBudget(cfg.Timeout, true)) {
							t.Fatalf("execution %d used %s of processor time and was executed again", i, out.cpu)
						}
						if last && suspectedStarved(out, usedBudget(cfg.Timeout, true)) && results[0].TimeoutRetries != cfg.TimeoutRetries {
							t.Fatalf("execution %d was suspected of starvation and not executed again: %+v", i, out)
						}
					}

					// Blocks: the runtime's start-up is all the processor
					// time there is — more than a sixty-fourth of this
					// timeout under AddressSanitizer and ThreadSanitizer —
					// and it stays under a sanitized build's threshold.
					executions = nil
					cfg = base("^TestBlocks$", 3*time.Second, resident)
					cfg.observe = func(out outcome) {
						mu.Lock()
						defer mu.Unlock()
						executions = append(executions, out)
					}
					code, results, stderr = runConfig(t, cfg, dir)
					if code != 1 || len(results) != 1 || results[0].Failure != "timeout" || results[0].Class != "liveness" {
						t.Fatalf("a blocked sanitized case must time out: exit %d %+v\n%s", code, results, stderr)
					}
					for i, out := range executions {
						t.Logf("blocked execution %d: processor time %s (known %v), share %s", i, out.cpu, out.cpuKnown, usedBudget(cfg.Timeout, true))
					}
					if results[0].TimeoutRetries != cfg.TimeoutRetries {
						t.Fatalf("a blocked sanitized case is re-executed %d times, got %d: %+v", cfg.TimeoutRetries, results[0].TimeoutRetries, results[0])
					}

					// A finding stays that finding.
					if !set.Has(toolchain.Address) {
						return
					}
					code, results, stderr = runConfig(t, base("^TestClaimsTooMuch$", quietTimeout, resident), dir)
					if code != 1 || len(results) != 1 {
						t.Fatalf("exit %d %+v\n%s", code, results, stderr)
					}
					finding := results[0]
					if finding.Status != "fail" || finding.Class != "crash" || !strings.HasPrefix(finding.Failure, "exit:") || !strings.Contains(finding.Output, "AddressSanitizer") || finding.TimeoutRetries != 0 || finding.Artifact == "" {
						t.Fatalf("the over-claimed read must be reported by AddressSanitizer: %+v", finding)
					}
					if err := os.RemoveAll(filepath.Join(dir, "testdata")); err != nil {
						t.Fatal(err)
					}
					// The simulated starvation waits out a whole budget, and
					// the budget must still cover a report: symbolizing one
					// takes seconds on a loaded machine (the reason a
					// sanitized case's default timeout is at least 20 s).
					cfg = base("^TestClaimsTooMuch$", 30*time.Second, resident)
					cfg.TimeoutRetries, cfg.starve = spareRetries, starveExecution(1)
					code, results, stderr = runConfig(t, cfg, dir)
					if code != 1 || len(results) != 1 {
						t.Fatalf("exit %d %+v\n%s", code, results, stderr)
					}
					starved := results[0]
					if starved.Failure != finding.Failure || starved.Class != finding.Class || !strings.Contains(starved.Output, "AddressSanitizer") || starved.TimeoutRetries < 1 || starved.TimeoutCPUNanos != nil || starved.Artifact == "" {
						t.Fatalf("a starved first execution changed the finding:\n%+v\n%+v", finding, starved)
					}
					if err := os.RemoveAll(filepath.Join(dir, "testdata")); err != nil {
						t.Fatal(err)
					}
				})
			}
		})
	}
}
