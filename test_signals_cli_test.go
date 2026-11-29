//go:build darwin || linux

package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/signal"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
)

// `oak test` under signals (docs/spec/115-tooling.md section 1, "Signals";
// docs/spec/110-testing.md, "Resident workers"; review report cli-dx,
// finding 6). The command is this test binary run as `oak`, as in
// child_signals_cli_test.go, whose helpers these tests use.
//
// Every test holds the command in the state it is about before it sends a
// signal, and finds that state in the process table or on disk, not by
// waiting a while: the C compiler's subprocess running, the process of a
// case running, a resident worker with the case it forked, a campaign that
// has saved its state.

// slowTestSource is a test that runs for hours: a recurrence the C
// compiler cannot close, so the loop is there at every optimization level
// (docs/spec/90-backend.md section 2b).
const slowTestSource = `package main

import(testing)

TestSlow: (): () {
  acc: u64 = u64(1)
  i: u64 = u64(0)
  while i < u64(40000000000000) {
    acc = acc * u64(6364136223846793005) + u64(1442695040888963407)
    i = i + u64(1)
  }
  test_check(acc == u64(12345), u32(1))
}
`

// passingPropertySource is a property that no input fails: a campaign
// over it goes on for as many cases as --runs asks for. A case takes about
// a millisecond, so that a campaign of the most cases --runs allows, a
// million, lasts minutes on any machine.
const passingPropertySource = `package main

import(testing)

PropertyAlwaysPasses: (data: []u8): () {
  acc: u64 = u64(1)
  i: u64 = u64(0)
  while i < u64(1000000) {
    acc = acc * u64(6364136223846793005) + u64(1442695040888963407)
    i = i + u64(1)
  }
  test_check(acc != u64(0), u32(1))
  testing_classify(u32(1))
}
`

// failingPropertySource is a property that every input fails: the runner
// records a replay file for it under testdata/oak.
const failingPropertySource = `package main

import(testing)

PropertyAlwaysFails: (data: []u8): () {
  test_check(false, u32(7))
}
`

// signalTestPackage writes a package that holds one test file.
func signalTestPackage(t *testing.T, source string) string {
	t.Helper()
	return signalTestPackageAt(t, filepath.Join(t.TempDir(), "pkg"), source)
}

// signalTestPackageAt writes a package that holds one test file, as the
// directory dir.
func signalTestPackageAt(t *testing.T, dir, source string) string {
	t.Helper()
	if err := os.Mkdir(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "signals_test.oak"), []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	return dir
}

// unfinishedCompiler writes a C compiler for `oak test` that does not
// finish a compile. It names itself at once, because the runner asks a
// compiler for its identity before it compiles with it; for the rest it is
// slowCompiler, a driver that waits for a subprocess. A stubborn one
// ignores the signals a command passes on, and so does its subprocess,
// which inherits that: only a kill ends the two.
func unfinishedCompiler(t *testing.T, stubborn bool) string {
	t.Helper()
	script := "#!/bin/sh\n"
	if stubborn {
		script += "trap '' TERM INT HUP\n"
	}
	script += "for argument in \"$@\"; do\n  if [ \"$argument\" = \"--version\" ]; then echo 'unfinished cc 1'; exit 0; fi\ndone\nsleep 120\nexit 1\n"
	compiler := filepath.Join(t.TempDir(), "cc")
	if err := os.WriteFile(compiler, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	return compiler
}

// testProgramArguments returns the arguments of a command line that runs a
// package's test program: the file "test" in a build directory, oak-test-*.
func testProgramArguments(command string) ([]string, bool) {
	fields := strings.Fields(command)
	if len(fields) == 0 || filepath.Base(fields[0]) != "test" || !strings.HasPrefix(filepath.Base(filepath.Dir(fields[0])), "oak-test-") {
		return nil, false
	}
	return fields[1:], true
}

// isTestWorker accepts a resident worker, and the case a worker forks,
// which keeps the worker's command line.
func isTestWorker(command string) bool {
	arguments, ok := testProgramArguments(command)
	return ok && len(arguments) == 1 && arguments[0] == "serve"
}

// isTestCase accepts the process of one case under --resident=false, whose
// arguments are the test's index and its report file.
func isTestCase(command string) bool {
	arguments, ok := testProgramArguments(command)
	return ok && len(arguments) == 2
}

// awaitChildren waits until at least n processes below the command have a
// command line that match accepts, and returns them.
func (p *oakProcess) awaitChildren(what string, n int, match func(command string) bool) []int {
	p.t.Helper()
	deadline := time.Now().Add(startLimit)
	for {
		var found []int
		for pid, command := range p.descendants() {
			if match(command) {
				found = append(found, pid)
			}
		}
		if len(found) >= n {
			return found
		}
		select {
		case <-p.exited:
			p.t.Fatalf("the command ended before it started %s: %s", what, p.outcome())
		case <-time.After(100 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			p.t.Fatalf("the command did not start %s within %s", what, startLimit)
		}
	}
}

// awaitPath waits until a path matches pattern, and returns it.
func (p *oakProcess) awaitPath(what, pattern string) string {
	p.t.Helper()
	deadline := time.Now().Add(startLimit)
	for {
		if matches, _ := filepath.Glob(pattern); len(matches) > 0 {
			return matches[0]
		}
		select {
		case <-p.exited:
			p.t.Fatalf("the command ended before %s: %s", what, p.outcome())
		case <-time.After(20 * time.Millisecond):
		}
		if time.Now().After(deadline) {
			p.t.Fatalf("the command did not get to where %s within %s", what, startLimit)
		}
	}
}

// awaitOutput waits for a line of the command's standard output that match
// accepts.
func (p *oakProcess) awaitOutput(what string, match func(line string) bool) {
	p.t.Helper()
	timeout := time.After(startLimit)
	for {
		select {
		case text, open := <-p.lines:
			if !open {
				p.t.Fatalf("the command ended before it printed %s: %s", what, p.outcome())
			}
			if match(text) {
				return
			}
		case <-timeout:
			p.t.Fatalf("the command did not print %s within %s", what, startLimit)
		}
	}
}

// signalGroup sends sig to the command's process group, as a terminal does
// for Ctrl-C. The command leads that group (startOak).
func (p *oakProcess) signalGroup(sig syscall.Signal) time.Time {
	p.t.Helper()
	sent := time.Now()
	if err := syscall.Kill(-p.cmd.Process.Pid, sig); err != nil {
		p.t.Fatal(err)
	}
	return sent
}

// testInterruptions are interruptions and the loss of the terminal.
var testInterruptions = []struct {
	sig    syscall.Signal
	status int
}{
	{syscall.SIGTERM, 143},
	{syscall.SIGINT, 130},
	{syscall.SIGHUP, 129},
}

// skipIgnored skips a test of a signal that this process ignores: a
// command it starts ignores the signal too, and is right to
// (docs/spec/115-tooling.md section 1: SIGHUP under nohup stays ignored).
func skipIgnored(t *testing.T, sig syscall.Signal) {
	t.Helper()
	if signal.Ignored(sig) {
		t.Skipf("%s is ignored in this process, so a command it starts ignores it as well", sig)
	}
}

// testFixtures are the packages the tests run `oak test` on, and a build
// cache of the test's own, so that a package's test program is compiled
// once however often the test starts the command.
type testFixtures struct {
	slow, passing, cache string
}

func newTestFixtures(t *testing.T) *testFixtures {
	t.Helper()
	return &testFixtures{
		slow:    signalTestPackage(t, slowTestSource),
		passing: signalTestPackage(t, passingPropertySource),
		cache:   t.TempDir(),
	}
}

// start runs `oak test args...` with the fixtures' build cache.
func (f *testFixtures) start(t *testing.T, args ...string) *oakProcess {
	t.Helper()
	// No case and no compile of these tests is to end on a time limit.
	args = append([]string{"test", "--timeout", "30m", "--build-timeout", "30m"}, args...)
	return startOak(t, t.TempDir(), []string{"OAKCACHE=" + f.cache}, args...)
}

// A heldTest is `oak test` in one state.
type heldTest struct {
	command *oakProcess
	// programs are the processes that make up the state.
	programs []int
	// kept, when set, checks after the command has ended what the command
	// wrote on purpose and is to leave behind.
	kept func(t *testing.T)
}

// testPhases are the states a signal can find `oak test` in while a
// program it started runs.
var testPhases = []struct {
	name string
	hold func(t *testing.T, f *testFixtures) heldTest
}{
	{"compiling", func(t *testing.T, f *testFixtures) heldTest {
		return holdTestCompiling(t, f, unfinishedCompiler(t, false))
	}},
	{"case", holdTestCase},
	{"worker", holdTestWorker},
	{"campaign", holdTestCampaign},
}

// noVerdict checks that the command printed no result line. What a signal
// ended is not a failure of the package or of the test: the command says
// nothing about it (docs/spec/115-tooling.md section 1, "Signals").
func noVerdict(command *oakProcess) func(t *testing.T) {
	return func(t *testing.T) {
		t.Helper()
		text := command.outcome()
		command.mu.Lock()
		defer command.mu.Unlock()
		for _, line := range command.printed {
			for _, verdict := range []string{"PASS ", "FAIL ", "ERROR "} {
				if strings.HasPrefix(line, verdict) {
					t.Errorf("the command gave a verdict on what the signal ended: %s", text)
					return
				}
			}
		}
	}
}

// holdTestCompiling returns `oak test` while the C compiler runs: the
// driver and its subprocess. The build cache is off, so the compile is not
// answered from it.
func holdTestCompiling(t *testing.T, f *testFixtures, compiler string) heldTest {
	t.Helper()
	command := startOak(t, t.TempDir(), []string{"OAKCACHE=off"}, "test", "--build-timeout", "30m", "--cc", compiler, f.slow)
	driver := command.awaitChild("the C compiler", func(command string) bool {
		return strings.Contains(command, compiler) && !strings.Contains(command, "--version")
	})
	subprocess := command.awaitChild("the C compiler's subprocess", func(command string) bool { return command == "sleep 120" })
	return heldTest{command: command, programs: []int{driver, subprocess}, kept: noVerdict(command)}
}

// holdTestCase returns `oak test --resident=false` while the process of a
// case runs.
func holdTestCase(t *testing.T, f *testFixtures) heldTest {
	t.Helper()
	command := f.start(t, "--resident=false", f.slow)
	return heldTest{command: command, programs: []int{command.awaitChild("the process of a case", isTestCase)}, kept: noVerdict(command)}
}

// holdTestWorker returns `oak test` while a resident worker serves a case:
// the worker and the case it forked.
func holdTestWorker(t *testing.T, f *testFixtures) heldTest {
	t.Helper()
	command := f.start(t, f.slow)
	return heldTest{command: command, programs: command.awaitChildren("a resident worker and the case it forked", 2, isTestWorker), kept: noVerdict(command)}
}

// holdTestCampaign returns `oak test --campaign` during a property
// campaign: it has saved the campaign's state, which it does after each
// batch of cases, and has far more cases to run than a test lasts. The
// state is a result. It is to be there afterwards, whole, and alone: the
// temporary file it is written through is scratch.
func holdTestCampaign(t *testing.T, f *testFixtures) heldTest {
	t.Helper()
	state := filepath.Join(t.TempDir(), "campaign")
	command := f.start(t, "--workers", "4", "--runs", "1000000", "--campaign", state, f.passing)
	command.awaitPath("the campaign saved its state", filepath.Join(state, "*.json"))
	workers := command.awaitChildren("the campaign's workers", 1, isTestWorker)
	return heldTest{command: command, programs: workers, kept: func(t *testing.T) {
		t.Helper()
		entries, err := os.ReadDir(state)
		if err != nil {
			t.Fatal(err)
		}
		if len(entries) != 1 || !strings.HasSuffix(entries[0].Name(), ".json") || strings.HasPrefix(entries[0].Name(), ".") {
			var names []string
			for _, entry := range entries {
				names = append(names, entry.Name())
			}
			t.Fatalf("the campaign directory holds %v, want the campaign's state alone", names)
		}
		data, err := os.ReadFile(filepath.Join(state, entries[0].Name()))
		if err != nil {
			t.Fatal(err)
		}
		var saved struct {
			Test        string `json:"test"`
			NextAttempt int    `json:"next_attempt"`
		}
		if err := json.Unmarshal(data, &saved); err != nil || saved.Test != "PropertyAlwaysPasses" || saved.NextAttempt <= 0 {
			t.Errorf("the campaign's state is not one to continue from (%v):\n%s", err, data)
		}
		// The cases the signal ended are not failures: the property has
		// none, and the command neither reports one nor records a replay
		// file for one.
		noVerdict(command)(t)
		if _, err := os.Stat(filepath.Join(f.passing, "testdata")); !errors.Is(err, os.ErrNotExist) {
			t.Errorf("the interrupted campaign recorded a replay file for a property that never fails (stat testdata: %v)", err)
		}
	}}
}

// ended checks that the command, signaled at sent, ended as the rule says:
// its programs within limit, its exit status the signal's, nothing left
// running or in its temporary directory, and what it was to keep, kept.
func (h heldTest) ended(t *testing.T, sent time.Time, limit time.Duration, status int) {
	t.Helper()
	endedWithin(t, sent, limit, h.programs...)
	if got := h.command.status(); got != status {
		t.Errorf("exit status %d, want %d; standard error:\n%s", got, status, h.command.stderr.String())
	}
	h.command.nothingLeft()
	if h.kept != nil {
		h.kept(t)
	}
}

// One SIGTERM, SIGINT or SIGHUP to `oak test` alone ends the programs it
// started within a second, whatever it was doing: compiling the test
// program, running a case in a process of its own, serving a case from a
// resident worker, or running a campaign. It exits with the signal's
// status, and no oak-test-* directory is left (review report cli-dx,
// finding 6, which the command was the last to be held to).
func TestTestEndsItsProgramsOnASignal(t *testing.T) {
	fixtures := newTestFixtures(t)
	for _, phase := range testPhases {
		for _, c := range testInterruptions {
			t.Run(phase.name+"/"+c.sig.String(), func(t *testing.T) {
				skipIgnored(t, c.sig)
				held := phase.hold(t, fixtures)
				held.ended(t, held.command.signal(c.sig), endLimit, c.status)
			})
		}
	}
}

// The same when the signal goes to the command's process group, as the
// terminal sends Ctrl-C. The programs are in sessions and process groups
// of their own, which the test checks, so the signal does not reach them:
// they end because the command ends them.
func TestTestEndsItsProgramsOnASignalToItsGroup(t *testing.T) {
	fixtures := newTestFixtures(t)
	for _, phase := range testPhases {
		t.Run(phase.name, func(t *testing.T) {
			held := phase.hold(t, fixtures)
			for _, program := range held.programs {
				if group, err := syscall.Getpgid(program); err == nil && group == held.command.cmd.Process.Pid {
					t.Fatalf("process %d is in the command's process group: the signal reaches it without the command", program)
				}
			}
			held.ended(t, held.command.signalGroup(syscall.SIGINT), endLimit, 130)
		})
	}
}

// A second signal does not leave `oak test` half stopped. The C compiler
// here ignores the signals the command passes on. After one signal the
// command waits out the grace period it gives a program, half a second,
// and kills the compiler. A second signal, of another kind so that the
// two cannot be delivered as one, ends the wait: the compiler is killed
// at once. Either way the command exits with the first signal's status
// and leaves nothing.
func TestTestEndsOnASecondSignal(t *testing.T) {
	const grace = 500 * time.Millisecond
	fixtures := newTestFixtures(t)
	t.Run("one signal, a compiler that ignores it", func(t *testing.T) {
		held := holdTestCompiling(t, fixtures, unfinishedCompiler(t, true))
		held.ended(t, held.command.signal(syscall.SIGTERM), grace+endLimit, 143)
	})
	t.Run("two signals, a compiler that ignores them", func(t *testing.T) {
		held := holdTestCompiling(t, fixtures, unfinishedCompiler(t, true))
		held.command.signal(syscall.SIGINT)
		held.ended(t, held.command.signal(syscall.SIGTERM), endLimit, 130)
	})
	t.Run("two signals, a resident worker", func(t *testing.T) {
		held := holdTestWorker(t, fixtures)
		held.command.signal(syscall.SIGINT)
		held.ended(t, held.command.signal(syscall.SIGTERM), endLimit, 130)
	})
}

// What `oak test` writes on purpose is not scratch. A failing property
// gets a replay file beside the package's sources, under testdata/oak: it
// is how the failure is run again and what a project keeps
// (docs/spec/110-testing.md). A signal that ends the command later leaves
// that file exactly as it was written, and nothing beside it, while the
// build directory goes like any other scratch.
//
// The command tests two packages, one process per case: the failing
// property's first, by the order of the arguments and by name, then the
// slow test's. When it has reported the property's failure, every case of
// the first package has ended, so a case's process found after that is the
// slow test of the second: the signal comes while the command is at work,
// after the file was recorded.
func TestTestKeepsTheReplayFileItRecorded(t *testing.T) {
	fixtures := newTestFixtures(t)
	packages := t.TempDir()
	failing := signalTestPackageAt(t, filepath.Join(packages, "a_failing"), failingPropertySource)
	slow := signalTestPackageAt(t, filepath.Join(packages, "b_slow"), slowTestSource)
	command := fixtures.start(t, "--resident=false", failing, slow)
	command.awaitOutput("the property's failure", func(line string) bool {
		return strings.HasPrefix(line, "FAIL") && strings.Contains(line, "PropertyAlwaysFails")
	})
	corpus := filepath.Join(failing, "testdata", "oak", "PropertyAlwaysFails")
	replay := command.awaitPath("it recorded a replay file", filepath.Join(corpus, "*.json"))
	recorded, err := os.ReadFile(replay)
	if err != nil {
		t.Fatal(err)
	}
	held := heldTest{command: command, programs: []int{command.awaitChild("the process of the slow test", isTestCase)}}
	held.ended(t, command.signal(syscall.SIGTERM), endLimit, 143)

	entries, err := os.ReadDir(corpus)
	if err != nil {
		t.Fatalf("the replay file's directory is gone: %v", err)
	}
	if len(entries) != 1 || entries[0].Name() != filepath.Base(replay) {
		var names []string
		for _, entry := range entries {
			names = append(names, entry.Name())
		}
		t.Errorf("%s holds %v, want the replay file %s alone", corpus, names, filepath.Base(replay))
	}
	after, err := os.ReadFile(replay)
	if err != nil {
		t.Fatalf("the replay file is gone: %v", err)
	}
	if !bytes.Equal(after, recorded) {
		t.Errorf("the replay file changed when the command was signaled:\n%s\nwas:\n%s", after, recorded)
	}
	var artifact struct {
		Test      string `json:"test"`
		Signature string `json:"signature"`
	}
	if err := json.Unmarshal(after, &artifact); err != nil || artifact.Test != "PropertyAlwaysFails" || artifact.Signature == "" {
		t.Errorf("the replay file does not name the failure it replays (%v):\n%s", err, after)
	}
}

// A case that runs into --timeout is ended, and in a resident worker its
// worker with it; the command reports the timeout, goes on, and leaves
// nothing running when it exits (a case that outlived its worker was
// reported with #868). The test follows the command's processes for as
// long as it runs, and counts for nothing unless it saw the test program.
func TestTestEndsATimedOutCase(t *testing.T) {
	fixtures := newTestFixtures(t)
	for _, mode := range []string{"--resident=true", "--resident=false"} {
		t.Run(mode, func(t *testing.T) {
			for run := 0; run < 2; run++ {
				command := startOak(t, t.TempDir(), []string{"OAKCACHE=" + fixtures.cache},
					"test", mode, "--timeout", "5s", "--timeout-retries", "0", "--build-timeout", "30m", fixtures.slow)
				seen, started := false, time.Now()
				for running := true; running; {
					for _, line := range command.descendants() {
						seen = seen || isTestWorker(line) || isTestCase(line)
					}
					select {
					case <-command.exited:
						running = false
					case <-time.After(50 * time.Millisecond):
					}
					if time.Since(started) > startLimit {
						t.Fatalf("the command still runs %s after it started with a time limit of 5s for its one case", startLimit)
					}
				}
				outcome := command.outcome()
				if status := command.status(); status != 1 || !strings.Contains(outcome, "timeout") {
					t.Fatalf("the case did not run into the time limit (want exit status 1 and a timeout): %s", outcome)
				}
				if !seen {
					t.Fatalf("the test program was not seen while the command ran, so nothing is known about its end: %s", outcome)
				}
				command.nothingLeft()
			}
		})
	}
}

// A process that is killed outright can neither end what it started nor
// remove anything. The programs of `oak test` end all the same. A resident
// worker reads the end of its standard input and kills the case it forked;
// the watchdog kills what is recorded with it, and it alone ends the
// process of a case under --resident=false, which read its input long
// ago. The build directory stays: nothing is left that could remove it.
func TestTestProgramsEndWhenOakIsKilled(t *testing.T) {
	// The watchdog acts once it has started (TestChildrenEndWhenOakIsKilled).
	const watchdogLimit = 30 * time.Second
	fixtures := newTestFixtures(t)
	for _, phase := range testPhases {
		if phase.name != "case" && phase.name != "worker" {
			continue
		}
		t.Run(phase.name, func(t *testing.T) {
			held := phase.hold(t, fixtures)
			watchdog := held.command.awaitChild("the watchdog", isWatchdog)
			sent := held.command.signal(syscall.SIGKILL)
			endedWithin(t, sent, watchdogLimit, append(held.programs, watchdog)...)
			if status := held.command.status(); status != -1 {
				t.Errorf("exit status %d, want a death by signal", status)
			}
			left := held.command.leftBehind()
			if len(left) != 1 || !strings.HasPrefix(left[0], "oak-test-") {
				t.Errorf("the killed command left %v in its temporary directory, want its build directory oak-test-* and nothing else", left)
			}
		})
	}
}
