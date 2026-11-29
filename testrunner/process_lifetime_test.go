//go:build darwin || linux

package testrunner

import (
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// The programs the runner starts end with a run, and its build directory
// goes with it (docs/spec/115-tooling.md section 1, "Signals";
// docs/spec/110-testing.md, "Resident workers"). These tests run the
// runner in this process, where a run returns; the root package's
// test_signals_cli_test.go runs the command and signals it.

// privateTemp gives the runner a temporary directory that nothing else
// uses, so that what a run leaves there, and every process that runs a
// test program built there, is this test's.
func privateTemp(t *testing.T) string {
	t.Helper()
	tmp := t.TempDir()
	t.Setenv("TMPDIR", tmp)
	return tmp
}

// leftIn lists a temporary directory.
func leftIn(t *testing.T, tmp string) []string {
	t.Helper()
	entries, err := os.ReadDir(tmp)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, entry := range entries {
		names = append(names, entry.Name())
	}
	return names
}

// testPrograms lists the processes that run a test program built under
// tmp, by process id. A process that has ended and is not yet collected
// has no command line to show and is not one.
func testPrograms(t *testing.T, tmp string) map[int]string {
	t.Helper()
	out, err := exec.Command("ps", "-A", "-o", "pid=", "-o", "command=").Output()
	if err != nil {
		t.Fatalf("ps: %v", err)
	}
	found := map[int]string{}
	for _, line := range strings.Split(string(out), "\n") {
		fields := strings.Fields(line)
		if len(fields) < 2 || !strings.HasPrefix(fields[1], tmp+string(filepath.Separator)) {
			continue
		}
		if pid, err := strconv.Atoi(fields[0]); err == nil {
			found[pid] = strings.Join(fields[1:], " ")
		}
	}
	return found
}

// A case that runs into --timeout is ended, and in a resident worker its
// worker with it: when the run has returned, no process of the test
// program is left and neither is its build directory. A case that outlived
// its worker and kept a processor busy was reported with #868; a worker's
// process group is now killed until nothing of it is alive
// (residentWorker.kill). The time limit is short, so that the kill comes
// while the worker is still at work on the case.
func TestTimedOutCaseLeavesNothingBehind(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)

TestHangs: (): () {
  i: u32 = u32(0)
  while i < u32(10) {
    i = i % u32(5)
  }
}
`})
	tmp := privateTemp(t)
	for _, mode := range []string{"--resident=true", "--resident=false"} {
		t.Run(mode, func(t *testing.T) {
			for round := 0; round < 3; round++ {
				code, results, stderr := runCLI(t, "--timeout", "300ms", "--timeout-retries", "0", mode, dir)
				if code != 1 || len(results) != 1 || results[0].Failure != "timeout" {
					t.Fatalf("round %d: the case did not run into the time limit: exit %d, %+v\n%s", round, code, results, stderr)
				}
				// A process that was killed takes a moment to be gone; one
				// that was missed stays.
				left := testPrograms(t, tmp)
				for deadline := time.Now().Add(5 * time.Second); len(left) != 0 && time.Now().Before(deadline); left = testPrograms(t, tmp) {
					time.Sleep(50 * time.Millisecond)
				}
				for pid, command := range left {
					t.Errorf("round %d: still running after the run returned: %d %s", round, pid, command)
					_ = syscall.Kill(pid, syscall.SIGKILL)
				}
				if left := leftIn(t, tmp); len(left) != 0 {
					t.Errorf("round %d: left in the temporary directory: %v", round, left)
				}
			}
		})
	}
}

// The build directory of a package's test program is removed when the run
// is done with the package, however the package fared: it is recorded as
// the command's scratch when it is made (buildNative), and every way out
// removes it through that record.
func TestBuildDirectoryGoesWithTheRun(t *testing.T) {
	passing := fixture(t, map[string]string{"a_test.oak": "import(testing)\n\nTestPasses: (): () { test_check(true, u32(1)) }\n"})
	failing := fixture(t, map[string]string{"a_test.oak": "import(testing)\n\nTestFails: (): () { test_check(false, u32(1)) }\n"})
	// A C compiler that names itself and compiles nothing.
	broken := filepath.Join(t.TempDir(), "cc")
	script := "#!/bin/sh\nfor argument in \"$@\"; do\n  if [ \"$argument\" = \"--version\" ]; then echo 'broken cc 1'; exit 0; fi\ndone\necho 'no compile today' >&2\nexit 1\n"
	if err := os.WriteFile(broken, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	tmp := privateTemp(t)
	for _, c := range []struct {
		name string
		args []string
		code int
	}{
		{"a passing test", []string{passing}, 0},
		{"a failing test", []string{failing}, 1},
		{"one process per case", []string{"--resident=false", passing}, 0},
		{"a compile that fails", []string{"--cc", broken, passing}, 2},
		{"a compiler that does not start", []string{"--cc", filepath.Join(tmp, "missing-cc"), passing}, 2},
		{"two packages", []string{failing, passing}, 1},
	} {
		t.Run(c.name, func(t *testing.T) {
			code, results, stderr := runCLI(t, c.args...)
			if code != c.code {
				t.Fatalf("exit %d, want %d: %+v\n%s", code, c.code, results, stderr)
			}
			if left := leftIn(t, tmp); len(left) != 0 {
				t.Errorf("left in the temporary directory: %v", left)
			}
		})
	}
}
