package testrunner

import (
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/toolchain"
)

// dialectFlags is the C dialect of `oak build` and `oak test` for the
// compiler cc (docs/spec/90-backend.md section 2b), for a test that
// compiles exported C itself.
func dialectFlags(cc string) []string {
	return toolchain.SemanticFlags(context.Background(), cc, nil, nil)
}

// divergingTimeout is the per-case budget of the tests below. Their
// expected outcome is a timeout, so load cannot fail them; but the defect
// they guard against makes the case return at once, and on a loaded
// machine a one-second budget was sometimes exceeded by process start-up
// alone, which reported the expected "timeout" for the wrong reason. Five
// seconds keeps the two apart.
const divergingTimeout = "5s"

// The test binary is compiled in the C dialect of `oak build`
// (docs/spec/90-backend.md section 2b), in which a loop is never assumed
// to terminate. settle never returns for an odd value above 1: its loop
// has a non-constant condition and no side effects, the shape C11 lets a
// compiler delete. Under the test runner's former -std=c11 clang did, and
// the test passed for a function that never returns in the built program.
func TestHangingCalleeFailsItsTest(t *testing.T) {
	dir := fixture(t, map[string]string{
		"settle.oak": `// Halve until 1. Bug: an odd value above 1 never changes, so the loop never ends.
settle: (x: u32): u32 {
  v: u32 = x
  while v != u32(1) {
    v = v % u32(2) == u32(0) ? v / u32(2) | v
  }
  u32(1)
}

main: (): i32 {
  settle(u32(3)) == u32(1) ? i32(0) | i32(1)
}
`,
		"settle_test.oak": `import(testing)

TestSettleOdd: (): () {
  test_check_eq_u32(settle(u32(3)), u32(1), u32(1))
}
`,
	})
	code, results, stderr := runCLI(t, "--timeout", divergingTimeout, dir)
	if code != 1 || len(results) != 1 {
		t.Fatalf("exit %d, %d results: %+v\n%s", code, len(results), results, stderr)
	}
	if r := results[0]; r.Status != "fail" || r.Failure != "timeout" || r.Class != "liveness" {
		t.Fatalf("a test of a function that never returns must time out, got %s %q (class %q)", r.Status, r.Failure, r.Class)
	}
}

// A test whose own loop diverges exceeds its time limit and is reported as
// a timeout (docs/spec/110-testing.md, "Failure classes"), the same in both
// isolation modes and with no output the test did not write. Under
// -std=c11 the C compiler deleted the test's case arm as unreachable, the
// harness fell through to its unknown-index exit, and the runner reported
// `crash: exit:exit status 124`. The package holds this one test: a healthy
// sibling under the same budget can be starved into a timeout of its own
// on a loaded machine.
func TestDivergingPureLoopTimesOut(t *testing.T) {
	dir := fixture(t, map[string]string{"a_test.oak": `import(testing)

TestHangs: (): () {
  i: u32 = u32(0)
  while i < u32(10) {
    i = i % u32(5)
  }
}
`})
	for _, mode := range []string{"--resident=true", "--resident=false"} {
		t.Run(mode, func(t *testing.T) {
			code, results, stderr := runCLI(t, "--timeout", divergingTimeout, mode, dir)
			if code != 1 || len(results) != 1 {
				t.Fatalf("exit %d, %d results: %+v\n%s", code, len(results), results, stderr)
			}
			hangs := results[0]
			if hangs.Status != "fail" || hangs.Failure != "timeout" || hangs.Class != "liveness" {
				t.Fatalf("a diverging loop must time out, got %s %q (class %q)", hangs.Status, hangs.Failure, hangs.Class)
			}
			if hangs.Output != "" {
				t.Fatalf("a timeout reports no output the test did not write, got %q", hangs.Output)
			}
		})
	}
}

// The question the dialect puts to the compiler is a compiler launch, so
// --trace-processes records it (docs/spec/110-testing.md, "Process
// diagnostics"), and once: the answer is kept for the rest of the run.
func TestProcessTraceRecordsTheDialectQuestion(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the stand-in compiler is a shell script")
	}
	if _, err := exec.LookPath("sh"); err != nil {
		t.Skip("no sh")
	}
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("requires cc")
	}
	// A compiler path no earlier test has asked, since the answer is kept
	// per compiler.
	standIn := filepath.Join(t.TempDir(), "cc")
	if err := os.WriteFile(standIn, []byte("#!/bin/sh\nexec \""+cc+"\" \"$@\"\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	dir := fixture(t, map[string]string{"a_test.oak": "import(testing)\nTestPass: (): () { test_check(true, u32(1)) }\n"})
	questions := func() int {
		t.Helper()
		code, results, stderr := runCLI(t, "--trace-processes", "--cc", standIn, dir)
		// Do not dump stderr: a process trace includes the host's full
		// environment.
		if code != 0 || len(results) != 1 {
			t.Fatalf("code %d, %d results; want one passing test", code, len(results))
		}
		count := 0
		for _, line := range strings.Split(strings.TrimSpace(stderr), "\n") {
			var record struct {
				Phase, Executable, CWD string
				Argv                   []string
			}
			if err := json.Unmarshal([]byte(line), &record); err != nil {
				t.Fatal("process trace contains a malformed JSON line")
			}
			if record.Phase != "compiler-dialect" {
				continue
			}
			count++
			if record.Executable != standIn || !slices.Contains(record.Argv, "-fno-finite-loops") || !slices.Contains(record.Argv, "-E") {
				t.Fatalf("the dialect question was traced as %s %q", record.Executable, record.Argv)
			}
			// The C compiler runs in the temporary build directory.
			if !strings.HasPrefix(filepath.Base(record.CWD), "oak-test-") {
				t.Fatalf("the dialect question ran in %s, want the build directory", record.CWD)
			}
		}
		return count
	}
	if count := questions(); count != 1 {
		t.Fatalf("the first build traced %d dialect questions, want 1", count)
	}
	if count := questions(); count != 0 {
		t.Fatalf("the second build traced %d dialect questions, want none: the answer is kept", count)
	}
}
