package testrunner

import (
	"encoding/json"
	"strings"
	"testing"
)

// The harness is cached under a key that holds the environment its C
// compiler reads, as a build is (docs/spec/115-tooling.md section 3.1):
// it is compiled once for one environment, served from the cache while
// that stays, and compiled again when a variable the compiler reads has
// another value. SOURCE_DATE_EPOCH is such a variable for clang and for
// GCC, and changes nothing else about the compile.
func TestHarnessCacheKeyHoldsCompilerEnvironment(t *testing.T) {
	t.Setenv("OAKCACHE", t.TempDir())
	dir := fixture(t, map[string]string{"a_test.oak": "import(testing)\nTestPass: (): () { test_check(true, u32(1)) }\n"})
	compiles := func(when string) int {
		t.Helper()
		code, results, stderr := runCLI(t, "--trace-processes", dir)
		// Do not print stderr: a process trace holds the host's environment.
		if code != 0 || len(results) != 1 {
			t.Fatalf("%s: code %d, %d results; want one passing test", when, code, len(results))
		}
		count := 0
		for _, line := range strings.Split(strings.TrimSpace(stderr), "\n") {
			var record struct{ Phase string }
			if err := json.Unmarshal([]byte(line), &record); err != nil {
				t.Fatalf("%s: the process trace has a malformed line", when)
			}
			if record.Phase == "compile" {
				count++
			}
		}
		return count
	}
	for _, step := range []struct {
		epoch, when string
		compiles    int
	}{
		{"1", "the first run", 1},
		{"1", "a second run in the same environment", 0},
		{"2", "a run under another SOURCE_DATE_EPOCH", 1},
		{"1", "a run back under the first", 0},
	} {
		t.Setenv("SOURCE_DATE_EPOCH", step.epoch)
		if got := compiles(step.when); got != step.compiles {
			t.Fatalf("%s compiled the harness %d times, want %d", step.when, got, step.compiles)
		}
	}
}
