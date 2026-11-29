package testrunner

import (
	"strings"
	"testing"
)

// `oak test` links the harness's own C main (docs/spec/110-testing.md,
// "Entry points and discovery"), so the package under test needs no entry
// point: main may be absent, and a main with a parameter is an ordinary
// function. A parameterless main keeps its C entry wrapper in the test
// binary, renamed and never called. When its result is one the wrapper
// cannot return, the build is refused with the entry point's diagnostic
// (docs/spec/90-backend.md §3a); it used to end in the C compiler's
// "operand of type 'oak_P' ... where arithmetic or pointer type is
// required" against test.c.
func TestApplicationMainUnderTest(t *testing.T) {
	for _, tc := range []struct{ name, application, test string }{
		{"no main", "twice: (x: u32): u32 = x + x\n", "TestTwice: (): () {\n  assert(twice(u32(2)) == u32(4))\n}\n"},
		{"main with a parameter", "main: (x: u32): u32 = x + x\n", "TestMain: (): () {\n  assert(main(u32(2)) == u32(4))\n}\n"},
		{"main with a status", "main: (): i32 = 7\n", "TestMain: (): () {\n  assert(main() == 7)\n}\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := fixture(t, map[string]string{"app.oak": tc.application, "app_test.oak": tc.test})
			code, results, stderr := runCLI(t, dir)
			if code != 0 || len(results) != 1 || results[0].Status != "pass" {
				t.Fatalf("exit %d, results %+v\n%s", code, results, stderr)
			}
		})
	}
	dir := fixture(t, map[string]string{
		"app.oak":      "P: type = { x: i32 }\nmain: (): P = P{ x: 1 }\n",
		"app_test.oak": "TestMain: (): () {\n  assert(main().x == 1)\n}\n",
	})
	code, results, stderr := runCLI(t, dir)
	if code == 0 || len(results) != 1 || results[0].Status != "error" {
		t.Fatalf("exit %d, results %+v\n%s", code, results, stderr)
	}
	failure := results[0].Failure
	for _, want := range []string{"error[OAK-C0203]: ", "main returns P, which the C entry wrapper cannot return as the exit status"} {
		if !strings.Contains(failure, want) {
			t.Errorf("failure does not contain %q:\n%s", want, failure)
		}
	}
	for _, raw := range []string{"test.c", "C compilation", "oak_P"} {
		if strings.Contains(failure, raw) {
			t.Errorf("the C compiler ran (%q):\n%s", raw, failure)
		}
	}
}
