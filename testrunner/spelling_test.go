package testrunner

import (
	"sort"
	"testing"
)

// The harness calls a test by its C symbol, and the backend spells every
// name of the package before the C compiler sees it
// (docs/spec/90-backend.md, "C identifier mangling"). The package below
// has a function with a zero width joiner in its name, a top-level
// binding and a local outside ASCII, and a test whose ASCII name reads
// like the spelling of a name outside ASCII, which the backend therefore
// respells: all of it builds, and both tests pass.
//
// Before the spelling the build of this package ended in the C compiler
// ("character <U+200D> not allowed in an identifier"), and a harness that
// wrote `oak_` before a test's name would not have found Test_U0000e9.
func TestNamesTheBackendRespellsUnderTest(t *testing.T) {
	dir := fixture(t, map[string]string{
		"app.oak": "a‍b: (x: u32): u32 = x + u32(1)\ncafé: u32 = 2\n",
		"app_test.oak": "Test_U0000e9: (): () {\n  größe: u32 = a‍b(café)\n  assert(größe == u32(3))\n}\n" +
			"TestPlain: (): () {\n  assert(a‍b(u32(1)) == café)\n}\n",
	})
	code, results, stderr := runCLI(t, dir)
	if code != 0 || len(results) != 2 {
		t.Fatalf("exit %d, results %+v\n%s", code, results, stderr)
	}
	var names []string
	for _, result := range results {
		if result.Status != "pass" {
			t.Errorf("%s: %s\n%s", result.Name, result.Status, result.Failure)
		}
		names = append(names, result.Name)
	}
	sort.Strings(names)
	// A result names its test as the program does.
	if len(names) != 2 || names[0] != "TestPlain" || names[1] != "Test_U0000e9" {
		t.Errorf("results name %q, want TestPlain and Test_U0000e9", names)
	}
}
