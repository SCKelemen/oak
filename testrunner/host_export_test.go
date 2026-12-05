package testrunner

import (
	"strings"
	"testing"
)

// The harness of `oak test` stands before and after the program in one C
// file and calls the host by name: fork, pipe, poll, waitpid. An export
// under one of those names defined the function the harness then called
// (docs/spec/92-ffi.md section 2.9.3; library request D73):
// `export("fork")` with the library's types, in a package whose one test
// passes, had the test reported as failing, with `harness:missing-result`.
// The runner hands the harness's text to the compilation
// (compiler.WithHarness), which reads it as it reads the unit and refuses
// the export with OAK-C0602.
func TestAnExportUnderAFunctionTheHarnessCalls(t *testing.T) {
	const test = "TestTwo: (): () {\n  assert(zq_two() == u32(2))\n}\n"
	application := func(symbol, signature string) string {
		return "export(\"" + symbol + "\") pub zq_own: " + signature + "\n\npub zq_two: (): u32 = u32(2)\n"
	}
	const asFork = "(): c.Int = c.Int(i32(0))"

	// Under a symbol nobody names the package is what it says.
	dir := fixture(t, map[string]string{"app.oak": application("zq_twin_symbol", asFork), "app_test.oak": test})
	if code, results, stderr := runCLI(t, dir); code != 0 || len(results) != 1 || results[0].Status != "pass" {
		t.Fatalf("under a symbol nobody names: exit %d, results %+v\n%s", code, results, stderr)
	}

	for _, row := range []struct {
		name, symbol, signature string
		wants                   []string
	}{
		{"only the harness calls it", "fork", asFork, []string{
			`export symbol "fork" is a function of the host that the test harness calls`,
			"= note: the test harness, which shares the C file of a test build with the program, calls it: pid_t pid = fork();",
			"= note: an export defines its symbol in the program, so that call would reach zq_own and not the host's fork",
			"= help: export the function under a symbol the test harness does not call",
		}},
		// The unit's own text is read first: a diagnostic of the program is
		// printed by a call of fprintf in every hosted unit.
		{"the unit and the harness call it", "fprintf", "(zq_x: u32): u32 = zq_x", []string{
			`export symbol "fprintf" is a function of the host that the generated C calls`,
			"= note: the generated C calls it at its line ",
			"= note: an export defines its symbol in the program, so that call would reach zq_own and not the host's fprintf",
			"= help: export the function under a symbol the generated C does not call",
		}},
	} {
		t.Run(row.name, func(t *testing.T) {
			dir := fixture(t, map[string]string{"app.oak": application(row.symbol, row.signature), "app_test.oak": test})
			code, results, stderr := runCLI(t, dir)
			if code == 0 || len(results) != 1 || results[0].Status != "error" {
				t.Fatalf("exit %d, results %+v\n%s", code, results, stderr)
			}
			failure := results[0].Failure
			for _, want := range append([]string{"error[OAK-C0602]: "}, row.wants...) {
				if !strings.Contains(failure, want) {
					t.Errorf("the failure does not contain %q:\n%s", want, failure)
				}
			}
			for _, raw := range []string{"test.c", "C compilation", "missing-result"} {
				if strings.Contains(failure, raw) {
					t.Errorf("the test binary was compiled or run (%q):\n%s", raw, failure)
				}
			}
		})
	}
}

// The export of a fuzz target's harness is one C file too, and its text
// calls longjmp and abort.
func TestAFuzzExportRefusesAnExportItsHarnessCalls(t *testing.T) {
	const test = "FuzzBytes: (data: []u8): () {\n  assert(len(data) <= u32(1048576))\n}\n"
	application := func(symbol string) string {
		return "export(\"" + symbol + "\") pub zq_own: (zq_x: u32): u32 = zq_x\n"
	}
	export := func(symbol string) (string, error) {
		dir := fixture(t, map[string]string{"app.oak": application(symbol), "app_test.oak": test})
		packages, err := Discover([]string{dir})
		if err != nil || len(packages) != 1 {
			t.Fatalf("the fixture is %d packages: %v", len(packages), err)
		}
		for _, registered := range packages[0].Registry {
			if registered.Name == "FuzzBytes" {
				return EmitFuzzHarness(packages[0], registered, 64)
			}
		}
		t.Fatalf("FuzzBytes is not registered: %+v", packages[0].Registry)
		return "", nil
	}
	if text, err := export("zq_twin_symbol"); err != nil || !strings.Contains(text, "LLVMFuzzerTestOneInput") {
		t.Fatalf("under a symbol nobody names: %v", err)
	}
	_, err := export("longjmp")
	if err == nil {
		t.Fatal("an export under longjmp is exported with the harness that calls it")
	}
	for _, want := range []string{
		"error[OAK-C0602]: ",
		`export symbol "longjmp" is a function of the host that the test harness calls`,
		"calls it: void oak_test_host_discard(void) { longjmp(oak_fuzz_discard, 1); }",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("the refusal does not contain %q:\n%v", want, err)
		}
	}
}

// A name of the program that a header of the test's C file defines as an
// object-like macro stops the C compiler at the name's stop line
// (docs/spec/90-backend.md, "C identifier mangling"; library request D73).
// The runner compiles its own file, and reads the C compiler's words
// through the function the C stage of a build reads them through
// (compiler.StoppedAtHeaderNames): the package is refused with OAK-C0601
// at the name's declaration, and not with lines about test.c.
//
// Which names a header defines is the host's to say, so the test asks it
// by trying two that the headers of macOS and of glibc define beyond ISO
// C: a package whose test passes under one of them has a host that does
// not define it.
func TestANameAHeaderDefinesIsRefusedUnderTest(t *testing.T) {
	const test = "TestHeld: (): () {\n  assert(held(u32(5)) == u32(7))\n}\n"
	application := func(name string) string {
		return "pub held: (seed: u32): u32 {\n  " + name + ": u32 = seed + 2\n  " + name + "\n}\n"
	}
	// Under a name no header has the package is what it says.
	dir := fixture(t, map[string]string{"app.oak": application("zq_twin_name"), "app_test.oak": test})
	if code, results, stderr := runCLI(t, dir); code != 0 || len(results) != 1 || results[0].Status != "pass" {
		t.Fatalf("under a name no header has: exit %d, results %+v\n%s", code, results, stderr)
	}
	for _, name := range []string{"P_tmpdir", "L_ctermid"} {
		dir := fixture(t, map[string]string{"app.oak": application(name), "app_test.oak": test})
		code, results, stderr := runCLI(t, dir)
		if code == 0 && len(results) == 1 && results[0].Status == "pass" {
			t.Logf("the host's headers do not define %s", name)
			continue
		}
		if code == 0 || len(results) != 1 || results[0].Status != "error" {
			t.Fatalf("%s: exit %d, results %+v\n%s", name, code, results, stderr)
		}
		failure := results[0].Failure
		for _, want := range []string{
			"error[OAK-C0601]: ",
			":3: the local " + name + " of held is a macro of a header of this unit: #define " + name + " ",
			"= note: the macro is defined at ",
			"= help: spell the name another way",
		} {
			if !strings.Contains(failure, want) {
				t.Errorf("%s: the failure does not contain %q:\n%s", name, want, failure)
			}
		}
		for _, raw := range []string{"test.c", "C compilation", "negative size", "oak_name_is_free"} {
			if strings.Contains(failure, raw) {
				t.Errorf("%s: the failure holds the C compiler's words (%q):\n%s", name, raw, failure)
			}
		}
		return
	}
	t.Skip("the host's headers define neither name as a macro")
}
