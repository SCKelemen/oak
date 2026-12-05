package testrunner

import (
	"encoding/json"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The package of these tests is the module package `m`: a function f in
// m.oak and a test file that registers TestTop, unless a row gives its own.
// A row adds what stands after TestTop, from line 7 of the test file on.
const (
	notRunLibrary = "package m\n\npub f: (n: u32): u32 = n + u32(1)\n"
	notRunTop     = "package m\n\nimport(testing)\n\nTestTop: (): () { test_check(f(u32(1)) == u32(2), u32(1)) }\n\n"
)

func notRunFixture(t *testing.T, files map[string]string) string {
	t.Helper()
	all := map[string]string{"oak.mod": "module example.com/m\noak 0.1.0\n", "m.oak": notRunLibrary}
	for name, text := range files {
		all[name] = text
	}
	return fixture(t, all)
}

// notRunLine is the line of a run for a declaration it does not register.
func notRunLine(dir, place, name, reason string) string {
	return "oak test: " + filepath.Join(dir, place) + ": " + name + " is not run: " + reason + "\n"
}

const (
	onlyTopLevelFunctions    = "; only top-level functions of *_test.oak files register tests"
	onlyTopLevelDeclarations = "; only top-level declarations of *_test.oak files register tests"
	listedTop                = "/TestTop (0 cases, 0 discarded, seed 1)\n"
)

// TestRunNamesWhatReadsAsATestAndIsNotRegistered holds the line a run
// prints for each declaration that reads as a test where the runner does
// not register it (docs/spec/110-testing.md, "What a run does not
// register"). Each row passed over its declaration without a word: the
// listing was TestTop alone, and a run passed with status 0 while a
// `test_check(false, …)` of the package never ran. The listing compiles
// nothing, so the rows need no C compiler.
func TestRunNamesWhatReadsAsATestAndIsNotRegistered(t *testing.T) {
	type place struct{ at, name, reason string }
	for _, row := range []struct {
		name     string
		files    map[string]string
		theorems []string
		lines    []place
	}{
		{name: "a nested module of a test file",
			files: map[string]string{"m_test.oak": notRunTop + "module inner {\n  import(testing)\n  TestInANestedModule: (): () { test_check(false, u32(2)) }\n}\n"},
			lines: []place{{"m_test.oak:9:3", "TestInANestedModule", "declared in the nested module inner" + onlyTopLevelFunctions}}},
		{name: "a nested module two deep, every kind",
			files: map[string]string{"m_test.oak": notRunTop + "module outer {\n  module deep {\n    import(testing)\n" +
				"    TestDeep: (): () { test_check(false, u32(2)) }\n" +
				"    PropertyDeep: (data: []u8): () { test_check(false, u32(3)) }\n" +
				"    FuzzDeep: (data: []u8): () { test_check(false, u32(4)) }\n" +
				"    SimDeep: (data: []u8): () { test_check(false, u32(5)) }\n" +
				"    TableDeep: (row: []u8): () { test_check(false, u32(6)) }\n" +
				"    LaunchDeep: (): () { test_check(false, u32(7)) }\n  }\n}\n"},
			lines: []place{
				{"m_test.oak:10:5", "TestDeep", "declared in the nested module deep" + onlyTopLevelFunctions},
				{"m_test.oak:11:5", "PropertyDeep", "declared in the nested module deep" + onlyTopLevelFunctions},
				{"m_test.oak:12:5", "FuzzDeep", "declared in the nested module deep" + onlyTopLevelFunctions},
				{"m_test.oak:13:5", "SimDeep", "declared in the nested module deep" + onlyTopLevelFunctions},
				{"m_test.oak:14:5", "TableDeep", "declared in the nested module deep" + onlyTopLevelFunctions},
				{"m_test.oak:15:5", "LaunchDeep", "declared in the nested module deep" + onlyTopLevelFunctions},
			}},
		{name: "a test's name in a nested module, whatever it declares",
			files: map[string]string{"m_test.oak": notRunTop + "module inner {\n  TestWithAParameter: (n: u32): u32 = n\n}\n"},
			lines: []place{{"m_test.oak:8:3", "TestWithAParameter", "declared in the nested module inner" + onlyTopLevelFunctions}}},
		{name: "inside the body of a test",
			files: map[string]string{"m_test.oak": "package m\n\nimport(testing)\n\nTestTop: (): () {\n  TestInABody: (): () { test_check(false, u32(2)) }\n  test_check(f(u32(1)) == u32(2), u32(1))\n}\n"},
			lines: []place{{"m_test.oak:6:3", "TestInABody", "declared inside the body of TestTop" + onlyTopLevelFunctions}}},
		{name: "inside a body of a nested module",
			files: map[string]string{"m_test.oak": notRunTop + "module inner {\n  helper: (): () {\n    PropertyInABody: (data: []u8): () {}\n  }\n}\n"},
			lines: []place{{"m_test.oak:9:5", "PropertyInABody", "declared inside the body of helper" + onlyTopLevelFunctions}}},
		{name: "a file that is no test file",
			files: map[string]string{"m.oak": notRunLibrary + "\nTestInAPlainFile: (): () { assert(1 == 2) }\n", "m_test.oak": notRunTop},
			lines: []place{{"m.oak:5:1", "TestInAPlainFile", "m.oak is not a *_test.oak file"}}},
		{name: "files named almost as a test file",
			files: map[string]string{"m_test.oak": notRunTop,
				"m_tests.oak": "package m\n\nTestInTestsFile: (): () { assert(1 == 2) }\n",
				"test_m.oak":  "package m\n\nPropertyInTestPrefixFile: (data: []u8): () { assert(1 == 2) }\n",
				"mtest.oak":   "package m\n\nLaunchInSuffixWithoutUnderscore: (): () { assert(1 == 2) }\n"},
			lines: []place{
				{"m_tests.oak:3:1", "TestInTestsFile", "m_tests.oak is not a *_test.oak file"},
				{"mtest.oak:3:1", "LaunchInSuffixWithoutUnderscore", "mtest.oak is not a *_test.oak file"},
				{"test_m.oak:3:1", "PropertyInTestPrefixFile", "test_m.oak is not a *_test.oak file"},
			}},
		{name: "a nested module and a body of a file that is no test file",
			files: map[string]string{"m.oak": notRunLibrary + "\nmodule inner {\n  TestInAModuleOfAPlainFile: (): () { assert(1 == 2) }\n}\n\nrun: (): () {\n  SimInABodyOfAPlainFile: (data: []u8): () {}\n}\n", "m_test.oak": notRunTop},
			lines: []place{
				{"m.oak:6:3", "TestInAModuleOfAPlainFile", "m.oak is not a *_test.oak file"},
				{"m.oak:10:3", "SimInABodyOfAPlainFile", "m.oak is not a *_test.oak file"},
			}},
		{name: "a concurrent declaration and a theorem in a nested module of a test file",
			files: map[string]string{"m_test.oak": notRunTop + "module inner {\n  cell: [1]u32\n  bump: (c: [*]u32): () { c[0] = c[0] + u32(1) }\n" +
				"  Racy: concurrent {\n    thread { bump(span(&cell)) }\n    thread { bump(span(&cell)) }\n    check { false }\n  }\n  never: theorem (x: u8) { x != x }\n}\n"},
			theorems: []string{"inner.never"},
			lines:    []place{{"m_test.oak:10:3", "Racy (concurrent)", "declared in the nested module inner" + onlyTopLevelDeclarations}}},
		{name: "a concurrent declaration in a file that is no test file",
			files: map[string]string{"m.oak": notRunLibrary + "\ncell: [1]u32\nbump: (c: [*]u32): () { c[0] = c[0] + u32(1) }\nRacyInAPlainFile: concurrent {\n  thread { bump(span(&cell)) }\n  thread { bump(span(&cell)) }\n  check { false }\n}\n", "m_test.oak": notRunTop},
			lines: []place{{"m.oak:7:1", "RacyInAPlainFile (concurrent)", "m.oak is not a *_test.oak file"}}},
		{name: "a prefix and a digit",
			files: map[string]string{"m_test.oak": notRunTop + "Test1: (): () { test_check(false, u32(2)) }\nProperty2: (data: []u8): () { test_check(false, u32(3)) }\n"},
			lines: []place{
				{"m_test.oak:7:1", "Test1", "a test's name is Test followed by an uppercase ASCII letter or an underscore"},
				{"m_test.oak:8:1", "Property2", "a test's name is Property followed by an uppercase ASCII letter or an underscore"},
			}},
		{name: "a prefix and nothing",
			files: map[string]string{"m_test.oak": notRunTop + "Test: (): () { test_check(false, u32(2)) }\nSim: (data: []u8): () { test_check(false, u32(3)) }\nLaunch: (): () { test_check(false, u32(4)) }\n"},
			lines: []place{
				{"m_test.oak:7:1", "Test", "a test's name is Test followed by an uppercase ASCII letter or an underscore"},
				{"m_test.oak:8:1", "Sim", "a test's name is Sim followed by an uppercase ASCII letter or an underscore"},
				{"m_test.oak:9:1", "Launch", "a test's name is Launch followed by an uppercase ASCII letter or an underscore"},
			}},
		{name: "a prefix and a letter outside ASCII",
			files: map[string]string{"m_test.oak": notRunTop + "TestÉcole: (): () { test_check(false, u32(2)) }\nFuzzÜber: (data: []u8): () { test_check(false, u32(3)) }\n"},
			lines: []place{
				{"m_test.oak:7:1", "TestÉcole", "a test's name is Test followed by an uppercase ASCII letter or an underscore"},
				{"m_test.oak:8:1", "FuzzÜber", "a test's name is Fuzz followed by an uppercase ASCII letter or an underscore"},
			}},
	} {
		t.Run(row.name, func(t *testing.T) {
			dir := notRunFixture(t, row.files)
			want := "LIST " + dir + listedTop
			for _, theorem := range row.theorems {
				want += "LIST " + dir + "/" + theorem + " (theorem, checked by oak prove)\n"
			}
			for _, line := range row.lines {
				want += notRunLine(dir, line.at, line.name, line.reason)
			}
			code, stdout, stderr := runText("--list", dir)
			if code != 0 || stdout != want || stderr != "" {
				t.Fatalf("--list: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
			}
			packages, err := Discover([]string{dir})
			if err != nil || len(packages) != 1 || len(packages[0].NotRun) != len(row.lines) || len(packages[0].Tests) != 1 {
				t.Fatalf("Discover: %+v, %v", packages, err)
			}
		})
	}
}

// TestRunSaysNothingOfWordsAndOfTheProgramsOwnNames holds the other side
// (docs/spec/110-testing.md, "What a run does not register"): a prefix
// followed by a lowercase letter is a word, a name in lowercase is no
// test's, the runner has the six kinds and no other, a function of the
// program that begins with a prefix is the program's unless it is declared
// as that kind's test, and a file whose name begins with a dot is no file
// of the package. None of them gets a line.
func TestRunSaysNothingOfWordsAndOfTheProgramsOwnNames(t *testing.T) {
	for _, row := range []struct {
		name  string
		files map[string]string
	}{
		{"a prefix and a lowercase letter", map[string]string{"m_test.oak": notRunTop +
			"Testlowercase: (): () { test_check(false, u32(2)) }\nSimple: (data: []u8): () {}\nTables: (row: []u8): () {}\nLauncher: (): () {}\nFuzzy: (data: []u8): () {}\nPropertyless: (data: []u8): () {}\n"}},
		{"names in lowercase", map[string]string{"m_test.oak": notRunTop +
			"test_lower: (): () { test_check(false, u32(2)) }\ntestCamel: (): () { test_check(false, u32(3)) }\nfuzz_words: (data: []u8): () {}\n"}},
		{"the prefixes of other runners", map[string]string{"m_test.oak": notRunTop +
			"BenchmarkF: (): () { test_check(false, u32(2)) }\nBenchF: (): () { test_check(false, u32(3)) }\nExampleF: (): () { test_check(false, u32(4)) }\n"}},
		{"a near name that is not declared as the kind's test", map[string]string{"m_test.oak": notRunTop +
			"Test1: (n: u32): u32 = n\nProperty2: (): () {}\nSim: type = struct { n: u32 }\nTest3: u32 = 3\n"}},
		{"a word in a nested module and in a body", map[string]string{"m_test.oak": notRunTop +
			"module inner {\n  Testbed: (): () {}\n  helper: (): () {\n    Simulate: (data: []u8): () {}\n  }\n}\n"}},
		{"the program's own names in a file that is no test file", map[string]string{"m_test.oak": notRunTop, "m.oak": notRunLibrary +
			"\nTableLookup: (i: u32): u32 = i\nTestVector: (n: u32): () {}\nSimStep: (): () {}\nLaunchCount: (): u32 = 0\nTestCase: type = struct { n: u32 }\nFuzzLimit: u32 = 3\nTest1: (): () {}\nTestGeneric[T]: (): () {}\n"}},
		{"a test file whose name begins with a dot", map[string]string{"m_test.oak": notRunTop,
			".hidden_test.oak": "package m\n\nimport(testing)\n\nTestInAHiddenFile: (): () { test_check(false, u32(2)) }\n\nmodule inner {\n  TestInAHiddenModule: (): () {}\n}\n"}},
	} {
		t.Run(row.name, func(t *testing.T) {
			dir := notRunFixture(t, row.files)
			code, stdout, stderr := runText("--list", dir)
			if want := "LIST " + dir + listedTop; code != 0 || stdout != want || stderr != "" {
				t.Fatalf("--list: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
			}
		})
	}
}

// TestRunWithNothingRegisteredNamesWhatItDoesNotRun checks a package whose
// only tests stand where the runner does not register them: the run fails
// as it did, `no matching Oak tests` with status 2, and now names them. A
// directory that holds no test file is loaded when it is the target, so a
// function of it that is declared as a test is named too.
func TestRunWithNothingRegisteredNamesWhatItDoesNotRun(t *testing.T) {
	nested := notRunFixture(t, map[string]string{"m_test.oak": "package m\n\nmodule inner {\n  import(testing)\n  TestOnlyInANestedModule: (): () { test_check(false, u32(2)) }\n}\n"})
	plain := notRunFixture(t, map[string]string{"m.oak": notRunLibrary + "\nTestInAPlainFile: (): () { assert(1 == 2) }\n"})
	for _, row := range []struct{ dir, want string }{
		{nested, notRunLine(nested, "m_test.oak:5:3", "TestOnlyInANestedModule", "declared in the nested module inner"+onlyTopLevelFunctions)},
		{plain, notRunLine(plain, "m.oak:5:1", "TestInAPlainFile", "m.oak is not a *_test.oak file")},
	} {
		for _, args := range [][]string{{row.dir}, {"--list", row.dir}} {
			code, stdout, stderr := runText(args...)
			if code != 2 || stdout != row.want || stderr != "no matching Oak tests\n" {
				t.Errorf("oak test %s: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", strings.Join(args, " "), code, stdout, stderr, row.want)
			}
		}
		// Under --json standard output carries results alone.
		code, stdout, stderr := runText("--json", row.dir)
		if code != 2 || stdout != "" || stderr != "no matching Oak tests\n"+row.want {
			t.Errorf("--json: exit %d\nstdout:\n%s\nstderr:\n%s", code, stdout, stderr)
		}
	}
}

// TestRunPassesAndNamesWhatItDidNotRun is the reproduction (found after
// the review, D92): a test file whose nested module holds a test that
// asserts false. The run passes as before, since the test is not one the
// runner registers, and ends with the line that says so; under --json the
// line goes to standard error.
func TestRunPassesAndNamesWhatItDidNotRun(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("requires cc")
	}
	dir := notRunFixture(t, map[string]string{"m_test.oak": notRunTop + "module inner {\n  import(testing)\n  TestInANestedModule: (): () { test_check(false, u32(2)) }\n}\n"})
	line := notRunLine(dir, "m_test.oak:9:3", "TestInANestedModule", "declared in the nested module inner"+onlyTopLevelFunctions)
	code, stdout, stderr := runText("--timeout", "60s", "--build-timeout", "10m", dir)
	if want := "PASS " + dir + "/TestTop (1 cases, 0 discarded, seed 1)\n" + line; code != 0 || stdout != want {
		t.Fatalf("run: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
	}
	code, results, stderr := runCLI(t, dir)
	if code != 0 || len(results) != 1 || results[0].Name != "TestTop" || results[0].Status != "pass" || stderr != line {
		t.Fatalf("--json: exit %d %+v\nstderr:\n%s", code, results, stderr)
	}
}

// TestNestedTheoremsAreListedAndCounted checks the theorems that the nested
// modules of a test file declare (docs/spec/110-testing.md, "Theorems in
// test files"): the listing and the closing count held the top-level ones
// alone, so a run said `1 theorem` of a package whose test files declare
// three. Package.Theorems, which `oak prove` reads by name, keeps the
// top-level ones alone.
func TestNestedTheoremsAreListedAndCounted(t *testing.T) {
	dir := notRunFixture(t, map[string]string{"m_test.oak": notRunTop +
		"top_holds: theorem (x: u8) { x == x }\n\nmodule inner {\n  holds: theorem (x: u8) { x == x }\n  module deep {\n    never: theorem (x: u8) { x != x }\n  }\n}\n"})
	code, stdout, stderr := runText("--list", dir)
	want := "LIST " + dir + listedTop +
		"LIST " + dir + "/top_holds (theorem, checked by oak prove)\n" +
		"LIST " + dir + "/inner.deep.never (theorem, checked by oak prove)\n" +
		"LIST " + dir + "/inner.holds (theorem, checked by oak prove)\n"
	if code != 0 || stdout != want || stderr != "" {
		t.Fatalf("--list: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
	}
	if code, stdout, _ = runText("--list", "--run", "never", dir); code != 0 || stdout != "LIST "+dir+"/inner.deep.never (theorem, checked by oak prove)\n" {
		t.Fatalf("--run never: exit %d\n%s", code, stdout)
	}
	code, stdout, stderr = runText("--list", "--json", "--run", "deep", dir)
	var record Result
	if err := json.Unmarshal([]byte(stdout), &record); err != nil || code != 0 || stderr != "" {
		t.Fatalf("--list --json: exit %d, %v\n%s%s", code, err, stdout, stderr)
	}
	if record.Name != "inner.deep.never" || record.Kind != "theorem" || record.Status != "list" || record.File != "m_test.oak" || record.Line != 12 || record.Package != dir {
		t.Fatalf("theorem record: %+v", record)
	}
	// A run that selects nothing still ends with the count.
	code, stdout, stderr = runText("--run", "^nothing$", dir)
	count := "oak test: 3 theorems in test files are not checked by oak test; run: oak prove \"" + dir + "\"\n"
	if code != 2 || stdout != count || stderr != "no matching Oak tests\n" {
		t.Fatalf("run: exit %d\nstdout:\n%s\nstderr:\n%s", code, stdout, stderr)
	}
	loaded, err := Load(dir)
	if err != nil || len(loaded.Theorems) != 1 || loaded.Theorems[0].Name != "top_holds" || len(loaded.NestedTheorems) != 0 {
		t.Fatalf("Load: %+v, %v", loaded, err)
	}
}

// TestSelectionNarrowsTheLinesAsItNarrowsTheTests checks the lines under
// the selections of a run (docs/spec/110-testing.md, "Entry points and
// discovery"): a test file given as the target takes the lines of the other
// files with their tests, and --run, which narrows what runs, takes none.
func TestSelectionNarrowsTheLinesAsItNarrowsTheTests(t *testing.T) {
	nestedIn := func(name string) string {
		return "module " + name + " {\n  Test" + strings.ToUpper(name[:1]) + name[1:] + ": (): () {}\n}\n"
	}
	dir := notRunFixture(t, map[string]string{
		"m.oak":      notRunLibrary + "\nTestInAPlainFile: (): () { assert(1 == 2) }\n",
		"a_test.oak": notRunTop + nestedIn("first"),
		"b_test.oak": "package m\n\nTestOther: (): () {}\n\n" + nestedIn("second"),
	})
	first := notRunLine(dir, "a_test.oak:8:3", "TestFirst", "declared in the nested module first"+onlyTopLevelFunctions)
	second := notRunLine(dir, "b_test.oak:6:3", "TestSecond", "declared in the nested module second"+onlyTopLevelFunctions)
	plain := notRunLine(dir, "m.oak:5:1", "TestInAPlainFile", "m.oak is not a *_test.oak file")
	top, other := "LIST "+dir+listedTop, "LIST "+dir+"/TestOther (0 cases, 0 discarded, seed 1)\n"
	for _, row := range []struct {
		args []string
		want string
	}{
		{[]string{dir}, other + top + first + second + plain},
		{[]string{filepath.Join(dir, "a_test.oak")}, top + first},
		{[]string{filepath.Join(dir, "b_test.oak")}, other + second},
		{[]string{"--run", "^TestTop$", dir}, top + first + second + plain},
	} {
		code, stdout, stderr := runText(append([]string{"--list"}, row.args...)...)
		if code != 0 || stdout != row.want || stderr != "" {
			t.Errorf("oak test --list %s: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", strings.Join(row.args, " "), code, stdout, stderr, row.want)
		}
	}
}

// TestWhatTheCommandLineLeavesOutIsNotNamed holds the silences that stay
// (docs/spec/110-testing.md, "What a run does not register"): the target of
// the command is the user's selection, so a run says nothing of the tests
// of another directory, of the directories a recursive pattern skips, or of
// a directory without a test file, which a pattern does not visit. The last
// is named when it is the target itself.
func TestWhatTheCommandLineLeavesOutIsNotNamed(t *testing.T) {
	failing := func(pkg, name string) string {
		return "package " + pkg + "\n\nimport(testing)\n\n" + name + ": (): () { test_check(false, u32(2)) }\n"
	}
	library := func(pkg string) string { return "package " + pkg + "\n\npub f: (n: u32): u32 = n + u32(1)\n" }
	dir := fixture(t, map[string]string{
		"oak.mod":       "module example.com/root\noak 0.1.0\n",
		"main.oak":      "package main\n\nimport(\"example.com/root/sub\")\n\nmain: (): i32 = i32_bits_u32(sub.f(u32(0))) - 1\n",
		"main_test.oak": "package main\n\nimport(testing)\n\nTestRoot: (): () { test_check(sub.f(u32(1)) == u32(2), u32(1)) }\n",
		// A package the root imports, and one nothing imports.
		"sub/sub.oak":          library("sub"),
		"sub/sub_test.oak":     failing("sub", "TestInAnImportedPackage"),
		"other/other.oak":      library("other"),
		"other/other_test.oak": failing("other", "TestInAPackageNothingImports"),
		// The directories recursive discovery skips.
		"testdata/t/t.oak":      library("t"),
		"testdata/t/t_test.oak": failing("t", "TestUnderTestdata"),
		"vendor/v/v.oak":        library("v"),
		"vendor/v/v_test.oak":   failing("v", "TestUnderVendor"),
		".hidden/h/h.oak":       library("h"),
		".hidden/h/h_test.oak":  failing("h", "TestUnderAHiddenDirectory"),
		// A directory without a test file.
		"plain/plain.oak": library("plain") + "\nTestInADirectoryWithoutATestFile: (): () { assert(1 == 2) }\n",
	})
	root := "LIST " + dir + "/TestRoot (0 cases, 0 discarded, seed 1)\n"
	code, stdout, stderr := runText("--list", dir)
	if code != 0 || stdout != root || stderr != "" {
		t.Fatalf("the directory: exit %d\nstdout:\n%s\nstderr:\n%s", code, stdout, stderr)
	}
	code, stdout, stderr = runText("--list", filepath.Join(dir, "..."))
	want := root +
		"LIST " + dir + "/other/TestInAPackageNothingImports (0 cases, 0 discarded, seed 1)\n" +
		"LIST " + dir + "/sub/TestInAnImportedPackage (0 cases, 0 discarded, seed 1)\n"
	if code != 0 || stdout != want || stderr != "" {
		t.Fatalf("the pattern: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", code, stdout, stderr, want)
	}
	// What a pattern leaves out is reached by its own path.
	skipped := filepath.Join(dir, "testdata", "t")
	if code, stdout, _ = runText("--list", skipped); code != 0 || stdout != "LIST "+skipped+"/TestUnderTestdata (0 cases, 0 discarded, seed 1)\n" {
		t.Fatalf("a directory under testdata: exit %d\n%s", code, stdout)
	}
	plain := filepath.Join(dir, "plain")
	code, stdout, stderr = runText("--list", plain)
	if want := notRunLine(plain, "plain.oak:5:1", "TestInADirectoryWithoutATestFile", "plain.oak is not a *_test.oak file"); code != 2 || stdout != want || stderr != "no matching Oak tests\n" {
		t.Fatalf("the directory without a test file: exit %d\nstdout:\n%s\nstderr:\n%s", code, stdout, stderr)
	}
}

// TestRefusalsOfTestDeclarationsSayWhereTheyStand holds what the runner
// refuses before anything runs (docs/spec/110-testing.md, "Entry points and
// discovery"): a test's name over a declaration the runner does not take,
// with the sentence it has had, and a command generator without a target
// or over a unit test, which said neither the file nor the line and, for
// the first, not the generator's name.
func TestRefusalsOfTestDeclarationsSayWhereTheyStand(t *testing.T) {
	unit := " must be a non-generic unit test returning (), with no arguments"
	property := " must be a non-generic property test returning (), with one []u8 argument"
	for _, row := range []struct{ name, declares, want string }{
		{"a parameter", "TestWithAParameter: (n: u32): () { test_check(false, n) }\n", "m_test.oak:7: TestWithAParameter" + unit},
		{"a result", "TestWithAResult: (): u32 = u32(0)\n", "m_test.oak:7: TestWithAResult" + unit},
		{"no data", "PropertyWithoutData: (): () {}\n", "m_test.oak:7: PropertyWithoutData" + property},
		{"a span", "PropertyOverASpan: (data: [*]u8): () {}\n", "m_test.oak:7: PropertyOverASpan" + property},
		{"a variadic", "PropertyVariadic: (data: ...u8): () {}\n", "m_test.oak:7: PropertyVariadic" + property},
		{"generic", "TestGeneric[T]: (): () {}\n", "m_test.oak:7: TestGeneric" + unit},
		{"a method", "Box: type = struct { n: u32 }\nfn (b: Box) TestMethod(): () {}\n", "m_test.oak:8: TestMethod" + unit},
		{"a theorem", "TestTheorem: theorem (x: u8) { x == x }\n", "m_test.oak:7: TestTheorem" + unit},
		{"an extern binding", "TestExtern: (): () = c.extern(\"abort\")\n", "m_test.oak:7: TestExtern" + unit},
		{"a letter outside ASCII after an uppercase one", "TestCafé: (): () {}\n", "m_test.oak:7: TestCafé" + unit},
		{"a generator without a target", "GeneratePropertyMissing: (data: []u8): () {}\n", "m_test.oak:7: command generator GeneratePropertyMissing has no registered target"},
		{"a generator of a unit test", "GenerateTestTop: (data: []u8): () {}\n", "m_test.oak:7: GenerateTestTop: command generators require a Property or Sim target"},
		{"a generator that takes no data", "PropertyP: (data: []u8): () {}\nGeneratePropertyP: (): () {}\n", "m_test.oak:8: GeneratePropertyP must be a non-generic generator test returning (), with one []u8 argument"},
	} {
		dir := notRunFixture(t, map[string]string{"m_test.oak": notRunTop + row.declares})
		for _, args := range [][]string{{dir}, {"--list", dir}} {
			code, stdout, stderr := runText(args...)
			if want := dir + "/" + row.want + "\n"; code != 2 || stdout != "" || stderr != want {
				t.Errorf("%s: oak test %s: exit %d\nstdout:\n%s\nstderr:\n%s\nwant:\n%s", row.name, strings.Join(args, " "), code, stdout, stderr, want)
			}
		}
	}
	// Two generators without a target: the first by its place is named.
	dir := notRunFixture(t, map[string]string{
		"b_test.oak": notRunTop + "GeneratePropertyLater: (data: []u8): () {}\n",
		"a_test.oak": "package m\n\n\nGenerateSimEarlier: (data: []u8): () {}\nGeneratePropertyEarly: (data: []u8): () {}\n",
	})
	for range 8 {
		code, _, stderr := runText("--list", dir)
		if want := dir + "/a_test.oak:4: command generator GenerateSimEarlier has no registered target\n"; code != 2 || stderr != want {
			t.Fatalf("two generators: exit %d\n%s\nwant:\n%s", code, stderr, want)
		}
	}
}

// TestPackagesTheBuildRefusesAreListedAndNamed checks two packages whose
// tests no run can reach, since the build of the package is refused: a
// generic package, which cannot be the root of a build
// (docs/spec/83-modules.md section 6.7), and a package without a clause
// that declares a nested module, which the joined source of such a package
// cannot hold (section 3.5). The run says so with the build's own
// diagnostic and status 2. The listing compiles nothing: it lists what it
// would register, and names the test of the nested module.
func TestPackagesTheBuildRefusesAreListedAndNamed(t *testing.T) {
	generic := fixture(t, map[string]string{
		"oak.mod":            "module example.com/root\noak 0.1.0\n",
		"main.oak":           "package main\n\nbytes := import(\"example.com/root/pair\")[u8]\n\nmain: (): i32 = i32_bits_u32(bytes.one()) - 1\n",
		"pair/pair.oak":      "package pair[T]\n\npub Pair: type = struct { first: T, second: T }\npub one: (): u32 = u32(1)\n",
		"pair/pair_test.oak": "package pair[T]\n\nimport(testing)\n\nTestInAGenericPackage: (): () { test_check(false, u32(2)) }\n",
	})
	pair := filepath.Join(generic, "pair")
	if code, stdout, stderr := runText("--list", pair); code != 0 || stdout != "LIST "+pair+"/TestInAGenericPackage (0 cases, 0 discarded, seed 1)\n" || stderr != "" {
		t.Fatalf("generic package, --list: exit %d\n%s%s", code, stdout, stderr)
	}
	if code, stdout, _ := runText(pair); code != 2 || !strings.Contains(stdout, "error[OAK-M0305]: "+filepath.Join(pair, "pair.oak")+":1:1: generic package example.com/root/pair cannot be the root of a build") {
		t.Fatalf("generic package: exit %d\n%s", code, stdout)
	}

	joined := fixture(t, map[string]string{
		"m.oak":      "f: (n: u32): u32 = n + u32(1)\n",
		"m_test.oak": "import(testing)\n\nTestTop: (): () { test_check(f(u32(1)) == u32(2), u32(1)) }\n\nmodule inner {\n  import(testing)\n  TestInANestedModule: (): () { test_check(false, u32(2)) }\n}\n",
	})
	line := notRunLine(joined, "m_test.oak:7:3", "TestInANestedModule", "declared in the nested module inner"+onlyTopLevelFunctions)
	if code, stdout, stderr := runText("--list", joined); code != 0 || stdout != "LIST "+joined+listedTop+line || stderr != "" {
		t.Fatalf("package without a clause, --list: exit %d\n%s%s", code, stdout, stderr)
	}
	code, stdout, _ := runText(joined)
	if code != 2 || !strings.Contains(stdout, "error[OAK-M0119]: ") || !strings.Contains(stdout, "the nested module inner is a package, and this source is compiled without the package loader") || !strings.HasSuffix(stdout, line) {
		t.Fatalf("package without a clause: exit %d\n%s", code, stdout)
	}
}
