package regressions

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestExpectedFileRoundTrips(t *testing.T) {
	results := []Result{
		{"differential/verify-language/bo/p32.oak", StatusRefusedOak, NotRun, NotRun},
		{"cases/c-backend/01-store-index-once.oak", StatusBuilt, "7", OutputDigest(nil)},
		{"differential/verify-backends/op/f8.oak", StatusBuilt, EndTimeout, OutputDigest(nil)},
		{"differential/verify-backends/cb/f1.oak", StatusBuilt, EndTrap, OutputDigest([]byte("hi\n"))},
		{"differential/verify-backends/cb/f2.oak", StatusBuilt, "signal:SIGSEGV", OutputDigest(nil)},
		{"differential/verify-backends/cb/f3.oak", StatusRefusedC, NotRun, NotRun},
	}
	text := FormatExpected("darwin/arm64", results)
	expected, err := ParseExpected(text)
	if err != nil {
		t.Fatalf("%v\n%s", err, text)
	}
	if expected.Host != "darwin/arm64" || len(expected.Results) != len(results) {
		t.Fatalf("host %q, %d results, want darwin/arm64 and %d", expected.Host, len(expected.Results), len(results))
	}
	// The lines are in the order of their paths, whatever order they were
	// given in, and writing what was read changes nothing.
	if !slices.IsSortedFunc(expected.Results, func(a, b Result) int { return strings.Compare(a.Path, b.Path) }) {
		t.Errorf("the results are not in the order of their paths:\n%s", text)
	}
	for _, want := range results {
		if got, ok := expected.Result(want.Path); !ok || got != want {
			t.Errorf("%s: read back %+v (%v), want %+v", want.Path, got, ok, want)
		}
	}
	if again := FormatExpected(expected.Host, expected.Results); !bytes.Equal(again, text) {
		t.Errorf("writing what was read gives another file:\n%s\nwant:\n%s", again, text)
	}
	if _, ok := expected.Result("differential/absent.oak"); ok {
		t.Error("a program without a line has a result")
	}
}

// Every way the expected file can be wrong is an error that names the line:
// a line that parsed by accident would be a program nothing is held to.
func TestParseExpectedRejectsMalformedFiles(t *testing.T) {
	const host = "# host: darwin/arm64\n"
	empty := OutputDigest(nil)
	for _, tc := range []struct{ name, text, want string }{
		{"no host", "differential/a.oak\tbuilt\t0\t" + empty + "\n", "no `# host: <os>/<arch>` line"},
		{"host stated twice", host + host, "the host is stated twice"},
		{"spaces for tabs", host + "differential/a.oak built 0 " + empty + "\n", "want `path<TAB>status<TAB>exit<TAB>digest`"},
		{"a field too many", host + "differential/a.oak\tbuilt\t0\t" + empty + "\tnote\n", "want `path<TAB>status<TAB>exit<TAB>digest`"},
		{"path outside the suites", host + "programs/a.oak\tbuilt\t0\t" + empty + "\n", "is not an .oak file under"},
		{"path that climbs", host + "differential/../cases/a.oak\tbuilt\t0\t" + empty + "\n", "is not an .oak file under"},
		{"not a program", host + "differential/a/oak.mod\tbuilt\t0\t" + empty + "\n", "is not an .oak file under"},
		{"unknown status", host + "differential/a.oak\trefused\t-\t-\n", "status \"refused\" is not"},
		{"exit status out of range", host + "differential/a.oak\tbuilt\t256\t" + empty + "\n", "is not a status from 0 to 255"},
		{"a signal as a number below zero", host + "differential/a.oak\tbuilt\t-5\t" + empty + "\n", "is not a status from 0 to 255"},
		{"exit status with a leading zero", host + "differential/a.oak\tbuilt\t07\t" + empty + "\n", "is not a status from 0 to 255"},
		{"built without a digest", host + "differential/a.oak\tbuilt\t0\t-\n", "is not ten hexadecimal digits"},
		{"a whole digest", host + "differential/a.oak\tbuilt\t0\te3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\n", "is not ten hexadecimal digits"},
		{"refused with an exit status", host + "differential/a.oak\trefused-oak\t1\t-\n", "a program that was not built has"},
		{"refused with a digest", host + "differential/a.oak\trefused-c\t-\t" + empty + "\n", "a program that was not built has"},
		{"out of order", host + "differential/b.oak\trefused-oak\t-\t-\ndifferential/a.oak\trefused-oak\t-\t-\n", "does not come after"},
		{"listed twice", host + "differential/a.oak\trefused-oak\t-\t-\ndifferential/a.oak\tbuilt\t0\t" + empty + "\n", "does not come after"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseExpected([]byte(tc.text)); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error %v, want one containing %q", err, tc.want)
			}
		})
	}
}

// A run that observed some of the programs replaces their lines and no
// others, and a line whose program is gone is dropped.
func TestRecordKeepsWhatDidNotRun(t *testing.T) {
	built := func(path, exit string) Result { return Result{path, StatusBuilt, exit, OutputDigest(nil)} }
	old, err := ParseExpected(FormatExpected("darwin/arm64", []Result{
		built("differential/a.oak", "1"),
		built("differential/b.oak", "2"),
		built("differential/gone.oak", "3"),
		built("differential/same.oak", "4"),
	}))
	if err != nil {
		t.Fatal(err)
	}
	programs := []string{"differential/a.oak", "differential/b.oak", "differential/new.oak", "differential/same.oak", "differential/unseen.oak"}
	observed := map[string]Result{
		"differential/b.oak":    {"differential/b.oak", StatusRefusedOak, NotRun, NotRun},
		"differential/new.oak":  built("differential/new.oak", "5"),
		"differential/same.oak": built("differential/same.oak", "4"),
	}
	results, added, changed := old.Record(programs, observed)
	want := []Result{
		built("differential/a.oak", "1"), // did not run: kept
		observed["differential/b.oak"],   // ran: replaced
		observed["differential/new.oak"], // ran, had no line: added
		built("differential/same.oak", "4"),
		// differential/unseen.oak did not run and has no line: none yet.
		// differential/gone.oak is not a program any more: dropped.
	}
	if !slices.Equal(results, want) || added != 1 || changed != 1 {
		t.Errorf("recorded %+v (%d added, %d changed), want %+v (1 added, 1 changed)", results, added, changed, want)
	}
}

func TestOutputDigest(t *testing.T) {
	// The first ten digits of the SHA-256 of nothing.
	if got := OutputDigest(nil); got != "e3b0c44298" {
		t.Errorf("digest of no output %q, want e3b0c44298", got)
	}
	// Only the first DigestBytes bytes count: a program that prints
	// without end has the digest of its first 4,096 bytes.
	long := bytes.Repeat([]byte("oak\n"), DigestBytes)
	if OutputDigest(long) != OutputDigest(long[:DigestBytes]) {
		t.Error("bytes past the first 4,096 change the digest")
	}
	if OutputDigest(long[:DigestBytes]) == OutputDigest(long[:DigestBytes-1]) {
		t.Error("the 4,096th byte does not change the digest")
	}
}

func TestRefusalStatus(t *testing.T) {
	for _, tc := range []struct{ output, want string }{
		{"typecheck failed:\nerror[OAK-T1101]: main.oak:3:3: expected i32, got Bool\n", StatusRefusedOak},
		{"", StatusRefusedOak},
		// A diagnostic that speaks of C compilation is the compiler's own.
		{"error[OAK-C0000]: main.oak:1:1: the C compilation of a kernel needs a target\n", StatusRefusedOak},
		{"program.c:12:3: error: use of undeclared identifier 'oak_int'\n1 error generated.\noak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1\n", StatusRefusedC},
		{"Undefined symbols for architecture arm64:\n  \"_missing\", referenced from:\noak build: C compilation for linux/amd64 failed (/usr/bin/cc): exit status 1\n", StatusRefusedC},
	} {
		if got := RefusalStatus(tc.output); got != tc.want {
			t.Errorf("status %s, want %s, for:\n%s", got, tc.want, tc.output)
		}
	}
}

func TestDeclaresLibraryPackage(t *testing.T) {
	for _, tc := range []struct {
		source string
		want   bool
	}{
		{"package geom\n\npub make: (): i32 = 1\n", true},
		{"// A library.\n\n  package   geom\n", true},
		{"package main\n\nmain: (): i32 = 0\n", false},
		{"main: (): i32 = 0\n", false},
		{"// package geom\nmain: (): i32 = 0\n", false},
		{"main: (): i32 = 0\npackage geom\n", false},
		{"", false},
	} {
		if got := DeclaresLibraryPackage([]byte(tc.source)); got != tc.want {
			t.Errorf("library package: %v, want %v, for:\n%s", got, tc.want, tc.source)
		}
	}
}

// A package beside a program is left out of the programs only inside a
// module: a single file that names a package is a program still.
func TestDifferentialProgramsLeavesOutLibraryPackages(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"differential/set/a.oak":             "main: (): i32 = 0\n",
		"differential/set/named.oak":         "package geom\n\nmain: (): i32 = 0\n",
		"differential/set/mod/oak.mod":       "module example.com/mod\n",
		"differential/set/mod/main.oak":      "package main\n",
		"differential/set/mod/geom/geom.oak": "package geom\n",
		"differential/set/mod/app/main.oak":  "package main\n",
		"differential/expected.tsv":          "# host: darwin/arm64\n",
		"cases/report/f01-case.oak":          "// A case.\n",
	} {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	programs, err := DifferentialPrograms(dir)
	if err != nil {
		t.Fatal(err)
	}
	want := []string{
		"cases/report/f01-case.oak",
		"differential/set/a.oak",
		"differential/set/mod/app/main.oak",
		"differential/set/mod/main.oak",
		"differential/set/named.oak",
	}
	if !slices.Equal(programs, want) {
		t.Errorf("programs %q, want %q", programs, want)
	}
}

// TestDifferentialFiles checks the committed differential without running
// a compiler: the expected file parses, it has a line for every reviewers'
// program and no line for one that is not there, and no line says that
// the C compiler refused a program.
//
// The lines of the corpus's cases are not held to the corpus here. Cases
// are added by changes that know nothing of this file, and this test must
// not turn red for them; TestDifferential reports a case without a line
// and a line without a case when it runs.
func TestDifferentialFiles(t *testing.T) {
	text, err := os.ReadFile(ExpectedFile)
	if err != nil {
		t.Fatal(err)
	}
	expected, err := ParseExpected(text)
	if err != nil {
		t.Fatal(err)
	}
	programs, err := DifferentialPrograms(".")
	if err != nil {
		t.Fatal(err)
	}
	reviewers := 0
	for _, program := range programs {
		if !strings.HasPrefix(program, DifferentialDir+"/") {
			continue
		}
		reviewers++
		if _, recorded := expected.Result(program); !recorded {
			t.Errorf("%s has no line in %s: record what the compiler does with it (%s/README.md, \"Adding a program\")", program, ExpectedFile, DifferentialDir)
		}
	}
	if reviewers == 0 {
		t.Fatalf("no program under %s", DifferentialDir)
	}
	for _, result := range expected.Results {
		if strings.HasPrefix(result.Path, DifferentialDir+"/") && !slices.Contains(programs, result.Path) {
			t.Errorf("%s has a line for %s, which is not a program under %s", ExpectedFile, result.Path, DifferentialDir)
		}
		if result.Status == StatusRefusedC {
			t.Errorf("%s records %s as refused by the C compiler. The emitted C of a program Oak accepts compiles (road map gate G12, docs/notes/v1-roadmap-2026-11.md): the checker refuses the program or the emitter is repaired, and no expected line excuses it", ExpectedFile, result.Path)
		}
	}
}
