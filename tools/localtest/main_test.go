package main

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestPackBalancesWithinAPackage(t *testing.T) {
	a := &goPackage{ImportPath: "a", Dir: "/a"}
	b := &goPackage{ImportPath: "b", Dir: "/b"}
	tests := []unit{
		{a, "a.test", "TestLong", 100},
		{a, "a.test", "TestX", 30}, {a, "a.test", "TestY", 30}, {a, "a.test", "TestZ", 30},
		{b, "b.test", "TestB", 1},
	}
	chunks := pack(tests, 60)
	got := map[string]bool{}
	seen := 0
	for _, c := range chunks {
		got[c.pkg.ImportPath+":"+strings.Join(c.tests, ",")] = true
		seen += len(c.tests)
		if len(c.tests) > 1 && c.estimate > 60 {
			t.Errorf("chunk %v exceeds the target: %v", c.tests, c.estimate)
		}
	}
	// A test longer than the target runs alone; packages never share a chunk.
	for _, want := range []string{"a:TestLong", "a:TestX,TestY", "a:TestZ", "b:TestB"} {
		if !got[want] {
			t.Errorf("missing chunk %s in %v", want, got)
		}
	}
	if seen != len(tests) {
		t.Errorf("packed %d tests, want %d", seen, len(tests))
	}
}

func TestParseLog(t *testing.T) {
	log := `=== RUN   TestA
--- PASS: TestA (1.50s)
=== RUN   TestB
=== RUN   TestB/sub
    --- FAIL: TestB/sub (0.10s)
--- FAIL: TestB (0.25s)
=== RUN   TestC
--- SKIP: TestC (0.00s)
=== RUN   TestD
panic: test timed out after 1s
`
	seconds := map[string]float64{}
	failed, unfinished := parseLog([]byte(log), seconds)
	if !reflect.DeepEqual(failed, []string{"TestB"}) {
		t.Errorf("failed = %v", failed)
	}
	if !reflect.DeepEqual(unfinished, []string{"TestD"}) {
		t.Errorf("unfinished = %v", unfinished)
	}
	if seconds["TestA"] != 1.5 || seconds["TestB"] != 0.25 || len(seconds) != 3 {
		t.Errorf("seconds = %v", seconds)
	}
}

func TestContainsPath(t *testing.T) {
	for _, c := range []struct {
		text, needle string
		want         bool
	}{
		{"examples/crdt/main.oak", "examples/crdt", true},
		{"../examples/crdt", "examples/crdt", true},
		{"examples/crdt2", "examples/crdt", false},
		{"my_examples/crdt", "examples/crdt", false},
		{"run examples/crdt now", "examples/crdt", true},
		{"docs/spec/106-crdt.md", "docs/spec/106-crdt.md", true},
		{"docs/spec/106-crdt.md.bak", "docs/spec/106-crdt.md", false},
	} {
		if got := containsPath(c.text, c.needle); got != c.want {
			t.Errorf("containsPath(%q, %q) = %v", c.text, c.needle, got)
		}
	}
}

func TestPathNeedles(t *testing.T) {
	got := pathNeedles("docs/spec/106-crdt.md")
	want := []string{"docs/spec/106-crdt.md", "docs/spec"}
	if !reflect.DeepEqual(got, want) {
		t.Errorf("pathNeedles = %v", got)
	}
}

// reach follows helpers: a test that calls a helper declared in a changed
// file, or a helper holding a needle, is selected; an unrelated one is not.
func TestReachFollowsHelpers(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) string {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	helpers := write("helpers_test.go", `package p
import "testing"
func build(t *testing.T) int { return shared }
var shared = 1
type fixture struct{}
func (fixture) load() string { return "examples/crdt" }
`)
	write("a_test.go", `package p
import "testing"
func TestUsesBuild(t *testing.T) { build(t) }
func TestUsesFixture(t *testing.T) { fixture{}.load() }
func TestAlone(t *testing.T) {}
func TestNamesPackage(t *testing.T) { _ = "package main\nimport(\"crdt\")\n" }
func TestTable(t *testing.T) { _ = []string{"crdt"} }
func TestOtherTable(t *testing.T) { _ = []string{"crdt_like"} }
`)
	p := &goPackage{ImportPath: "p", Dir: dir, TestGoFiles: []string{"helpers_test.go", "a_test.go"}}
	source, err := parseTestFiles(p)
	if err != nil {
		t.Fatal(err)
	}
	all, tests := source.reach([]string{helpers}, nil, map[string]bool{})
	if all || !reflect.DeepEqual(tests, []string{"TestUsesBuild", "TestUsesFixture"}) {
		t.Errorf("changed helper file: all=%v tests=%v", all, tests)
	}
	matched := map[string]bool{}
	_, tests = source.reach(nil, []string{`import("crdt")`, "=crdt", "examples/crdt"}, matched)
	if !reflect.DeepEqual(tests, []string{"TestNamesPackage", "TestTable", "TestUsesFixture"}) {
		t.Errorf("needles: tests=%v", tests)
	}
	if !matched["examples/crdt"] || !matched["=crdt"] {
		t.Errorf("matched = %v", matched)
	}

	main := write("main_test.go", "package p\nimport \"testing\"\nfunc TestMain(m *testing.M) {}\n")
	p.TestGoFiles = append(p.TestGoFiles, "main_test.go")
	source, err = parseTestFiles(p)
	if err != nil {
		t.Fatal(err)
	}
	if all, _ := source.reach([]string{main}, nil, map[string]bool{}); !all {
		t.Error("a changed TestMain must select every test")
	}
}

// The layout is read from the repository's own stdlib/source.go, so a change
// to how that file registers packages fails here and not silently in a
// narrowed run.
func TestStdlibLayoutOfThisRepository(t *testing.T) {
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	layout, err := readStdlibLayout(root)
	if err != nil {
		t.Fatal(err)
	}
	if got := layout.owners("stdlib/crdt_seq.oak"); !reflect.DeepEqual(got, []string{"crdt"}) {
		t.Errorf("owners of crdt_seq.oak = %v", got)
	}
	if !layout.libraryOnly("stdlib/crdt_seq.oak") {
		t.Error("crdt is a library-only package")
	}
	// uuid is spliced into the flat prelude: every program can reach it.
	if layout.libraryOnly("stdlib/uuid.oak") {
		t.Error("uuid is part of the flat prelude and cannot be narrowed")
	}
	if layout.libraryOnly("stdlib/std.oak") {
		t.Error("the core prelude cannot be narrowed")
	}
	names := layout.dependents(root, "stdlib/intrusive_list.oak")
	if len(names) == 0 || names[0] != "intrusive" && !contains(names, "intrusive") {
		t.Errorf("dependents of intrusive_list.oak = %v", names)
	}
	// testing/simulation links its free list through intrusive.
	if !contains(names, "testing/simulation") {
		t.Errorf("testing/simulation imports intrusive; dependents = %v", names)
	}
}

func contains(names []string, want string) bool {
	for _, name := range names {
		if name == want {
			return true
		}
	}
	return false
}

func TestOakVerb(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), nil, 0o644); err != nil {
		t.Fatal(err)
	}
	if got := oakVerb(dir); got != "vet" {
		t.Errorf("program only: got %q, want vet", got)
	}
	if err := os.WriteFile(filepath.Join(dir, "lru_test.oak"), nil, 0o644); err != nil {
		t.Fatal(err)
	}
	if got := oakVerb(dir); got != "test" {
		t.Errorf("with a test file: got %q, want test", got)
	}
}
