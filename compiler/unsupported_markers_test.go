package compiler

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/serialize"
	"github.com/SCKelemen/oak/stdlib"
)

// A shape the C emitter does not lower is written as a name the C compiler
// stops on, `OAK_UNSUPPORTED_INDEX_TARGET` and its like: an unknown
// container fails closed at compile time (docs/spec/50-borrowing.md section
// 7, docs/spec/90-backend.md section 8). Each is there so that a defect of
// the emitter stops a build and never becomes a wrong program. A program
// `oak vet` accepts that reaches one is a build that ends in the C
// compiler, on a name the program never wrote: defect D33 of
// docs/notes/library-language-requests-2026-11.md was 273 of the 528 twins
// of the first table below.
//
// The suites of regressions/ fail for a program of theirs that the C
// compiler refuses, whatever stopped it: the corpus on its build lane, the
// nine programs, and the result differential over the reviewers' programs
// (regressions/README.md). These tests hold what those suites do not
// build: the golden corpus, the examples, every package of the library,
// and the generated twins. The next shape that reaches a marker fails here
// and not in a user's build.
const unsupportedMarker = "OAK_UNSUPPORTED_"

// markerIn names the first marker in emitted C, or "".
func markerIn(code string) string {
	at := strings.Index(code, unsupportedMarker)
	if at < 0 {
		return ""
	}
	end := at
	for end < len(code) && (code[end] == '_' || code[end] >= 'A' && code[end] <= 'Z' || code[end] >= '0' && code[end] <= '9') {
		end++
	}
	return code[at:end]
}

// The golden corpus, and every file under examples/ and spec/oak/ that is a
// program by itself.
func TestEmittedCOfTheExamplesHoldsNoUnsupportedMarker(t *testing.T) {
	skipInShort(t)
	type program struct{ name, source string }
	var programs []program
	for _, golden := range serialize.GoldenCases() {
		if !golden.Skip {
			programs = append(programs, program{"golden/" + golden.Name, golden.SourceCode})
		}
	}
	for _, root := range []string{"../examples", "../spec/oak"} {
		err := filepath.WalkDir(root, func(path string, entry os.DirEntry, err error) error {
			if err != nil || entry.IsDir() || !strings.HasSuffix(path, ".oak") {
				return err
			}
			text, err := os.ReadFile(path)
			if err != nil {
				return err
			}
			if mainI32.Match(text) {
				programs = append(programs, program{strings.TrimPrefix(path, "../"), string(text)})
			}
			return nil
		})
		if err != nil {
			t.Fatal(err)
		}
	}
	emitted := 0
	for _, p := range programs {
		code, err := New().WithSource(filepath.Base(p.name), p.source).EmitC().Get()
		if err != nil {
			// A file that imports a package of the library is a module.
			code, err = New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": p.source}).EmitC().Get()
		}
		if err != nil {
			// A program that is not emitted has no C to look at: a file
			// that needs the packages beside it, a target or a flag, or a
			// golden program that is an error on purpose.
			t.Logf("%s is not emitted: %.120s", p.name, strings.ReplaceAll(err.Error(), "\n", " "))
			continue
		}
		emitted++
		if marker := markerIn(code); marker != "" {
			t.Errorf("%s: the emitted C names %s", p.name, marker)
		}
	}
	t.Logf("%d of %d programs emitted", emitted, len(programs))
	if emitted < 60 {
		t.Fatalf("only %d of %d programs were emitted: the test looked at too little", emitted, len(programs))
	}
}

// Every module under examples/, built as the package its directory is.
func TestEmittedCOfTheExamplePackagesHoldsNoUnsupportedMarker(t *testing.T) {
	skipInShort(t)
	var directories []string
	err := filepath.WalkDir("../examples", func(path string, entry os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if _, missing := os.Stat(filepath.Join(path, "oak.mod")); missing == nil {
				directories = append(directories, path)
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	emitted := 0
	for _, directory := range directories {
		code, err := New().WithPackageDir(directory).EmitC().Get()
		if err != nil {
			// A library package, or one that needs a target or a flag.
			t.Logf("%s is not emitted: %.120s", directory, strings.ReplaceAll(err.Error(), "\n", " "))
			continue
		}
		emitted++
		if marker := markerIn(code); marker != "" {
			t.Errorf("%s: the emitted C names %s", directory, marker)
		}
	}
	t.Logf("%d of %d example packages emitted", emitted, len(directories))
	if emitted < 5 {
		t.Fatalf("only %d of %d example packages were emitted", emitted, len(directories))
	}
}

// Every package of the library, imported by a program that names nothing of
// it: the emitter writes every function of an imported package that is not
// a template, whether or not the program calls it.
func TestEmittedCOfTheLibraryHoldsNoUnsupportedMarker(t *testing.T) {
	skipInShort(t)
	paths := make([]string, 0, len(stdlib.Packages))
	for path := range stdlib.Packages {
		paths = append(paths, path)
	}
	sort.Strings(paths)
	emitted := 0
	for _, path := range paths {
		source := "package main\nimport(\"" + path + "\")\nmain: (): i32 { 42 }\n"
		code, err := New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse().EmitC().Get()
		if err != nil {
			// A package that needs a target, a flag or a host this build
			// does not have is not emitted here.
			continue
		}
		emitted++
		if marker := markerIn(code); marker != "" {
			t.Errorf("import(%q): the emitted C names %s", path, marker)
		}
	}
	t.Logf("%d of %d library packages emitted", emitted, len(paths))
	if emitted < len(paths)/2 {
		t.Fatalf("only %d of %d library packages were emitted", emitted, len(paths))
	}
}

// The twins: a conditional, a match or a block where the thing indexed,
// sliced, measured, stored through or read for a field stands, over the
// values (the first table) and over the element types (the second). Each
// is accepted, and its C names no marker.
//
// With OAK_IN_PLACE_TWINS set to a directory the test also writes each
// twin there, its oracle beside it and the pairs in index.tsv, for the
// lanes a test of this package does not drive: `oak vet`, `oak build` at
// each `--opt`, and `oak run --sanitize`.
func TestEmittedCOfInPlaceArmsHoldsNoUnsupportedMarker(t *testing.T) {
	skipInShort(t)
	values, elements := inPlaceTwins(), inPlaceElementTwins()
	if len(values) < 500 || len(elements) < 500 {
		t.Fatalf("%d and %d twins: a table shrank", len(values), len(elements))
	}
	if dump := os.Getenv("OAK_IN_PLACE_TWINS"); dump != "" {
		var index strings.Builder
		for _, twin := range append(values, elements...) {
			// The forms of one value and use share an oracle.
			_, shared, _ := strings.Cut(twin.name, "/")
			file := strings.ReplaceAll(twin.name, "/", ".") + ".oak"
			oracle := strings.ReplaceAll(shared, "/", ".") + ".oracle.oak"
			for name, text := range map[string]string{file: twin.source, oracle: twin.oracle} {
				if err := os.WriteFile(filepath.Join(dump, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			index.WriteString(twin.name + "\t" + file + "\t" + oracle + "\n")
		}
		if err := os.WriteFile(filepath.Join(dump, "index.tsv"), []byte(index.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, twin := range append(values, elements...) {
		code, err := New().WithSource("twin.oak", twin.source).EmitC().Get()
		if err != nil {
			t.Errorf("%s is not emitted: %v", twin.name, err)
			continue
		}
		if marker := markerIn(code); marker != "" {
			t.Errorf("%s: the emitted C names %s", twin.name, marker)
		}
	}
}

// inPlaceSample is the twins that are built and run: of the first table,
// one value of each kind, in the three ways the value reaches the access
// (where it stands, through statements, through a match); of the second,
// every element type read through a view and stored through a span, with
// statements in the arms.
func inPlaceSample() []inPlaceTwin {
	var sample []inPlaceTwin
	for _, twin := range inPlaceTwins() {
		parts := strings.Split(twin.name, "/")
		form, value := parts[0], parts[1]
		switch value {
		case "view", "span", "record-call", "string-literal", "array":
			if form == "block" || form == "busy" || form == "variant-match" {
				sample = append(sample, twin)
			}
		}
	}
	for _, twin := range inPlaceElementTwins() {
		parts := strings.Split(twin.name, "/")
		form, container, use := parts[0], parts[2], parts[3]
		if form == "busy" && (container == "view" && use == "index" || container == "span" && use == "store") {
			sample = append(sample, twin)
		}
	}
	return sample
}

// The sample, built, run and compared with its oracle: the value bound to a
// local first. Under OAK_E2E_SANITIZE the programs are built with the
// sanitizers, and a report is an abnormal end.
func TestE2EInPlaceArmsGiveWhatTheirBindingGives(t *testing.T) {
	skipInShort(t)
	sample := inPlaceSample()
	if len(sample) < 70 {
		t.Fatalf("%d twins in the sample: it shrank", len(sample))
	}
	// The forms of one value and use share an oracle: it is built once.
	var oracles []string
	forms := map[string][]inPlaceTwin{}
	for _, twin := range sample {
		if _, seen := forms[twin.oracle]; !seen {
			oracles = append(oracles, twin.oracle)
		}
		forms[twin.oracle] = append(forms[twin.oracle], twin)
	}
	for _, oracle := range oracles {
		twins := forms[oracle]
		_, shared, _ := strings.Cut(twins[0].name, "/")
		t.Run(shared, func(t *testing.T) {
			t.Parallel()
			want, trapped := buildAndRun(t, "in_place_oracle", oracle)
			// An index out of range traps in both.
			if trapped != (twins[0].use == "index-out") {
				t.Fatalf("the oracle ended abnormally: %v", trapped)
			}
			for _, twin := range twins {
				got, abnormal := buildAndRun(t, "in_place", twin.source)
				if abnormal != trapped || !abnormal && got != want {
					t.Errorf("%s: exit %d (abnormal %v), and the value bound first gives %d (abnormal %v)", twin.name, got, abnormal, want, trapped)
				}
			}
		})
	}
}

// The interpreter gives every twin of the sample what its oracle gives it,
// but for a store into a conditional of owned arrays: it stores into the
// array the conditional selects, and the compiled lanes into the value, as
// every lane does when the value is bound to a local first. What that store
// means is not decided (docs/spec/90-backend.md section 8).
func TestInPlaceArmsInterpretedAsTheirBinding(t *testing.T) {
	skipInShort(t)
	for _, twin := range inPlaceSample() {
		if twin.kind == "array" && twin.use == "store" || twin.use == "index-out" {
			continue
		}
		if got, want := interpretChecked(t, twin.source), interpretChecked(t, twin.oracle); got != want {
			t.Errorf("%s: the interpreter gives %d, and %d with the value bound first", twin.name, got, want)
		}
	}
}

// acceptedShape is a program `oak vet` accepted and the C compiler stopped
// on, with the status it exits with. interpreted is false where the
// interpreter gives another result: see the case.
type acceptedShape struct {
	name, source string
	want         int
	interpreted  bool
}

// runAcceptedShapes emits each program, looks for a marker, builds it, runs
// it, and holds the interpreter to the same result.
func runAcceptedShapes(t *testing.T, shapes []acceptedShape) {
	t.Helper()
	for _, shape := range shapes {
		t.Run(shape.name, func(t *testing.T) {
			t.Parallel()
			code, err := New().WithSource("shape.oak", shape.source).EmitC().Get()
			if err != nil {
				t.Fatal(err)
			}
			if marker := markerIn(code); marker != "" {
				t.Fatalf("the emitted C names %s", marker)
			}
			got, abnormal := buildAndRun(t, "shape", shape.source)
			if abnormal || got != shape.want {
				t.Fatalf("exit %d (abnormal %v), want %d", got, abnormal, shape.want)
			}
			if shape.interpreted {
				if interpreted := interpretChecked(t, shape.source); interpreted != int64(shape.want) {
					t.Fatalf("the interpreter gives %d, the compiled program %d", interpreted, shape.want)
				}
			}
		})
	}
}

// Shapes outside the tables: containers and store roots that are neither
// names nor conditionals of names (OAK_UNSUPPORTED_INDEX_TARGET,
// OAK_UNSUPPORTED_LEN_TARGET, OAK_UNSUPPORTED_LVALUE,
// OAK_UNSUPPORTED_STORE_TARGET), a row stored through the checked store
// macro, whose commas the preprocessor counted as arguments, and a
// conditional with statements in its arms whose value is an instance of a
// generic sum, declared with the __typeof__ of the statements.
func TestE2EConditionalAndStoreShapesThatStoppedTheCCompiler(t *testing.T) {
	skipInShort(t)
	runAcceptedShapes(t, []acceptedShape{
		{"an element of what a function value returns", `pick: (a: [4]u8, b: [4]u8, flag: Bool): [4]u8 = flag ? a | b
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 42, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  f: ([4]u8, [4]u8, Bool) -> [4]u8 = pick
  x: u8 = f(a, b, true)[2]
  i32(x)
}
`, 42, true},
		{"the length of a string literal and of a conditional of them", `main: (): i32 {
  flag: Bool = true
  n: u32 = len(flag ? "alpha" | "be")
  m: u32 = len("gamma")
  i32_bits_u32(n + m) + 32
}
`, 42, true},
		{"a store through the span a region-indexed function returns", `Rec: type = struct { data: [4]u8, n: u32 }
rest[R]: (s: Span[Rec, R]): Span[Rec, R] = subslice(s, u32(1), len(s) - u32(1))
main: (): i32 {
  rs: [3]Rec
  rest(span(&rs))[0].n = u32(35)
  rest(span(&rs))[1].data[2] = u8(7)
  i32_bits_u32(rs[1].n) + i32(rs[2].data[2])
}
`, 42, true},
		{"a store into the array a call returns reaches no binding", `pick: (a: [4]u8): [4]u8 = a
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 42, 3, 4 }
  pick(a)[1] = u8(9)
  i32(a[1])
}
`, 42, true},
		{"a store into the record a call returns reaches no binding", `Rec: type = struct { data: [4]u8, n: u32 }
make: (): Rec = Rec { data: [4]u8{ 1, 2, 3, 4 }, n: u32(42) }
main: (): i32 {
  make().n = u32(5)
  make().data[1] = u8(9)
  i32_bits_u32(make().n)
}
`, 42, true},
		{"an element of a conditional of arrays of functions", `inc: (x: u16): u16 = x + u16(1)
dec: (x: u16): u16 = x - u16(1)
main: (): i32 {
  flag: Bool = true
  fs: [2]((u16) -> u16) = [inc, dec]
  gs: [2]((u16) -> u16) = [dec, inc]
  n: u16 = (flag ? fs | gs)[0](u16(41))
  i32(n)
}
`, 42, true},
		{"a row stored at an index the checker did not prove", `put: (i: u32): i32 {
  grid: [4][3]u8
  grid[i] = [10, 42, 12]
  i32(grid[1][1])
}
main: (): i32 = put(u32(1))
`, 42, true},
		// The interpreter stores into the array the conditional chose and
		// gives 9: whether a conditional of owned arrays is a place is not
		// settled. The compiled lanes store into the value, as they do when
		// the conditional is bound to a local first.
		{"a store into a conditional of owned arrays", `main: (): i32 {
  flag: Bool = true
  a: [4]u8 = [4]u8{ 1, 42, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  (flag ? a | b)[1] = u8(9)
  i32(a[1])
}
`, 42, false},
		{"a conditional with statements in an arm that yields a generic sum, as an argument", `Gen[T]: type = Full: T | Empty
show: (g: Gen[u16], n: u32): i32 = g ? | .Full(k) => i32(k) + i32_bits_u32(n) | .Empty => 9
bump: (): u32 = 1
main: (): i32 {
  flag: Bool = true
  show(flag ? {
    junk: [4]u8 = [9, 9, 9, 9]
    junk[0] = u8(8)
    Gen.Full(u16(41))
  } | {
    Gen.Empty
  }, bump())
}
`, 42, true},
	})
}

// An untyped function literal (docs/spec/10-syntax.md section 3c) is lifted
// with the signature the checker gave it. Bound, passed or called, it was
// written as OAK_UNSUPPORTED_UNTYPED_FUNCTION_LITERAL.
func TestE2EUntypedFunctionLiteralIsLifted(t *testing.T) {
	skipInShort(t)
	runAcceptedShapes(t, []acceptedShape{
		{"an untyped function literal, bound and called", `main: (): i32 {
  f := fn() { 40 }
  g := fn(a, b) { a + b }
  i32(f()) + g(1, 1)
}
`, 42, true},
		{"an untyped function literal as an argument and where it is called", `apply: (f: () -> i32): i32 = f()
main: (): i32 {
  say := fn() {}
  say()
  apply(fn() { i32(40) }) + i32(fn() { u8(2) }())
}
`, 42, true},
	})
}
