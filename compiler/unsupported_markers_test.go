package compiler

import (
	"errors"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/serialize"
	"github.com/SCKelemen/oak/stdlib"
	"github.com/SCKelemen/oak/typechecker"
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
//
// The emitter writes other names of the same kind, which do not begin
// OAK_UNSUPPORTED_ (`OAK_UNRESOLVED_VARIANT`, `OAK_INVALID_ATOMIC_ORDER`,
// `OAK_CONTEXTUAL_FIELD_ACCESSOR`): codegen.FailClosedPrefixes lists the
// beginnings of all of them, codegen/refusal_sites_test.go records each
// with the check that refuses its program first, and these tests look for
// every one.

// markerIn names the first marker in emitted C, or "".
func markerIn(code string) string {
	return codegen.FailClosedName(code)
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
// is accepted, and its C names no marker, but for the stores into a value
// that has no name: those are refused where code is generated
// (TestStoreIntoAnInPlaceValueIsRefusedWhereCodeIsGenerated).
//
// With OAK_IN_PLACE_TWINS set to a directory the test also writes each
// twin there, its oracle beside it and the pairs in index.tsv with what is
// expected of the twin (`built`, or the code it is refused with), for the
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
			expected := "built"
			if twin.refused {
				expected = typechecker.CodeStoreIntoValue
			}
			index.WriteString(twin.name + "\t" + file + "\t" + oracle + "\t" + expected + "\n")
		}
		if err := os.WriteFile(filepath.Join(dump, "index.tsv"), []byte(index.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	built := 0
	for _, twin := range append(values, elements...) {
		if twin.refused {
			continue
		}
		built++
		code, err := New().WithSource("twin.oak", twin.source).EmitC().Get()
		if err != nil {
			t.Errorf("%s is not emitted: %v", twin.name, err)
			continue
		}
		if marker := markerIn(code); marker != "" {
			t.Errorf("%s: the emitted C names %s", twin.name, marker)
		}
	}
	if built < 1000 {
		t.Fatalf("%d twins built: the tables shrank", built)
	}
}

// The refusal twins: a store into an owned array that a conditional, a
// match or a call yields where the store stands. No step of the place
// selects through a span, so where code is generated the store would be
// made in a temporary and reach no binding. A build and the check `oak
// vet` makes refuse each with OAK-T1106 and nothing else, none is emitted,
// and the oracle, the same store into a local that holds the value, is
// emitted. The check a session makes accepts the twin, as it did
// (docs/spec/90-backend.md sections 5b and 8).
func TestStoreIntoAnInPlaceValueIsRefusedWhereCodeIsGenerated(t *testing.T) {
	skipInShort(t)
	refused := 0
	for _, twin := range append(inPlaceTwins(), inPlaceElementTwins()...) {
		if !twin.refused {
			continue
		}
		refused++
		for lane, check := range map[string]func() error{
			"a build": func() error { _, err := New().WithSource("twin.oak", twin.source).EmitC().Get(); return err },
			"a check for vet": func() error {
				_, err := New().WithSource("twin.oak", twin.source).WithCodegenChecks().Check().Get()
				return err
			},
		} {
			var rejected *DiagnosticError
			if err := check(); !errors.As(err, &rejected) || rejected.Phase != "values" {
				t.Errorf("%s, %s: want a refusal of the compiled lanes, got %v", twin.name, lane, err)
				continue
			}
			for _, d := range rejected.Diagnostics {
				if string(d.Code) != typechecker.CodeStoreIntoValue || !strings.Contains(d.Message, "this store reaches no binding") {
					t.Errorf("%s, %s: %s %s", twin.name, lane, d.Code, d.Message)
				}
			}
		}
		if _, err := New().WithSource("twin.oak", twin.source).Check().Get(); err != nil {
			t.Errorf("%s: the check a session makes refuses it: %v", twin.name, err)
		}
		if code, err := New().WithSource("oracle.oak", twin.oracle).EmitC().Get(); err != nil || markerIn(code) != "" {
			t.Errorf("%s: its oracle is not emitted: %v %s", twin.name, err, markerIn(code))
		}
	}
	if refused < 60 {
		t.Fatalf("%d refusal twins: the table shrank", refused)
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

// The interpreter gives every twin of the sample what its oracle gives it.
// The sample holds no store into a value that has no name: that family is
// left out here, because the interpreter stores into the array a
// conditional selects where the oracle, a store into a local, stores into
// a copy. What that store means is not decided, and the compiled lanes
// refuse it (docs/spec/90-backend.md section 5b).
func TestInPlaceArmsInterpretedAsTheirBinding(t *testing.T) {
	skipInShort(t)
	for _, twin := range inPlaceSample() {
		if twin.refused || twin.use == "index-out" {
			continue
		}
		if got, want := interpretChecked(t, twin.source), interpretChecked(t, twin.oracle); got != want {
			t.Errorf("%s: the interpreter gives %d, and %d with the value bound first", twin.name, got, want)
		}
	}
}

// acceptedShape is a program `oak vet` accepted and the C compiler stopped
// on, with the status it exits with on every lane.
type acceptedShape struct {
	name, source string
	want         int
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
			if interpreted := interpretChecked(t, shape.source); interpreted != int64(shape.want) {
				t.Fatalf("the interpreter gives %d, the compiled program %d", interpreted, shape.want)
			}
		})
	}
}

// Shapes outside the tables: containers that are neither names nor
// conditionals of names (OAK_UNSUPPORTED_INDEX_TARGET,
// OAK_UNSUPPORTED_LEN_TARGET), a row stored through the checked store
// macro, whose commas the preprocessor counted as arguments, and a
// conditional with statements in its arms whose value is an instance of a
// generic sum, declared with the __typeof__ of the statements.
func TestE2EConditionalShapesThatStoppedTheCCompiler(t *testing.T) {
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
`, 42},
		{"the length of a string literal and of a conditional of them", `main: (): i32 {
  flag: Bool = true
  n: u32 = len(flag ? "alpha" | "be")
  m: u32 = len("gamma")
  i32_bits_u32(n + m) + 32
}
`, 42},
		{"an element of a conditional of arrays of functions", `inc: (x: u16): u16 = x + u16(1)
dec: (x: u16): u16 = x - u16(1)
main: (): i32 {
  flag: Bool = true
  fs: [2]((u16) -> u16) = [inc, dec]
  gs: [2]((u16) -> u16) = [dec, inc]
  n: u16 = (flag ? fs | gs)[0](u16(41))
  i32(n)
}
`, 42},
		{"a row stored at an index the checker did not prove", `put: (i: u32): i32 {
  grid: [4][3]u8
  grid[i] = [10, 42, 12]
  i32(grid[1][1])
}
main: (): i32 = put(u32(1))
`, 42},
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
`, 42},
	})
}

// A store whose place is not rooted in a name builds where a step of the
// place selects through a span: the element is the span's storage,
// whatever holds the span. Each case names the step. Such a store was
// written as OAK_UNSUPPORTED_STORE_TARGET or OAK_UNSUPPORTED_LVALUE
// (docs/spec/90-backend.md section 8).
func TestE2EStoreThroughASpanReachesItsStorage(t *testing.T) {
	skipInShort(t)
	const records = `Rec: type = struct { data: [4]u8, n: u32 }
Holder[R]: type = struct { items: Span[Rec, R], tag: u32 }
rest[R]: (s: Span[Rec, R]): Span[Rec, R] = subslice(s, u32(1), len(s) - u32(1))
hold[R]: (s: Span[Rec, R]): Holder[R] = Holder { items: s, tag: u32(1) }
`
	runAcceptedShapes(t, []acceptedShape{
		{"the store's own index, of a conditional of spans", `main: (): i32 {
  flag: Bool = true
  a: [4]u8 = [4]u8{ 1, 9, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 2, 7, 8 }
  (flag ? { span(&a) } | { span(&b) })[1] = u8(40)
  i32(a[1]) + i32(b[1])
}
`, 42},
		{"the index before the field, of the span a call returns", records + `main: (): i32 {
  rs: [3]Rec
  rest(span(&rs))[0].n = u32(42)
  i32_bits_u32(rs[1].n)
}
`, 42},
		{"the index before the field and its element, of the span a call returns", records + `main: (): i32 {
  rs: [3]Rec
  rest(span(&rs))[1].data[2] = u8(42)
  i32(rs[2].data[2])
}
`, 42},
		{"the index of the span a record holds, the record the value of a call", records + `main: (): i32 {
  rs: [3]Rec
  hold(span(&rs)).items[1].n = u32(40)
  hold(span(&rs)).items[2].data[1] = u8(2)
  i32_bits_u32(rs[1].n) + i32(rs[2].data[1])
}
`, 42},
		{"the index of the span a record holds, the record the value of a conditional", records + `main: (): i32 {
  rs: [3]Rec
  qs: [3]Rec
  flag: Bool = true
  (flag ? { hold(span(&rs)) } | { hold(span(&qs)) }).items[0].n = u32(42)
  i32_bits_u32(rs[0].n + qs[0].n)
}
`, 42},
	})
}

// storesIntoAValue are stores whose place is not rooted in a name and
// crosses no span, with what a command that generates no code makes main
// return: the interpreter stores into the array a conditional of names
// selects, and into a copy of what a call or a literal gives.
var storesIntoAValue = []struct {
	name, source string
	interpreted  int64
}{
	{"an element of a conditional of owned arrays", `main: (): i32 {
  flag: Bool = true
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
  (flag ? a | b)[1] = u8(9)
  i32(a[1])
}
`, 9},
	{"an element of a conditional whose arms are blocks", `main: (): i32 {
  flag: Bool = true
  a: [2]u8 = [1, 2]
  b: [2]u8 = [3, 4]
  (flag ? { a } | { b })[0] = u8(9)
  i32(a[0])
}
`, 9},
	{"an element of a row of a conditional of grids", `main: (): i32 {
  flag: Bool = true
  g: [2][2]u8 = [[1, 2], [3, 4]]
  h: [2][2]u8 = [[5, 6], [7, 8]]
  (flag ? { g } | { h })[1][0] = u8(9)
  i32(g[1][0])
}
`, 9},
	{"an element of a match on a sum type", `Opt: type = Some: u32 | None
main: (): i32 {
  sel: Opt = .Some(u32(1))
  a: [2]u8 = [1, 2]
  b: [2]u8 = [3, 4]
  (sel ? | .Some(k) => { a } | .None => { b })[0] = u8(9)
  i32(a[0])
}
`, 9},
	{"a field of a conditional of records", `Rec: type = struct { data: [4]u8, n: u32 }
main: (): i32 {
  flag: Bool = true
  r: Rec = Rec { data: [4]u8{ 1, 2, 3, 4 }, n: u32(1) }
  q: Rec = Rec { data: [4]u8{ 5, 6, 7, 8 }, n: u32(2) }
  (flag ? r | q).n = u32(9)
  i32_bits_u32(r.n)
}
`, 9},
	{"an element of the array a call returns", `pick: (a: [4]u8): [4]u8 = a
main: (): i32 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  pick(a)[1] = u8(9)
  i32(a[1])
}
`, 2},
	{"a field of the record a call returns, and an element of its array", `Rec: type = struct { data: [4]u8, n: u32 }
make: (): Rec = Rec { data: [4]u8{ 1, 2, 3, 4 }, n: u32(3) }
main: (): i32 {
  make().n = u32(5)
  make().data[1] = u8(9)
  i32_bits_u32(make().n)
}
`, 3},
	{"a field that is no span, of a record that holds one", `Rec: type = struct { data: [4]u8, n: u32 }
Holder[R]: type = struct { items: Span[Rec, R], tag: u32 }
hold[R]: (s: Span[Rec, R]): Holder[R] = Holder { items: s, tag: u32(1) }
main: (): i32 {
  rs: [3]Rec
  hold(span(&rs)).tag = u32(9)
  i32_bits_u32(hold(span(&rs)).tag)
}
`, 1},
}

// A store that reaches no binding is refused where code is generated
// (OAK-T1106), at the store: a build, a native build and the check
// `oak vet` makes say the same thing. Before the place of a store was
// classified by its type, each stopped in the C compiler on a marker; with
// the value held in a temporary a build would store into a copy, where
// `oak prove` decides the store into a conditional's array
// (docs/spec/90-backend.md sections 5b and 8).
func TestStoreIntoAValueIsRefusedWhereCodeIsGenerated(t *testing.T) {
	for _, program := range storesIntoAValue {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			functionValueRefusedWhereCodeIsGenerated(t, func() Compilation { return New().WithSource("store.oak", program.source) }, typechecker.CodeStoreIntoValue, "this store reaches no binding")
		})
	}
}

// The same programs are Oak for a command that generates no code: a
// session and `oak prove` ran each, and run it, with the value they gave.
// What such a store means is not decided.
func TestStoreIntoAValueRunsWhereNoCodeIsGenerated(t *testing.T) {
	for _, program := range storesIntoAValue {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			if got := interpretChecked(t, program.source); got != program.interpreted {
				t.Errorf("interpreted %d, want %d", got, program.interpreted)
			}
		})
	}
}

// Behind the refusal the emitter still fails closed. A tree that was
// checked without the restrictions of the compiled lanes is what the
// emitter would be handed if the refusal missed a store: the root of the
// place is left where it is written, and the C names a marker. No such
// store is ever made in a temporary copy.
func TestStoreIntoAValueFailsClosedInTheEmitter(t *testing.T) {
	for _, program := range storesIntoAValue {
		t.Run(program.name, func(t *testing.T) {
			t.Parallel()
			code := emitCWithoutCodegenChecks(t, "store.oak", program.source)
			if marker := markerIn(code); marker != "OAK_UNSUPPORTED_LVALUE" && marker != "OAK_UNSUPPORTED_STORE_TARGET" {
				t.Fatalf("the emitted C names %q, want the marker of a store with no place", marker)
			}
		})
	}
}

// The refusal is at the store, and it is the only thing the compiled lanes
// say of the program.
func TestStoreIntoAValueIsRefusedAtTheStore(t *testing.T) {
	const source = "main: (): i32 {\n  flag: Bool = true\n  a: [2]u8 = [1, 2]\n  b: [2]u8 = [3, 4]\n  (flag ? a | b)[0] = u8(9)\n  i32(a[0])\n}\n"
	_, err := New().WithSource("store.oak", source).WithCodegenChecks().Check().Get()
	var rejected *DiagnosticError
	if !errors.As(err, &rejected) || len(rejected.Diagnostics) != 1 {
		t.Fatalf("want one diagnostic, got %v", err)
	}
	d := rejected.Diagnostics[0]
	if string(d.Code) != typechecker.CodeStoreIntoValue || d.Range.Start.Line+1 != 5 || d.Range.Start.Character+1 != 21 {
		t.Fatalf("%s at %d:%d, want %s at 5:21, the `=` of the store", d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, typechecker.CodeStoreIntoValue)
	}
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
`, 42},
		{"an untyped function literal as an argument and where it is called", `apply: (f: () -> i32): i32 = f()
main: (): i32 {
  say := fn() {}
  say()
  apply(fn() { i32(40) }) + i32(fn() { u8(2) }())
}
`, 42},
	})
}
