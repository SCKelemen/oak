package compiler

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// A field of a record literal is one node (library request D109,
// docs/spec/90-backend.md section 17a).
//
// A record literal holds each field's value in two views: FieldOrder, the
// fields as written, and Fields, the map a lookup by name reads. The
// parser gives both the node it parsed. A pass that copied the literal
// copied the two views apart, and a pass that put another value in a
// field wrote it into each view by a visit of its own: after either, the
// field had two nodes, and the stages behind read one or the other.
//
//   - A walk with no case for a map renamed a function in the node the
//     order holds; the checker typed the node the map holds, and every
//     lane built the call of the builtin the program had hidden.
//   - The lowering renamed a binding in the node the order holds and built
//     the literal from the node the map holds: every lane read a zero, and
//     both decision procedures of `oak prove` decided the theorem the
//     built program contradicts.
//   - The borrow checker read the node the order holds, which the checker
//     had never typed, took a view in it for no borrow, and `oak vet`
//     accepted a read of an array after its block had ended. The resource
//     analysis read a literal there as one of no typestate and a method
//     call as no transition, and `oak vet` accepted a handle in a state
//     no transition had entered and a handle used after it was consumed.
//     The effect analysis read a call of the c library there as a call
//     through a value and refused a program its twin is not refused for.
//   - A derive replaced the subject of a refinement in the node the order
//     holds, and the checker refused the program for a name the map's
//     node still held.
//
// The rule is the tree's and no pass can be asked about it alone, so it is
// held where each stage hands the tree on (compiler/stages.go): every
// record literal of the tree a stage leaves, and of each copy of the tree
// a stage makes for itself, has one node for each field.

// envRecordFields set to 1 holds every program of the tree to the rule:
// each directory that holds Oak sources, as a package, and each file. Not
// set, a sample of them is held to it. envRecordFieldsOut names a file to
// write what each stage of each compilation left to.
const (
	envRecordFields    = "OAK_RECORD_FIELDS"
	envRecordFieldsOut = "OAK_RECORD_FIELDS_OUT"
)

// splitFieldsUnder calls found for each record literal under root that
// holds a field as two nodes, once for each literal, in whichever of the
// two nodes of a split field it stands.
func splitFieldsUnder(root any, found func(literal *ast.RecordLiteral, split []ast.SplitField)) {
	type place struct {
		at  uintptr
		typ reflect.Type
	}
	tokenType := reflect.TypeOf(token.Token{})
	seen := map[place]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			at := place{v.Pointer(), v.Type()}
			if seen[at] {
				return
			}
			seen[at] = true
			if v.CanInterface() {
				if literal, isLiteral := v.Interface().(*ast.RecordLiteral); isLiteral {
					if split := literal.SplitFields(); len(split) != 0 {
						found(literal, split)
					}
				}
			}
			walk(v.Elem())
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			if v.Type() == tokenType {
				return
			}
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for entries := v.MapRange(); entries.Next(); {
				walk(entries.Value())
			}
		}
	}
	walk(reflect.ValueOf(root))
}

// splitKind names how the two views of a field differ.
func splitKind(field ast.SplitField) string {
	switch {
	case field.Mapped == nil:
		return "the order alone holds it"
	case field.Ordered == nil:
		return "the map alone holds it"
	}
	return "two nodes"
}

// stageSplits is what one stage of one compilation left: the fields its
// tree holds as two nodes, each as a line that names the field and the
// literal.
type stageSplits struct {
	program, mode, stage string
	fields               []string
}

// sideCopies are the stages that report a copy of the tree a stage made
// for itself, beside the tree the stages hand on.
var sideCopies = map[string]bool{stagePublicSurface: true, stageSourceCheck: true, stageSecondCheck: true}

// watchRecordFields returns the compilation with an observer that reads
// the tree each stage leaves, and the list the observer fills, in the
// order the stages ran.
func watchRecordFields(comp Compilation, program, mode string) (Compilation, *[]stageSplits) {
	var stages []stageSplits
	comp.stageObserver = func(stage string, root *ast.Program) {
		left := stageSplits{program: program, mode: mode, stage: stage}
		splitFieldsUnder(root, func(literal *ast.RecordLiteral, split []ast.SplitField) {
			text := strings.Join(strings.Fields(literal.String()), " ")
			if len(text) > 120 {
				text = text[:120] + "..."
			}
			for _, field := range split {
				left.fields = append(left.fields, fmt.Sprintf("field %s of the record literal at %d:%d (%s): %s", field.Name, literal.Token.Line, literal.Token.Column, splitKind(field), text))
			}
		})
		stages = append(stages, left)
	}
	return comp, &stages
}

// recordFieldsModes are the ways a command compiles a program: `oak vet`
// checks it, held to what the code generator lowers, and a build runs the
// source inliner and the rewrites after specialization, lowers it and
// emits C.
var recordFieldsModes = []struct {
	name string
	run  func(Compilation)
}{
	{"vet", func(comp Compilation) {
		comp.codegenChecks = true
		_, _ = comp.Check().Get()
	}},
	{"build", func(comp Compilation) {
		_, _ = comp.EmitC().Get()
	}},
}

// recordFieldsPrograms lists the programs of the tree as a sweep of the
// commands takes them: every directory that holds Oak sources, and every
// Oak file, from the root of the repository.
func recordFieldsPrograms(t *testing.T) []string {
	t.Helper()
	var files []string
	dirs := map[string]bool{}
	err := filepath.WalkDir("..", func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if name := entry.Name(); name != ".." && strings.HasPrefix(name, ".") {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasSuffix(path, ".oak") {
			files = append(files, path)
			dirs[filepath.Dir(path)] = true
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	programs := make([]string, 0, len(files)+len(dirs))
	for dir := range dirs {
		programs = append(programs, dir)
	}
	sort.Strings(programs)
	sort.Strings(files)
	return append(programs, files...)
}

// TestEveryStageLeavesOneNodeForARecordField compiles the programs of the
// tree, as `oak vet` and as a build, and reads the tree after every stage.
func TestEveryStageLeavesOneNodeForARecordField(t *testing.T) {
	programs := recordFieldsPrograms(t)
	if os.Getenv(envRecordFields) != "1" {
		// The sample: the cases written for the rule, and one program in
		// forty of the rest, the same ones on every run.
		var sample []string
		for i, program := range programs {
			if i%40 == 0 || strings.Contains(program, "post-review/d109-") {
				sample = append(sample, program)
			}
		}
		programs = sample
	}
	var mu sync.Mutex
	var all []stageSplits
	const parts = 16
	t.Run("programs", func(t *testing.T) {
		for part := 0; part < parts; part++ {
			t.Run(fmt.Sprintf("part%02d", part), func(t *testing.T) {
				t.Parallel()
				for i := part; i < len(programs); i += parts {
					program := programs[i]
					for _, mode := range recordFieldsModes {
						comp, err := libraryMarkCompilation(program)
						if err != nil {
							t.Errorf("%s: %v", program, err)
							continue
						}
						watched, stages := watchRecordFields(comp, strings.TrimPrefix(program, "../"), mode.name)
						mode.run(watched)
						mu.Lock()
						all = append(all, *stages...)
						mu.Unlock()
					}
				}
			})
		}
	})
	reportRecordFields(t, len(programs), all)
}

// reportRecordFields fails for every field a stage left as two nodes,
// with the program, the stage and the field, and logs what was read: for
// each stage how many trees it was shown, how many of them held a split
// field, and in how many the stage was the one that split it.
func reportRecordFields(t *testing.T, programs int, all []stageSplits) {
	t.Helper()
	sort.SliceStable(all, func(i, j int) bool {
		if all[i].program != all[j].program {
			return all[i].program < all[j].program
		}
		return all[i].mode < all[j].mode
	})
	type tally struct{ trees, split, made, fields, failures int }
	byStage := map[string]*tally{}
	var order, lines []string
	splitPrograms := map[string]bool{}
	compilations, splitCompilations := 0, 0
	for i := 0; i < len(all); {
		j := i
		for j < len(all) && all[j].program == all[i].program && all[j].mode == all[i].mode {
			j++
		}
		compilations++
		// A stage made the split fields its tree holds beyond the ones the
		// stage before handed it; a copy a stage makes for itself is read
		// on its own.
		before, any := 0, false
		for _, left := range all[i:j] {
			at := byStage[left.stage]
			if at == nil {
				at = &tally{}
				byStage[left.stage] = at
				order = append(order, left.stage)
			}
			at.trees++
			n := len(left.fields)
			lines = append(lines, fmt.Sprintf("%s\t%s\t%s\t%d\t%s", left.program, left.mode, left.stage, n, strings.Join(left.fields, " | ")))
			if n != 0 {
				any = true
				at.split++
				at.fields += n
				if sideCopies[left.stage] || n > before {
					at.made++
				}
				for _, field := range left.fields {
					if at.failures++; at.failures <= 12 {
						t.Errorf("%s (%s), after the stage %q: %s", left.program, left.mode, left.stage, field)
					}
				}
			}
			if !sideCopies[left.stage] {
				before = n
			}
		}
		if any {
			splitCompilations++
			splitPrograms[all[i].program] = true
		}
		i = j
	}
	if out := os.Getenv(envRecordFieldsOut); out != "" {
		if err := os.WriteFile(out, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
			t.Error(err)
		}
	}
	for _, stage := range order {
		at := byStage[stage]
		t.Logf("%-22s %5d trees, %5d with a split field, %5d of them split by the stage, %7d fields", stage, at.trees, at.split, at.made, at.fields)
		if at.failures > 12 {
			t.Errorf("after the stage %q: %d more fields held as two nodes, in %d trees of %d", stage, at.failures-12, at.split, at.trees)
		}
	}
	t.Logf("%d programs, %d compilations; %d compilations of %d programs leave a field of a record literal as two nodes after some stage", programs, compilations, splitCompilations, len(splitPrograms))
}

// recordFieldForms are programs written for each thing that made two
// nodes of one: a copier of the tree, and a walk that puts another value
// in a field's place. Each has a record literal where that pass reaches
// it. files, where set, is a module's files in place of source, and
// stage a stage that runs only for some programs and that a build of the
// form must reach.
var recordFieldForms = []struct {
	makes  string
	source string
	files  map[string]string
	stage  string
}{
	{makes: "the copy of the statements below a guard clause (parser, the lowering of a return)", source: `Slot: type = struct { x: u32, y: u32 }
f: (c: Bool, v: u32): u32 {
  c ? { return 1 }
  s: Slot = Slot{ x: v + 1, y: 0 }
  s.x
}
main: (): i32 = f(false, 41) == 42 ? 42 | 7
`},
	{makes: "the copy of a deferred statement at each exit of its block (parser)", source: `Slot: type = struct { x: u32, y: u32 }
total: u32 = 0
note: (s: Slot): () { total = total + s.x }
f: (n: u32): u32 {
  i: u32 = 0
  while i < n {
    defer note(Slot{ x: i + 1, y: 0 })
    i == 2 ? { break }
    i = i + 1
  }
  total
}
main: (): i32 = f(9) == 6 ? 42 | 7
`},
	{makes: "the copy of a callee a capturing literal is passed to (the capturing-literal pass)", source: `Slot: type = struct { x: u32, y: u32 }
apply: (g: (u32) -> u32, v: u32): u32 {
  s: Slot = Slot{ x: g(v), y: 0 }
  s.x
}
f: (k: u32): u32 = apply(fn(w: u32): u32 = w + k, 40)
main: (): i32 = f(2) == 42 ? 42 | 7
`},
	{makes: "the copy of a helper's body a build expands (the source inliner)", source: `Slot: type = struct { x: u32, y: u32 }
first: (s: Slot): u32 = s.x
make: (p: u32): u32 = first(Slot{ x: p + 1, y: 0 })
main: (): i32 {
  v: u32 = make(41)
  v == 42 ? 42 | 7
}
`},
	{makes: "the copy of a protocol's data, its initial record and a line's effects (the projection)", source: `import(std)
Slot: type = struct { x: u32, y: u32 }
Quantum: protocol = {
  data { budget: u32, slot: Slot }
  init { budget: u32(2), slot: Slot{ x: u32(1), y: u32(0) } }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.slot = Slot{ x: data.budget, y: u32(0) } }
}
main: (): i32 = 42
`},
	{makes: "a quantifier form replaced by its helper where it is a field's whole value (the projection's rewrite)", source: `import(std)
Flag: type = struct { on: Bool, n: u8 }
Votes: protocol = {
  data { votes: [3]Bool, done: Bool }
  init { votes: [3]Bool{ false, false, false }, done: false }
  initial Open
  close: Open -> Closed when Flag{ on: all(data.votes), n: u8(0) }.on then { data.done = true }
}
main: (): i32 = 42
`},
	{makes: "a qualified variant replaced where it is a field's whole value (transformSyntax)", source: `Opt: type = None | Some: u32
Held: type = struct { o: Opt, n: u32 }
main: (): i32 {
  h: Held = Held{ o: Opt.Some(40), n: 2 }
  h.o ? | .Some(v) => (v + h.n == 42 ? 42 | 7) | .None => 9
}
`},
	{makes: "a bound operator replaced by its call where it is a field's whole value (syntaxVisitor.walk)", source: `V: type = struct { x: u32 }
operator(+) plus: (a: V, b: V): V = V { x: a.x + b.x }
W: type = struct { v: V, n: u32 }
main: (): i32 {
  a: V = V { x: 40 }
  b: V = V { x: 2 }
  w: W = W{ v: a + b, n: 0 }
  w.v.x == 42 ? 42 | 7
}
`},
	{makes: "a member of an imported package replaced by its name where it is a field's whole value (the module pass)", files: map[string]string{
		"oak.mod":     "module example.org/d109\noak 0.1.0\n",
		"main.oak":    "package main\n\nlib := import(\"example.org/d109/lib\")\n\nSlot: type = struct { x: u32, y: u32 }\n\nmain: (): i32 {\n  s: Slot = Slot{ x: lib.forty, y: lib.two() }\n  s.x + s.y == 42 ? 42 | 7\n}\n",
		"lib/lib.oak": "package lib\n\npub forty: u32 = 40\n\npub two: (): u32 = 2\n",
	}},
	{makes: "the subject of a refinement replaced where it is a field's whole value (the derives of a test)", source: `import(std)
import(testing)
Slot: type = struct { x: u8, y: u8 }
Small: type = u8 where Slot{ x: value, y: 0 }.x < 4
Gate: protocol = {
  initial Idle
  set(to: Small): Idle -> Idle
}
gate_step_generate: (choices: [*]TestChoices, data: []u8): GateStep = derive.test_generate
gate_step_encode: (v: GateStep): TestCommand = derive.test_encode
gate_step_decode: (command: TestCommand): Option[GateStep] = derive.test_decode
main: (): i32 = 42
`},
	{makes: "the copy a second checker is held to after a rewrite of the checked program (a build)", stage: stageSecondCheck, source: `Slot: type = struct { x: u32, y: u32 }
f: (v: u32): u32 {
  s: Slot = Slot{ x: v + 0, y: 0 }
  s.x
}
main: (): i32 = f(42) == 42 ? 42 | 7
`},
}

// recordFieldFormCompilations are the ways a command reads one form: a
// module's directory, or a text given as a bare source and as a file,
// which is loaded as the package of its directory.
func recordFieldFormCompilations(t *testing.T, source string, files map[string]string) map[string]Compilation {
	t.Helper()
	dir := t.TempDir()
	if files != nil {
		for name, text := range files {
			path := filepath.Join(dir, filepath.FromSlash(name))
			if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		return map[string]Compilation{"a module": New().WithPackageDir(dir)}
	}
	return map[string]Compilation{
		"a bare source": New().WithSource("main.oak", source),
		"a file":        New().WithFile(filepath.Join(dir, "main.oak"), source),
	}
}

// TestEveryMakerOfTwoNodesLeavesOne compiles the forms, each as `oak vet`
// and as a build reads it, and holds every stage to the rule. Each form is
// accepted: a form the front end refuses stops before the stage it was
// written for.
func TestEveryMakerOfTwoNodesLeavesOne(t *testing.T) {
	for _, form := range recordFieldForms {
		t.Run(form.makes, func(t *testing.T) {
			t.Parallel()
			var all []stageSplits
			literals := 0
			everReached := map[string]bool{}
			for read, comp := range recordFieldFormCompilations(t, form.source, form.files) {
				for _, mode := range recordFieldsModes {
					watched, stages := watchRecordFields(comp, form.makes, read+", "+mode.name)
					mode.run(watched)
					all = append(all, *stages...)
					reached := map[string]bool{}
					for _, left := range *stages {
						reached[left.stage] = true
						everReached[left.stage] = true
					}
					last := stageChecked
					if mode.name == "build" {
						last = stageEmittedC
					}
					if !reached[last] {
						checked := comp
						checked.codegenChecks = true
						_, err := checked.Check().Get()
						t.Errorf("as %s (%s) the form does not reach the stage %q: %v", read, mode.name, last, err)
					}
				}
				tree, err := comp.Parse().Get()
				if err != nil {
					t.Fatal(err)
				}
				walkSyntax(reflect.ValueOf(tree.Root), func(node any) bool {
					if literal, isLiteral := node.(*ast.RecordLiteral); isLiteral && len(literal.FieldOrder) != 0 {
						literals++
					}
					return true
				})
			}
			if literals == 0 {
				t.Errorf("the form holds no record literal with a field")
			}
			if form.stage != "" && !everReached[form.stage] {
				t.Errorf("no compilation of the form reaches the stage %q it is written for", form.stage)
			}
			reportRecordFields(t, 1, all)
		})
	}
}

// TestTheRuleOfOneNodeSeesASplitField holds the check itself: a literal
// whose two views hold two nodes for a field, a field only one view has,
// and a literal inside either node of a split field are each reported,
// and a literal as parsed is not.
func TestTheRuleOfOneNodeSeesASplitField(t *testing.T) {
	tree, err := New().WithSource("main.oak", "Slot: type = struct { x: u32, y: u32 }\nPair: type = struct { a: Slot, b: u32 }\nmain: (): i32 {\n  p: Pair = Pair{ a: Slot{ x: 1, y: 2 }, b: 3 }\n  42\n}\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	count := func() (literals, fields int) {
		splitFieldsUnder(tree.Root, func(_ *ast.RecordLiteral, split []ast.SplitField) {
			literals++
			fields += len(split)
		})
		return literals, fields
	}
	if literals, fields := count(); literals != 0 || fields != 0 {
		t.Fatalf("the tree as parsed holds %d split fields in %d literals", fields, literals)
	}
	var pair *ast.RecordLiteral
	walkSyntax(reflect.ValueOf(tree.Root), func(node any) bool {
		if literal, isLiteral := node.(*ast.RecordLiteral); isLiteral && literal.TypeName != nil && literal.TypeName.Value == "Pair" {
			pair = literal
		}
		return true
	})
	if pair == nil {
		t.Fatal("no literal of Pair in the tree")
	}
	// A copy of the inner literal in the map: two nodes for `a`, and the
	// copy is a literal of its own that the walk reaches through the map.
	inner := *pair.Fields["a"].(*ast.RecordLiteral)
	inner.Fields = map[string]ast.Expression{"x": inner.Fields["x"], "y": &ast.IntegerLiteral{Value: 2}}
	pair.Fields["a"] = &inner
	if literals, fields := count(); literals != 2 || fields != 2 {
		t.Errorf("a field held as two nodes, with a split field inside the map's node: %d fields in %d literals, want 2 in 2", fields, literals)
	}
	delete(pair.Fields, "b")
	pair.Fields["c"] = &ast.IntegerLiteral{Value: 4}
	split := pair.SplitFields()
	var kinds []string
	for _, field := range split {
		kinds = append(kinds, field.Name+": "+splitKind(field))
	}
	if got, want := strings.Join(kinds, "; "), "a: two nodes; b: the order alone holds it; c: the map alone holds it"; got != want {
		t.Errorf("the fields of the literal that are split: %s, want %s", got, want)
	}
	// A literal built with the map alone has one view.
	if split := (&ast.RecordLiteral{Fields: map[string]ast.Expression{"x": &ast.IntegerLiteral{Value: 1}}}).SplitFields(); len(split) != 0 {
		t.Errorf("a literal with no order reports %d split fields", len(split))
	}
}

// recordLiteralsOf returns the record literals under root that are values
// written with their type's name, in the order a walk meets them, each
// once: the shape of a record type is a record literal too, and is not
// among them.
func recordLiteralsOf(root any) []*ast.RecordLiteral {
	var literals []*ast.RecordLiteral
	seen := map[*ast.RecordLiteral]bool{}
	walkSyntax(reflect.ValueOf(root), func(node any) bool {
		if literal, isLiteral := node.(*ast.RecordLiteral); isLiteral && literal.TypeName != nil && !seen[literal] {
			seen[literal] = true
			literals = append(literals, literal)
		}
		return true
	})
	return literals
}

// nestedLiteralProgram is a program whose one statement holds a record
// literal inside a field of another.
const nestedLiteralProgram = "Slot: type = struct { x: u32, y: u32 }\nPair: type = struct { a: Slot, b: u32 }\nmain: (): i32 {\n  p: Pair = Pair{ a: Slot{ x: 1, y: 2 }, b: 3 }\n  42\n}\n"

// TestACopyOfSyntaxHoldsARecordFieldOnce holds the compiler's copier: a
// copy has one node for each field, as many nodes as its source and none
// of the source's, with a table of copies and without one; and a copy of
// a literal that is split takes the node its map holds.
func TestACopyOfSyntaxHoldsARecordFieldOnce(t *testing.T) {
	tree, err := New().WithSource("main.oak", nestedLiteralProgram).Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	nodes := func(root any) (count int, set map[any]bool) {
		set = map[any]bool{}
		walkSyntax(reflect.ValueOf(root), func(node any) bool {
			if set[node] {
				return false
			}
			set[node] = true
			return true
		})
		return len(set), set
	}
	// The function alone: a declaration of a record type holds its name
	// twice (ast.ADTType.Name is the name of its one variant), which a copy
	// without a table of copies makes two nodes of.
	body := tree.Root.Statements[len(tree.Root.Statements)-1]
	written, originals := nodes(body)
	for name, copied := range map[string]ast.Statement{
		"cloneSyntax":      cloneSyntax(reflect.ValueOf(body)).Interface().(ast.Statement),
		"cloneSyntaxGraph": cloneSyntaxGraph(reflect.ValueOf(body), map[any]reflect.Value{}).Interface().(ast.Statement),
	} {
		splitFieldsUnder(copied, func(literal *ast.RecordLiteral, split []ast.SplitField) {
			t.Errorf("%s: the copy holds %d fields of %s as two nodes", name, len(split), literal.String())
		})
		count, set := nodes(copied)
		if count != written {
			t.Errorf("%s: the copy holds %d nodes, its source %d", name, count, written)
		}
		for node := range set {
			if originals[node] {
				t.Errorf("%s: the copy holds a node of its source: %T", name, node)
			}
		}
		if got := len(recordLiteralsOf(copied)); got != 2 {
			t.Errorf("%s: the copy holds %d record literals with a field, want 2", name, got)
		}
	}
	// A literal that is split, as a pass outside this package may leave
	// one: the copy has one node, the copy of the one the map holds.
	pair := recordLiteralsOf(tree.Root)[0]
	pair.Fields["b"] = &ast.IntegerLiteral{Value: 30}
	copied := cloneSyntax(reflect.ValueOf(pair)).Interface().(*ast.RecordLiteral)
	if split := copied.SplitFields(); len(split) != 0 {
		t.Errorf("the copy of a split literal holds %d split fields", len(split))
	}
	if value, isInteger := copied.Fields["b"].(*ast.IntegerLiteral); !isInteger || value.Value != 30 || value == pair.Fields["b"] {
		t.Errorf("the copy of a split literal holds %v for the field, want a copy of the node its map holds", copied.Fields["b"])
	}
}

// TestAReplacementOfARecordFieldIsMadeOnce holds the walks that put
// another value in a place: where the place is a field of a record
// literal the callback is handed the field once and its replacement stands
// in both views; a field it leaves is handed to it through both views, as
// it was, and stays one node.
func TestAReplacementOfARecordFieldIsMadeOnce(t *testing.T) {
	// Each walk replaces the integer 1, the whole value of the field x of
	// the inner literal, and counts how often it is handed that literal
	// and the integer 3, the whole value of the field b, which it leaves.
	walks := map[string]func(root *ast.Program, replace func(ast.Expression) ast.Expression){
		"transformSyntax": func(root *ast.Program, replace func(ast.Expression) ast.Expression) {
			_ = transformSyntax(reflect.ValueOf(root), func(e ast.Expression) (ast.Expression, error) {
				if replaced := replace(e); replaced != nil {
					return replaced, nil
				}
				return e, nil
			})
		},
		"syntaxVisitor.walk": func(root *ast.Program, replace func(ast.Expression) ast.Expression) {
			visitor := &syntaxVisitor{expr: func(slot reflect.Value) {
				if replaced := replace(slot.Interface().(ast.Expression)); replaced != nil {
					slot.Set(reflect.ValueOf(replaced))
				}
			}}
			visitor.walk(reflect.ValueOf(root), false)
		},
		"rewriteValue": func(root *ast.Program, replace func(ast.Expression) ast.Expression) {
			rewriteExpressions(root, replace)
		},
	}
	for name, walk := range walks {
		t.Run(name, func(t *testing.T) {
			tree, err := New().WithSource("main.oak", nestedLiteralProgram).Parse().Get()
			if err != nil {
				t.Fatal(err)
			}
			replaced, kept := 0, 0
			var made []ast.Expression
			walk(tree.Root, func(e ast.Expression) ast.Expression {
				literal, isInteger := e.(*ast.IntegerLiteral)
				if !isInteger {
					return nil
				}
				switch literal.Value {
				case 1:
					replaced++
					made = append(made, &ast.IntegerLiteral{Token: literal.Token, Value: 100})
					return made[len(made)-1]
				case 3:
					kept++
				}
				return nil
			})
			if replaced != 1 {
				t.Errorf("the callback was handed the field it replaces %d times, want once", replaced)
			}
			if kept != 2 {
				t.Errorf("the callback was handed the field it leaves %d times, want twice: once for each view, as before", kept)
			}
			splitFieldsUnder(tree.Root, func(literal *ast.RecordLiteral, split []ast.SplitField) {
				t.Errorf("the walk leaves %d fields of %s as two nodes", len(split), literal.String())
			})
			inner := recordLiteralsOf(tree.Root)[1]
			if len(made) == 0 || inner.Fields["x"] != made[0] || inner.FieldOrder[0].Value != made[0] {
				t.Errorf("the two views of the field hold %v and %v, want the first replacement in both", inner.Fields["x"], inner.FieldOrder[0].Value)
			}
		})
	}
}

// TestASubjectReplacedInARecordFieldStandsInBothViews holds the derive's
// substitution, which reaches a literal's fields in their written order
// alone: a subject that is a field's whole value is replaced in both
// views, and so is one inside a field's value.
func TestASubjectReplacedInARecordFieldStandsInBothViews(t *testing.T) {
	tree, err := New().WithSource("main.oak", "Slot: type = struct { x: u8, y: u8 }\nmain: (): i32 {\n  value: u8 = 1\n  s: Slot = Slot{ x: value, y: value + 1 }\n  42\n}\n").Parse().Get()
	if err != nil {
		t.Fatal(err)
	}
	literal := recordLiteralsOf(tree.Root)[0]
	made := 0
	copied := substituteIdentifier(literal, "value", func() ast.Expression {
		made++
		return &ast.Identifier{Value: "candidate"}
	})
	if made != 2 {
		t.Errorf("%d candidates made for two occurrences of the subject", made)
	}
	result, isLiteral := copied.(*ast.RecordLiteral)
	if !isLiteral {
		t.Fatalf("the substitution of a literal is %T", copied)
	}
	if split := result.SplitFields(); len(split) != 0 {
		t.Errorf("the substitution leaves %d fields as two nodes", len(split))
	}
	if got, want := result.String(), "{x: candidate, y: (candidate + 1)}"; got != want {
		t.Errorf("the ordered view of the substitution is %s, want %s", got, want)
	}
	for name, value := range result.Fields {
		if strings.Contains(value.String(), "value") {
			t.Errorf("the map's node of the field %s still names the subject: %s", name, value.String())
		}
	}
	if strings.Contains(literal.String(), "candidate") {
		t.Errorf("the substitution changed its source: %s", literal.String())
	}
}

// recordFieldFaces are the programs the rule was found by, each with what
// the language gives it. In each a pass had changed one node of a field
// that was held as two, or read the one the checker had not typed. In the
// last nothing is copied: a walk had replaced the field's value twice.
var recordFieldFaces = []struct {
	name, source string
	// exit is what the built program returns; refused, when set, is the
	// code `oak vet` refuses the program with.
	exit    int
	refused string
}{
	{name: "a function named like a builtin, declared in a field below a guard clause", exit: 42, source: `Slot: type = struct { x: u32, y: u32 }
uses: (c: Bool): u32 {
  c ? { return 1 }
  s: Slot = Slot{ x: (true ? {
    len: (v: [3]u8): u32 = u32(99)
    a: [3]u8 = [1, 2, 3]
    len(a)
  } | { u32(0) }), y: 0 }
  s.x
}
main: (): i32 = uses(false) == 99 ? 42 | 7
`},
	{name: "an arm's local named like the target of its match, in a callee copied for a capturing literal", exit: 42, source: `Opt: type = None | Some: u32
Slot: type = struct { x: u32, y: u32 }
apply: (g: (u32) -> u32, o: Opt): u32 {
  v: u32 = o ? | .Some(x) => {
    v: u32 = g(x)
    Slot{ x: v, y: u32(0) }.x
  } | .None => u32(0)
  v
}
f: (k: u32, o: Opt): u32 = apply(fn(w: u32): u32 = w + k, o)
main: (): i32 = f(u32(2), .Some(u32(40))) == u32(42) ? 42 | 7
`},
	{name: "a catch-all named like the target of its match, in a callee copied for a capturing literal", exit: 42, source: `Slot: type = struct { x: u32, y: u32 }
pick: (g: (u32) -> u32, k: u32): u32 {
  n: u32 = k ? | 0 => u32(0) | n => Slot{ x: g(n), y: u32(0) }.x
  n
}
f: (j: u32, k: u32): u32 = pick(fn(w: u32): u32 = w + j, k)
main: (): i32 = f(u32(2), u32(40)) == u32(42) ? 42 | 7
`},
	{name: "a record over an array of its block, below a guard clause", refused: "OAK-B0109", source: `Cursor[R]: type = struct { data: View[u8, R], pos: u32 }
read: (c: Bool): u8 {
  c ? { return u8(1) }
  x: u8 = (true ? {
    a: [4]u8 = [4]u8{ 41, 42, 43, 44 }
    Cursor { data: view(&a), pos: 0 }
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    Cursor { data: view(&b), pos: 0 }
  }).data[1]
  x
}
main: (): i32 = i32(read(false))
`},
	{name: "a handle of a typestate-indexed resource constructed in a field below a guard clause, in a state no transition entered", refused: "OAK-B0121", source: `Segment[S]: type = struct { id: u32, generation: u32 }
Custody: protocol = {
  resource Segment
  initial Fresh
  publish: Fresh -> Published via publish(consumed s)
  offload: Published -> Offloaded via offload(consumed s)
  evict: Offloaded -> Evicted via evict(consumed s)
}
publish: (s: Segment[Fresh]): Segment[Published] = Segment { id: s.id, generation: s.generation + u32(1) }
offload: (s: Segment[Published]): Segment[Offloaded] = Segment { id: s.id, generation: s.generation + u32(1) }
evict: (s: Segment[Offloaded]): Segment[Evicted] = Segment { id: s.id, generation: s.generation + u32(1) }
Box: type = struct { seg: Segment[Evicted], n: u32 }
forge: (c: Bool): u32 {
  c ? { return u32(1) }
  b: Box = Box{ seg: Segment { id: u32(0), generation: u32(0) }, n: u32(42) }
  b.n
}
main: (): i32 = i32_bits_u32(forge(false))
`},
	{name: "a handle used after a method consumed it in a field below a guard clause", refused: "OAK-B0111", source: `Handle: type = Open: u32 | Closed
Seen: type = struct { shut: u32, n: u32 }
fn (h: Handle) peek(): u32 = u32(41)
fn (h: Handle) close(): u32 = u32(1)
Lifecycle: protocol = {
  resource Handle
  initial Open
  look: Open -> Open via Handle.peek(borrowed receiver)
  shut: Open -> Closed via Handle.close(consumed receiver)
}
f: (c: Bool, h: Handle): u32 {
  c ? { return u32(1) }
  s: Seen = Seen{ shut: h.close(), n: u32(0) }
  s.shut + h.peek()
}
main: (): i32 = i32_bits_u32(f(false, .Open(u32(7))))
`},
	{name: "a call of the c library in a field below a guard clause, in a function that forbids an effect", exit: 42, source: `Slot: type = struct { x: i32, y: i32 }
hot: (stop: Bool): i32 forbids { Os.Syscall } = {
  stop ? { return 1 }
  s: Slot = Slot{ x: i32(c.Int(42)), y: 0 }
  s.x
}
main: (): i32 = hot(false) == 42 ? 42 | 7
`},
	{name: "a variant written with its type, over an array of its block, as a field's whole value", refused: "OAK-B0109", source: `Wrap: type = | Hold: []u8
Holder: type = struct { w: Wrap, pos: u32 }
read: (): u32 {
  (true ? {
    a: [4]u8 = [4]u8{ 41, 42, 43, 44 }
    Holder{ w: Wrap.Hold(view(&a)), pos: 42 }
  } | {
    b: [4]u8 = [4]u8{ 5, 6, 7, 8 }
    Holder{ w: Wrap.Hold(view(&b)), pos: 7 }
  }).pos
}
main: (): i32 = i32_bits_u32(read())
`},
}

// TestTheFacesOfASplitRecordField builds and runs, or checks, the programs
// the rule was found by, as a bare source and as a file.
func TestTheFacesOfASplitRecordField(t *testing.T) {
	skipInShort(t)
	for i, face := range recordFieldFaces {
		t.Run(face.name, func(t *testing.T) {
			t.Parallel()
			for read, comp := range recordFieldFormCompilations(t, face.source, nil) {
				if face.refused != "" {
					checked := comp
					checked.codegenChecks = true
					if _, err := checked.Check().Get(); err == nil || !strings.Contains(err.Error(), face.refused) {
						t.Errorf("as %s: the check says %v, want %s", read, err, face.refused)
					}
					continue
				}
				name := fmt.Sprintf("d109_face_%d_%s", i, strings.ReplaceAll(strings.TrimPrefix(read, "a "), " ", "_"))
				if _, exit, abnormal := buildAndRunFrom(t, name, comp); abnormal || exit != face.exit {
					t.Errorf("as %s: the built program returns %d (abnormal: %v), want %d", read, exit, abnormal, face.exit)
				}
			}
		})
	}
}
