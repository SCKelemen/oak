package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/hostform"
	"github.com/SCKelemen/oak/internal/indexreading"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// indexFacts is what the compiler says of one program of the table of
// internal/indexreading, or of its twin, without building anything.
type indexFacts struct {
	// vet is "accepted", or "refused" with the phase and the codes, as
	// `oak vet` reads the program.
	vet string
	// values is what the interpreter gives for each position's function,
	// `t_<position>()`: its value, or what stopped it. It is what
	// `oak prove` enumerates with and what a session prints.
	values map[string]string
	// readings counts the index expressions of the checked program by
	// what the checker read them as and how they are written.
	readings string
	// emitted is the C of the program, and refused why there is none.
	emitted, refused string
}

var indexReadingNames = map[ast.IndexReading]string{
	ast.IndexUnread:  "unread",
	ast.IndexElement: "element",
	ast.IndexField:   "field",
	ast.IndexVariant: "variant",
}

// readingsOf counts the index expressions of a tree that stand where a
// value is read, by the checker's reading and by a dot or a bracket.
func readingsOf(program *ast.Program) string {
	counts := map[string]int{}
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		if ie, isIndex := node.(*ast.IndexExpression); isIndex && ie.TypeForm == ast.IndexValue {
			form := "brackets"
			if ie.Dot {
				form = "dot"
			}
			counts[indexReadingNames[ie.Read]+" "+form]++
		}
		return true
	})
	keys := make([]string, 0, len(counts))
	for key := range counts {
		keys = append(keys, fmt.Sprintf("%s %d", key, counts[key]))
	}
	sort.Strings(keys)
	return strings.Join(keys, ", ")
}

// interpretPositions runs the function of each position of a checked
// program in the interpreter.
func interpretPositions(model *SemanticModel, positions []string) (values map[string]string) {
	values = map[string]string{}
	all := func(said string) map[string]string {
		for _, position := range positions {
			if _, has := values[position]; !has {
				values[position] = said
			}
		}
		return values
	}
	defer func() {
		if r := recover(); r != nil {
			values = all(fmt.Sprintf("panic: %v", r))
		}
	}()
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if e, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		return all("stopped: " + e.Message)
	}
	for _, position := range positions {
		result := evaluator.Eval(parser.New(layout.New(scanner.New("t_"+position+"()"))).ParseProgram(), env)
		switch result := result.(type) {
		case *object.Error:
			values[position] = "stopped: " + result.Message
		case nil:
			values[position] = "nothing"
		default:
			values[position] = result.Inspect()
		}
	}
	return values
}

// indexFactsOf asks the compiler about a program of the table, written
// below dir, or about its twin.
func indexFactsOf(dir string, program indexreading.Program, twin bool) indexFacts {
	var facts indexFacts
	comp, err := libraryMarkCompilation(filepath.Join(dir, filepath.FromSlash(program.Target(twin))))
	if err != nil {
		facts.vet = "refused () " + err.Error()
		return facts
	}
	facts.vet = "accepted"
	if _, err := guarded(func() (*SemanticModel, error) { return comp.WithCodegenChecks().SemanticModel().Get() }); err != nil {
		facts.vet = calleeRefusal(err)
	}
	if checked, err := guarded(func() (*SemanticModel, error) { return comp.Check().Get() }); err == nil {
		facts.values = interpretPositions(checked, program.Positions)
		facts.readings = readingsOf(checked.Tree.Root)
	}
	emitted, err := guarded(func() (string, error) { return comp.EmitC().Get() })
	if err != nil {
		facts.refused = calleeRefusal(err)
	}
	facts.emitted = emitted
	return facts
}

// sameIndexC reports whether the emitted C of a program of the table is
// its twin's up to the names. It is one of two things. The twin's C with
// the one name the two differ in written as the program writes it is the
// program's, token for token. Or the two are one program under a
// renaming of their names (sameUpToNames), which is what a program of two
// packages is: a selective or an open import gives the name it binds the
// package's internal spelling wherever the importing file writes it, the
// parameter of that name with its uses among them, so the program's
// parameter is `example_dcom_stable_skinds__zq` where the twin's is `zq`.
// The first is not the second for a field: under a type that is another
// type, the field `zq` of the program's record and the member the type's
// own C has for its payload are one name, and two in the twin.
func sameIndexC(program indexreading.Program, named, twin string) bool {
	if reflect.DeepEqual(cTokens(named), cTokens(strings.ReplaceAll(twin, program.Apart, program.Shared))) {
		return true
	}
	return sameUpToNames(named, twin)
}

// An index expression is what the type checker read it as, in the
// interpreter as in the emitted C (docs/spec/83-modules.md section 3.4,
// library request D84).
//
// Each program of internal/indexreading reads a value whose name a type
// of the program has: a parameter, a local, the binder of a pattern, a
// field and a binding of the package, under a type that is another type,
// a sum type, a generic type, an instance of one, a type of the standard
// library, a type that a selective or an open import binds, a record
// type, a refinement and a composition, in every position a read can
// stand in. The twin is the same program with the type under a name of
// its own. For each program this holds, without building anything:
//
//   - `oak vet` accepts it or refuses it with the code the table states,
//     so the kinds of type that a value may share a name with are the
//     ones the table says, and the twin is accepted;
//   - the interpreter gives 1 for every position, as for the twin. It is
//     what `oak prove` enumerates with and what a session prints; it read
//     the type where the checker and every build read the value, for a
//     name in brackets after a name its table of types holds, for a name
//     in brackets spelled like the accessor `raw`, for the index the host
//     form of a kernel writes, and for a field read with a dot from the
//     binder of a pattern under the name of a record type or of a
//     composition: under a composition's, only the checker's reading
//     tells the field from a variant;
//   - the checker read the same number of elements, fields and variants
//     as in the twin;
//   - the emitted C is the twin's up to the names (sameIndexC), which is
//     the lowering's and the emitter's reading of the same expressions.
func TestAValueUnderATypesNameIsReadAsTheCheckerReadIt(t *testing.T) {
	programs := indexreading.Programs()
	type pair struct{ named, twin indexFacts }
	facts := make([]pair, len(programs))
	eachRow(t, len(programs), func(i int, dir string) {
		for _, twin := range []bool{false, true} {
			for path, text := range programs[i].Files(twin) {
				full := filepath.Join(dir, filepath.FromSlash(path))
				if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
					t.Error(err)
					return
				}
				if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
					t.Error(err)
					return
				}
			}
		}
		facts[i] = pair{indexFactsOf(dir, programs[i], false), indexFactsOf(dir, programs[i], true)}
	})
	accepted, refused, rows := 0, 0, 0
	byPlace := map[string]int{}
	for i, program := range programs {
		named, twin := facts[i].named, facts[i].twin
		if twin.vet != "accepted" {
			t.Errorf("%s: the twin is %s", program.ID, twin.vet)
			continue
		}
		for _, position := range program.Positions {
			if twin.values[position] != "1" {
				t.Errorf("%s, %s: the interpreter gives %s for the twin, want 1", program.ID, position, twin.values[position])
			}
		}
		if twin.refused != "" {
			t.Errorf("%s: the twin has no C: %s", program.ID, twin.refused)
		}
		if program.Refusal != "" {
			refused++
			if !strings.HasPrefix(named.vet, "refused") || !strings.Contains(named.vet, program.Refusal) {
				t.Errorf("%s: %s, want refused with %s: %s under %s", program.ID, named.vet, program.Refusal,
					indexreading.BinderDescriptions[program.Binder], indexreading.KindDescriptions[program.Kind])
			}
			continue
		}
		accepted++
		byPlace[program.Place]++
		if named.vet != "accepted" {
			t.Errorf("%s: %s, want accepted: %s under %s", program.ID, named.vet,
				indexreading.BinderDescriptions[program.Binder], indexreading.KindDescriptions[program.Kind])
			continue
		}
		for _, position := range program.Positions {
			rows++
			if named.values[position] != "1" {
				t.Errorf("%s, %s: the interpreter gives %s, and 1 for the twin", program.ID, position, named.values[position])
			}
		}
		if named.readings != twin.readings {
			t.Errorf("%s: the checker read the index expressions as %s, and the twin's as %s", program.ID, named.readings, twin.readings)
		}
		switch {
		case named.refused != "":
			t.Errorf("%s: no C: %s", program.ID, named.refused)
		case !sameIndexC(program, named.emitted, twin.emitted):
			t.Errorf("%s: the emitted C is not the twin's up to the names", program.ID)
		}
	}
	// The numbers of the table as the change made it: a program that
	// begins to be refused, or to be accepted, moves them.
	if len(programs) != 109 || accepted != 66 || refused != 43 || rows != 676 {
		t.Errorf("%d programs, %d accepted with %d positions and %d refused; the table is 109 programs, 66 accepted with 676 positions and 43 refused",
			len(programs), accepted, rows, refused)
	}
	t.Logf("%d programs: %d accepted (%d positions; by place %v), %d refused", len(programs), accepted, rows, byPlace, refused)
}

// indexAudit counts the index expressions of checked trees that stand
// where a value is read, by what the checker read them as, and the ones it
// did not read by where they stand.
type indexAudit struct {
	read map[string]int
	// unread counts the expressions without a reading by their place:
	// the callee of a call, the target of a store, a part of either.
	unread map[string]int
	// stray lists the ones that stand anywhere else.
	stray []string
}

func auditIndexes(program *ast.Program, path string, audit *indexAudit) {
	// The callee of a call and the target of a store are typed by the
	// rules of a call and of a store, and so is what stands before the
	// brackets of a callee: the name of a compiler-known library's member
	// in `c.own[u8](p, n)`.
	place := map[*ast.IndexExpression]string{}
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		switch node := node.(type) {
		case *ast.InvocationExpression:
			if callee, isIndex := node.Function.(*ast.IndexExpression); isIndex {
				place[callee] = "the callee of a call"
				if inner, nested := callee.Left.(*ast.IndexExpression); nested && !callee.Dot {
					place[inner] = "the member of a library before the brackets of a callee"
				}
			}
		case *ast.IndexAssignmentStatement:
			place[node.Target] = "the target of a store"
		}
		return true
	})
	walkSyntax(reflect.ValueOf(program), func(node any) bool {
		if fn, isFunction := node.(*ast.FunctionStatement); isFunction && typechecker.DeclaresTemplate(fn) {
			// A template is never checked or evaluated as it is declared:
			// each instance is a function of its own.
			return false
		}
		ie, isIndex := node.(*ast.IndexExpression)
		if !isIndex || ie.TypeForm != ast.IndexValue {
			return true
		}
		if ie.Read != ast.IndexUnread {
			audit.read[indexReadingNames[ie.Read]]++
			return true
		}
		if where := place[ie]; where != "" {
			audit.unread[where]++
			return true
		}
		if len(audit.stray) < 20 {
			audit.stray = append(audit.stray, fmt.Sprintf("%s: %s", path, ie.String()))
		}
		return true
	})
}

// Every index expression of a checked program that the interpreter
// evaluates as one carries the checker's reading (ast.IndexReading).
//
// The interpreter reads an index expression by that record
// (evaluator/index_reading.go), and one without a record by its syntax.
// This checks every case of the regression corpus the front end accepts,
// and the program that imports the whole library, as `oak prove` and a
// session do, and reads every index expression that stands where a value
// is read.
//
// The checker leaves three without a reading, each typed by another rule
// than the one for an index, and none evaluated as an index: the callee
// of a call, `p.method(x)` and `geo.make(1, 2)`, which is evaluated as a
// call; the target of a store, `a[i] = v` and `p.x = v`, which is
// evaluated as a store; and the member of a compiler-known library before
// the brackets of a callee, `c.own` in `c.own[u8](p, n)`. A template, a
// generic function or one with an extensible-record parameter, is never
// checked or evaluated as it is declared.
//
// No other index expression of a checked program is unread. One would be
// read by the interpreter's own rule where the checker had a scope, which
// is how an element of a parameter was a variant of a type.
func TestEveryIndexOfACheckedProgramIsRead(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	audit := &indexAudit{read: map[string]int{}, unread: map[string]int{}}
	programs, refused := 0, 0
	check := func(comp Compilation, path string) bool {
		model, err := comp.Check().Get()
		if err != nil {
			return false
		}
		auditIndexes(model.Tree.Root, path, audit)
		return true
	}
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		if check(comp, c.Path) {
			programs++
		} else {
			refused++
		}
	}
	source, packages := libraryMarkLibrarySource()
	if !check(New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": source}).WithImportsBeforeUse(), "the library") {
		t.Errorf("the program that imports the %d packages of the library is not accepted", packages)
	}
	for _, stray := range audit.stray {
		t.Errorf("%s: the checker did not read this index expression, and it is no callee and no target of a store: the interpreter reads it by its syntax (evaluator/index_reading.go)", stray)
	}
	for _, reading := range []string{"element", "field"} {
		if audit.read[reading] == 0 {
			t.Errorf("the corpus and the library hold no index expression the checker read as %s: %v", reading, audit.read)
		}
	}
	for _, where := range []string{"the callee of a call", "the target of a store", "the member of a library before the brackets of a callee"} {
		if audit.unread[where] == 0 {
			t.Errorf("the corpus and the library hold no index expression without a reading that is %s: the place is no longer shown", where)
		}
	}
	t.Logf("%d programs of the corpus (%d not accepted) and the library: index expressions by the checker's reading %v; without a reading, by place %v",
		programs, refused, audit.read, audit.unread)
}

// A pass that writes an index expression after the checker ran writes
// one without a reading, and the interpreter reads it by its syntax: the
// host form of a kernel (docs/spec/56-kernels.md section 2a), which the
// interpreter writes where it evaluates the kernel. A local that lives
// across a barrier is an array of the rewrite's own indexed by the lane
// counter and so is the temporary of a shuffle, each a name before a
// bracket with a name in the brackets; and `lane(G)` in the brackets of an
// array the kernel declares is rewritten to the counter's name in a copy
// of the program's own expression, which keeps the checker's reading.
// Under a type of the program named like the array the interpreter read a
// variant of the type in all three.
//
// The first two arrays were spelled `oak_priv_<name>` and `oak_sh<n>`
// then, which a type of the program can be, and the table's kernels of
// those kinds declare one. The names the host form adds have a spelling
// no declaration can carry since (ast.CompilerBinder, library request
// D83), so a type can no longer be named like either: those two kernels
// are programs with a type that meets nothing, and what is held of them
// is that the host form's own index is still one without a reading. The
// third array is the kernel's own, and a type of its name still stands
// beside it.
func TestTheHostFormOfAKernelWritesIndexesNoCheckerRead(t *testing.T) {
	want := map[string]struct {
		array   string
		reading ast.IndexReading
	}{
		"private": {ast.CompilerBinder(ast.BinderOfTheHostForm, "priv_v"), ast.IndexUnread},
		"shuffle": {ast.CompilerBinder(ast.BinderOfTheHostForm, "sh1"), ast.IndexUnread},
		"lane":    {"tile", ast.IndexElement},
	}
	seen := 0
	for _, program := range indexreading.Programs() {
		if program.Place != indexreading.Kernel {
			continue
		}
		seen++
		expected, known := want[program.Kind]
		if !known {
			t.Errorf("%s: no index is stated for the kernel of the kind %s", program.ID, program.Kind)
			continue
		}
		model, err := New().WithSource(program.Target(false), program.Main(false)).Check().Get()
		if err != nil {
			t.Errorf("%s is not accepted: %v", program.ID, err)
			continue
		}
		found := map[ast.IndexReading]int{}
		for _, stmt := range model.Tree.Root.Statements {
			kernel, isFunction := stmt.(*ast.FunctionStatement)
			if !isFunction || !kernel.Kernel {
				continue
			}
			host, err := hostform.Rewrite(kernel)
			if err != nil || host == kernel {
				t.Errorf("%s: the kernel %s has no host form: %v", program.ID, kernel.Name.Value, err)
				continue
			}
			targets := map[*ast.IndexExpression]bool{}
			walkSyntax(reflect.ValueOf(host), func(node any) bool {
				if store, isStore := node.(*ast.IndexAssignmentStatement); isStore {
					targets[store.Target] = true
				}
				return true
			})
			walkSyntax(reflect.ValueOf(host), func(node any) bool {
				ie, isIndex := node.(*ast.IndexExpression)
				if !isIndex || ie.TypeForm != ast.IndexValue || ie.Dot || targets[ie] {
					return true
				}
				array, named := ie.Left.(*ast.Identifier)
				index, byName := ie.Index.(*ast.Identifier)
				if named && byName && array.Value == expected.array && index.Value == hostform.LaneVar {
					found[ie.Read]++
				}
				return true
			})
		}
		if found[expected.reading] == 0 || len(found) != 1 {
			t.Errorf("%s: the host form reads %s[%s] with the readings %v, want every one %s",
				program.ID, expected.array, hostform.LaneVar, found, indexReadingNames[expected.reading])
		}
	}
	if seen != len(want) {
		t.Errorf("the table has %d kernels, and %d are stated here", seen, len(want))
	}
}
