package compiler

import (
	"crypto/sha256"
	"fmt"
	"reflect"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/bodytemplates"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/regressions"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/typechecker"
)

// A template is never checked or emitted as it is declared, and each
// instance is a function of its own (docs/spec/20-types.md section 11.2). A
// template of the package is gone from the checked program. One declared
// inside a body stays in the body beside its instances, and every stage
// that walks the body meets it. The tests here hold the stages after the
// type checker to reading nothing of it: they are handed the same program
// twice, as it is checked and with every template of a body emptied of its
// parameters, its result and its body once the checker is done, and they
// must give the same thing for both.

// emptyTemplate is the syntax an emptied template takes its result type
// and its body from.
const emptyTemplate = "f: (): () {\n  g[T]: (): () {\n  }\n}\n"

// templatesOfBodiesIn returns the templates declared inside the bodies of
// a program, outermost first. What an outer one declares is not listed:
// it goes with the outer one.
func templatesOfBodiesIn(program *ast.Program) []*ast.FunctionStatement {
	var found []*ast.FunctionStatement
	for _, statement := range program.Statements {
		fn, isFunction := statement.(*ast.FunctionStatement)
		var root any = statement
		if isFunction {
			if fn.Body == nil {
				continue
			}
			// A template of the package is read where no checker has
			// replaced it by its instances; what it declares goes with it.
			if typechecker.DeclaresTemplate(fn) {
				continue
			}
			root = fn.Body
		}
		walkSyntax(reflect.ValueOf(root), func(node any) bool {
			if template, declared := node.(*ast.FunctionStatement); declared && typechecker.DeclaresTemplate(template) {
				found = append(found, template)
				return false
			}
			return true
		})
	}
	return found
}

// emptyTemplatesOfBodies takes out of every template declared in a body
// what a stage could read of it: its parameters, its result and its body.
// A function that is a template by an extensible-record parameter keeps
// that parameter, which is what makes it one. It returns how many it
// emptied.
func emptyTemplatesOfBodies(t testing.TB, program *ast.Program) int {
	t.Helper()
	tree, err := New().WithSource("empty.oak", emptyTemplate).Parse().Get()
	if err != nil {
		t.Fatalf("the empty template does not parse: %v", err)
	}
	empties := templatesOfBodiesIn(tree.Root)
	if len(empties) != 1 {
		t.Fatalf("the empty template holds %d templates", len(empties))
	}
	templates := templatesOfBodiesIn(program)
	for _, template := range templates {
		empty := cloneSyntax(reflect.ValueOf(empties[0])).Interface().(*ast.FunctionStatement)
		var kept []*ast.FunctionParameter
		for _, parameter := range template.Parameters {
			if record, isRecord := parameter.Type.(*ast.RecordLiteral); isRecord && record.Extension != nil {
				kept = append(kept, parameter)
			}
		}
		template.Parameters = kept
		template.ReturnType = empty.ReturnType
		template.Body = empty.Body
	}
	return len(templates)
}

// afterTheChecker is what the stages after the type checker give for one
// program: what a check that generates no code reports, as `oak vet` asks
// for it; the emitted C; the source-level optimizations made; and, where
// the native lane is asked for, the C and the object it emits.
type afterTheChecker struct {
	check, c, optimizations, native string
	// templates is the number of templates of bodies in the checked
	// program, and -1 where the checker refused it.
	templates int
}

// stagesAfterTheChecker runs the stages on comp. emptied says the
// templates of bodies are emptied once the checker has accepted the
// program, and native that the native lane is run as well, as `oak build
// --native` runs it for an executable.
func stagesAfterTheChecker(t testing.TB, comp Compilation, emptied, native bool) afterTheChecker {
	t.Helper()
	out := afterTheChecker{templates: -1}
	comp.typedObserver = func(program *ast.Program, _ *typechecker.TypeChecker) {
		out.templates = len(templatesOfBodiesIn(program))
		if emptied {
			emptyTemplatesOfBodies(t, program)
		}
	}
	render := func(model *SemanticModel, err error) string {
		if err != nil {
			return "refused: " + err.Error()
		}
		var lines []string
		for _, d := range model.Diagnostics {
			lines = append(lines, d.PlainText())
		}
		return "accepted\n" + strings.Join(lines, "\n")
	}
	out.check = render(comp.WithCodegenChecks().Check().Get())
	if c, err := comp.EmitC().Get(); err != nil {
		out.c = "refused: " + err.Error()
	} else {
		out.c = c
	}
	if report, err := comp.Optimizations().Get(); err != nil {
		out.optimizations = "refused: " + err.Error()
	} else {
		var remarks []string
		for _, remark := range report.Remarks {
			remarks = append(remarks, fmt.Sprintf("%v", remark))
		}
		sort.Strings(remarks)
		out.optimizations = strings.Join(remarks, "\n")
	}
	if native {
		if emitted, err := comp.WithNativeBodies().WithNativeAsm().WithEntryReachable().EmitNative(HostObjectFormat()).Get(); err != nil {
			out.native = "refused: " + err.Error()
		} else {
			out.native = fmt.Sprintf("%s\nobject: %d bytes, %x", emitted.C, len(emitted.Object), sha256.Sum256(emitted.Object))
		}
	}
	return out
}

// firstDifference is the first line two texts differ at.
func firstDifference(a, b string) string {
	left, right := strings.Split(a, "\n"), strings.Split(b, "\n")
	for i := 0; i < len(left) || i < len(right); i++ {
		var l, r string
		if i < len(left) {
			l = left[i]
		}
		if i < len(right) {
			r = right[i]
		}
		if l != r {
			return fmt.Sprintf("line %d:\n  as declared: %s\n  emptied:     %s", i+1, l, r)
		}
	}
	return "nothing"
}

// readsOfTemplates compares the stages on a program as it is declared and
// with its templates of bodies emptied, and returns one line for each
// thing that differs, and the number of templates of bodies.
func readsOfTemplates(t testing.TB, comp Compilation, native bool) (templates int, reads []string) {
	t.Helper()
	declared := stagesAfterTheChecker(t, comp, false, native)
	if declared.templates <= 0 {
		return declared.templates, nil
	}
	emptied := stagesAfterTheChecker(t, comp, true, native)
	if declared.check != emptied.check {
		reads = append(reads, "the check differs at "+firstDifference(declared.check, emptied.check))
	}
	if declared.c != emptied.c {
		reads = append(reads, "the emitted C differs at "+firstDifference(declared.c, emptied.c))
	}
	if declared.optimizations != emptied.optimizations {
		reads = append(reads, "the optimizations differ at "+firstDifference(declared.optimizations, emptied.optimizations))
	}
	if declared.native != emptied.native {
		reads = append(reads, nativeLaneDiffers+firstDifference(declared.native, emptied.native))
	}
	return declared.templates, reads
}

const nativeLaneDiffers = "the native lane differs at "

// nativeReachesThroughATemplate are the things whose template names a
// function of the package that nothing else reaches. The native lane
// lowers the bodies its entry point reaches, and its call graph draws an
// edge for every identifier that names a function, the ones in the
// declaration of a template among them (nativegen/callgraph.go,
// BuildCallGraph: "sound over the program as written"). So a function
// that only a template nothing instantiates calls or names is lowered,
// verified and given a symbol, where the program without the declaration
// leaves it to the C backend as an inline helper. No value moves. The
// graph is the native lane's and is not changed here; the record leaves
// when the graph leaves a template out.
var nativeReachesThroughATemplate = map[string]string{
	"try":            "half is called by the template alone",
	"defer":          "bump is called by the template alone",
	"effect-row":     "loud is named by the template alone",
	"function-value": "step is named by the template alone",
}

// nativeAssignsThroughATemplate are the things whose template stores to
// an array of the package that nothing else assigns, in a program where
// a body the native lane lowers reads the array. The lane keeps an array
// of the package that the program never assigns as a constant table of
// its own object, and it asks the program as written whether one is
// assigned, the declaration of a template among the rest (nativegen).
// So with the store in a template that nothing instantiates the array is
// the C backend's variable, which the lowered body addresses, and with
// the template emptied it is a table of the object. The code of the body
// is the same in both, and no value moves. The question is the native
// lane's and is not changed here; the record leaves when the lane asks
// it of what a lane lowers.
//
// The record came with the rule that a helper which declares a function
// keeps its call (inlinableBodyWithScalarLocals). Until then `f` was
// copied into `main` with its template, a body that holds a function
// statement is left to the C backend, and the lane lowered no body that
// reads the array.
var nativeAssignsThroughATemplate = map[string]string{
	"global-array-store": "table is assigned by the template alone, and main reads it",
}

// TestNoStageAfterTheCheckerReadsATemplateOfABody holds it for the
// generated programs: a template that holds each thing a stage looks for,
// in every place a body can declare one, never instantiated, instantiated
// once, twice at two types, and from another template
// (internal/bodytemplates).
func TestNoStageAfterTheCheckerReadsATemplateOfABody(t *testing.T) {
	compared := 0
	for _, program := range bodytemplates.Programs() {
		if program.Control == program.Name || program.State == bodytemplates.StateAbsent {
			continue
		}
		comp := New().WithSource(program.Name+".oak", program.Source)
		// The native lane verifies what it lowers: it is run for the
		// template as a statement of the body that uses it.
		native := runtime.GOARCH == "arm64" && program.Place == bodytemplates.PlaceBody
		templates, reads := readsOfTemplates(t, comp, native)
		if templates < 0 {
			// The checker refuses the program, as it refuses its control:
			// TestATemplateOfABodyIsReadAsThePackages holds the two alike.
			continue
		}
		if templates == 0 {
			t.Errorf("%s: no template of a body in the checked program", program.Name)
			continue
		}
		compared++
		_, reaches := nativeReachesThroughATemplate[program.Thing]
		if _, assigns := nativeAssignsThroughATemplate[program.Thing]; assigns {
			reaches = true
		}
		reaches = reaches && native && program.Instances == 0
		reached := false
		for _, read := range reads {
			if reaches && strings.HasPrefix(read, nativeLaneDiffers) {
				reached = true
				continue
			}
			t.Errorf("%s: %s", program.Name, read)
		}
		if reaches && !reached {
			t.Errorf("%s: the native lane gives the program what it gives it with the template emptied; the record of %q is to go", program.Name, program.Thing)
		}
	}
	if compared < 300 {
		t.Errorf("%d programs compared: the test shows little", compared)
	}
	t.Logf("%d programs with a template of a body: the stages after the checker give each what they give it with the template emptied", compared)
}

// TestNoStageAfterTheCheckerReadsATemplateOfTheCorpus holds it for every
// case of the regression corpus that the front end accepts, and for the
// program that imports the whole standard library.
func TestNoStageAfterTheCheckerReadsATemplateOfTheCorpus(t *testing.T) {
	cases, err := regressions.LoadCases(libraryMarkCorpus)
	if err != nil {
		t.Fatal(err)
	}
	type program struct {
		name string
		comp Compilation
	}
	library, packages := libraryMarkLibrarySource()
	programs := []program{{
		name: fmt.Sprintf("the standard library (%d packages)", packages),
		comp: New().WithSessionSources(t.TempDir(), map[string]string{"main.oak": library}).WithImportsBeforeUse(),
	}}
	for _, c := range cases {
		if !c.Frontend.Accept {
			continue
		}
		comp, err := libraryMarkCompilation(c.Path)
		if err != nil {
			t.Fatal(err)
		}
		programs = append(programs, program{name: c.Name, comp: comp})
	}
	with, templates := 0, 0
	for _, p := range programs {
		found, reads := readsOfTemplates(t, p.comp, false)
		if found <= 0 {
			continue
		}
		with++
		templates += found
		for _, read := range reads {
			t.Errorf("%s: %s", p.name, read)
		}
	}
	if with == 0 {
		t.Errorf("no program of %d has a template of a body: the test shows nothing", len(programs))
	}
	t.Logf("%d programs, %d of them with %d templates of bodies: the stages after the checker give each what they give it with the templates emptied", len(programs), with, templates)
}

// outcomeOfATemplateProgram is what the commands make of one program, as
// far as one process can say it: what a check held to the code generator
// reports, as `oak vet` asks for it; whether C is emitted; the value the
// interpreter gives main, which is the one `oak prove` and a session
// compute with; and whether the program is a core WebAssembly module and
// has a Lean extraction, two emitters that take a subset of the language.
type outcomeOfATemplateProgram struct {
	check, emitted, interpreted, wasm, lean string
}

// reasonOf is the last part of an error of an emitter, which names what
// is outside its subset and not the function it met it in: an instance of
// a body's template and one of the package's have different names.
func reasonOf(err error) string {
	line, _, _ := strings.Cut(err.Error(), "\n")
	if at := strings.LastIndex(line, ": "); at >= 0 {
		line = line[at+2:]
	}
	return "refused: " + line
}

// codesOf reduces a refusal to its phase and its codes, and any other
// error to its first line. counted adds, to each code, the number of
// diagnostics that carry it.
func codesOf(err error, counted bool) string {
	refusal, coded := err.(*DiagnosticError)
	if !coded {
		line, _, _ := strings.Cut(err.Error(), "\n")
		return "refused: " + line
	}
	return "refused in " + refusal.Phase + ": " + codesIn(refusal.Diagnostics, counted)
}

func codesIn(diagnostics []*diagnostic.Diagnostic, counted bool) string {
	counts := map[string]int{}
	for _, d := range diagnostics {
		counts[d.Code]++
	}
	var codes []string
	for code, n := range counts {
		if counted && n > 1 {
			code = fmt.Sprintf("%s x%d", code, n)
		}
		codes = append(codes, code)
	}
	sort.Strings(codes)
	return strings.Join(codes, " ")
}

func templateProgramOutcome(program bodytemplates.Program) outcomeOfATemplateProgram {
	comp := func() Compilation { return New().WithSource(program.Name+".oak", program.Source) }
	var out outcomeOfATemplateProgram
	// The check says each thing once for each function it is about, so
	// the number of its diagnostics is part of what it says: a template
	// that was read was reported beside its instances.
	if model, err := comp().WithCodegenChecks().Check().Get(); err != nil {
		out.check = codesOf(err, true)
	} else {
		out.check = strings.TrimSpace("accepted " + codesIn(model.Diagnostics, true))
	}
	// A build expands helpers into their callers first, and a diagnostic
	// about a helper is made once for each copy: the codes are compared,
	// and not how many there are.
	if _, err := comp().EmitC().Get(); err != nil {
		out.emitted = codesOf(err, false)
	} else {
		out.emitted = "emits C"
	}
	// Where nothing instantiates the template, the module is that of the
	// program without the declaration, byte for byte; with instances,
	// their names differ.
	if module, err := comp().EmitWasm().Get(); err != nil {
		out.wasm = reasonOf(err)
	} else if program.Instances == 0 {
		out.wasm = fmt.Sprintf("a module of %d bytes, %x", len(module.Bytes), sha256.Sum256(module.Bytes))
	} else {
		out.wasm = "a module"
	}
	// The extraction writes a block of one expression as that expression
	// and any other as a do-block, and the declaration is a statement of
	// its block: the two texts are of one function and are not compared.
	if _, err := comp().EmitLean("Oak.Template").Get(); err != nil {
		out.lean = reasonOf(err)
	} else {
		out.lean = "an extraction"
	}
	model, err := comp().Check().Get()
	if err != nil {
		out.interpreted = codesOf(err, true)
		return out
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	result := evaluator.Eval(model.Tree.Root, env)
	if _, failed := result.(*object.Error); !failed {
		result = evaluator.Eval(parser.New(layout.New(scanner.New("main()"))).ParseProgram(), env)
	}
	switch value := result.(type) {
	case *object.Error:
		out.interpreted = "the interpreter stops: " + value.Message
	case *object.Integer:
		out.interpreted = fmt.Sprintf("%d", value.Value)
	default:
		out.interpreted = "main gives " + result.Inspect()
	}
	return out
}

// differsFrom lists what an outcome differs in from its oracle's. subsets
// says the two emitters that take a subset of the language are compared.
func (o outcomeOfATemplateProgram) differsFrom(oracle outcomeOfATemplateProgram, subsets bool) []string {
	var differs []string
	if subsets && o.wasm != oracle.wasm {
		differs = append(differs, fmt.Sprintf("the WebAssembly emitter: %s, not %s", o.wasm, oracle.wasm))
	}
	if subsets && o.lean != oracle.lean {
		differs = append(differs, fmt.Sprintf("the Lean extraction: %s, not %s", o.lean, oracle.lean))
	}
	if o.check != oracle.check {
		differs = append(differs, fmt.Sprintf("the check: %s, not %s", o.check, oracle.check))
	}
	if o.emitted != oracle.emitted {
		differs = append(differs, fmt.Sprintf("the emitter: %s, not %s", o.emitted, oracle.emitted))
	}
	if o.interpreted != oracle.interpreted {
		differs = append(differs, fmt.Sprintf("the interpreter: %s, not %s", o.interpreted, oracle.interpreted))
	}
	return differs
}

// TestATemplateOfABodyIsReadAsThePackages holds every generated program
// that declares its template inside a body to its oracles
// (internal/bodytemplates): the same template at package level, in a
// function of the same shape; the program without the declaration, where
// nothing instantiates the template; and the function written at the
// type in the template's place, where the instance is a function of the
// body. A program that builds gives 42 in the interpreter.
func TestATemplateOfABodyIsReadAsThePackages(t *testing.T) {
	programs := bodytemplates.Programs()
	outcomes := make(map[string]outcomeOfATemplateProgram, len(programs))
	byName := make(map[string]bodytemplates.Program, len(programs))
	for _, program := range programs {
		byName[program.Name] = program
		outcomes[program.Name] = templateProgramOutcome(program)
	}
	held, differ := 0, 0
	for _, program := range programs {
		out := outcomes[program.Name]
		if out.emitted == "emits C" && out.interpreted != fmt.Sprint(program.Value) && !strings.HasPrefix(out.interpreted, "the interpreter stops") {
			t.Errorf("%s: the interpreter gives %s for a program that builds; it states %d", program.Name, out.interpreted, program.Value)
		}
		for _, oracle := range []struct{ what, name string }{
			{"the template at package level", program.Control},
			{"the program without the declaration", program.Absent},
			{"the function written at the type", program.Written},
		} {
			if oracle.name == "" || oracle.name == program.Name {
				continue
			}
			held++
			// A function declared in a body is outside the subset of the
			// WebAssembly emitter and of the Lean extraction. The body
			// whose template reads it declares one, and so does not its
			// control, which declares that function at package level: the
			// two emitters are held to the program without the declaration
			// and to the function written at the type.
			subsets := !(program.Place == bodytemplates.PlaceBound && oracle.name == program.Control)
			differs := out.differsFrom(outcomes[oracle.name], subsets)
			known, expected := knownTemplateDifferences[program.Name+" / "+oracle.name]
			switch {
			case len(differs) == 0 && expected:
				t.Errorf("%s agrees with %s (%s); the difference recorded for it is gone: %s", program.Name, oracle.name, oracle.what, known)
			case len(differs) != 0 && !expected:
				differ++
				t.Errorf("%s differs from %s (%s):\n  %s", program.Name, oracle.name, oracle.what, strings.Join(differs, "\n  "))
			}
		}
	}
	if held < 500 {
		t.Errorf("%d comparisons: the test shows little", held)
	}
	t.Logf("%d programs, %d comparisons with an oracle, %d recorded differences", len(programs), held, len(knownTemplateDifferences))
}

// knownTemplateDifferences are the programs that do not agree with an
// oracle, each with the reason. None of them is a stage reading the
// declaration of a template that nothing instantiates.
var knownTemplateDifferences = map[string]string{
	// An instance of a template that reads its body is a function declared
	// in that body (docs/spec/20-types.md section 11.2), and is held to
	// what a function declared in a body is held to. Each agrees with the
	// function written at the type in its place.
	"effect.bound.once / effect.package-reads.once": "a call of a function declared in a body is a call the effect analysis cannot follow (OAK-E0103), beside the effect the instance performs",
	"tail.bound.once / tail.package-reads.once":     "a function declared in a body that calls itself is not lowered to a loop, in tail position either (OAK-D0101)",

	// Two of the things a specialization does not carry, which the
	// function written at the type is not refused for
	// (docs/spec/20-types.md section 11.2, OAK-T1007).
	"inner-function.bound.once / inner-function.written.once": "a generic function does not hold a function declared in its body yet (OAK-T1007)",
	"inner-type.bound.once / inner-type.written.once":         "a generic function does not hold a type declared in its body yet (OAK-T1007); the function written at the type is refused for the compiled lanes alone (OAK-C0303)",

	// A generic function of the package with an unsafe block is fixed at
	// its first instantiation (docs/spec/25-type-inference.md section 7),
	// and one of a body is instantiated at every type it is called at.
	// Which of the two holds is not settled here: every lane runs the
	// program of the body, so it keeps running.
	"unsafe.body.twice / unsafe.package.twice":         "a generic function of the package that holds an unsafe block is not instantiated at a second type (OAK-T0000), and one of a body is",
	"assumption.body.twice / assumption.package.twice": "a generic function of the package that holds an unsafe block is not instantiated at a second type (OAK-T0000), and one of a body is",

	// The capture rule reads a template where it is declared, whether or
	// not anything instantiates it (docs/spec/20-types.md section 11.2,
	// docs/spec/60-effects-allocation.md section 11): what a template in
	// the body of a function literal reads of the package's bindings is a
	// capture of the literal, on every lane.
	"global-array-store.literal.never / global-array-store.package-literal.never": "a function literal captures the binding of the package that a template in its body stores to (OAK-T0401)",
	"global-array-store.literal.never / global-array-store.literal.absent":        "a function literal captures the binding of the package that a template in its body stores to (OAK-T0401)",
	"global-array-store.literal.once / global-array-store.package-literal.once":   "a function literal captures the binding of the package that a template in its body stores to (OAK-T0401)",

	// A generic function with a constraint is checked against its contract
	// where it is declared (docs/spec/20-types.md section 11.2), at
	// package level as in a body: the declaration is read by rule, and the
	// two agree.
	"constraint.body.via-never / constraint.body.absent": "a constrained generic function is checked where it is declared, and its call of another with its own parameter is refused there (OAK-T0104), as at package level",
}

// A function whose only call of itself is a tail call is lowered to a loop
// (docs/spec/85-discipline.md section 2), and a generic function that its
// body declares and nothing instantiates is no part of it. The analysis
// counted the call of `spin` in the declaration of `unused` among `spin`'s
// calls of itself: `spin` was then no loop for the analysis, which
// recorded the cycle (OAK-D0102), and none for the C backend, which left
// the calls, so a deep recursion ended a build at --opt 0 on a signal.
func TestATemplateNothingInstantiatesLeavesTheLoopOfTheFunctionAroundIt(t *testing.T) {
	const source = `spin: (n: u32, acc: u32): u32 {
  unused[T]: (v: T): u32 = spin(u32(0), u32(0))
  n == u32(0) ? acc | spin(n - u32(1), acc + u32(1))
}

main: (): i32 = i32_bits_u32(spin(u32(40), u32(2)))
`
	comp := func() Compilation { return New().WithSource("spin.oak", source) }
	model, err := comp().WithCodegenChecks().Check().Get()
	if err != nil {
		t.Fatalf("the check: %v", err)
	}
	for _, d := range model.Diagnostics {
		t.Errorf("the check records %s", d.PlainText())
	}
	c, err := comp().EmitC().Get()
	if err != nil {
		t.Fatalf("the build: %v", err)
	}
	_, definition, found := strings.Cut(c, "u32 oak_spin( u32 n, u32 acc ) {")
	if !found {
		t.Fatalf("the emitted C does not define spin:\n%s", c)
	}
	definition, _, _ = strings.Cut(definition, "\n}\n")
	if !strings.Contains(definition, "while (1)") || strings.Contains(definition, "oak_spin(") {
		t.Errorf("spin is not a loop in the emitted C:\n%s", definition)
	}
	checkOnEveryLane(t, "spin", comp, 42, false)
}

// A function declared inside a body is a function of its own, generic or
// not (docs/spec/10-syntax.md section 3), and `x: T = try e` in the tail
// block of its body leaves it with the error (section 2d). The lowering of
// `try` visited the functions of the package and the function literals, so
// a try in a function declared in a body was refused (OAK-M0401) as one
// that does not return from the function. `step` and the two instances of
// `keep` each propagate the error of `half`, which an odd number makes:
// `f` gives its argument for an even one and the argument and 100 for an
// odd one.
func TestATryInAFunctionOfABodyLeavesThatFunction(t *testing.T) {
	const source = `Result[A, E]: type = | Ok: A | Err: E

half: (n: u32): Result[u32, u32] = n % u32(2) == u32(0) ? .Ok(n / u32(2)) | .Err(n)

f: (x: u32): u32 {
  step: (n: u32, v: u32): Result[u32, u32] {
    q: u32 = try half(n)
    .Ok(v + q - q)
  }
  keep[T]: (v: T, n: u32): Result[T, u32] {
    q: u32 = try half(n)
    .Ok(v)
  }
  plain: u32 = step(x, x) ? | .Ok(got) => got | .Err(lost) => lost + u32(100)
  small: u8 = u8(7)
  kept: u8 = keep(small, x) ? | .Ok(got) => got | .Err(lost) => u8(9)
  wide: u32 = keep(x, x) ? | .Ok(got) => got - x | .Err(lost) => u32(2)
  plain + u32(kept) + wide - u32(7)
}

main: (): i32 = i32_bits_u32(MAIN)
`
	for _, test := range []struct {
		name, main string
		want       int64
	}{
		{"every try yields its payload", "f(u32(42))", 42},
		{"every try leaves its function with the error", "f(u32(7)) - u32(69)", 42},
	} {
		t.Run(test.name, func(t *testing.T) {
			comp := func() Compilation {
				return New().WithSource("try.oak", strings.Replace(source, "MAIN", test.main, 1))
			}
			checkOnEveryLane(t, "try_"+strings.ReplaceAll(test.name, " ", "_"), comp, test.want, false)
		})
	}
	// A try that does not return from the function it stands in is still
	// one the lowering has no meaning for, in a function of a body as in
	// one of the package.
	const loop = `Result[A, E]: type = | Ok: A | Err: E

half: (n: u32): Result[u32, u32] = n % u32(2) == u32(0) ? .Ok(n / u32(2)) | .Err(n)

f: (x: u32): u32 {
  step: (n: u32): u32 {
    q: u32 = try half(n)
    q
  }
  step(x)
}

main: (): i32 = i32_bits_u32(f(u32(42)))
`
	if _, err := New().WithSource("try_loop.oak", loop).Check().Get(); err == nil || !strings.Contains(err.Error(), CodeTryShape) {
		t.Errorf("a try in a function of a body that returns no Result: want %s, got %v", CodeTryShape, err)
	}
}

// TestTheInstancesOfABodysTemplateGiveItsValueOnEveryLane builds, for each
// thing a template's declaration can hold, the program that declares the
// template as a statement of the body that uses it and instantiates it at
// two types, or once where the thing has one instance: the interpreter,
// the C backend and the native backend each give 42.
func TestTheInstancesOfABodysTemplateGiveItsValueOnEveryLane(t *testing.T) {
	programs := map[string]bodytemplates.Program{}
	for _, program := range bodytemplates.Programs() {
		if program.Place == bodytemplates.PlaceBody {
			programs[program.Thing+"."+program.State] = program
		}
	}
	built := 0
	for _, thing := range bodytemplates.Things() {
		var program bodytemplates.Program
		for _, state := range []string{bodytemplates.StateTwice, bodytemplates.StateOnce, bodytemplates.StateNever} {
			candidate, generated := programs[thing+"."+state]
			if !generated {
				continue
			}
			if _, err := New().WithSource(candidate.Name+".oak", candidate.Source).EmitC().Get(); err == nil {
				program = candidate
				break
			}
		}
		if program.Name == "" {
			t.Errorf("%s: no program with the template in a body builds", thing)
			continue
		}
		built++
		t.Run(program.Name, func(t *testing.T) {
			t.Parallel()
			comp := func() Compilation { return New().WithSource(program.Name+".oak", program.Source) }
			// The interpreter has no foreign functions and no device
			// registers: such a program is built and run.
			compiledOnly := (thing == "extern" || thing == "assumption") && program.Instances != 0
			// assumption and effect-row instantiate AArch64-only
			// instructions (arm64 MMIO register construction and
			// arm64.dmb_ishld), so their C lane compiles for arm64 on a
			// host of another architecture and does not run it.
			tgt := target.Target{}
			if thing == "assumption" || thing == "effect-row" {
				tgt = target.Target{OS: target.OSLinux, Arch: target.ArchArm64}
			}
			checkOnEveryLaneForTarget(t, strings.NewReplacer(".", "_", "-", "_").Replace(program.Name), comp, int64(program.Value), compiledOnly, tgt)
		})
	}
	if built < 40 {
		t.Errorf("%d things built: the test shows little", built)
	}
}
