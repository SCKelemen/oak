package compiler

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/indexedsums"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/typechecker"
)

// An instance of an indexed sum type says which variants it has
// (docs/spec/30-adts-patterns.md section 9.1, docs/spec/90-backend.md
// section 5c). The checker decides it and every stage behind the checker
// reads the answer on the instance's declaration
// (ast.ADTVariant.Excluded). These tests hold the mark to the checker's
// own answers, on every path that hands a stage the declaration, for the
// instances of the generated programs (internal/indexedsums) and of the
// regression corpus.

// indexedCompilation is the compilation of one generated program.
func indexedCompilation(t *testing.T, program indexedsums.Program, main string) Compilation {
	t.Helper()
	if !program.Module {
		return New().WithSource("main.oak", main)
	}
	files := map[string]string{}
	for name, text := range program.Files {
		files[name] = text
	}
	files["main.oak"] = main
	return New().WithPackageDir(writeModule(t, files))
}

// TestIndexedSumProgramsGiveTheirValue runs every generated program on
// the interpreter and in a build of the C backend: a value of an indexed
// sum type in each position, under each way a match treats the variants
// the instance excludes, gives what the program states.
func TestIndexedSumProgramsGiveTheirValue(t *testing.T) {
	programs := indexedsums.Programs()
	for _, program := range programs {
		t.Run(program.Name, func(t *testing.T) {
			t.Parallel()
			want := int64(program.Value)
			if got := interpretCheckedCompilation(t, indexedCompilation(t, program, program.Source())); got != want {
				t.Errorf("interpreted %d, want %d\n%s", got, want, program.Source())
			}
			name := "indexed_" + strings.NewReplacer(".", "_", "-", "_").Replace(program.Name)
			if _, code, abnormal := buildAndRunFrom(t, name, indexedCompilation(t, program, program.Source())); abnormal || int64(code) != want {
				t.Errorf("built to exit=(%d, abnormal=%v), want %d\n%s", code, abnormal, want, program.Source())
			}
		})
	}
	if len(programs) != 99 {
		t.Errorf("%d programs, want 99", len(programs))
	}
}

// markedInstance is one instance of an indexed sum type as a stage is
// handed it.
type markedInstance struct {
	symbol      string
	spelled     string // as the source writes the instance
	declaration *ast.ADTType
}

// indexedTemplates names the sum types of a program whose constructors
// state a result.
func indexedTemplates(root *ast.Program) map[string]*ast.ADTType {
	templates := map[string]*ast.ADTType{}
	for _, statement := range root.Statements {
		declaration, isADT := statement.(*ast.ADTType)
		if !isADT || declaration.Name == nil || len(declaration.TypeParams) == 0 {
			continue
		}
		for _, variant := range declaration.Variants {
			if variant != nil && variant.Result != nil {
				templates[declaration.Name.Value] = declaration
				break
			}
		}
	}
	return templates
}

// markedInstances lists the instances of indexed sum types among the
// declarations a stage is handed for a checked program.
func markedInstances(t *testing.T, model *SemanticModel, handed []*ast.ADTType) []markedInstance {
	t.Helper()
	templates := indexedTemplates(model.Tree.Root)
	byName := map[string]*ast.ADTType{}
	for _, declaration := range handed {
		byName[declaration.Name.Value] = declaration
	}
	var instances []markedInstance
	for _, instantiation := range model.TypeChecker.ADTInstantiations() {
		template := templates[instantiation.ADT]
		if template == nil {
			continue
		}
		symbol := instantiation.MangledName()
		declaration := byName[symbol]
		if declaration == nil {
			t.Fatalf("no declaration was handed over for the instance %s", symbol)
		}
		if len(declaration.TypeParams) != 0 || len(declaration.Variants) != len(template.Variants) {
			t.Fatalf("%s: %d parameters and %d variants; an instance has none and its template's %d", symbol, len(declaration.TypeParams), len(declaration.Variants), len(template.Variants))
		}
		for i, variant := range declaration.Variants {
			if variant.Name.Value != template.Variants[i].Name.Value {
				t.Fatalf("%s: variant %d is %s, and the template's is %s: a variant keeps its place and so its tag", symbol, i, variant.Name.Value, template.Variants[i].Name.Value)
			}
			if (variant.Payload == nil) != (template.Variants[i].Payload == nil) {
				t.Fatalf("%s.%s: the instance and the template do not both have a payload", symbol, variant.Name.Value)
			}
			if variant.Result != nil {
				t.Fatalf("%s.%s: the declaration of an instance states a result, %s", symbol, variant.Name.Value, variant.Result)
			}
		}
		instances = append(instances, markedInstance{
			symbol:      symbol,
			spelled:     modules.DemangleText(model.TypeChecker.SourceSpellingOfName(symbol)),
			declaration: declaration,
		})
	}
	return instances
}

// excludedNames are the variants a declaration marks, in its order.
func excludedNames(declaration *ast.ADTType) []string {
	var names []string
	for _, variant := range declaration.Variants {
		if variant.Excluded {
			names = append(names, variant.Name.Value)
		}
	}
	return names
}

// checkersAnswers asks the checker, through the diagnostics a user reads,
// which variants the instance spelled typ has: a construction of each
// variant is accepted or refused (OAK-T0302), and an arm for each is
// reachable or reported impossible (OAK-T0203). It returns the variants
// the checker excludes, and fails when the two questions have two
// answers.
func checkersAnswers(t *testing.T, compile func(main string) Compilation, source, typ string, payloads []string, variants []string) []string {
	t.Helper()
	lines := strings.Count(source, "\n")
	if !strings.HasSuffix(source, "\n") {
		source += "\n"
		lines++
	}
	var makes, reads strings.Builder
	makeLine, readLine := map[int]string{}, map[int]string{}
	for i, variant := range variants {
		if payloads[i] == "" {
			fmt.Fprintf(&makes, "indexedprobemake%d: (): %s = .%s\n", i, typ, variant)
		} else {
			fmt.Fprintf(&makes, "indexedprobemake%d: (p: %s): %s = .%s(p)\n", i, payloads[i], typ, variant)
		}
		makeLine[lines+i] = variant
		pattern := "." + variant
		if payloads[i] != "" {
			pattern += "(_)"
		}
		fmt.Fprintf(&reads, "indexedproberead%d: (e: %s): i32 = e ?\n  | %s => 1\n  | _ => 0\n", i, typ, pattern)
		readLine[lines+3*i+1] = variant
	}

	refused := map[string]bool{}
	if _, err := compile(source + makes.String()).Check().Get(); err != nil {
		failure, isDiagnostics := err.(*DiagnosticError)
		if !isDiagnostics {
			t.Fatalf("%s: the constructions were not checked: %v", typ, err)
		}
		for _, d := range failure.Diagnostics {
			variant, onProbe := makeLine[int(d.Range.Start.Line)]
			if d.Code != typechecker.CodeGADTResultMismatch || !onProbe {
				t.Fatalf("%s: a construction is refused for another reason: %s", typ, d.PlainText())
			}
			refused[variant] = true
		}
	}

	impossible := map[string]bool{}
	var warnings []*diagnostic.Diagnostic
	model, err := compile(source + reads.String()).WithDiagnosticSink(func(d *diagnostic.Diagnostic) { warnings = append(warnings, d) }).Check().Get()
	if err != nil {
		t.Fatalf("%s: the matches were not checked: %v", typ, err)
	}
	for _, d := range append(warnings, model.Diagnostics...) {
		if variant, onProbe := readLine[int(d.Range.Start.Line)]; onProbe && d.Code == typechecker.CodeMatchImpossibleArm {
			impossible[variant] = true
		}
	}

	var excluded []string
	for _, variant := range variants {
		if refused[variant] != impossible[variant] {
			t.Errorf("%s.%s: the construction is refused: %v; the arm is impossible: %v", typ, variant, refused[variant], impossible[variant])
		}
		if refused[variant] {
			excluded = append(excluded, variant)
		}
	}
	return excluded
}

// holdMarksToTheChecker compares, for every instance of an indexed sum
// type a checked program has, the variants its declaration marks with the
// variants the checker excludes when asked in source.
func holdMarksToTheChecker(t *testing.T, compile func(main string) Compilation, source string, spelling func(markedInstance) string) int {
	t.Helper()
	model, err := compile(source).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	instances := markedInstances(t, model, ProofSpecializations(model.Tree.Root, model.TypeChecker))
	for _, instance := range instances {
		var variants, payloads []string
		for _, variant := range instance.declaration.Variants {
			variants = append(variants, variant.Name.Value)
			payload := ""
			if variant.Payload != nil {
				payload = modules.DemangleText(model.TypeChecker.SourceSpellingOfTypeExpression(variant.Payload))
				// A construction is checked against the payload the
				// variant's result gives, which is not always the one
				// the instance lays out (OAK-T0304).
				if checked, has := model.TypeChecker.VariantPayload(instance.symbol, variant.Name.Value); has {
					payload = modules.DemangleText(model.TypeChecker.SourceSpelling(checked))
				}
			}
			payloads = append(payloads, payload)
		}
		typ := instance.spelled
		if spelling != nil {
			typ = spelling(instance)
		}
		marked := excludedNames(instance.declaration)
		answered := checkersAnswers(t, compile, source, typ, payloads, variants)
		if !reflect.DeepEqual(marked, answered) {
			t.Errorf("%s: the declaration marks %v as excluded, and the checker refuses the construction and the arm of %v", typ, marked, answered)
		}
	}
	return len(instances)
}

// TestInstanceMarksAreTheCheckersAnswers: for every instance of an
// indexed sum type in the generated programs, the variants the instance's
// declaration says it has are those a construction is accepted for and an
// arm is reachable for, and they are the variants the program's generator
// states from the specification's rule.
func TestInstanceMarksAreTheCheckersAnswers(t *testing.T) {
	for _, program := range indexedsums.Programs() {
		t.Run(program.Name, func(t *testing.T) {
			t.Parallel()
			compile := func(main string) Compilation { return indexedCompilation(t, program, main) }
			stated := program.Instances[0]
			count := holdMarksToTheChecker(t, compile, program.Source(), func(instance markedInstance) string {
				// A member of a module block is spelled as the root
				// package writes it.
				if strings.HasSuffix(stated.Type, instance.spelled[strings.LastIndex(instance.spelled, ".")+1:]) {
					return stated.Type
				}
				return instance.spelled
			})
			if count == 0 {
				t.Fatalf("the program has no instance of an indexed sum type")
			}

			// The generator's own reading of section 9.
			model, err := compile(program.Source()).Check().Get()
			if err != nil {
				t.Fatalf("check failed: %v", err)
			}
			found := false
			for _, instance := range markedInstances(t, model, ProofSpecializations(model.Tree.Root, model.TypeChecker)) {
				if !strings.HasSuffix(stated.Type, instance.spelled[strings.LastIndex(instance.spelled, ".")+1:]) {
					continue
				}
				found = true
				var want []string
				for _, variant := range stated.Variants {
					if variant.Excluded {
						want = append(want, variant.Name)
					}
				}
				if got := excludedNames(instance.declaration); !reflect.DeepEqual(got, want) {
					t.Errorf("%s marks %v as excluded, and the program states %v", stated.Type, got, want)
				}
			}
			if !found {
				t.Errorf("the program names %s, and the checker recorded no such instance", stated.Type)
			}
		})
	}
}

var indexedConstructor = regexp.MustCompile(`(?m)^\s*\|?\s*[A-Z][A-Za-z0-9_]*(:\s*[^=\n]+?)?\s*=>\s*[A-Z][A-Za-z0-9_]*\[`)

// TestInstanceMarksOfTheCorpusAreTheCheckersAnswers does the same for
// every program of the regression suites that declares an indexed sum
// type and passes the check.
func TestInstanceMarksOfTheCorpusAreTheCheckersAnswers(t *testing.T) {
	root := filepath.Join("..", "regressions")
	var paths []string
	err := filepath.WalkDir(root, func(path string, entry os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() || !strings.HasSuffix(path, ".oak") {
			return nil
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if indexedConstructor.Match(text) {
			paths = append(paths, path)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	sort.Strings(paths)
	programs, instances := 0, 0
	for _, path := range paths {
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		source := string(text)
		compile := func(main string) Compilation { return New().WithSource(filepath.Base(path), main) }
		if _, err := compile(source).Check().Get(); err != nil {
			// A case the language refuses, or one that needs a package.
			continue
		}
		t.Run(strings.TrimPrefix(filepath.ToSlash(path), "../regressions/"), func(t *testing.T) {
			programs++
			instances += holdMarksToTheChecker(t, compile, source, nil)
		})
	}
	// Two programs of the differential declare one and pass the check
	// (a third is refused for a match that is not exhaustive), and 38
	// of the corpus's D54 cases do: the six whose storage has no value
	// are refused, and the four whose payload a compiled lane cannot
	// lay out are held here, where no code is generated.
	if programs < 40 || instances < 40 {
		t.Errorf("%d programs with %d instances of indexed sum types were held, of %d files that declare one", programs, instances, len(paths))
	}
}

const markedProgram = `Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

Opt[U]: type =
  | Some: U
  | None

pick: (b: Bool, n: i64): i64 = (b && true) ? n | 0

value: (o: Opt[Expr[i64]], f: Expr[Bool], b: Bool): i64 = o ?
  | .Some(e) => (e ?
    | .Int(n) => pick(b, n)
    | .Id(v) => v)
  | .None => (f ?
    | .Flag(p) => (p ? 1 | 2)
    | .Id(q) => 3)

main: (): i32 {
  o: Opt[Expr[i64]] = .Some(.Int(5))
  f: Expr[Bool] = .Flag(true)
  value(o, f, true) == 5 ? 42 | 1
}
`

// TestInstanceMarksReachEveryStage: each path that hands a stage the
// declaration of an instance hands it the marks, and the passes that copy
// a declaration keep them.
func TestInstanceMarksReachEveryStage(t *testing.T) {
	want := map[string][]string{"Expr_i64": {"Flag"}, "Expr_Bool": {"Int"}}
	check := func(t *testing.T, path string, declarations map[string]*ast.ADTType) {
		t.Helper()
		for symbol, excluded := range want {
			declaration := declarations[symbol]
			if declaration == nil {
				t.Errorf("%s: no declaration of %s", path, symbol)
				continue
			}
			if got := excludedNames(declaration); !reflect.DeepEqual(got, excluded) {
				t.Errorf("%s: %s marks %v as excluded, want %v", path, symbol, got, excluded)
			}
		}
		// An instance of a sum type that is not indexed marks nothing.
		if declaration := declarations["Opt_Expr_i64"]; declaration != nil && len(excludedNames(declaration)) != 0 {
			t.Errorf("%s: Opt_Expr_i64 marks %v", path, excludedNames(declaration))
		}
	}
	byName := func(declarations []*ast.ADTType) map[string]*ast.ADTType {
		named := map[string]*ast.ADTType{}
		for _, declaration := range declarations {
			named[declaration.Name.Value] = declaration
		}
		return named
	}
	comp := New().WithSource("main.oak", markedProgram)
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	tc := model.TypeChecker
	templates := map[string]*ast.ADTType{}
	for _, statement := range model.Tree.Root.Statements {
		if declaration, isADT := statement.(*ast.ADTType); isADT && len(declaration.TypeParams) > 0 {
			templates[declaration.Name.Value] = declaration
		}
	}

	// The theorem decider.
	check(t, "ProofSpecializations", byName(ProofSpecializations(model.Tree.Root, tc)))

	// The native lowering and its validator.
	adts := map[string]*ast.ADTType{}
	specializeInstantiations(tc, templates, map[string]*ast.RecordLiteral{}, adts)
	check(t, "specializeInstantiations", adts)

	// The layout model.
	layouts := newLayoutModel(model.Tree.Root, tc)
	check(t, "newLayoutModel", layouts.unions)

	// The checker that validates a rewritten program is handed the
	// declarations in a copy of the program, and a copy of a declaration
	// keeps its marks.
	candidate, ok := cloneSyntax(reflect.ValueOf(model.Tree.Root)).Interface().(*ast.Program)
	if !ok {
		t.Fatal("the program was not copied")
	}
	addPostSpecializationValidationTypes(candidate, tc)
	appended := map[string]*ast.ADTType{}
	for _, statement := range candidate.Statements {
		if declaration, isADT := statement.(*ast.ADTType); isADT {
			appended[declaration.Name.Value] = declaration
		}
	}
	check(t, "addPostSpecializationValidationTypes", appended)
	copied, ok := cloneSyntax(reflect.ValueOf(candidate)).Interface().(*ast.Program)
	if !ok {
		t.Fatal("the candidate was not copied")
	}
	again := map[string]*ast.ADTType{}
	for _, statement := range copied.Statements {
		if declaration, isADT := statement.(*ast.ADTType); isADT {
			if declaration == appended[declaration.Name.Value] {
				t.Fatalf("%s was not copied", declaration.Name.Value)
			}
			again[declaration.Name.Value] = declaration
		}
	}
	check(t, "cloneSyntax", again)

	// The lowered program holds the templates, as the checked one does:
	// the instances are handed over beside it, by the paths above.
	lowered, err := comp.Lower().Get()
	if err != nil {
		t.Fatalf("lowering failed: %v", err)
	}
	check(t, "ProofSpecializations of the lowered program", byName(ProofSpecializations(lowered.Root, lowered.Model.TypeChecker)))
}

// TestCanonicalRewriteKeepsAnIndexedInstance: a program with an instance
// of an indexed sum type and an identity the canonical rewrite removes
// builds. The checker that validates the rewritten program is handed the
// instances' declarations, and refused each for the result its template
// states (OAK-T0301); it also needs the marks, to accept again the
// matches that omit an excluded arm.
func TestCanonicalRewriteKeepsAnIndexedInstance(t *testing.T) {
	comp := New().WithSource("main.oak", markedProgram)
	comp.options.InlineHelpers = true
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("the check with the source optimizer failed: %v", err)
	}
	rewritten := false
	for _, remark := range model.Optimizations.Remarks {
		if remark.Transform == OptimizationCanonicalBool {
			rewritten = true
		}
	}
	if !rewritten {
		t.Fatalf("the canonical rewrite did not run, so nothing validated the instances: %+v", model.Optimizations.Remarks)
	}
	built := New().WithSource("main.oak", markedProgram)
	built.options.InlineHelpers = true
	if _, code, abnormal := buildAndRunFrom(t, "indexed_canonical", built); abnormal || code != 42 {
		t.Errorf("built to exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
}

// TestConstructorThatNoPositionTypesIsBuilt: a constructor whose result
// fixes every index is a value of that instance where no position types
// it (docs/spec/30-adts-patterns.md section 9.3), and every lane builds
// it. `oak vet` accepted each program, the interpreter ran it, and the C
// backend wrote the constructor of the declaration, which it never emits:
// the build stopped in the C compiler.
func TestConstructorThatNoPositionTypesIsBuilt(t *testing.T) {
	const declarations = `Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Unit       => Expr[Bool]

value: (e: Expr[i64]): i32 = e ?
  | .Int(n) => (n == 5 ? 42 | 7)
  | _ => 9

flag: (e: Expr[Bool]): i32 = e ?
  | .Flag(b) => (b ? 2 | 3)
  | _ => 9

keep[U]: (x: U): U = x
`
	cases := []struct{ name, body string }{
		{"an inferred binding", "main: (): i32 {\n  x := Expr.Int(5)\n  value(x)\n}\n"},
		{"the value a match inspects", "main: (): i32 = Expr.Int(5) ?\n  | .Int(n) => (n == 5 ? 42 | 7)\n  | _ => 9\n"},
		{"an expression evaluated for nothing", "main: (): i32 {\n  Expr.Int(9)\n  x: Expr[i64] = .Int(5)\n  value(x)\n}\n"},
		{"an inferred array", "main: (): i32 {\n  a := [Expr.Int(6), Expr.Int(5)]\n  value(a[1])\n}\n"},
		{"the arms of a conditional", "pick: (c: Bool): i32 {\n  x := c ? Expr.Int(5) | Expr.Int(6)\n  value(x)\n}\nmain: (): i32 = pick(true)\n"},
		{"the argument of a generic function", "main: (): i32 = value(keep(Expr.Int(5)))\n"},
		{"the shorthand", "main: (): i32 {\n  x := .Int(5)\n  value(x)\n}\n"},
		{"two instances", "main: (): i32 {\n  x := Expr.Int(5)\n  y := Expr.Flag(true)\n  value(x) - 2 + flag(y)\n}\n"},
		{"two instances by the shorthand", "main: (): i32 {\n  x := .Int(5)\n  y := .Flag(true)\n  value(x) - 2 + flag(y)\n}\n"},
		{"a constructor without a payload", "main: (): i32 {\n  x := Expr.Unit\n  flag(x) + 33\n}\n"},
		{"a constructor without a payload by the shorthand", "main: (): i32 {\n  x := .Unit\n  flag(x) + 33\n}\n"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			name := "positionless_" + strings.ReplaceAll(c.name, " ", "_")
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource("main.oak", declarations+"\n"+c.body) }, 42, false)
		})
	}
}

// TestIndexedRefusalsAreOneForVetAndABuild: the two refusals of this
// subject are made where the program is checked, so `oak vet` and every
// build say one thing. The zero value of an excluded first variant is the
// language's, for every command; the payload a compiled lane cannot lay
// out is the compiled lanes', and a check that generates no code keeps
// the program, which the interpreter runs with the checker's type.
func TestIndexedRefusalsAreOneForVetAndABuild(t *testing.T) {
	codes := func(err error) (string, []string) {
		failure, isDiagnostics := err.(*DiagnosticError)
		if !isDiagnostics {
			return "", nil
		}
		var found []string
		for _, d := range failure.Diagnostics {
			found = append(found, d.Code)
		}
		return failure.Phase, found
	}
	const zero = `Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

main: (): i32 {
  a: [2]Expr[Bool]
  a[0] ?
    | .Flag(b) => 2
    | .Id(v) => 3
}
`
	for _, lane := range []struct {
		name string
		run  func(Compilation) error
	}{
		{"Check", func(c Compilation) error { return c.Check().Err() }},
		{"vet", func(c Compilation) error { return c.WithCodegenChecks().Check().Err() }},
		{"Lower", func(c Compilation) error { return c.Lower().Err() }},
		{"EmitC", func(c Compilation) error { return c.EmitC().Err() }},
	} {
		phase, found := codes(lane.run(New().WithSource("main.oak", zero)))
		if phase != "typecheck" || !reflect.DeepEqual(found, []string{typechecker.CodeZeroExcludedVariant}) {
			t.Errorf("%s of the zero value: phase %q, codes %v; want typecheck and %s alone", lane.name, phase, found, typechecker.CodeZeroExcludedVariant)
		}
	}

	// A payload whose parameter the variant's result does not bind has no
	// type at an instance, and the compiled lanes have nothing to lay it
	// out with (docs/spec/90-backend.md section 5b). The program that
	// held this code before, a result that names a parameter at another
	// place, is laid out with the payload the checker types and built
	// (TestPayloadOfAnInstanceIsTheCheckersType).
	const payload = `Rel[A, B]: type =
  | Both: B  => Rel[A, B]
  | Twice: B => Rel[A, A]

tag: (r: Rel[i64, i64]): i32 = r ?
  | .Both(b) => 42
  | .Twice(t) => 2

main: (): i32 {
  r: Rel[i64, i64] = .Both(7)
  tag(r)
}
`
	for _, lane := range []struct {
		name string
		run  func(Compilation) error
	}{
		{"vet", func(c Compilation) error { return c.WithCodegenChecks().Check().Err() }},
		{"Lower", func(c Compilation) error { return c.Lower().Err() }},
		{"EmitC", func(c Compilation) error { return c.EmitC().Err() }},
	} {
		phase, found := codes(lane.run(New().WithSource("main.oak", payload)))
		if phase != "values" || !reflect.DeepEqual(found, []string{typechecker.CodeIndexedPayloadLayout}) {
			t.Errorf("%s of the payload: phase %q, codes %v; want values and %s alone", lane.name, phase, found, typechecker.CodeIndexedPayloadLayout)
		}
	}
	// A check that generates no code keeps the program, and the
	// interpreter runs it.
	if err := New().WithSource("main.oak", payload).Check().Err(); err != nil {
		t.Errorf("a check that generates no code refuses the program: %v", err)
	}
	if got := interpretCheckedCompilation(t, New().WithSource("main.oak", payload)); got != 42 {
		t.Errorf("the interpreter gave %d for the program a compiled lane is refused, want 42", got)
	}
}

// TestStaticBindingOfAnInstanceHasOneRefusal: a binding of the package is
// static storage. Without a value it holds its type's zero value, which
// an instance that excludes its first variant does not have (OAK-T0303,
// for every command), and with one it has an initializer that is no
// compile-time constant, a variant of a sum type (OAK-T0501, for the
// compiled lanes: docs/spec/60-effects-allocation.md section 10a). Each
// refusal told the program to write what the other refuses. Every lane
// gives the one refusal of the form it is handed, `oak vet` as a build
// does, and both name the other and say what is left: the binding is
// declared in a function (docs/spec/30-adts-patterns.md section 9.2). A
// check that generates no code keeps the binding with its value, which
// the interpreter gives the match.
func TestStaticBindingOfAnInstanceHasOneRefusal(t *testing.T) {
	const declarations = `Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

`
	const rest = `
main: (): i32 = g ?
  | .Flag(b) => (b ? 42 | 2)
  | .Id(v) => 3
`
	refusal := func(err error) (phase string, texts []string) {
		failure, isDiagnostics := err.(*DiagnosticError)
		if !isDiagnostics {
			return "", nil
		}
		for _, d := range failure.Diagnostics {
			text := d.Code + " " + d.Title
			for _, advice := range d.Advice {
				text += "\n" + advice.Message
			}
			texts = append(texts, text)
		}
		return failure.Phase, texts
	}
	lanes := []struct {
		name     string
		compiled bool
		run      func(Compilation) error
	}{
		{"Check", false, func(c Compilation) error { return c.Check().Err() }},
		{"vet", true, func(c Compilation) error { return c.WithCodegenChecks().Check().Err() }},
		{"Lower", true, func(c Compilation) error { return c.Lower().Err() }},
		{"EmitC", true, func(c Compilation) error { return c.EmitC().Err() }},
	}
	const left = "in a function"

	without := declarations + "g: Expr[Bool]\n" + rest
	for _, lane := range lanes {
		phase, texts := refusal(lane.run(New().WithSource("main.oak", without)))
		if phase != "typecheck" || len(texts) != 1 || !strings.HasPrefix(texts[0], typechecker.CodeZeroExcludedVariant+" ") {
			t.Errorf("%s of the binding without a value: phase %q, %v; want typecheck and %s alone", lane.name, phase, texts, typechecker.CodeZeroExcludedVariant)
			continue
		}
		if !strings.Contains(texts[0], left) || !strings.Contains(texts[0], typechecker.CodeGlobalInitializerNotConstant) || strings.Contains(texts[0], "write an initializer") {
			t.Errorf("%s of the binding without a value: the refusal does not say what is left, or sends the binding to %s:\n%s", lane.name, typechecker.CodeGlobalInitializerNotConstant, texts[0])
		}
	}

	with := declarations + "g: Expr[Bool] = Expr.Flag(true)\n" + rest
	for _, lane := range lanes {
		phase, texts := refusal(lane.run(New().WithSource("main.oak", with)))
		if !lane.compiled {
			if phase != "" || len(texts) != 0 {
				t.Errorf("%s of the binding with a value: refused in phase %q, %v; a check that generates no code keeps it", lane.name, phase, texts)
			}
			continue
		}
		if phase != "values" || len(texts) != 1 || !strings.HasPrefix(texts[0], typechecker.CodeGlobalInitializerNotConstant+" ") {
			t.Errorf("%s of the binding with a value: phase %q, %v; want values and %s alone", lane.name, phase, texts, typechecker.CodeGlobalInitializerNotConstant)
			continue
		}
		if !strings.Contains(texts[0], left) || !strings.Contains(texts[0], typechecker.CodeZeroExcludedVariant) ||
			strings.Contains(texts[0], "given its value in a function") || strings.Contains(texts[0], "at the top of main") {
			t.Errorf("%s of the binding with a value: the refusal does not say what is left, or sends the binding to %s:\n%s", lane.name, typechecker.CodeZeroExcludedVariant, texts[0])
		}
	}
	if got := interpretCheckedCompilation(t, New().WithSource("main.oak", with)); got != 42 {
		t.Errorf("the interpreter gave %d for the binding with a value, want 42", got)
	}

	// What both refusals say to write is accepted and built: the binding
	// in a function, and static storage of a type that has its first
	// variant.
	for name, source := range map[string]string{
		"in a function": declarations + `main: (): i32 {
  g: Expr[Bool] = Expr.Flag(true)
  g ?
    | .Flag(b) => (b ? 42 | 2)
    | .Id(v) => 3
}
`,
		"in a type that has its first variant": declarations + `Slot: type =
  | Empty
  | Full: Expr[Bool]

g: Slot

read: (e: Expr[Bool]): i32 = e ?
  | .Flag(b) => (b ? 42 | 2)
  | .Id(v) => 3

main: (): i32 {
  g = Slot.Full(Expr.Flag(true))
  g ?
    | .Empty => 1
    | .Full(e) => read(e)
}
`,
	} {
		for _, lane := range lanes {
			if err := lane.run(New().WithSource("main.oak", source)); err != nil {
				t.Errorf("%s of the binding %s: %v", lane.name, name, err)
			}
		}
		if got := interpretCheckedCompilation(t, New().WithSource("main.oak", source)); got != 42 {
			t.Errorf("the interpreter gave %d for the binding %s, want 42", got, name)
		}
	}
}

// TestInstanceOfAnIndexedSumIsNoBoundaryType: the mark on an instance
// says that no value of it is an excluded variant, and that holds only
// while nothing but a constructor makes a value
// (docs/spec/30-adts-patterns.md section 9.2). An instance of a generic
// sum type is no boundary type, so a foreign function cannot hand one in:
// not as a result, not through storage it fills, not as foreign memory.
// Each form is refused, and a sum type that is not generic crosses, which
// shows the refusal is about the instance.
func TestInstanceOfAnIndexedSumIsNoBoundaryType(t *testing.T) {
	const declarations = `Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

Box: type = struct { e: Expr[Bool], k: u32 }

Plain: type =
  | Num: i64
  | Yes: Bool

locate: (): c.Ptr = c.extern("locate")
fill: (into: c.Ptr, count: c.Size): () = c.extern("fill")
fill_one: (into: c.Ptr): () = c.extern("fill_one")
`
	refused := []struct{ name, code, body string }{
		{"the result of an extern function", "OAK-F0101", "get: (): Expr[Bool] = c.extern(\"get\")\nmain: (): i32 = 0\n"},
		{"a record an extern function returns", "OAK-F0101", "get: (): Box = c.extern(\"get\")\nmain: (): i32 = 0\n"},
		{"a span an extern function writes", "OAK-F0104", "main: (): i32 {\n  a: [2]Expr[Bool] = [.Flag(true), .Flag(false)]\n  s: [*]Expr[Bool] = span(&a)\n  fill(c.span_mut_of(s))\n  0\n}\n"},
		{"a span of records an extern function writes", "OAK-F0104", "main: (): i32 {\n  a: [1]Box = [Box { e: .Flag(true), k: 1 }]\n  s: [*]Box = span(&a)\n  fill(c.span_mut_of(s))\n  0\n}\n"},
		{"borrowed foreign memory", "OAK-F0104", "main: (): i32 {\n  unsafe {\n    v: []Expr[Bool] = c.borrow[Expr[Bool]](locate(), u32(2))\n  }\n  0\n}\n"},
		{"borrowed foreign records", "OAK-F0104", "main: (): i32 {\n  unsafe {\n    v: []Box = c.borrow[Box](locate(), u32(2))\n  }\n  0\n}\n"},
		{"an out-parameter", "OAK-F0112", "main: (): i32 {\n  b: Box = Box { e: .Flag(true), k: 1 }\n  fill_one(c.out(b))\n  0\n}\n"},
	}
	for _, c := range refused {
		_, err := New().WithSource("main.oak", declarations+"\n"+c.body).Check().Get()
		failure, isDiagnostics := err.(*DiagnosticError)
		if !isDiagnostics {
			t.Errorf("%s: accepted, or refused without a diagnostic: %v", c.name, err)
			continue
		}
		found := false
		for _, d := range failure.Diagnostics {
			found = found || d.Code == c.code
		}
		if !found {
			t.Errorf("%s: want %s among the errors, got: %v", c.name, c.code, err)
		}
	}
	// A sum type that is not generic is a boundary type.
	const crossing = "main: (): i32 {\n  unsafe {\n    v: []Plain = c.borrow[Plain](locate(), u32(2))\n  }\n  0\n}\n"
	if _, err := New().WithSource("main.oak", declarations+"\n"+crossing).Check().Get(); err != nil {
		t.Errorf("a sum type that is not generic does not cross: %v", err)
	}
}

// TestPayloadOfAnInstanceIsTheCheckersType compares, for each variant an
// instance has, the payload type the checker gives a construction and an
// arm (typechecker.VariantPayload, the declared payload under the
// equations of the variant's result) with the payload type the instance's
// declaration states, the one every stage behind the checker is handed:
// a backend lays the instance out with it, and a theorem decider
// quantifies over it. They are one type. Where a result names a parameter
// at another place than its own, that is another type than the
// instance's arguments give in the declaration's order: the declaration
// stated that one, a compiled lane stored the checker's value in it, and
// a decider tried its values for a payload of the other.
func TestPayloadOfAnInstanceIsTheCheckersType(t *testing.T) {
	const moved = `Two[X, Y]: type = struct { x: X, y: Y }
P: type = struct { x: u8, y: u8 }
Opt[U]: type =
  | Some: U
  | None

Rel[A, B]: type =
  | Both: B          => Rel[A, B]
  | Swap: A          => Rel[B, A]
  | Twice: A         => Rel[A, A]
  | Pair: Two[A, B]  => Rel[B, A]
  | Fixed: i64       => Rel[B, A]

Tri[A, B, C]: type =
  | Keep: A  => Tri[A, B, C]
  | Left: A  => Tri[B, C, A]
  | Right: A => Tri[C, A, B]
`
	cases := []struct {
		kind, instance string
		moved          []string // the variants whose payload is another type than the declaration's order gives
	}{
		{"an exchanged parameter, narrower by the arguments", "Rel[u8, i64]", []string{"Swap", "Pair"}},
		{"an exchanged parameter, wider by the arguments", "Rel[i64, u8]", []string{"Swap", "Pair"}},
		{"an exchanged parameter, another signedness", "Rel[u8, i8]", []string{"Swap", "Pair"}},
		{"an exchanged parameter, Bool and an integer", "Rel[Bool, i64]", []string{"Swap", "Pair"}},
		{"an exchanged parameter, two widths of one signedness", "Rel[u16, u32]", []string{"Swap", "Pair"}},
		{"an index that is an array", "Rel[[4]u8, u32]", []string{"Swap", "Pair"}},
		{"an index that is a record", "Rel[P, u32]", []string{"Swap", "Pair"}},
		{"an index that is another instance", "Rel[Opt[i64], u8]", []string{"Swap", "Pair"}},
		{"arguments of one type", "Rel[i64, i64]", nil},
		{"arguments of one record", "Rel[P, P]", nil},
		{"three parameters, two results that turn them", "Tri[u8, u16, u32]", []string{"Left", "Right"}},
		{"three parameters of one type", "Tri[u8, u8, u8]", nil},
	}
	counted := 0
	for _, c := range cases {
		source := moved + "\nuse: (r: " + c.instance + "): i32 = 0\nmain: (): i32 = 0\n"
		for _, compilation := range []struct {
			name string
			comp Compilation
		}{
			{"a check that generates no code", New().WithSource("main.oak", source)},
			{"a compilation held to the compiled lanes", New().WithSource("main.oak", source).WithCodegenChecks()},
		} {
			model, err := compilation.comp.Check().Get()
			if err != nil {
				t.Errorf("%s: %s is refused by %s: %v", c.kind, c.instance, compilation.name, err)
				continue
			}
			tc := model.TypeChecker
			templates := indexedTemplates(model.Tree.Root)
			var differ []string
			for _, instance := range markedInstances(t, model, ProofSpecializations(model.Tree.Root, tc)) {
				if instance.spelled != c.instance {
					continue
				}
				template := templates[strings.SplitN(c.instance, "[", 2)[0]]
				positional := map[string]ast.Expression{}
				for i, parameter := range template.TypeParams {
					positional[parameter.Name.Value] = typeArgumentsOf(t, model.Tree.Root)[i]
				}
				for i, variant := range instance.declaration.Variants {
					checked, has := tc.VariantPayload(instance.symbol, variant.Name.Value)
					if !has {
						if !variant.Excluded && variant.Payload != nil {
							t.Errorf("%s.%s: the instance has the variant and the checker gives its payload no type", c.instance, variant.Name.Value)
						}
						continue
					}
					stated := tc.SourceSpellingOfTypeExpression(variant.Payload)
					if tc.SourceSpelling(checked) != stated {
						t.Errorf("%s.%s: the payload is %s by the checker and %s in the declaration every stage is handed", c.instance, variant.Name.Value, tc.SourceSpelling(checked), stated)
					}
					byPosition, ok := typechecker.SubstituteTypeAST(template.Variants[i].Payload, positional)
					if ok && tc.SourceSpellingOfTypeExpression(byPosition) != stated {
						differ = append(differ, variant.Name.Value)
					}
				}
			}
			if !reflect.DeepEqual(differ, c.moved) {
				t.Errorf("%s (%s): the payloads of %s that are not the declaration's order are %v, want %v", c.kind, compilation.name, c.instance, differ, c.moved)
			}
			counted += len(differ)
		}
	}
	if counted != 36 {
		t.Errorf("%d payloads in another order than the declaration's, want 36", counted)
	}

	// No program of the generated table has an instance whose declaration
	// states another payload than the checker types.
	for _, program := range indexedsums.Programs() {
		model, err := indexedCompilation(t, program, program.Source()).Check().Get()
		if err != nil {
			t.Fatalf("%s: %v", program.Name, err)
		}
		tc := model.TypeChecker
		for _, instance := range markedInstances(t, model, ProofSpecializations(model.Tree.Root, tc)) {
			for _, variant := range instance.declaration.Variants {
				if checked, has := tc.VariantPayload(instance.symbol, variant.Name.Value); has && tc.SourceSpelling(checked) != tc.SourceSpellingOfTypeExpression(variant.Payload) {
					t.Errorf("%s: %s.%s is %s by its result and %s in its declaration", program.Name, instance.spelled, variant.Name.Value, tc.SourceSpelling(checked), tc.SourceSpellingOfTypeExpression(variant.Payload))
				}
			}
		}
	}
}

// typeArgumentsOf returns the arguments of the application that the one
// parameter of the function `use` is declared with.
func typeArgumentsOf(t *testing.T, root *ast.Program) []ast.Expression {
	t.Helper()
	for _, statement := range root.Statements {
		function, isFunction := statement.(*ast.FunctionStatement)
		if !isFunction || function.Name == nil || function.Name.Value != "use" || len(function.Parameters) != 1 {
			continue
		}
		_, args, ok := flattenGenericApplication(function.Parameters[0].Type)
		if !ok {
			t.Fatalf("the parameter of use is declared with no application")
		}
		return args
	}
	t.Fatal("the program has no function use of one parameter")
	return nil
}

// TestMovedPayloadGivesTheCheckersValueOnEveryLane: a value constructed
// with a payload at the boundary of the type the declaration's order
// would give, or held by storage declared without a value, is read back
// as the checker typed it by the interpreter, the C backend and the
// native backend.
func TestMovedPayloadGivesTheCheckersValueOnEveryLane(t *testing.T) {
	const declarations = `Two[X, Y]: type = struct { x: X, y: Y }
P: type = struct { x: u8, y: u8 }
Opt[U]: type =
  | Some: U
  | None

Rel[A, B]: type =
  | Both: B          => Rel[A, B]
  | Swap: A          => Rel[B, A]
  | Pair: Two[A, B]  => Rel[B, A]
  | Maybe: Opt[A]    => Rel[B, A]

First[A, B]: type =
  | Swap: A => First[B, A]
  | Both: B => First[A, B]

Tri[A, B, C]: type =
  | Keep: A  => Tri[A, B, C]
  | Left: A  => Tri[B, C, A]
  | Right: A => Tri[C, A, B]

`
	cases := []struct{ name, body string }{
		{"a narrower type by the declaration's order", "get: (r: Rel[u8, i64]): i64 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[u8, i64] = .Swap(300)\n  get(r) == 300 ? 42 | 1\n}\n"},
		{"another signedness", "get: (r: Rel[u8, i8]): i64 = r ?\n  | .Swap(s) => i64(s)\n  | _ => 0\nmain: (): i32 {\n  r: Rel[u8, i8] = .Swap(-1)\n  get(r) == -1 ? 42 | 1\n}\n"},
		{"the first value a u16 does not hold", "get: (r: Rel[u16, u32]): u32 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[u16, u32] = .Swap(65536)\n  get(r) == u32(65536) ? 42 | 1\n}\n"},
		{"the first value an i32 does not hold", "get: (r: Rel[i32, i64]): i64 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[i32, i64] = .Swap(2147483648)\n  get(r) == 2147483648 ? 42 | 1\n}\n"},
		{"an integer where the order gives a Bool", "get: (r: Rel[Bool, i64]): i64 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[Bool, i64] = .Swap(2)\n  get(r) == 2 ? 42 | 1\n}\n"},
		{"a u32 where the order gives an array", "get: (r: Rel[[4]u8, u32]): u32 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[[4]u8, u32] = .Swap(70000)\n  get(r) == u32(70000) ? 42 | 1\n}\n"},
		{"an array where the order gives a u32", "get: (r: Rel[u32, [4]u8]): u32 = r ?\n  | .Swap(s) => u32(s[0]) + u32(s[3])\n  | _ => 0\nmain: (): i32 {\n  r: Rel[u32, [4]u8] = .Swap([40, 0, 0, 2])\n  get(r) == u32(42) ? 42 | 1\n}\n"},
		{"a u32 where the order gives a record", "get: (r: Rel[P, u32]): u32 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[P, u32] = .Swap(70000)\n  get(r) == u32(70000) ? 42 | 1\n}\n"},
		{"a u8 where the order gives an instance", "get: (r: Rel[Opt[i64], u8]): u8 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 {\n  r: Rel[Opt[i64], u8] = .Swap(200)\n  get(r) == u8(200) ? 42 | 1\n}\n"},
		{"a record of the parameters", "get: (r: Rel[u8, i64]): i64 = r ?\n  | .Pair(p) => p.x + i64(p.y)\n  | _ => 0\nmain: (): i32 {\n  r: Rel[u8, i64] = .Pair(Two { x: 300, y: 7 })\n  get(r) == 307 ? 42 | 1\n}\n"},
		{"an instance of the parameter", "get: (r: Rel[u8, i64]): i64 = r ?\n  | .Maybe(o) => (o ?\n    | .Some(v) => v\n    | .None => 0)\n  | _ => 0\nmain: (): i32 {\n  o: Opt[i64] = .Some(300)\n  r: Rel[u8, i64] = .Maybe(o)\n  get(r) == 300 ? 42 | 1\n}\n"},
		{"three parameters turned", "get: (r: Tri[u8, u16, u32]): u32 = r ?\n  | .Keep(k) => u32(k)\n  | .Left(l) => l\n  | .Right(g) => u32(g)\nmain: (): i32 {\n  l: Tri[u8, u16, u32] = .Left(70000)\n  g: Tri[u8, u16, u32] = .Right(65535)\n  get(l) == u32(70000) && get(g) == u32(65535) ? 42 | 1\n}\n"},
		{"storage without a value, a longer array", "count: (r: First[[2]u8, [4]u8]): u32 = r ?\n  | .Swap(s) => len(s) + u32(s[3])\n  | .Both(b) => u32(0)\nmain: (): i32 {\n  r: First[[2]u8, [4]u8]\n  count(r) == u32(4) ? 42 | 1\n}\n"},
		{"storage without a value, a record", "sum: (r: First[u32, P]): u32 = r ?\n  | .Swap(s) => u32(s.x) + u32(s.y) + u32(1)\n  | .Both(b) => u32(0)\nmain: (): i32 {\n  r: First[u32, P]\n  sum(r) == u32(1) ? 42 | 1\n}\n"},
		{"storage without a value, far past the order's payload", "peek: (r: First[[1]u8, [64]u8]): u32 = r ?\n  | .Swap(s) => u32(s[63])\n  | .Both(b) => u32(1)\nmain: (): i32 {\n  r: First[[1]u8, [64]u8]\n  peek(r) == u32(0) ? 42 | 1\n}\n"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			name := "moved_" + strings.NewReplacer(" ", "_", ",", "", "'", "").Replace(c.name)
			checkOnEveryLane(t, name, func() Compilation { return New().WithSource("main.oak", declarations+c.body) }, 42, false)
		})
	}
}

// TestMovedPayloadOfADeclarationInAPackage: the order of a payload is
// asked by the declaration's name, and a declaration of a nested module
// or of an imported package has another name than the one its results
// spell. Each gives the checker's value on the interpreter, the C
// backend and the native backend, for a payload that is constructed and
// for the zero payload of storage declared without a value, in the
// package and in the program that names it. A build that laid the
// instances out in the declaration's order gave 44, and read past the
// zero payload.
func TestMovedPayloadOfADeclarationInAPackage(t *testing.T) {
	const manifest = "module example.com/moved\noak 0.1.0\n"
	const use = `mine: (r: %[1]sRel[u8, i64]): i64 = r ?
  | .Both(b) => b
  | .Swap(s) => s

probe: (): i32 {
  r: %[1]sRel[u8, i64] = .Swap(300)
  z: %[1]sRel[i64, u8] = .Swap(200)
  w: i64 = z ?
    | .Both(b) => i64(b)
    | .Swap(s) => i64(s)
  q: %[1]sRel[u16, u32] = .Swap(65536)
  f: %[1]sFirst[[2]u8, [4]u8]
  moved: Bool = %[1]sget(r) == 300 && mine(r) == 300 && w == 200 && %[1]sfirst[u16, u32](q) == u32(65536)
  zero: Bool = %[1]scount(f) == u32(4) && %[1]szero() == u32(4)
  moved && zero ? 30 | 44
}

main: (): i32 = probe()
`
	const declarations = `%[1]spub Rel[A, B]: type =
%[1]s  | Both: B => Rel[A, B]
%[1]s  | Swap: A => Rel[B, A]

%[1]spub get: (r: Rel[u8, i64]): i64 = r ?
%[1]s  | .Both(b) => b
%[1]s  | .Swap(s) => s

%[1]spub first[X, Y]: (r: Rel[X, Y]): Y = r ?
%[1]s  | .Both(b) => b
%[1]s  | .Swap(s) => s

%[1]spub First[A, B]: type =
%[1]s  | Swap: A => First[B, A]
%[1]s  | Both: B => First[A, B]

%[1]spub count: (r: First[[2]u8, [4]u8]): u32 = r ?
%[1]s  | .Swap(s) => len(s) + u32(s[3])
%[1]s  | .Both(b) => u32(0)

%[1]spub zero: (): u32 {
%[1]s  r: First[[2]u8, [4]u8]
%[1]s  count(r)
%[1]s}
`
	cases := []struct {
		name    string
		files   map[string]string
		program string // the directory of the program, below the module's
	}{
		{"a nested module", map[string]string{
			"oak.mod":  manifest,
			"main.oak": "module m {\n" + fmt.Sprintf(declarations, "  ") + "}\n\n" + fmt.Sprintf(use, "m."),
		}, ""},
		{"an imported package", map[string]string{
			"oak.mod":      manifest,
			"rel/rel.oak":  "package rel\n\n" + fmt.Sprintf(declarations, ""),
			"app/main.oak": "package main\n\nimport(\"example.com/moved/rel\")\n\n" + fmt.Sprintf(use, "rel."),
		}, "app"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			name := "moved_in_" + strings.NewReplacer(" ", "_").Replace(c.name)
			checkOnEveryLane(t, name, func() Compilation {
				return New().WithPackageDir(filepath.Join(writeModule(t, c.files), c.program))
			}, 30, false)
		})
	}
}

// TestLayoutOfAMovedPayloadIsOneForEveryReader: the size of an instance
// whose result moves a parameter is the size of the declaration every
// stage is handed, for the layout builtins a program asks, for the
// record that holds the instance, and for the type the API layouts place
// from its syntax.
func TestLayoutOfAMovedPayloadIsOneForEveryReader(t *testing.T) {
	const source = `Rel[A, B]: type =
  | Both: B => Rel[A, B]
  | Swap: A => Rel[B, A]

One[A, B]: type =
  | Swap: A => One[B, A]

Wide: type = struct { r: Rel[u8, i64], k: u32 }
Narrow: type = struct { r: Rel[i64, u8], k: u32 }
Far: type = struct { r: One[[1]u8, [64]u8] }

use: (a: Rel[u8, i64], b: Rel[i64, u8], c: One[[1]u8, [64]u8]): i32 = 0

main: (): i32 {
  a: i32 = size_of[Rel[u8, i64]]() == u32(16) ? 0 | 1
  b: i32 = size_of[Rel[i64, u8]]() == u32(8) ? 0 | 2
  c: i32 = align_of[Rel[i64, u8]]() == u32(4) ? 0 | 4
  d: i32 = size_of[Far]() == u32(68) ? 0 | 8
  e: i32 = size_of[Wide]() == u32(24) ? 0 | 16
  f: i32 = size_of[Narrow]() == u32(12) ? 0 | 32
  g: i32 = offset_of[Narrow](k) == u32(8) ? 0 | 64
  a + b + c + d + e + f + g == 0 ? 42 | a + b + c + d + e + f + g
}
`
	comp := func() Compilation { return New().WithSource("main.oak", source) }
	if _, code, abnormal := buildAndRunFrom(t, "moved_layout", comp()); abnormal || code != 42 {
		t.Errorf("the layout builtins of the built program: exit %d (abnormal %v), want 42", code, abnormal)
	}
	model, err := comp().WithCodegenChecks().Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The API layouts place an application from its syntax.
	resolver := newAPILayoutResolver(model.Tree.Root, model.Tree.Root, model.TypeChecker, comp().options)
	var parameters []*ast.FunctionParameter
	for _, statement := range model.Tree.Root.Statements {
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name != nil && function.Name.Value == "use" {
			parameters = function.Parameters
		}
	}
	want := []uint32{16, 8, 68}
	if len(parameters) != len(want) {
		t.Fatalf("use has %d parameters", len(parameters))
	}
	for i, parameter := range parameters {
		application, isApplication := parameter.Type.(*ast.IndexExpression)
		if !isApplication {
			t.Fatalf("parameter %d is declared with a %T", i, parameter.Type)
		}
		layout, placed, err := resolver.placeGenericApplication(application)
		if err != nil || !placed || layout.Size != want[i] {
			t.Errorf("the API layout of parameter %d: size %d (placed %v, %v), want %d", i, layout.Size, placed, err, want[i])
		}
	}
}

// TestDerivedFunctionsOfAMovedPayload: derive writes its functions from
// the declaration of the instance, and the payload it compares is the
// one the arm binds. In the declaration's order it compared a
// Two[u8, i64] where the arm bound a Two[i64, u8], and the program was
// refused for code the compiler wrote.
func TestDerivedFunctionsOfAMovedPayload(t *testing.T) {
	const source = `Two[X, Y]: type = struct { x: X, y: Y }

Rel[A, B]: type =
  | Both: B => Rel[A, B]
  | Swap: A => Rel[B, A]
  | Pair: Two[A, B] => Rel[B, A]

same: (a: Rel[u8, u64], b: Rel[u8, u64]): Bool = derive.equal
hash: (e: Rel[u8, u64]): u64 = derive.hash

main: (): i32 {
  a: Rel[u8, u64] = .Pair(Two { x: 300, y: 7 })
  b: Rel[u8, u64] = .Pair(Two { x: 44, y: 7 })
  c: Rel[u8, u64] = .Pair(Two { x: 300, y: 7 })
  s: Rel[u8, u64] = .Swap(300)
  u: Rel[u8, u64] = .Swap(44)
  (same(a, c) && !same(a, b) && !same(s, u) && same(s, s) && hash(s) != hash(u) && hash(a) == hash(c)) ? 42 | 1
}
`
	comp := func() Compilation { return New().WithSource("main.oak", source) }
	if err := comp().WithCodegenChecks().Check().Err(); err != nil {
		t.Fatalf("the program is refused: %v", err)
	}
	if got := interpretCheckedCompilation(t, comp()); got != 42 {
		t.Errorf("interpreted %d, want 42", got)
	}
	if _, code, abnormal := buildAndRunFrom(t, "moved_derive", comp()); abnormal || code != 42 {
		t.Errorf("compiled exit=(%d, abnormal=%v), want 42", code, abnormal)
	}
}

// TestLayoutsOfTheCorpusThatMoved: an instance whose declaration states
// another payload than the instance's arguments give in the declaration's
// order is one whose layout is another since instances are laid out by
// their results (docs/spec/90-backend.md section 5c). Among the programs
// of the repository, the standard library, the examples, the models in
// Oak and the regression suites, those are in the cases of D55 and in the
// four cases of D54 that stated the compiled lanes' refusal of such an
// instance: no program that a compiled lane built before has one, so no
// layout that existed moved.
func TestLayoutsOfTheCorpusThatMoved(t *testing.T) {
	root := ".."
	var paths []string
	err := filepath.WalkDir(root, func(path string, entry os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if name := entry.Name(); path != root && strings.HasPrefix(name, ".") {
				return filepath.SkipDir // a checkout's own directories hold no program of the tree
			}
			return nil
		}
		if !strings.HasSuffix(path, ".oak") {
			return nil
		}
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if indexedConstructor.Match(text) {
			paths = append(paths, path)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	sort.Strings(paths)
	refusedBefore := map[string]bool{
		"d54-payload-array-by-the-arguments.oak":                 true,
		"d54-payload-narrower-by-the-arguments.oak":              true,
		"d54-payload-of-another-signedness-by-the-arguments.oak": true,
		"d54-payload-record-of-parameters-by-the-arguments.oak":  true,
	}
	programs, instances, moved := 0, 0, 0
	for _, path := range paths {
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		model, err := New().WithSource(filepath.Base(path), string(text)).Check().Get()
		if err != nil {
			continue // a case the language refuses, or one that needs a package
		}
		programs++
		tc := model.TypeChecker
		templates := indexedTemplates(model.Tree.Root)
		for _, instantiation := range tc.ADTInstantiations() {
			template := templates[instantiation.ADT]
			if template == nil {
				continue
			}
			instances++
			for _, variant := range template.Variants {
				if variant == nil || variant.Name == nil {
					continue
				}
				if _, isMoved := tc.MovedPayloadArguments(instantiation, variant.Name.Value); !isMoved {
					continue
				}
				taken, _ := tc.MovedPayloadArguments(instantiation, variant.Name.Value)
				same := true
				for i := range taken {
					same = same && taken[i] == instantiation.Args[i]
				}
				if same {
					continue // the moved arguments are one type: the payload is what it was
				}
				moved++
				base := filepath.Base(path)
				if !strings.HasPrefix(base, "d55-") && !refusedBefore[base] {
					t.Errorf("%s: the payload of %s in %s is laid out in another order than the declaration's, and the program is no case of D55", filepath.ToSlash(path), variant.Name.Value, instantiation.MangledName())
				}
			}
		}
	}
	t.Logf("%d programs, %d instances of indexed sum types, %d payloads in another order than the declaration's", programs, instances, moved)
	if programs < 60 || instances < 60 || moved < 30 {
		t.Errorf("%d programs, %d instances of indexed sum types, %d payloads in another order: fewer than the corpus holds", programs, instances, moved)
	}
}
