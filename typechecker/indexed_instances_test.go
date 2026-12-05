package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

const indexedDeclarations = `
Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

Rel[A, B]: type =
  | Same: i64  => Rel[i64, i64]
  | Left: A    => Rel[A, Bool]
  | Both: B    => Rel[A, B]
  | Twice: A   => Rel[A, A]
  | Swap: A    => Rel[B, A]

Opt[U]: type =
  | Some: U
  | None

Box: type = struct { e: Expr[Bool], k: u32 }
Holder: type =
  | Has: Expr[Bool]
  | Not
Cell[X]: type = struct { e: Expr[X], k: u32 }
`

func checkIndexedSource(t *testing.T, source string, compiledLanes bool) (*TypeChecker, *ast.Program) {
	t.Helper()
	return checkIndexedSourceOf(t, indexedDeclarations, source, compiledLanes)
}

// checkIndexedSourceOf checks source after the given declarations.
func checkIndexedSourceOf(t *testing.T, declarations, source string, compiledLanes bool) (*TypeChecker, *ast.Program) {
	t.Helper()
	p := parser.New(layout.New(scanner.New(declarations + source)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("the case does not parse: %v", errors)
	}
	tc := New(object.NewEnvironment())
	tc.SetCompiledLaneChecks(compiledLanes)
	tc.CheckProgram(program)
	return tc, program
}

// TestVariantExcludedIsTheResultEquations holds VariantExcluded to the
// results the declarations state (docs/spec/30-adts-patterns.md section
// 9), instance by instance, and to "false" for everything that is no
// instance of an indexed sum type.
func TestVariantExcludedIsTheResultEquations(t *testing.T) {
	tc, _ := checkIndexedSource(t, `
use: (a: Expr[i64], b: Expr[Bool], c: Expr[u8], d: Rel[i64, i64], e: Rel[i64, Bool], f: Rel[u8, i64], g: Opt[i64], h: Opt[Expr[i64]]): i32 = 0
main: (): i32 = 0
`, false)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	for symbol, want := range map[string]string{
		"Expr_i64":     "Flag",
		"Expr_Bool":    "Int",
		"Expr_u8":      "Int Flag",
		"Rel_i64_i64":  "Left",
		"Rel_i64_Bool": "Same Twice",
		"Rel_u8_i64":   "Same Left Twice",
		// Not instances of an indexed sum type.
		"Opt_i64":      "",
		"Opt_Expr_i64": "",
		// Not instances at all.
		"Expr":     "",
		"Expr_i32": "",
		"Box":      "",
	} {
		var excluded []string
		for _, variant := range []string{"Int", "Flag", "Id", "Same", "Left", "Both", "Twice", "Swap", "Some", "None", "Nothing"} {
			if tc.VariantExcluded(symbol, variant) {
				excluded = append(excluded, variant)
			}
		}
		if got := strings.Join(excluded, " "); got != want {
			t.Errorf("%s excludes %q, want %q", symbol, got, want)
		}
	}
}

// TestVariantExcludedAgreesWithConstructionAndCoverage asks the checker
// the same question three ways for every variant of every instance: is
// the construction refused (OAK-T0302), is the arm impossible
// (OAK-T0203), and what does VariantExcluded say.
func TestVariantExcludedAgreesWithConstructionAndCoverage(t *testing.T) {
	payloads := map[string]string{"Int": "i64", "Flag": "Bool", "Same": "i64"}
	for _, instance := range []struct {
		typ, symbol string
		variants    []string
		parameter   map[string]string // the payload of a variant that names a parameter
	}{
		{"Expr[i64]", "Expr_i64", []string{"Int", "Flag", "Id"}, map[string]string{"Id": "i64"}},
		{"Expr[Bool]", "Expr_Bool", []string{"Int", "Flag", "Id"}, map[string]string{"Id": "Bool"}},
		{"Expr[u8]", "Expr_u8", []string{"Int", "Flag", "Id"}, map[string]string{"Id": "u8"}},
		{"Rel[i64, i64]", "Rel_i64_i64", []string{"Same", "Left", "Both", "Twice", "Swap"}, map[string]string{"Left": "i64", "Both": "i64", "Twice": "i64", "Swap": "i64"}},
		{"Rel[i64, Bool]", "Rel_i64_Bool", []string{"Same", "Left", "Both", "Twice", "Swap"}, map[string]string{"Left": "i64", "Both": "Bool", "Twice": "i64", "Swap": "Bool"}},
	} {
		for _, variant := range instance.variants {
			payload := payloads[variant]
			if payload == "" {
				payload = instance.parameter[variant]
			}
			source := "make: (p: " + payload + "): " + instance.typ + " = ." + variant + "(p)\n" +
				"read: (e: " + instance.typ + "): i32 = e ?\n  | ." + variant + "(q) => 1\n  | _ => 0\n" +
				"main: (): i32 = 0\n"
			tc, _ := checkIndexedSource(t, source, false)
			refused := len(diagnosticsWithCode(tc, CodeGADTResultMismatch)) != 0
			impossible := len(diagnosticsWithCode(tc, CodeMatchImpossibleArm)) != 0
			excluded := tc.VariantExcluded(instance.symbol, variant)
			if refused != excluded || impossible != excluded {
				t.Errorf("%s.%s: construction refused %v, arm impossible %v, VariantExcluded %v", instance.typ, variant, refused, impossible, excluded)
			}
			for _, d := range tc.Diagnostics() {
				if d.Severity == diagnostic.SeverityError && d.Code != CodeGADTResultMismatch {
					t.Errorf("%s.%s: the probe is refused for another reason: %s %s", instance.typ, variant, d.Code, d.Title)
				}
			}
		}
	}
}

// TestZeroValueOfAnExcludedFirstVariantIsRefused: storage declared
// without a value holds a sum type's first variant
// (docs/spec/30-adts-patterns.md section 2), and an instance that excludes
// that variant has no such value. Each declaration is refused for every
// command, and the same storage of an instance that has its first
// variant, or with a value, is not.
func TestZeroValueOfAnExcludedFirstVariantIsRefused(t *testing.T) {
	refused := map[string]string{
		"a local":                   "main: (): i32 {\n  e: Expr[Bool]\n  0\n}\n",
		"an array":                  "main: (): i32 {\n  a: [2]Expr[Bool]\n  0\n}\n",
		"a field of a record":       "main: (): i32 {\n  b: Box\n  0\n}\n",
		"an array of records":       "main: (): i32 {\n  b: [3]Box\n  0\n}\n",
		"the payload of a variant":  "main: (): i32 {\n  h: Holder\n  0\n}\n",
		"the payload of a generic":  "main: (): i32 {\n  o: Opt[Expr[Bool]]\n  0\n}\n",
		"a field of an instance":    "main: (): i32 {\n  c: Cell[Bool]\n  0\n}\n",
		"a binding of the package":  "g: Expr[Bool]\nmain: (): i32 = 0\n",
		"an array of the package":   "g: [2]Expr[Bool]\nmain: (): i32 = 0\n",
		"two excluded variants":     "main: (): i32 {\n  e: Expr[u8]\n  0\n}\n",
		"two indexes":               "main: (): i32 {\n  r: Rel[i64, Bool]\n  0\n}\n",
		"a generic function's body": "zero[X]: (): Expr[X] {\n  e: Expr[X]\n  e\n}\nmain: (): i32 {\n  z: Expr[Bool] = zero[Bool]()\n  0\n}\n",
	}
	for name, source := range refused {
		for _, compiledLanes := range []bool{true, false} {
			tc, _ := checkIndexedSource(t, source, compiledLanes)
			found := diagnosticsWithCode(tc, CodeZeroExcludedVariant)
			if len(found) != 1 {
				t.Errorf("%s (compiled lanes %v): %d diagnostics %s, want one; errors: %v", name, compiledLanes, len(found), CodeZeroExcludedVariant, tc.Errors())
				continue
			}
			if tc.CompiledLaneRefusal(found[0]) {
				t.Errorf("%s: the refusal is the language's, not the compiled lanes'", name)
			}
			// A binding of the package is static storage and takes no
			// variant for its initializer on a compiled lane (OAK-T0501):
			// it is told to be declared in a function.
			write := "; write an initializer"
			if strings.Contains(name, "of the package") {
				write = "; declare it in a function, with an initializer"
			}
			if !strings.HasSuffix(found[0].Title, write) {
				t.Errorf("%s: the message does not say what to write (%q): %s", name, write, found[0].Title)
			}
		}
	}
	accepted := map[string]string{
		"a local that has its first variant":       "main: (): i32 {\n  e: Expr[i64]\n  0\n}\n",
		"an array that has its first variant":      "main: (): i32 {\n  a: [2]Expr[i64]\n  0\n}\n",
		"two indexes that have the first variant":  "main: (): i32 {\n  r: Rel[i64, i64]\n  0\n}\n",
		"a local with a value":                     "main: (): i32 {\n  e: Expr[Bool] = .Flag(true)\n  0\n}\n",
		"an array with a value":                    "main: (): i32 {\n  a: [2]Expr[Bool] = [.Flag(true), .Id(false)]\n  0\n}\n",
		"a record with a value":                    "main: (): i32 {\n  b: Box = Box { e: .Flag(true), k: 1 }\n  0\n}\n",
		"a view, which constructs no element":      "use: (v: []Expr[Bool]): i32 = 0\nmain: (): i32 = 0\n",
		"an empty array":                           "main: (): i32 {\n  a: [0]Expr[Bool]\n  0\n}\n",
		"a variant after the first":                "Later: type =\n  | Not\n  | Has: Expr[Bool]\nmain: (): i32 {\n  l: Later\n  0\n}\n",
		"a generic function at an index that fits": "zero[X]: (): Expr[X] {\n  e: Expr[X]\n  e\n}\nmain: (): i32 {\n  z: Expr[i64] = zero[i64]()\n  0\n}\n",
		"a plain generic sum":                      "main: (): i32 {\n  o: Opt[i64]\n  0\n}\n",
	}
	for name, source := range accepted {
		tc, _ := checkIndexedSource(t, source, true)
		if found := diagnosticsWithCode(tc, CodeZeroExcludedVariant); len(found) != 0 {
			t.Errorf("%s: refused: %s", name, found[0].Title)
		}
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: rejected: %v", name, errors)
		}
	}
}

// adviceOf joins the notes and the help of a diagnostic.
func adviceOf(d *diagnostic.Diagnostic) string {
	var lines []string
	for _, advice := range d.Advice {
		lines = append(lines, advice.Message)
	}
	return strings.Join(lines, "\n")
}

// TestStaticBindingOfAnInstanceIsToldOneThing: a top-level binding is
// static storage, so its initializer is a compile-time constant, which a
// variant of a sum type is not for the compiled lanes (OAK-T0501,
// docs/spec/60-effects-allocation.md section 10a), and without a value it
// holds its type's zero value, which an instance that excludes its first
// variant does not have (OAK-T0303). Each refusal sent such a binding to
// the other: "write an initializer", and "a binding of a sum type is given
// its value in a function". Both say what is left, and a binding whose
// type has its zero value keeps the advice of OAK-T0501.
func TestStaticBindingOfAnInstanceIsToldOneThing(t *testing.T) {
	const left = "in a function"
	for name, binding := range map[string]struct{ declaration, value, at string }{
		"an instance":          {"g: Expr[Bool]", ".Flag(true)", "Expr[Bool],"},
		"an array":             {"g: [2]Expr[Bool]", "[.Flag(true), .Id(false)]", "(at g[])"},
		"a field of a record":  {"g: Box", "Box { e: .Flag(true), k: 1 }", "(at g.e)"},
		"a payload of a first": {"g: Holder", ".Has(.Flag(true))", "(at g::Has)"},
	} {
		// Without a value: the language's refusal, for every command.
		for _, compiledLanes := range []bool{true, false} {
			tc, _ := checkIndexedSource(t, binding.declaration+"\nmain: (): i32 = 0\n", compiledLanes)
			found := diagnosticsWithCode(tc, CodeZeroExcludedVariant)
			if len(found) != 1 {
				t.Errorf("%s without a value: %d diagnostics %s, want one; errors: %v", name, len(found), CodeZeroExcludedVariant, tc.Errors())
				continue
			}
			text := found[0].Title + "\n" + adviceOf(found[0])
			if !strings.Contains(text, left) || !strings.Contains(text, CodeGlobalInitializerNotConstant) {
				t.Errorf("%s without a value: the refusal does not say what is left, or why:\n%s", name, text)
			}
			if strings.Contains(text, "write an initializer") || strings.Contains(text, "initialize the storage with") {
				t.Errorf("%s without a value: the refusal sends the binding to %s:\n%s", name, CodeGlobalInitializerNotConstant, text)
			}
			if len(tc.NonConstantInitializers()) != 0 {
				t.Errorf("%s without a value: an initializer is refused: %v", name, tc.NonConstantInitializers())
			}
		}
		// With one: the compiled lanes' refusal, and nothing of the
		// language's.
		tc, _ := checkIndexedSource(t, binding.declaration+" = "+binding.value+"\nmain: (): i32 = 0\n", true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s with a value: rejected by the check: %v", name, errors)
			continue
		}
		refusals := tc.NonConstantInitializers()
		if len(refusals) != 1 || refusals[0].Code != CodeGlobalInitializerNotConstant {
			t.Errorf("%s with a value: %d refusals, want one %s: %v", name, len(refusals), CodeGlobalInitializerNotConstant, refusals)
			continue
		}
		text := refusals[0].Title + "\n" + adviceOf(refusals[0])
		if !strings.Contains(text, left) || !strings.Contains(text, CodeZeroExcludedVariant) || !strings.Contains(text, binding.at) {
			t.Errorf("%s with a value: the refusal does not say what is left, why, or where (%s):\n%s", name, binding.at, text)
		}
		if strings.Contains(text, "given its value in a function") || strings.Contains(text, "at the top of main") {
			t.Errorf("%s with a value: the refusal sends the binding to %s:\n%s", name, CodeZeroExcludedVariant, text)
		}
	}
	for name, source := range map[string]string{
		"an instance that has its first variant": "g: Expr[i64] = .Int(7)\nmain: (): i32 = 0\n",
		"a plain generic sum":                    "g: Opt[i64] = .Some(7)\nmain: (): i32 = 0\n",
		"a variant after the first":              "Later: type =\n  | Not\n  | Has: Expr[Bool]\ng: Later = .Has(.Flag(true))\nmain: (): i32 = 0\n",
		"a call":                                 "seven: (): i64 = 7\ng: i64 = seven()\nmain: (): i32 = 0\n",
	} {
		tc, _ := checkIndexedSource(t, source, true)
		if errors := tc.Errors(); len(errors) != 0 {
			t.Errorf("%s: rejected by the check: %v", name, errors)
			continue
		}
		refusals := tc.NonConstantInitializers()
		if len(refusals) != 1 {
			t.Errorf("%s: %d refusals, want one: %v", name, len(refusals), refusals)
			continue
		}
		text := adviceOf(refusals[0])
		if !strings.Contains(text, "at the top of main") || strings.Contains(text, CodeZeroExcludedVariant) {
			t.Errorf("%s: the binding has its zero value and is not told to initialize it at the top of main:\n%s", name, text)
		}
		if _, isCall := map[string]bool{"a call": true}[name]; !isCall && !strings.Contains(text, "given its value in a function") {
			t.Errorf("%s: the reason of a variant lost its end:\n%s", name, text)
		}
	}
}

// TestMovedPayloadIsLaidOutOnTheCompiledLanes: a result that names a
// parameter at another place than its own gives the payload the argument
// of that place, and an instance is laid out with it
// (payload_arguments.go). The compiled lanes were refused such an
// instance while it was laid out with the argument the declaration's
// order gives (OAK-T0304). What the refusal still holds is a payload that
// names a parameter its result does not bind: the equations give it no
// type at an instance. A check that generates no code keeps that program.
func TestMovedPayloadIsLaidOutOnTheCompiledLanes(t *testing.T) {
	const loose = `
Loose[A, B]: type =
  | Both: B  => Loose[A, B]
  | Twice: B => Loose[A, A]
`
	accepted := map[string]string{
		"a narrower member":                "get: (r: Rel[u8, i64]): i64 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 = 0\n",
		"a wider member":                   "get: (r: Rel[i64, u8]): u8 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 = 0\n",
		"another signedness":               "get: (r: Rel[u8, i8]): i8 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 = 0\n",
		"nothing uses it":                  "keep: (r: Rel[u8, i64]): Rel[u8, i64] = r\nmain: (): i32 = 0\n",
		"an array for a u32":               "keep: (r: Rel[[4]u8, u32]): Rel[[4]u8, u32] = r\nmain: (): i32 = 0\n",
		"an instance for u8":               "keep: (r: Rel[Opt[i64], u8]): Rel[Opt[i64], u8] = r\nmain: (): i32 = 0\n",
		"in a record's field":              "W: type = struct { r: Rel[u8, i64] }\nmain: (): i32 = 0\n",
		"the arguments are one type":       "get: (r: Rel[i64, i64]): i64 = r ?\n  | .Swap(s) => s\n  | _ => 0\nmain: (): i32 = 0\n",
		"a parameter twice, where it fits": "get: (r: Rel[i64, i64]): i64 = r ?\n  | .Twice(s) => s\n  | _ => 0\nmain: (): i32 = 0\n",
		"each parameter at its own place":  "get: (e: Expr[i64]): i64 = e ?\n  | .Int(n) => n\n  | .Id(v) => v\nmain: (): i32 = 0\n",
		"an unbound parameter, excluded":   loose + "keep: (r: Loose[u8, i64]): Loose[u8, i64] = r\nmain: (): i32 = 0\n",
	}
	for name, source := range accepted {
		for _, compiledLanes := range []bool{true, false} {
			tc, _ := checkIndexedSource(t, source, compiledLanes)
			if errors := tc.Errors(); len(errors) != 0 {
				t.Errorf("%s (compiled lanes %v): rejected: %v", name, compiledLanes, errors)
			}
		}
	}
	refused := map[string]string{
		"an unbound parameter":            loose + "keep: (r: Loose[i64, i64]): Loose[i64, i64] = r\nmain: (): i32 = 0\n",
		"an unbound parameter in a match": loose + "tag: (r: Loose[u8, u8]): i32 = r ?\n  | .Both(b) => 1\n  | .Twice(t) => 2\nmain: (): i32 = 0\n",
	}
	for name, source := range refused {
		tc, _ := checkIndexedSource(t, source, true)
		found := diagnosticsWithCode(tc, CodeIndexedPayloadLayout)
		if len(found) != 1 {
			t.Errorf("%s: %d diagnostics %s, want one; errors: %v", name, len(found), CodeIndexedPayloadLayout, tc.Errors())
			continue
		}
		if !tc.CompiledLaneRefusal(found[0]) {
			t.Errorf("%s: the refusal is not recorded as the compiled lanes'", name)
		}
		if found[0].Range.Start.Line == 0 && found[0].Range.Start.Character == 0 {
			t.Errorf("%s: the refusal has no place: %s", name, found[0].Title)
		}
		if text := found[0].Title + "\n" + adviceOf(found[0]); !strings.Contains(text, "does not name B") || strings.Contains(text, "defect of the compiler") {
			t.Errorf("%s: the refusal does not say which parameter the result leaves unbound:\n%s", name, text)
		}
		kept, _ := checkIndexedSource(t, source, false)
		if errors := kept.Errors(); len(errors) != 0 {
			t.Errorf("%s: a check that generates no code refuses the program: %v", name, errors)
		}
	}
}

// TestVariantPayloadIsTheTypeOfAConstruction: VariantPayload is the type
// a construction and an arm of the variant are checked against.
func TestVariantPayloadIsTheTypeOfAConstruction(t *testing.T) {
	tc, _ := checkIndexedSource(t, `
use: (a: Expr[i64], b: Rel[u8, i64], c: Opt[i64]): i32 = 0
main: (): i32 = 0
`, false)
	for _, c := range []struct{ symbol, variant, want string }{
		{"Expr_i64", "Int", "i64"},
		{"Expr_i64", "Id", "i64"},
		{"Expr_i64", "Flag", ""},
		{"Rel_u8_i64", "Both", "i64"},
		{"Rel_u8_i64", "Swap", "i64"},
		{"Rel_u8_i64", "Twice", ""},
		{"Opt_i64", "Some", ""},
		{"Expr_i64", "Nothing", ""},
	} {
		payload, ok := tc.VariantPayload(c.symbol, c.variant)
		got := ""
		if ok {
			got = payload.String()
		}
		if got != c.want {
			t.Errorf("VariantPayload(%s, %s) = %q, want %q", c.symbol, c.variant, got, c.want)
		}
	}
}

// TestConstructorWithoutAPositionNamesItsInstance: a constructor whose
// result fixes every index is a value of that instance where no position
// types it, and the checker records the instance for it, as it does where
// a position does (docs/spec/30-adts-patterns.md section 1a).
func TestConstructorWithoutAPositionNamesItsInstance(t *testing.T) {
	tc, program := checkIndexedSource(t, `
main: (): i32 {
  x := .Int(5)
  y := .Flag(true)
  0
}
`, false)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	want := map[string]string{"Int": "Expr_i64", "Flag": "Expr_Bool"}
	seen := 0
	var visit func(node ast.Node)
	visit = func(node ast.Node) {
		switch n := node.(type) {
		case *ast.FunctionStatement:
			visit(n.Body)
		case *ast.BlockExpression:
			visit(n.Block)
		case *ast.BlockStatement:
			for _, statement := range n.Statements {
				visit(statement)
			}
		case *ast.VariableDeclaration:
			constructor, isConstructor := n.Value.(*ast.VariantExpression)
			if !isConstructor {
				return
			}
			seen++
			symbol, recorded := tc.VariantResolution(constructor)
			if !recorded || symbol != want[constructor.Variant.Value] {
				t.Errorf(".%s: recorded instance %q (%v), want %q", constructor.Variant.Value, symbol, recorded, want[constructor.Variant.Value])
			}
		}
	}
	for _, statement := range program.Statements {
		visit(statement)
	}
	if seen != 2 {
		t.Fatalf("found %d constructors, want 2", seen)
	}
	recorded := map[string]bool{}
	for _, instance := range tc.ADTInstantiations() {
		recorded[instance.MangledName()] = true
	}
	for _, symbol := range want {
		if !recorded[symbol] {
			t.Errorf("%s is not a recorded instance", symbol)
		}
	}
}

// TestDeclarationOfAnInstanceSaysWhatItLacks: a checker that is handed
// the declaration of an instance, as the one that validates a rewritten
// program is, reads which variants it lacks from the declaration: the
// match that omits the arm is exhaustive, and the construction is refused.
func TestDeclarationOfAnInstanceSaysWhatItLacks(t *testing.T) {
	declaration := func(excluded bool) *ast.ADTType {
		return &ast.ADTType{
			Name: &ast.Identifier{Value: "Expr_i64"},
			Variants: []*ast.ADTVariant{
				{Name: &ast.Identifier{Value: "Int"}, Payload: &ast.Identifier{Value: "i64"}},
				{Name: &ast.Identifier{Value: "Flag"}, Payload: &ast.Identifier{Value: "Bool"}, Excluded: excluded},
			},
		}
	}
	match := &ast.MatchExpression{
		Scrutinee: &ast.Identifier{Value: "x"},
		Arms: []*ast.MatchArm{
			{Pattern: variantPattern("Int", &ast.BindingPattern{Name: &ast.Identifier{Value: "n"}}), Body: &ast.IntegerLiteral{Value: 1}},
		},
	}
	for _, excluded := range []bool{true, false} {
		tc := New(object.NewEnvironment())
		tc.checkADTType(declaration(excluded))
		if errors := tc.Errors(); len(errors) != 0 {
			t.Fatalf("the declaration was rejected: %v", errors)
		}
		scrutinee := &ADTType{Name: "Expr_i64"}
		tc.env.SetType("x", scrutinee)
		analysis := tc.analyzeMatch(match, scrutinee)
		if exhaustive := len(analysis.Missing) == 0; exhaustive != excluded {
			t.Errorf("excluded %v: the match without the arm is exhaustive: %v (missing %v)", excluded, exhaustive, analysis.Missing)
		}
		constructor := &ast.VariantExpression{Variant: &ast.Identifier{Value: "Flag"}, Payload: &ast.Boolean{Value: true}}
		if accepted := tc.checkVariantExpression(constructor, scrutinee) != nil; accepted == excluded {
			t.Errorf("excluded %v: the construction is accepted: %v", excluded, accepted)
		}
	}
}

// TestInstanceNamedAheadOfItsDeclarationIsMarked: a record that names an
// instance stands in a cycle with the sum type, so the instance is
// recorded before the sum's declaration is checked. The checker knows
// ahead of the first type which sums are indexed, and notes the instance
// all the same.
func TestInstanceNamedAheadOfItsDeclarationIsMarked(t *testing.T) {
	p := parser.New(layout.New(scanner.New(`
Node: type = struct { kids: []Tree[i64], flags: []Tree[Bool], n: u32 }

Tree[T]: type =
  | Leaf: i64   => Tree[i64]
  | Mark: Bool  => Tree[Bool]
  | Branch: Node => Tree[T]

main: (): i32 = 0
`)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("the case does not parse: %v", errors)
	}
	tc := New(object.NewEnvironment())
	tc.SetCompiledLaneChecks(false)
	tc.CheckProgram(program)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("the program was rejected: %v", errors)
	}
	for symbol, excluded := range map[string]string{"Tree_i64": "Mark", "Tree_Bool": "Leaf"} {
		for _, variant := range []string{"Leaf", "Mark", "Branch"} {
			if got, want := tc.VariantExcluded(symbol, variant), variant == excluded; got != want {
				t.Errorf("VariantExcluded(%s, %s) = %v, want %v", symbol, variant, got, want)
			}
		}
	}
}
