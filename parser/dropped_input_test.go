package parser

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/token"
)

// Source text is never dropped (docs/spec/15-diagnostics.md section 10): a
// statement or an expression the parser cannot finish is a syntax error at
// the token where it stopped, never an absent node. The review found the
// parser deleting `return ,` and the program building without the return.
//
// The tests hold the rule four ways: the invariant over a table of malformed
// sources and their well-formed neighbors; the diagnostic each malformed
// source raises; the tree a failed child leaves behind; and the guard behind
// the productions. FuzzParse (fuzz_test.go) starts from the same sources and
// holds the tree half of the invariant on arbitrary input.

// malformedInputs each hold one statement or expression the grammar cannot
// finish. The first group used to parse without a diagnostic, the construct
// gone from the tree; the second group was reported by a caller further out,
// away from the mistake, or without a code.
var malformedInputs = []struct {
	name       string
	input      string
	statements int    // the statements the source holds, the malformed one included
	code       string // the diagnostic the mistake raises
	line       int    // its 1-based position: the token where the parser stops
	column     int
	message    string // a fragment of the current wording
}{
	// Dropped without a diagnostic.
	{"return before a comma", "f: (c: Bool): i32 {\n  c ? { return , }\n  7\n}\n\nmain: (): i32 = f(true) == 7 ? 0 | 1\n", 5, CodeExpectedExpression, 2, 16, "expected a value after 'return'"},
	{"return before a declaration operator", "main: (): i32 {\n  return := 1\n  0\n}\n", 3, CodeExpectedExpression, 2, 10, "expected a value after 'return'"},
	{"refinement without a predicate", "Small: type = u32 where ,\nmain: (): i32 = 0\n", 2, CodeExpectedExpression, 1, 25, "expected a predicate after 'where'"},
	{"fn signature before a comma", "fn helper(): i32 ,\nmain: (): i32 = 0\n", 2, CodeExpectedExpression, 1, 18, "expected a function body after the signature"},
	{"match arm without a body", "f: (x: u32): i32 {\n  y: i32 = x ? | 1 => ,\n  y\n}\n", 3, CodeExpectedExpression, 2, 23, "expected an arm body after the arrow"},
	{"braced match arm without a body", "f: (x: u32): i32 {\n  x ? { | 1 => , }\n  0\n}\n", 3, CodeExpectedExpression, 2, 16, "expected an arm body after the arrow"},
	{"variant payload that is a comma", "f: (): i32 {\n  g(.Some(,))\n  0\n}\n", 3, CodeExpectedExpression, 2, 11, "expected a variant payload after '('"},
	{"array type without its bracket", "value: [3 u8\nmain: (): i32 = 0\n", 2, CodeUnexpectedToken, 1, 11, "expected next token to be ']'"},
	{"symbolic array length without its bracket", "f: (): i32 {\n  n: [m u8\n  0\n}\n", 3, CodeUnexpectedToken, 2, 9, "expected next token to be ']'"},
	{"array type that begins with a comma", "f: (): i32 {\n  units: [ , u16\n  0\n}\n", 3, CodeUnexpectedToken, 2, 12, "expected an array length, '*' or ']' after '[' in a type, found ','"},
	{"pub before a semicolon", "pub ;\nmain: (): i32 = 0\n", 2, CodeUnexpectedToken, 1, 5, "pub must be followed by a declaration"},
	{"operator marker before a semicolon", "operator(+) ;\nmain: (): i32 = 0\n", 2, CodeUnexpectedToken, 1, 13, "operator(+) must be followed by a function declaration"},
	{"interface method without a receiver", "Reader: interface = fn ( ) read(buf: [*]u8) -> u32\nmain: (): i32 = 0\n", 2, CodeUnexpectedToken, 1, 26, "expected the receiver name of an interface method, found ')'"},

	// Reported, but by a caller further out or without a code.
	{"empty variant payload", "f: (): i32 {\n  x: Option = .Some()\n  0\n}\n", 3, CodeExpectedExpression, 2, 21, "expected a variant payload after '('"},
	{"conditional without its second branch", "f: (c: Bool): i32 {\n  x: i32 = c ? 1 | ,\n  x\n}\n", 3, CodeExpectedExpression, 2, 20, "expected a branch of the '?' conditional"},
	{"parentheses around a comma", "f: (): i32 {\n  x: i32 = (,)\n  x\n}\n", 3, CodeExpectedExpression, 2, 13, "expected an expression after '('"},
	{"index without an expression", "f: (a: [4]u8): u8 {\n  a[]\n}\n", 2, CodeExpectedExpression, 2, 5, "expected an index after '['"},
	{"slice bound that is a comma", "f: (a: [4]u8): u8 {\n  b: []u8 = a[1:,]\n  0\n}\n", 3, CodeExpectedExpression, 2, 17, "expected a slice bound after ':'"},
	{"type argument that is a parenthesis", "x := f[u8, )]\n", 1, CodeExpectedExpression, 1, 12, "expected a type argument after comma"},
	{"type arguments that end in a comma", "x := f[u8, ]\n", 1, CodeExpectedExpression, 1, 12, "expected a type argument after comma"},
	{"fn receiver without its type", "fn (self) read(): i32 = 0\nmain: (): i32 = 0\n", 2, CodeUnexpectedToken, 1, 9, "expected next token to be ':'"},
	{"law without its argument", "operator(+) add: (a: i32, b: i32): i32 laws { identity(,) } = a + b\nmain: (): i32 = 0\n", 2, CodeExpectedExpression, 1, 56, "expected the law's argument after '('"},
	{"protocol guard that is a comma", "Door: protocol = {\n  initial Closed\n  open: Closed -> Open when ,\n}\nmain: (): i32 = 0\n", 2, CodeExpectedExpression, 3, 29, "expected a guard after 'when'"},
	{"liveness without a target", "Door: protocol = {\n  initial Closed\n  open: Closed -> Open\n  eventually ,\n}\nmain: (): i32 = 0\n", 2, CodeExpectedExpression, 4, 14, "expected a state or a condition after 'eventually'"},
	{"liveness arrow without a target", "Door: protocol = {\n  initial Closed\n  open: Closed -> Open\n  eventually Closed -> ,\n}\nmain: (): i32 = 0\n", 2, CodeExpectedExpression, 4, 24, "expected a state or a condition after '->'"},
}

// wellFormedNeighbors are the same constructs written correctly, and the
// optional forms beside them: nothing here is a diagnostic. `;` is the empty
// statement and holds none (docs/spec/10-syntax.md section 5). A `return` is
// lowered when its function ends (parser/return.go), which moves the
// statements after it; the guard clause below is a shape the lowering keeps
// count of, `7` nested into the arm that did not return.
var wellFormedNeighbors = []struct {
	name       string
	input      string
	statements int
}{
	{"return in a guard clause", "f: (c: Bool): i32 {\n  c ? { return 1 }\n  7\n}\n\nmain: (): i32 = f(true) == 1 ? 0 | 1\n", 5},
	{"return as the tail", "main: (): i32 {\n  return 1\n}\n", 2},
	{"refinement", "Small: type = u32 where value < 10\nmain: (): i32 = 0\n", 2},
	{"fn with an expression body", "fn helper(): i32 7\nmain: (): i32 = 0\n", 2},
	{"fn without a definition", "fn helper(): i32;\nmain: (): i32 = 0\n", 2},
	{"match arms", "f: (x: u32): i32 {\n  y: i32 = x ? | 1 => 3 | _ => 2\n  y\n}\n", 3},
	{"braced match arms", "f: (x: u32): i32 {\n  x ? { | 1 => 3 | _ => 2 }\n}\n", 2},
	{"variants with and without a payload", "f: (): i32 {\n  g(.Some(1))\n  g(.None)\n  0\n}\n", 4},
	{"conditionals with one and two branches", "f: (c: Bool): i32 {\n  x: i32 = c ? 1 | 2\n  c ? { x = 3 }\n  x\n}\n", 5},
	{"index, slices and a group", "f: (a: [4]u8): u8 {\n  b: []u8 = a[1:]\n  c: []u8 = a[:]\n  d: []u8 = a[:2]\n  (a[0])\n}\n", 5},
	{"type arguments", "x := f[u8, u16](1)\nr: Ring[u8, 16] = make()\n", 2},
	{"array types", "value: [3]u8\nunits: []u16\nf: (v: [*]u8, n: [N]u8): u32 = len(v)\n", 3},
	{"pub and operator declarations", "pub x: i32 = 1\noperator(+) add: (a: i32, b: i32): i32 laws { identity(0) } = a + b\n", 2},
	{"interface and receiver", "Reader: interface = fn (self) read(buf: [*]u8) -> u32\nfn (r: Reader) get(): i32 = 0\n", 2},
	{"protocol with a guard and liveness", "Door: protocol = {\n  initial Closed\n  open: Closed -> Open when true\n  eventually Open\n  eventually Closed -> Open\n}\nmain: (): i32 = 0\n", 2},
	{"empty statements", "main: (): i32 = { ; x: i32 = 40; x + 2 }\n", 3},
	{"assignment and discard", "f: (): i32 {\n  x: i32 = 1\n  x = 2\n  _ = x\n  x\n}\n", 5},
	{"literal pattern", "f: (x: u64): i32 {\n  x ? | 200 => 1 | _ => 2\n}\n", 2},
	{"tag schema", "json: tag = { name: string }\n", 1},
}

// parseInput parses input as compilation does, through the layout
// normalizer, or over the raw tokens as the tools that skip layout do.
func parseInput(input string, normalize bool) (*ast.Program, *Parser) {
	var src token.Source = scanner.New(input)
	if normalize {
		src = layout.New(src)
	}
	p := New(src)
	return p.ParseProgram(), p
}

// The invariant: a parse without a diagnostic dropped nothing, so its tree
// has no missing child and holds as many statements as the source; a parse
// with one leaves a tree that still prints, which is what a tool that walks
// an erroneous buffer needs of it.
func TestNoDiagnosticMeansNoDroppedInput(t *testing.T) {
	for _, tc := range malformedInputs {
		t.Run("malformed/"+tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				program, p := parseInput(tc.input, normalize)
				requireNoDroppedInput(t, fmt.Sprintf("layout=%v", normalize), program, p, tc.statements)
			}
		})
	}
	for _, tc := range wellFormedNeighbors {
		t.Run("well formed/"+tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				program, p := parseInput(tc.input, normalize)
				if errs := p.Errors(); len(errs) != 0 {
					t.Errorf("layout=%v: a well-formed source is rejected: %v", normalize, errs)
					continue
				}
				requireNoDroppedInput(t, fmt.Sprintf("layout=%v", normalize), program, p, tc.statements)
			}
		})
	}
}

// Each malformed source is a coded syntax error at the token where the
// parser stops, with and without layout, whatever else recovery reports.
func TestMalformedInputIsReportedWhereItStops(t *testing.T) {
	for _, tc := range malformedInputs {
		t.Run(tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				_, p := parseInput(tc.input, normalize)
				found := false
				for _, d := range p.Diagnostics() {
					if string(d.Code) == tc.code && strings.Contains(d.Message, tc.message) &&
						d.Range.Start.Line+1 == tc.line && d.Range.Start.Character+1 == tc.column {
						found = true
					}
				}
				if !found {
					t.Errorf("layout=%v: want %s %q at %d:%d, got:", normalize, tc.code, tc.message, tc.line, tc.column)
					for _, d := range p.Diagnostics() {
						t.Errorf("  %s %d:%d %s", d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
					}
				}
			}
		})
	}
}

// A node whose required child failed to parse is not kept. The child's own
// diagnostic stands, and the tree holds no assignment without a value, no
// declaration with neither a type nor a value, no parameter without a type
// and no typed-nil statement for a tool to trip on.
func TestFailedChildLeavesNoPartialNode(t *testing.T) {
	cases := []struct{ name, input, message string }{
		{"assignment without a value", "f: (): i32 {\n  x: i32 = 1\n  x = )\n  x\n}\n", "expected value expression after ="},
		{"discard without a value", "f: (): i32 {\n  _ = )\n  0\n}\n", "expected value expression after ="},
		{"inferred declaration without a value", "f: (): i32 {\n  x := )\n  0\n}\n", "expected value expression after :="},
		{"function literal parameter without a type", "inc := fn(x: ,): i32 = x + 1\n", "unexpected token in type expression"},
		{"interface method parameter without a type", "Reader: interface = fn (self) read(buf: ,) -> u32\n", "unexpected token in type expression"},
		{"receiver without a type", "fn (r: ,) get(): i32 = 0\n", "unexpected token in type expression"},
		{"literal pattern out of range", "f: (x: u64): i32 {\n  x ? | 99999999999999999999 => 1 | _ => 2\n}\n", "integer literal out of range"},
		{"type argument out of range", "r: Ring[u8, 99999999999999999999] = make()\n", "integer literal out of range"},
		{"import argument out of range", "m := import(\"a/b\")[99999999999999999999]\n", "integer literal out of range"},
		{"tag declaration without a schema", "json: tag = ,\nmain: (): i32 = 0\n", "expected next token to be '{'"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, normalize := range []bool{false, true} {
				program, p := parseInput(tc.input, normalize)
				if !strings.Contains(strings.Join(p.Errors(), "\n"), tc.message) {
					t.Errorf("layout=%v: want %q among the errors, got %v", normalize, tc.message, p.Errors())
				}
				for _, missing := range missingChildren(program) {
					t.Errorf("layout=%v: the tree keeps a partial node: %s", normalize, missing)
				}
				if err := treePrints(program); err != nil {
					t.Errorf("layout=%v: String() on the tree panics: %v", normalize, err)
				}
			}
		})
	}
}

// requireStatement is the guard behind the productions: a statement that
// came back nil without an error of its own is reported at the token where
// the parser stands; a production that said why, and the empty statement,
// are left alone.
func TestRequireStatementReportsASilentProduction(t *testing.T) {
	p := New(scanner.New("alpha beta"))
	start, mark := p.currentToken, p.diagnosticMark()
	p.nextToken() // a production that consumed `alpha` and gave up at `beta`
	p.requireStatement(start, mark)
	diags := p.Diagnostics()
	if len(diags) != 1 {
		t.Fatalf("want one diagnostic for a statement dropped in silence, got %v", p.Errors())
	}
	d := diags[0]
	if string(d.Code) != CodeUnexpectedToken || d.Range.Start.Line+1 != 1 || d.Range.Start.Character+1 != 7 || !strings.Contains(d.Message, "unexpected 'beta'") {
		t.Errorf("want %s at 1:7 naming 'beta', got %s at %d:%d (%s)", CodeUnexpectedToken, d.Code, d.Range.Start.Line+1, d.Range.Start.Character+1, d.Message)
	}

	mark = p.diagnosticMark()
	p.addErrorAtCurrentToken("the production's own error")
	p.requireStatement(start, mark)
	if got := len(p.Diagnostics()); got != 2 {
		t.Errorf("a production that reported its failure is reported again: %v", p.Errors())
	}

	empty := New(scanner.New(";"))
	empty.requireStatement(empty.currentToken, empty.diagnosticMark())
	if errs := empty.Errors(); len(errs) != 0 {
		t.Errorf("the empty statement is no dropped statement: %v", errs)
	}
}

// requireNoDroppedInput holds the invariant for one parse of a source that
// holds the given number of statements.
func requireNoDroppedInput(t *testing.T, label string, program *ast.Program, p *Parser, statements int) {
	t.Helper()
	if len(p.Errors()) != 0 {
		if err := treePrints(program); err != nil {
			t.Errorf("%s: String() on the tree of a rejected source panics: %v", label, err)
		}
		return
	}
	for _, missing := range missingChildren(program) {
		t.Errorf("%s: no diagnostic, yet the tree is incomplete: %s", label, missing)
	}
	if got := statementCount(program); got != statements {
		t.Errorf("%s: no diagnostic, yet the tree holds %d statement(s) and the source %d: input was dropped", label, got, statements)
	}
}

// treePrints reports the panic of String() on the tree, if any.
func treePrints(program *ast.Program) (err error) {
	defer func() {
		if recovered := recover(); recovered != nil {
			err = fmt.Errorf("%v", recovered)
		}
	}()
	_ = program.String()
	return nil
}

// requiredChildren are, per node, the children it is never without: the
// grammar always supplies them, and ast's String methods and the later
// phases read them without a nil check. Every other child is optional: an
// initializer, a variant's payload, a slice bound, a receiver. A declaration
// has a type, a value or both, which missingChildren checks beside these.
var requiredChildren = map[string][]string{
	"ExpressionStatement":      {"Expression"},
	"VariableDeclaration":      {"Name"},
	"AssignmentStatement":      {"Name", "Value"},
	"IndexAssignmentStatement": {"Target", "Value"},
	"WhileStatement":           {"Condition", "Body"},
	"UnsafeBlock":              {"Body"},
	"FunctionStatement":        {"Name"},
	"FunctionParameter":        {"Name", "Type"},
	"FunctionLiteral":          {"Body"},
	"TypeParameter":            {"Name"},
	"ADTType":                  {"Name"},
	"ADTVariant":               {"Name"},
	"InterfaceType":            {"Name"},
	"InterfaceMethod":          {"Name", "ReturnType"},
	"TagDeclaration":           {"Name", "Schema"},
	"LiteralsDeclaration":      {"Name"},
	"ProtocolDeclaration":      {"Name"},
	"ProtocolTransition":       {"Name", "From", "To"},
	"ProtocolFairness":         {"Step"},
	"ProtocolLiveness":         {"Target"},
	"ProtocolFact":             {"Name"},
	"ProtocolParameterMode":    {"Name"},
	"PackageStatement":         {"Name"},
	"ModuleDeclaration":        {"Name", "Body"},
	"ImportStatement":          {"Path"},
	"ImportExpression":         {"Path"},
	"PrefixExpression":         {"Right"},
	"InfixExpression":          {"Left", "Right"},
	"IndexExpression":          {"Left", "Index"},
	"SliceExpression":          {"Seq"},
	"InvocationExpression":     {"Function"},
	"MatchExpression":          {"Scrutinee", "Arms"},
	"MatchArm":                 {"Pattern", "Body"},
	"BlockExpression":          {"Block"},
	"TryExpression":            {"Operand"},
	"QuantifierExpression":     {"Body"},
	"FieldAccessorExpression":  {"Field"},
	"VariantExpression":        {"Variant"},
	"BindingPattern":           {"Name"},
	"LiteralPattern":           {"Value"},
	"VariantPattern":           {"Variant"},
	"RecordField":              {"Value"},
	"FieldTag":                 {"Value"},
}

const astPackage = "github.com/SCKelemen/oak/ast"

// missingChildren walks the tree and lists what a complete tree never has:
// a required child that is absent, and a nil element in a list of nodes. A
// nil pointer inside a node interface counts as nil: it passes a `!= nil`
// check and fails at its first use.
func missingChildren(program *ast.Program) []string {
	var missing []string
	visited := map[uintptr]bool{}
	absent := func(v reflect.Value) bool {
		switch v.Kind() {
		case reflect.Pointer:
			return v.IsNil()
		case reflect.Interface:
			return v.IsNil() || (v.Elem().Kind() == reflect.Pointer && v.Elem().IsNil())
		case reflect.Slice:
			return v.Len() == 0
		}
		return false
	}
	var walk func(v reflect.Value, where string)
	walk = func(v reflect.Value, where string) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() || visited[v.Pointer()] {
				return
			}
			visited[v.Pointer()] = true
			walk(v.Elem(), where)
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem(), where)
			}
		case reflect.Struct:
			node := v.Type()
			if node.PkgPath() != astPackage {
				return // a token: it holds no node
			}
			for _, name := range requiredChildren[node.Name()] {
				if absent(v.FieldByName(name)) {
					missing = append(missing, node.Name()+"."+name+" is absent")
				}
			}
			if node.Name() == "VariableDeclaration" && absent(v.FieldByName("Type")) && absent(v.FieldByName("Value")) {
				missing = append(missing, "VariableDeclaration has neither a type nor a value")
			}
			for i := 0; i < v.NumField(); i++ {
				walk(v.Field(i), node.Name()+"."+node.Field(i).Name)
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				element := v.Index(i)
				if element.Kind() != reflect.Slice && absent(element) {
					missing = append(missing, fmt.Sprintf("%s[%d] is nil", where, i))
					continue
				}
				walk(element, where)
			}
		case reflect.Map:
			for iter := v.MapRange(); iter.Next(); {
				if absent(iter.Value()) {
					missing = append(missing, fmt.Sprintf("%s[%v] is nil", where, iter.Key()))
					continue
				}
				walk(iter.Value(), where)
			}
		}
	}
	walk(reflect.ValueOf(program), "Program")
	return missing
}

// statementCount is the number of statements the tree holds: the elements
// of every statement list, the program's and each block's.
func statementCount(program *ast.Program) int {
	statement := reflect.TypeOf((*ast.Statement)(nil)).Elem()
	count := 0
	visited := map[uintptr]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() || visited[v.Pointer()] {
				return
			}
			visited[v.Pointer()] = true
			walk(v.Elem())
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			if v.Type().PkgPath() != astPackage {
				return
			}
			for i := 0; i < v.NumField(); i++ {
				walk(v.Field(i))
			}
		case reflect.Slice:
			if v.Type().Elem() == statement {
				count += v.Len()
			}
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			for iter := v.MapRange(); iter.Next(); {
				walk(iter.Value())
			}
		}
	}
	walk(reflect.ValueOf(program))
	return count
}
