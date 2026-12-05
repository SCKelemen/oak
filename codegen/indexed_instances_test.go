package codegen

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The C backend builds the declaration of an instance itself
// (specializeADT), and marks on it the variants the instance excludes as
// the checker decided them (docs/spec/90-backend.md section 5c). It
// emits every variant all the same: the tags, the payload union and the
// constructors of an instance of an indexed sum type are those of every
// instance, so its layout does not depend on which variants it has.
func TestInstanceOfAnIndexedSumKeepsItsLayoutAndSaysItsVariants(t *testing.T) {
	const source = `
Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]
  | Id: T      => Expr[T]

Opt[U]: type =
  | Some: U
  | None

value: (e: Expr[i64]): i64 = e ?
  | .Int(n) => n
  | .Id(v) => v

flag: (e: Expr[Bool], o: Opt[i64]): i64 = e ?
  | .Flag(b) => 1
  | .Id(v) => 2

main: (): i32 = 0
`
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("parse: %v", errors)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("typecheck: %v", errors)
	}
	cg := New("main", tc)
	output, err := cg.Generate(lowering.LowerProgram(program, tc), tc)
	if err != nil {
		t.Fatalf("code generation: %v", err)
	}

	for symbol, want := range map[string][]string{"Expr_i64": {"Flag"}, "Expr_Bool": {"Int"}, "Opt_i64": nil} {
		declaration := cg.adtTypes[symbol]
		if declaration == nil {
			t.Fatalf("the backend built no declaration of %s", symbol)
		}
		var excluded []string
		for _, variant := range declaration.Variants {
			if variant.Excluded {
				excluded = append(excluded, variant.Name.Value)
			}
			if variant.Result != nil {
				t.Errorf("%s.%s states a result", symbol, variant.Name.Value)
			}
		}
		if !reflect.DeepEqual(excluded, want) {
			t.Errorf("%s marks %v as excluded, want %v", symbol, excluded, want)
		}
	}

	// Every variant is emitted for each instance, excluded or not: its
	// tag in the declaration's order, its member of the union, and its
	// constructor.
	for _, instance := range []string{"oak_Expr_i64", "oak_Expr_Bool"} {
		opening := strings.Index(output, "typedef enum "+instance+"_tag {")
		closing := strings.Index(output, "} "+instance+"_tag;")
		if opening < 0 || closing < opening {
			t.Errorf("the emitted C has no tag enum for %s", instance)
			continue
		}
		enum := output[opening:closing]
		at := -1
		for _, variant := range []string{"Int", "Flag", "Id"} {
			next := strings.Index(enum, instance+"_tag_"+variant)
			if next <= at {
				t.Errorf("%s: the tag of %s is not in the declaration's place:\n%s", instance, variant, enum)
			}
			at = next
		}
	}
	for _, text := range []string{
		"oak_Expr_i64_Flag(",
		"oak_Expr_Bool_Int(",
		"sizeof(oak_Expr_i64) == 16u",
		"sizeof(oak_Expr_Bool) == 16u",
	} {
		if !strings.Contains(output, text) {
			t.Errorf("the emitted C lacks %q", text)
		}
	}
	for _, member := range []string{"i64 Int;", "Bool Flag;"} {
		if got := strings.Count(output, member); got != 2 {
			t.Errorf("the payload member %q is emitted %d times, want once in each instance", member, got)
		}
	}
}

// The declaration the C backend builds for an instance states, for each
// variant the instance has, the payload a construction and an arm are
// checked against, and the instance is laid out with it: a result that
// names a parameter at another place than its own gives the payload the
// argument of that place (docs/spec/90-backend.md section 5c). The
// backend substituted the arguments in the declaration's order, which
// makes the payload of Swap in Rel[u8, i64] a u8 and Rel[i64, u8] sixteen
// bytes.
func TestInstanceWhoseResultMovesAParameterIsLaidOutAsItIsTyped(t *testing.T) {
	const source = `
Rel[A, B]: type =
  | Both: B => Rel[A, B]
  | Swap: A => Rel[B, A]

Tri[A, B, C]: type =
  | Keep: A  => Tri[A, B, C]
  | Left: A  => Tri[B, C, A]
  | Right: A => Tri[C, A, B]

use: (r: Rel[u8, i64], w: Rel[i64, u8], t: Tri[u8, u16, u32]): i32 = 0

main: (): i32 = 0
`
	p := parser.New(layout.New(scanner.New(source)))
	program := p.ParseProgram()
	if errors := p.Errors(); len(errors) != 0 {
		t.Fatalf("parse: %v", errors)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("typecheck: %v", errors)
	}
	cg := New("main", tc)
	output, err := cg.Generate(lowering.LowerProgram(program, tc), tc)
	if err != nil {
		t.Fatalf("code generation: %v", err)
	}
	for symbol, payloads := range map[string]map[string]string{
		"Rel_u8_i64":     {"Both": "i64", "Swap": "i64"},
		"Rel_i64_u8":     {"Both": "u8", "Swap": "u8"},
		"Tri_u8_u16_u32": {"Keep": "u8", "Left": "u32", "Right": "u16"},
	} {
		declaration := cg.adtTypes[symbol]
		if declaration == nil {
			t.Fatalf("the backend built no declaration of %s", symbol)
		}
		for _, variant := range declaration.Variants {
			stated := tc.SourceSpellingOfTypeExpression(variant.Payload)
			if stated != payloads[variant.Name.Value] {
				t.Errorf("%s.%s is declared with a payload %s, want %s", symbol, variant.Name.Value, stated, payloads[variant.Name.Value])
			}
			checked, has := tc.VariantPayload(symbol, variant.Name.Value)
			if !has || tc.SourceSpelling(checked) != stated {
				t.Errorf("%s.%s: the checker types the payload %v and the backend declares %s", symbol, variant.Name.Value, checked, stated)
			}
		}
	}
	for _, text := range []string{
		"sizeof(oak_Rel_u8_i64) == 16u",
		"sizeof(oak_Rel_i64_u8) == 8u",
		"sizeof(oak_Tri_u8_u16_u32) == 8u",
	} {
		if !strings.Contains(output, text) {
			t.Errorf("the emitted C lacks %q", text)
		}
	}
}

// A qualified constructor of a generic sum type names the template, and
// the checker's record says which instance it constructs. A template has
// no constructor in the generated C, so without that record the emitter
// has nothing to write. It wrote the template's constructor, a function
// the C never declares, and `x := Expr.Int(5)` stopped in the C compiler
// on it. The checker records the instance now
// (docs/spec/30-adts-patterns.md section 9.3), and behind the checker the
// emitter fails closed by name: OAK_UNRESOLVED_VARIANT, as the shorthand
// does. The second tree here has its constructor one column further than
// the tree the checker read, which is a tree without the record.
func TestQualifiedConstructorOfATemplateFailsClosedByName(t *testing.T) {
	const declarations = `
Expr[T]: type =
  | Int: i64   => Expr[i64]
  | Flag: Bool => Expr[Bool]

value: (e: Expr[i64]): i64 = e ?
  | .Int(n) => n

`
	// The parser reads `Expr.Int(5)` as a call of a member, and the
	// compilation rewrites it to a constructor before the check
	// (compiler/variants.go). This package stands below that pass, so the
	// one statement is rewritten here the same way.
	parse := func(source string) *ast.Program {
		t.Helper()
		p := parser.New(layout.New(scanner.New(source)))
		program := p.ParseProgram()
		if errors := p.Errors(); len(errors) != 0 {
			t.Fatalf("parse: %v", errors)
		}
		rewritten := false
		for _, statement := range program.Statements {
			function, isFunction := statement.(*ast.FunctionStatement)
			if !isFunction || function.Name == nil || function.Name.Value != "main" {
				continue
			}
			body, isBlock := function.Body.(*ast.BlockExpression)
			if !isBlock || body.Block == nil || len(body.Block.Statements) == 0 {
				t.Fatalf("the body of main is a %T", function.Body)
			}
			declaration, isDeclaration := body.Block.Statements[0].(*ast.VariableDeclaration)
			if !isDeclaration {
				t.Fatalf("the first statement of main is a %T", body.Block.Statements[0])
			}
			call, isCall := declaration.Value.(*ast.InvocationExpression)
			if !isCall || len(call.Arguments) != 1 {
				t.Fatalf("the value of x is a %T", declaration.Value)
			}
			access, isAccess := call.Function.(*ast.IndexExpression)
			if !isAccess || !access.Dot {
				t.Fatalf("the callee of the value of x is a %T", call.Function)
			}
			declaration.Value = &ast.VariantExpression{
				BaseNode: call.BaseNode,
				Token:    call.Token,
				TypeName: access.Left.(*ast.Identifier),
				Variant:  access.Index.(*ast.Identifier),
				Payload:  call.Arguments[0],
			}
			rewritten = true
		}
		if !rewritten {
			t.Fatal("the source has no main")
		}
		return program
	}
	const checked = declarations + "main: (): i32 {\n  x: Expr[i64] = Expr.Int(5)\n  value(x) == 5 ? 0 | 1\n}\n"
	const moved = declarations + "main: (): i32 {\n  x: Expr[i64] =  Expr.Int(5)\n  value(x) == 5 ? 0 | 1\n}\n"

	program := parse(checked)
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errors := tc.Errors(); len(errors) != 0 {
		t.Fatalf("typecheck: %v", errors)
	}
	output, err := New("main", tc).Generate(lowering.LowerProgram(program, tc), tc)
	if err != nil {
		t.Fatalf("code generation: %v", err)
	}
	if name := FailClosedName(output); name != "" {
		t.Errorf("the checked tree names %s", name)
	}
	if !strings.Contains(output, "oak_Expr_i64_Int(5)") || strings.Contains(output, "oak_Expr_Int(") {
		t.Errorf("the checked tree does not construct the instance:\n%s", constructions(output))
	}

	unrecorded, err := New("main", tc).Generate(lowering.LowerProgram(parse(moved), tc), tc)
	if err != nil {
		t.Fatalf("code generation of the tree without the record: %v", err)
	}
	if name := FailClosedName(unrecorded); name != "OAK_UNRESOLVED_VARIANT" {
		t.Errorf("the tree without the record names %q, want OAK_UNRESOLVED_VARIANT:\n%s", name, constructions(unrecorded))
	}
	if strings.Contains(unrecorded, "oak_Expr_Int(") {
		t.Errorf("the tree without the record calls the template's constructor:\n%s", constructions(unrecorded))
	}
}

// constructions returns the lines of emitted C that declare the local x.
func constructions(code string) string {
	var lines []string
	for _, line := range strings.Split(code, "\n") {
		if strings.Contains(line, " x ") {
			lines = append(lines, strings.TrimSpace(line))
		}
	}
	return strings.Join(lines, "\n")
}
