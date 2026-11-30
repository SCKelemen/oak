package typechecker

import (
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A diagnostic that names a type spells it as the source writes it
// (docs/spec/15-diagnostics.md §4). The checker knows an instance of a
// generic declaration by the symbol of its specialization, and that is how
// the type prints: Box[u8] is Box_u8, and the refinement IrqId[4] is
// IrqId_4. SourceSpelling is the one spelling a diagnostic takes, from the
// checker's record of the instantiation: the template applied to its
// arguments, at any nesting, and under an array, a view or a span. The
// layout stages, which know a type by its name or by a type expression of a
// specialized declaration, take the same spelling through
// SourceSpellingOfName and SourceSpellingOfTypeExpression.
const sourceSpellingProgram = `Box[A]: type = struct { a: A }
Opt[T]: type = Some: T | None
Table[T, N: u32]: type = struct { head: u32, slots: [N]T }
IrqId[N: u32]: type = u16 where value < N
Slot: type = u16 where value < u16(4)
Box_u16: type = struct { a: u16 }
Point: type = struct { x: u8, y: u8 }
keep[T]: (x: T): T = x
use: (a: Box[u8], b: Opt[Box[u8]], c: [4]Opt[u8], d: []Box[Opt[u8]], e: [*]Table[u8, 4], f: IrqId[4], g: Box[u16], h: Box_u16, i: Point, j: [2]Slot, k: string, l: [2][3]Box[Opt[u8]]): u8 = keep(a).a
`

func TestSourceSpellingIsTheApplicationTheSourceWrites(t *testing.T) {
	tc := setupTypeChecker(sourceSpellingProgram)
	program := parseProgram(sourceSpellingProgram)
	tc.CheckProgram(program)
	if len(tc.Errors()) != 0 {
		t.Fatalf("unexpected errors: %v", tc.Errors())
	}
	var use *ast.FunctionStatement
	for _, statement := range program.Statements {
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name.Value == "use" {
			use = function
		}
	}
	if use == nil {
		t.Fatal("the program declares no function use")
	}
	// Each parameter's type: what the type itself prints, and what a
	// diagnostic prints for it.
	want := map[string][2]string{
		"a": {"Box_u8", "Box[u8]"},
		"b": {"Opt[Box_u8]", "Opt[Box[u8]]"},
		"c": {"[4]Opt[u8]", "[4]Opt[u8]"},
		"d": {"[]Box_Opt_u8", "[]Box[Opt[u8]]"},
		"e": {"[*]Table_u8_4", "[*]Table[u8, 4]"},
		"f": {"IrqId_4", "IrqId[4]"},
		// Box_u16 is a record the program declares, so the instance
		// Box[u16] has the reserved symbol and Box_u16 is itself.
		"g": {"__oak_spec__Box__u16__", "Box[u16]"},
		"h": {"Box_u16", "Box_u16"},
		"i": {"Point", "Point"},
		"j": {"[2]Slot", "[2]Slot"},
		"k": {"string", "string"},
		"l": {"[2][3]Box_Opt_u8", "[2][3]Box[Opt[u8]]"},
	}
	if len(use.Parameters) != len(want) {
		t.Fatalf("use has %d parameters, want %d", len(use.Parameters), len(want))
	}
	for _, parameter := range use.Parameters {
		typ := tc.parseTypeExpression(parameter.Type)
		if typ == nil {
			t.Fatalf("parameter %s: no type", parameter.Name.Value)
		}
		printed, spelled := fmt.Sprint(typ), tc.SourceSpelling(typ)
		if expect := want[parameter.Name.Value]; printed != expect[0] || spelled != expect[1] {
			t.Errorf("parameter %s: the type prints %q and is spelled %q, want %q and %q", parameter.Name.Value, printed, spelled, expect[0], expect[1])
		}
	}

	// A name of the checked program: the symbol of an instance is the
	// application, of a type and of a function alike, and every other name
	// is itself, whatever it looks like.
	for name, spelling := range map[string]string{
		"Box_u8":                 "Box[u8]",
		"Box_Opt_u8":             "Box[Opt[u8]]",
		"Table_u8_4":             "Table[u8, 4]",
		"IrqId_4":                "IrqId[4]",
		"keep_Box_u8":            "keep[Box[u8]]",
		"__oak_spec__Box__u16__": "Box[u16]",
		"Box_u16":                "Box_u16",
		"Point":                  "Point",
		"Slot":                   "Slot",
		"u8":                     "u8",
		"Box_u32":                "Box_u32",
		"":                       "",
	} {
		if got := tc.SourceSpellingOfName(name); got != spelling {
			t.Errorf("SourceSpellingOfName(%q) = %q, want %q", name, got, spelling)
		}
	}

	// The symbols the checker chose, each with its application: what a
	// test of the diagnostics looks for in a message
	// (compiler/diagnostic_hygiene_test.go). A declared name is not one.
	symbols := tc.InstanceSymbols()
	for symbol, application := range map[string]string{
		"Box_u8":                 "Box[u8]",
		"Box_Opt_u8":             "Box[Opt[u8]]",
		"Table_u8_4":             "Table[u8, 4]",
		"IrqId_4":                "IrqId[4]",
		"keep_Box_u8":            "keep[Box[u8]]",
		"__oak_spec__Box__u16__": "Box[u16]",
	} {
		if symbols[symbol] != application {
			t.Errorf("InstanceSymbols()[%q] = %q, want %q (all: %v)", symbol, symbols[symbol], application, symbols)
		}
	}
	for _, declared := range []string{"Box_u16", "Point", "Slot", "Box", "Opt", "use", "keep"} {
		if application, listed := symbols[declared]; listed {
			t.Errorf("InstanceSymbols() lists the declared name %q as the instance %q", declared, application)
		}
	}
}

// The layout model reads the declarations, where a field of an instance is
// typed by the symbol of another instance and an array, a view or a span is
// written around it. The same spelling serves there.
func TestSourceSpellingOfTypeExpression(t *testing.T) {
	tc := setupTypeChecker(sourceSpellingProgram)
	tc.CheckProgram(parseProgram(sourceSpellingProgram))
	if len(tc.Errors()) != 0 {
		t.Fatalf("unexpected errors: %v", tc.Errors())
	}
	name := func(value string) ast.Expression { return &ast.Identifier{Value: value} }
	array := func(index, element ast.Expression) ast.Expression {
		return &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element, Index: index}
	}
	apply := func(template string, args ...ast.Expression) ast.Expression {
		expr := name(template)
		for _, arg := range args {
			expr = &ast.IndexExpression{TypeForm: ast.IndexGenericType, Left: expr, Index: arg}
		}
		return expr
	}
	four := &ast.IntegerLiteral{Value: 4}
	for _, tt := range []struct {
		expr ast.Expression
		want string
	}{
		{name("Box_u8"), "Box[u8]"},
		{name("Box_Opt_u8"), "Box[Opt[u8]]"},
		{name("Box_u16"), "Box_u16"},
		{name("u8"), "u8"},
		{array(four, name("Box_u8")), "[4]Box[u8]"},
		{array(name(""), name("Box_Opt_u8")), "[]Box[Opt[u8]]"},
		{array(name("*"), name("Table_u8_4")), "[*]Table[u8, 4]"},
		{array(four, array(four, name("IrqId_4"))), "[4][4]IrqId[4]"},
		// An application the source wrote is the instance the checker
		// recorded for it, and an application of anything else is spelled
		// argument by argument.
		{apply("Box", name("u8")), "Box[u8]"},
		{apply("Box", apply("Opt", name("u8"))), "Box[Opt[u8]]"},
		{apply("Table", name("u8"), four), "Table[u8, 4]"},
		{apply("IrqId", four), "IrqId[4]"},
		{apply("Atomic", name("u32")), "Atomic[u32]"},
		{apply("Unknown", name("Box_u8")), "Unknown[Box[u8]]"},
		{array(four, apply("Box", name("u8"))), "[4]Box[u8]"},
		{nil, ""},
	} {
		if got := tc.SourceSpellingOfTypeExpression(tt.expr); got != tt.want {
			printed := "<nil>"
			if tt.expr != nil {
				printed = tt.expr.String()
			}
			t.Errorf("SourceSpellingOfTypeExpression(%s) = %q, want %q", printed, got, tt.want)
		}
	}
}
