package codegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// generateListLiteralProgram checks and lowers source and returns the C the
// backend emits for it; reshape may edit the lowered tree first.
func generateListLiteralProgram(t *testing.T, source string, reshape func(*ast.Program)) string {
	t.Helper()
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v", p.Errors())
	}
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("the checker rejects the program: %v", errs)
	}
	lowered := lowering.LowerProgram(program, checker)
	if reshape != nil {
		reshape(lowered)
	}
	code, err := New("main", checker).Generate(lowered, checker)
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	return code
}

// A list literal that no context typed is a view of its own storage
// (docs/spec/90-backend.md section 6a): a view over an unnamed array of the
// enclosing block for a local, and over static storage at the top level.
// The binding was declared as the view and initialized with the brace form
// of an owned array, `oak_view_u8 a = { { 1, 2, 3 } }`, which gives the
// view's pointer the first element: the C compiler refuses that, except for
// a constant zero, which it takes for a null pointer, and the view was then
// empty. Measured or indexed where it stands, the literal was an unknown
// container.
func TestListLiteralWithoutAContextIsAViewOfItsOwnStorage(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		want         []string
	}{
		{"local binding", `main: (): i32 {
  a := [u8(1), u8(2), u8(3)]
  i32(a[2]) + 39
}
`, []string{"= (oak_view_u8){ (u8[]){ ((u8)( 1 )), ((u8)( 2 )), ((u8)( 3 )) }, 3 }"}},
		{"local binding that begins with zero", `main: (): i32 {
  a := [u8(0), u8(0)]
  i32_bits_u32(len(a)) + 40
}
`, []string{"= (oak_view_u8){ (u8[]){ ((u8)( 0 )), ((u8)( 0 )) }, 2 }"}},
		{"top-level binding", `TABLE := [u8(0), u8(2), u8(3)]

main: (): i32 = i32(TABLE[2]) + 39
`, []string{"oak_view_u8 TABLE = { (u8[]){ ((u8)( 0 )), ((u8)( 2 )), ((u8)( 3 )) }, 3 };"}},
		// The annotated forms of the top level were emitted the same way.
		{"top-level view of a literal", `TABLE: []u8 = [0, 2, 3]

main: (): i32 = i32(TABLE[2]) + 39
`, []string{"oak_view_u8 TABLE = { (u8[]){ 0, 2, 3 }, 3 };"}},
		{"top-level span of a literal", `BUF: [*]u8 = [1, 2, 3]

main: (): i32 {
  BUF[2] = 42
  i32(BUF[2])
}
`, []string{"oak_span_u8 BUF = { (u8[]){ 1, 2, 3 }, 3 };"}},
		{"top-level view of records", `P: type = struct { a: u8, b: u16 }

PS := [P { a: 1, b: 2 }, P { a: 40, b: 2 }]

main: (): i32 = i32(PS[1].a) + i32(PS[1].b)
`, []string{"oak_view_oak_P PS = { (oak_P[]){ { .a = 1, .b = 2 }, { .a = 40, .b = 2 } }, 2 };"}},
		// An empty view has no array to point at: the empty braces zero the
		// pointer and the length.
		{"top-level view of no elements", `E: []u8 = []

main: (): i32 = i32_bits_u32(len(E)) + 42
`, []string{"oak_view_u8 E = { {  } };"}},
		{"measured where it stands", `main: (): i32 = i32_bits_u32(len([u8(1), u8(2), u8(3)])) + 39
`, []string{"((u32)( (oak_view_u8){ (u8[]){ ((u8)( 1 )), ((u8)( 2 )), ((u8)( 3 )) }, 3 } ).len)"}},
		{"indexed where it stands", `main: (): i32 = i32([u8(1), u8(2), u8(42)][2])
`, []string{"oak_view_index_u8( (oak_view_u8){ (u8[]){ ((u8)( 1 )), ((u8)( 2 )), ((u8)( 42 )) }, 3 }, (u64)( 2 ) )"}},
		// oak_0index is a macro: the literal is parenthesized, or the
		// preprocessor splits it at its commas.
		{"owned array indexed where it stands", `pick: (i: u32): u8 = [3]u8{1, 2, 42}[i]

main: (): i32 = i32(pick(2))
`, []string{"oak_0index( ( (oak_arr_u8_3){ { 1, 2, 42 } } ).v, 3, (u64)( i ) )"}},
		{"owned array measured where it stands", `main: (): i32 = i32_bits_u32(len([3]u8{1, 2, 3})) + 39
`, []string{"((void)((oak_arr_u8_3){ { 1, 2, 3 } }), 3)"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code := generateListLiteralProgram(t, tc.source, nil)
			for _, want := range tc.want {
				if !strings.Contains(code, want) {
					t.Errorf("the emitted C lacks %q", want)
				}
			}
			if strings.Contains(code, "OAK_UNSUPPORTED") {
				t.Errorf("the emitted C holds an unsupported marker:\n%s", linesContaining(code, "OAK_UNSUPPORTED"))
			}
			// The brace form of an owned array, as the initializer of a view
			// that has elements.
			for _, line := range strings.Split(code, "\n") {
				if (strings.Contains(line, "oak_view_") || strings.Contains(line, "oak_span_")) && strings.Contains(line, "= { { ") && !strings.Contains(line, "= { {  } }") {
					t.Errorf("a view is initialized as an owned array: %s", strings.TrimSpace(line))
				}
			}
		})
	}
}

// linesContaining returns the lines of text that hold fragment.
func linesContaining(text, fragment string) string {
	var found []string
	for _, line := range strings.Split(text, "\n") {
		if strings.Contains(line, fragment) {
			found = append(found, strings.TrimSpace(line))
		}
	}
	return strings.Join(found, "\n")
}

// A view or a span declared over a list literal that reaches the backend
// without a shape is still a view of the literal's storage: the backend
// reads the shape off the declaration (borrowedLiteralDeclaration). The
// checker and the lowering give every such literal its shape today, so the
// trees here have it taken away.
func TestViewDeclaredOverAnUnshapedLiteralIsItsStorage(t *testing.T) {
	unshape := func(name string) func(*ast.Program) {
		return func(program *ast.Program) {
			found := false
			strip := func(decl *ast.VariableDeclaration) {
				if literal, isLiteral := decl.Value.(*ast.ArrayLiteral); isLiteral && decl.Name.Value == name {
					bare := *literal
					bare.Type = nil
					decl.Value = &bare
					found = true
				}
			}
			for _, stmt := range program.Statements {
				switch s := stmt.(type) {
				case *ast.VariableDeclaration:
					strip(s)
				case *ast.FunctionStatement:
					body, isBlock := s.Body.(*ast.BlockExpression)
					if !isBlock {
						continue
					}
					for _, inner := range body.Block.Statements {
						if decl, isDecl := inner.(*ast.VariableDeclaration); isDecl {
							strip(decl)
						}
					}
				}
			}
			if !found {
				panic("no declaration of " + name + " over a list literal")
			}
		}
	}
	for _, tc := range []struct{ name, source, binding, want string }{
		{"local view", `main: (): i32 {
  a: []u8 = [0, 2, 42]
  i32(a[2])
}
`, "a", "= (oak_view_u8){ (u8[]){ 0, 2, 42 }, 3 }"},
		{"local span", `main: (): i32 {
  b: [*]u8 = [0, 2, 3]
  b[2] = 42
  i32(b[2])
}
`, "b", "= (oak_span_u8){ (u8[]){ 0, 2, 3 }, 3 }"},
		{"top-level view", `TABLE: []u8 = [0, 2, 42]

main: (): i32 = i32(TABLE[2])
`, "TABLE", "oak_view_u8 TABLE = { (u8[]){ 0, 2, 42 }, 3 };"},
		// An owned array is declared with the brace form whatever its
		// literal carries.
		{"local array", `main: (): i32 {
  c: [3]u8 = [0, 2, 42]
  i32(c[2])
}
`, "c", "oak_arr_u8_3 c = { { 0, 2, 42 } }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			code := generateListLiteralProgram(t, tc.source, unshape(tc.binding))
			if !strings.Contains(code, tc.want) {
				t.Fatalf("the emitted C lacks %q:\n%s", tc.want, linesContaining(code, " "+tc.binding+" "))
			}
		})
	}
}
