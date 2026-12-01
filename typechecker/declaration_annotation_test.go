package typechecker

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// The checked type of an unannotated binding is spelled as the annotation
// its author could have written (docs/spec/90-backend.md section 6a): the
// spelling is the type syntax the parser builds for that annotation.
func TestDeclarationAnnotationSpellsBindingTypes(t *testing.T) {
	u8 := &PrimitiveType{Name: "u8"}
	option := &GenericType{Name: "Option", TypeArgs: []Type{u8}}
	shape := &RecordType{Fields: map[string]Type{"a": u8, "b": &StringType{}}, Order: []string{"a", "b"}}
	for name, tc := range map[string]struct {
		typ  Type
		want string
	}{
		"string":             {&StringType{}, "string"},
		"encoded string":     {&StringType{Encoding: "Ascii"}, "Str[Ascii]"},
		"generic instance":   {option, "Option[u8]"},
		"two type arguments": {&GenericType{Name: "Result", TypeArgs: []Type{u8, &ADTType{Name: "Overflow"}}}, "Result[u8, Overflow]"},
		"narrowed variant":   {&NarrowedADTVariantType{ADTName: "Opt", VariantName: "Some"}, "Opt"},
		"narrowed instance":  {&NarrowedADTVariantType{ADTName: "Option", VariantName: "Some", TypeArgs: []Type{u8}}, "Option[u8]"},
		"c library":          {&CType{Name: "Ptr"}, "c.Ptr"},
		"simd library":       {&SimdType{Name: "U8x16"}, "simd.U8x16"},
		"never":              {&NeverType{}, "never"},
		"mmio handle":        {&MmioRegisterType{}, "u64"},
		"function":           {&FunctionType{Parameters: []Type{u8, option}, ReturnType: &StringType{}}, "(u8, Option[u8]) -> string"},
		"procedure":          {&FunctionType{Parameters: []Type{u8}, ReturnType: &UnitType{}}, "(u8) -> ()"},
		"anonymous record":   {shape, "{ a: u8, b: string }"},
		"unit":               {&UnitType{}, "()"},
		"array of unit":      {&ArrayType{ElementType: &UnitType{}, Length: 2}, "[2]()"},
		"array":              {&ArrayType{ElementType: option, Length: 2}, "[2]Option[u8]"},
		"view":               {&ArrayType{ElementType: &StringType{}, IsSlice: true, Length: -1}, "[]string"},
		"span":               {&ArrayType{ElementType: &SimdType{Name: "U8x16"}, IsSpan: true, Length: -1, Align: 16}, "[* align 16]simd.U8x16"},
		"array of arrays":    {&ArrayType{ElementType: &ArrayType{ElementType: option, Length: 2}, Length: 3}, "[3][2]Option[u8]"},
		// An instance at an argument that has no name is its application
		// over the argument's own syntax (structural_atoms.go).
		"instance over a view":      {&GenericType{Name: "Option", TypeArgs: []Type{&ArrayType{ElementType: u8, IsSlice: true, Length: -1}}}, "Option[[]u8]"},
		"instance over an array":    {&GenericType{Name: "Option", TypeArgs: []Type{&ArrayType{ElementType: option, Length: 2}}}, "Option[[2]Option[u8]]"},
		"instance over a function":  {&GenericType{Name: "Option", TypeArgs: []Type{&FunctionType{Parameters: []Type{u8}, ReturnType: &UnitType{}}}}, "Option[(u8) -> ()]"},
		"instance over an instance": {&GenericType{Name: "Result", TypeArgs: []Type{&ArrayType{ElementType: u8, IsSpan: true, Length: -1}, option}}, "Result[[*]u8, Option[u8]]"},
		// The names typeExpressionFor already spelled.
		"scalar":       {u8, "u8"},
		"Bool":         {&BoolType{}, "Bool"},
		"sum type":     {&ADTType{Name: "Color"}, "Color"},
		"named record": {&RecordType{Name: "Point", Struct: true}, "Point"},
	} {
		t.Run(name, func(t *testing.T) {
			got := declarationAnnotation(tc.typ, token.Token{TokenKind: token.IDENT, Literal: "source_location"})
			if got == nil {
				t.Fatalf("%s has no spelling, want %s", tc.typ, tc.want)
			}
			if want := sourceTypeForFidelity(t, tc.want); got.String() != want.String() {
				t.Fatalf("%s is spelled %s, want %s", tc.typ, got, want)
			}
		})
	}
}

// A type without type syntax leaves the binding unannotated.
func TestDeclarationAnnotationOfUnspelledTypes(t *testing.T) {
	u8 := &PrimitiveType{Name: "u8"}
	shape := &RecordType{Fields: map[string]Type{"a": u8}, Order: []string{"a"}}
	for name, typ := range map[string]Type{
		"open record":                   &RecordType{Fields: map[string]Type{"a": u8}, Open: true, Row: "r"},
		"instance over a shape":         &GenericType{Name: "Option", TypeArgs: []Type{shape}},
		"instance over a type variable": &GenericType{Name: "Option", TypeArgs: []Type{&ArrayType{ElementType: &TypeVar{}, Length: 2}}},
		"function over a type variable": &FunctionType{Parameters: []Type{&TypeVar{}}, ReturnType: u8},
	} {
		t.Run(name, func(t *testing.T) {
			if got := declarationAnnotation(typ, token.Token{}); got != nil {
				t.Fatalf("%s is spelled %s, want no spelling", typ, got)
			}
		})
	}
}

// Lowering reads the annotation of an unannotated binding off its checked
// type. A binding of `int`, the type of a literal with no context, and a
// binding of a typed function literal stay unannotated; an alias takes its
// carrier; a scrutinee copied inside the arm that narrowed it is the sum
// type.
func TestLoweredDeclarationAnnotation(t *testing.T) {
	source := `Opt: type = None | Some: u8
inc: (n: u8): u8 = n + u8(1)

main: (): i32 {
  s := "hello"
  n := 5
  b := byte(65)
  f := inc
  g := fn(n: u8): u8 = n + u8(1)
  o: Opt = .Some(u8(1))
  o ?
    | .Some(v) => {
      y := o
      0
    }
    | .None => 1
}
`
	program := parseSyntaxSpec(t, source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatal(errs)
	}
	declarations := map[string]*ast.VariableDeclaration{}
	collectDeclarations(reflect.ValueOf(program), declarations, map[uintptr]bool{})
	for name, want := range map[string]string{"s": "string", "n": "", "b": "u8", "f": "(u8) -> u8", "g": "", "y": "Opt"} {
		decl := declarations[name]
		if decl == nil {
			t.Errorf("the binding %s was not found", name)
			continue
		}
		got := ""
		if annotation := tc.LoweredDeclarationAnnotation(decl); annotation != nil {
			got = annotation.String()
		}
		if got != want {
			t.Errorf("%s is annotated %q, want %q", name, got, want)
		}
	}
}

// collectDeclarations gathers the variable declarations under a node by name.
func collectDeclarations(v reflect.Value, out map[string]*ast.VariableDeclaration, seen map[uintptr]bool) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			collectDeclarations(v.Elem(), out, seen)
		}
	case reflect.Pointer:
		if v.IsNil() || seen[v.Pointer()] {
			return
		}
		seen[v.Pointer()] = true
		if v.CanInterface() {
			if decl, isDecl := v.Interface().(*ast.VariableDeclaration); isDecl && decl.Name != nil {
				out[decl.Name.Value] = decl
			}
		}
		collectDeclarations(v.Elem(), out, seen)
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			collectDeclarations(v.Field(i), out, seen)
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			collectDeclarations(v.Index(i), out, seen)
		}
	}
}
