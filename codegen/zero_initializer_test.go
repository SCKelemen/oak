package codegen

import (
	"fmt"
	goast "go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	oakparser "github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// Storage declared without a value is the zero of its type, and one
// function writes it for a global and for a local (zeroInitializer,
// docs/spec/90-backend.md section 6, library request D101).
//
// Two functions used to decide it. A global asked the syntax of its
// annotation and took `= 0` unless the type was an index expression,
// `string` or a name the program declares; a local asked the C spelling
// and took `{0}` unless it was a scalar's. They parted on 25 kinds of
// type. On 18 the type is a scalar in C and both texts mean zero. On the
// six simd vectors, which are structs of their lanes, and on the type of
// a sealed import, which is a typedef of the package's struct, the
// global's `= 0` is no initializer: every build of a program `oak vet`
// accepts stopped in the C compiler, where the same declaration as a
// local built.

// zeroKind is a kind of type storage is declared at without a value.
type zeroKind struct {
	name string
	// prelude declares what the annotation names.
	prelude string
	// typ is the annotation.
	typ string
	// want is the initializer both declarations take.
	want string
	// localOnly marks a type the checker gives a local and no global
	// (OAK-S0401).
	localOnly bool
}

const (
	zeroScalar = " = 0"
	zeroBraces = " = {0}"
	zeroEmpty  = " = { { } }"
)

// zeroKinds is the table: the kinds the interpreter's maker of a zero
// value knows (evaluator/zero.go), each with what the C backend writes.
func zeroKinds() []zeroKind {
	const record = "P: type = struct { a: u8, b: u32 }\n"
	const sum = "Color: type =\n  | Red\n  | Green\n"
	const refinement = "Small: type = u8 where value < 10\n"
	const generic = "Box[T]: type = struct { v: T, n: u8 }\n"
	kinds := []zeroKind{
		// The scalars a global and a local were both given `= 0`. Nothing
		// moves for them: each has a C spelling zeroInitializerFor lists.
		{name: "u8", typ: "u8", want: zeroScalar},
		{name: "u16", typ: "u16", want: zeroScalar},
		{name: "u32", typ: "u32", want: zeroScalar},
		{name: "u64", typ: "u64", want: zeroScalar},
		{name: "i8", typ: "i8", want: zeroScalar},
		{name: "i16", typ: "i16", want: zeroScalar},
		{name: "i32", typ: "i32", want: zeroScalar},
		{name: "i64", typ: "i64", want: zeroScalar},
		{name: "int", typ: "int", want: zeroScalar},
		{name: "uint", typ: "uint", want: zeroScalar},
		{name: "ptr", typ: "ptr", want: zeroScalar},
		{name: "uptr", typ: "uptr", want: zeroScalar},
		{name: "byte", typ: "byte", want: zeroScalar},
		{name: "rune", typ: "rune", want: zeroScalar},
		{name: "f32", typ: "f32", want: zeroScalar},
		{name: "f64", typ: "f64", want: zeroScalar},
		{name: "f16", typ: "f16", want: zeroScalar},
		{name: "bf16", typ: "bf16", want: zeroScalar},
		{name: "Bool", typ: "Bool", want: zeroScalar},
		{name: "c.Size", typ: "c.Size", want: zeroScalar},
		{name: "c.Bool", typ: "c.Bool", want: zeroScalar},
		{name: "c.Ptr", typ: "c.Ptr", want: zeroScalar},
		{name: "c.String", typ: "c.String", want: zeroScalar},
		{name: "an atomic cell", typ: "Atomic[u32]", want: zeroScalar},

		// The scalars a local was given `{0}` and a global `= 0`: the
		// global takes the local's braces, which C reads as the bare
		// expression (C99 6.7.8p11).
		{name: "u128", typ: "u128", want: zeroBraces},
		{name: "f8e4m3", typ: "f8e4m3", want: zeroBraces},
		{name: "f8e5m2", typ: "f8e5m2", want: zeroBraces},
		{name: "c.Char", typ: "c.Char", want: zeroBraces},
		{name: "c.Int8", typ: "c.Int8", want: zeroBraces},
		{name: "c.Int16", typ: "c.Int16", want: zeroBraces},
		{name: "c.Int32", typ: "c.Int32", want: zeroBraces},
		{name: "c.Int64", typ: "c.Int64", want: zeroBraces},
		{name: "c.UInt8", typ: "c.UInt8", want: zeroBraces},
		{name: "c.UInt16", typ: "c.UInt16", want: zeroBraces},
		{name: "c.UInt32", typ: "c.UInt32", want: zeroBraces},
		{name: "c.UInt64", typ: "c.UInt64", want: zeroBraces},
		{name: "c.Int", typ: "c.Int", want: zeroBraces},
		{name: "c.UInt", typ: "c.UInt", want: zeroBraces},
		{name: "c.Long", typ: "c.Long", want: zeroBraces},
		{name: "c.ULong", typ: "c.ULong", want: zeroBraces},
		{name: "c.Float", typ: "c.Float", want: zeroBraces},
		{name: "c.Double", typ: "c.Double", want: zeroBraces},

		// A refinement is a typedef of its base, in braces in both places.
		{name: "a refinement", prelude: refinement, typ: "Small", want: zeroBraces},
		{name: "an instance of a generic refinement", prelude: "Under[L: u8]: type = u64 where value != L\n", typ: "Under[41]", want: zeroBraces},

		// Structs and unions.
		{name: "a struct", prelude: record, typ: "P", want: zeroBraces},
		{name: "a declared shape", prelude: "Q: type = { a: u8, b: u8 }\n", typ: "Q", want: zeroBraces},
		{name: "a struct with a simd vector first", prelude: "R: type = struct { v: simd.U32x4, n: u8 }\n", typ: "R", want: zeroBraces},
		{name: "a sum", prelude: sum, typ: "Color", want: zeroBraces},
		{name: "a sum with a payload", prelude: "Shape: type =\n  | Dot: u8\n  | Line\n", typ: "Shape", want: zeroBraces},
		{name: "an alias of a scalar", prelude: "Meters: type = u32\n", typ: "Meters", want: zeroBraces},
		{name: "an alias of a simd vector", prelude: "Vec: type = simd.U32x4\n", typ: "Vec", want: zeroBraces},
		{name: "an instance of a generic record", prelude: generic, typ: "Box[u32]", want: zeroBraces},
		{name: "an instance of a generic sum", prelude: "Maybe[T]: type =\n  | Just: T\n  | Nothing\n", typ: "Maybe[u32]", want: zeroBraces},
		{name: "a view", typ: "[]u8", want: zeroBraces},
		{name: "a span", typ: "[*]u8", want: zeroBraces},
		{name: "a view of structs", prelude: record, typ: "[]P", want: zeroBraces},

		// The simd vectors: a global was `= 0`, which is no initializer of
		// a struct.
		{name: "simd.U8x16", typ: "simd.U8x16", want: zeroBraces},
		{name: "simd.U16x8", typ: "simd.U16x8", want: zeroBraces},
		{name: "simd.U32x4", typ: "simd.U32x4", want: zeroBraces},
		{name: "simd.U64x2", typ: "simd.U64x2", want: zeroBraces},
		{name: "simd.F32x4", typ: "simd.F32x4", want: zeroBraces},
		{name: "simd.F64x2", typ: "simd.F64x2", want: zeroBraces},
		{name: "the active extent", typ: "simd.Active", want: zeroBraces, localOnly: true},
		// A scalable vector is a sizeless vector on some carriers, which
		// no braces initialize: it names the macro of its zero
		// (codegen/scalable_zero_test.go).
		{name: "simd.ScalableU8", typ: "simd.ScalableU8", want: " = OAK_SCALABLE_ZERO_U8", localOnly: true},
		{name: "simd.ScalableU32", typ: "simd.ScalableU32", want: " = OAK_SCALABLE_ZERO_U32", localOnly: true},

		// Owned arrays: `{0}` names the first element of the first
		// element, and the empty braces stand where there is none.
		{name: "an array", typ: "[4]u8", want: zeroBraces},
		{name: "an array of arrays", typ: "[2][2]u8", want: zeroBraces},
		{name: "an array of structs", prelude: record, typ: "[2]P", want: zeroBraces},
		{name: "an array of sums", prelude: sum, typ: "[2]Color", want: zeroBraces},
		{name: "an array of simd vectors", typ: "[2]simd.U32x4", want: zeroBraces},
		{name: "an array of atomic cells", typ: "[2]Atomic[u32]", want: zeroBraces},
		{name: "an array of no elements", typ: "[0]u8", want: zeroEmpty},
		{name: "no arrays of two", typ: "[0][2]u8", want: zeroEmpty},
		{name: "two arrays of no elements", typ: "[2][0]u8", want: zeroEmpty},
		{name: "three arrays of two arrays of no elements", typ: "[3][2][0]u8", want: zeroEmpty},
		{name: "two arrays of no arrays of three", typ: "[2][0][3]u8", want: zeroEmpty},
	}
	return kinds
}

// emitted generates the C of a program the checker accepts.
func emitted(t *testing.T, source string) string {
	t.Helper()
	p := oakparser.New(scanner.New(source))
	program := p.ParseProgram()
	if len(p.Errors()) > 0 {
		t.Fatalf("parser errors: %v\n%s", p.Errors(), source)
	}
	checker := typechecker.New(object.NewEnvironment())
	checker.CheckProgram(program)
	if errs := checker.Errors(); len(errs) != 0 {
		t.Fatalf("the checker rejects the program: %v\n%s", errs, source)
	}
	code, err := New("main", checker).Generate(lowering.LowerProgram(program, checker), checker)
	if err != nil {
		t.Fatalf("Generate = %v\n%s", err, source)
	}
	return code
}

// declaredInitializer is what follows the name in the one declaration of
// name in the emitted C: "" for a declaration without an initializer.
func declaredInitializer(t *testing.T, code, name string) string {
	t.Helper()
	// The emitter pads a statement of a body; a declaration is read with
	// single spaces and nothing before its semicolon.
	code = strings.ReplaceAll(regexp.MustCompile(`[ \t]+`).ReplaceAllString(code, " "), " ;", ";")
	// What stands before the name may hold parentheses (`_Atomic(u32)`, an
	// attribute); a pointer to a function holds the name in its own.
	quoted := regexp.QuoteMeta(name)
	declaration := regexp.MustCompile(`(?m)^[^=;\n(]*(?:\([^=;\n]*?\)[^=;\n(]*)*?(?:\b` + quoted + `\b|\(\*` + quoted + `\)\([^=;\n]*\))( = [^;\n]*)?;$`)
	found := declaration.FindAllStringSubmatch(code, -1)
	if len(found) != 1 {
		t.Fatalf("%d declarations of %s in the emitted C, want one:\n%s", len(found), name, code)
	}
	return found[0][1]
}

func TestStorageWithoutAValueIsInitializedOneWay(t *testing.T) {
	for _, kind := range zeroKinds() {
		t.Run(kind.name, func(t *testing.T) {
			source := kind.prelude
			if !kind.localOnly {
				source += "zeroed_global: " + kind.typ + "\n"
			}
			source += "\nprobe: (): u32 {\n  zeroed_local: " + kind.typ + "\n  u32(0)\n}\n\nmain: (): i32 = i32(u8_trunc_u32(probe())) + 42\n"
			code := emitted(t, source)
			local := declaredInitializer(t, code, "zeroed_local")
			if local != kind.want {
				t.Errorf("the local is declared with %q, want %q", local, kind.want)
			}
			if kind.localOnly {
				return
			}
			global := declaredInitializer(t, code, "zeroed_global")
			if global != kind.want {
				t.Errorf("the global is declared with %q, want %q", global, kind.want)
			}
			if global != local {
				t.Errorf("the global is declared with %q and the local with %q: one function writes both", global, local)
			}
		})
	}
}

// A global placed in a section takes the initializer of its type: the
// section is an attribute before the declarator.
func TestAPlacedGlobalWithoutAValueIsInitializedAsItsType(t *testing.T) {
	section := ".oak_zero"
	if runtime.GOOS == "darwin" {
		section = "__DATA,__oak_zero"
	}
	for _, tt := range []struct{ typ, want string }{
		{"u32", zeroScalar},
		{"simd.U32x4", zeroBraces},
		{"[4]u8", zeroBraces},
	} {
		t.Run(tt.typ, func(t *testing.T) {
			code := emitted(t, fmt.Sprintf("zeroed_global: %s (section: %q)\n\nmain: (): i32 = 42\n", tt.typ, section))
			if got := declaredInitializer(t, code, "zeroed_global"); got != tt.want {
				t.Errorf("the placed global is declared with %q, want %q", got, tt.want)
			}
		})
	}
}

// No checked program declares storage of a function type without a value:
// a function value has no zero (OAK-T0801, typechecker/
// callable_initialization.go). The emitter is handed one all the same,
// with the value taken out of a declaration the checker accepted, and
// writes the null pointer in both places. The local's declarator used to
// stand alone, the one declaration the backend wrote without an
// initializer.
func TestAFunctionTypeWithoutAValueIsInitialized(t *testing.T) {
	const source = `same: (x: u8): u8 = x

zeroed_global: (u8) -> u8 = same

probe: (): u32 {
  zeroed_local: (u8) -> u8 = same
  u32(0)
}

main: (): i32 = i32(u8_trunc_u32(probe())) + 42
`
	p := oakparser.New(scanner.New(source))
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
	taken := 0
	var take func(statements []ast.Statement)
	take = func(statements []ast.Statement) {
		for _, statement := range statements {
			switch s := statement.(type) {
			case *ast.VariableDeclaration:
				if s.Name != nil && strings.HasPrefix(s.Name.Value, "zeroed_") {
					s.Value = nil
					taken++
				}
			case *ast.FunctionStatement:
				if block, isBlock := s.Body.(*ast.BlockExpression); isBlock && block.Block != nil {
					take(block.Block.Statements)
				}
			}
		}
	}
	take(lowered.Statements)
	if taken != 2 {
		t.Fatalf("took the value out of %d declarations, want 2", taken)
	}
	code, err := New("main", checker).Generate(lowered, checker)
	if err != nil {
		t.Fatalf("Generate = %v", err)
	}
	for _, name := range []string{"zeroed_global", "zeroed_local"} {
		if got := declaredInitializer(t, code, name); got != zeroScalar {
			t.Errorf("%s is declared with %q, want %q", name, got, zeroScalar)
		}
	}
}

// TestTheZeroOfStorageHasOneDecider reads the emitter's source and builds
// nothing. It holds that zeroInitializer is the one function that decides
// the initializer of storage declared without a value:
//
//   - zeroInitializerFor and zeroArrayInitializer, which spell it, are
//     called by zeroInitializer and by no other function;
//   - the three functions that declare storage, emitGlobal,
//     emitAtomicGlobals and emitVariableDeclaration, ask zeroInitializer,
//     and none of them spells a zero itself.
//
// What it cannot hold: a new function that declares storage and writes an
// initializer of its own. The rows of
// TestStorageWithoutAValueIsInitializedOneWay hold what is written today.
func TestTheZeroOfStorageHasOneDecider(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	spellers := map[string]bool{"zeroInitializerFor": true, "zeroArrayInitializer": true}
	declarers := map[string]bool{"emitGlobal": true, "emitAtomicGlobals": true, "emitVariableDeclaration": true}
	asks := map[string]int{}
	set := token.NewFileSet()
	var problems []string
	for _, file := range files {
		if strings.HasSuffix(file, "_test.go") {
			continue
		}
		source, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		parsed, err := parser.ParseFile(set, file, source, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, declaration := range parsed.Decls {
			function, isFunction := declaration.(*goast.FuncDecl)
			if !isFunction || function.Body == nil {
				continue
			}
			name := function.Name.Name
			goast.Inspect(function.Body, func(node goast.Node) bool {
				switch n := node.(type) {
				case *goast.CallExpr:
					called := ""
					switch callee := n.Fun.(type) {
					case *goast.Ident:
						called = callee.Name
					case *goast.SelectorExpr:
						called = callee.Sel.Name
					}
					if spellers[called] && name != "zeroInitializer" {
						problems = append(problems, fmt.Sprintf("%s: %s calls %s; only zeroInitializer does", set.Position(n.Pos()), name, called))
					}
					if called == "zeroInitializer" {
						asks[name]++
					}
				case *goast.BasicLit:
					if n.Kind != token.STRING || !declarers[name] {
						return true
					}
					for _, zero := range []string{"= 0;", "= {0}", "{ }"} {
						if strings.Contains(n.Value, zero) {
							problems = append(problems, fmt.Sprintf("%s: %s spells the zero %q itself; zeroInitializer writes it", set.Position(n.Pos()), name, zero))
						}
					}
				}
				return true
			})
		}
	}
	for name := range declarers {
		if asks[name] == 0 {
			problems = append(problems, name+" does not ask zeroInitializer")
		}
	}
	var others []string
	for name := range asks {
		if !declarers[name] {
			others = append(others, name)
		}
	}
	sort.Strings(others)
	if len(others) != 0 {
		problems = append(problems, fmt.Sprintf("zeroInitializer is asked by %v, which this test does not know to declare storage: add it to the test with the rows that hold what it writes", others))
	}
	sort.Strings(problems)
	for _, problem := range problems {
		t.Error(problem)
	}
}
