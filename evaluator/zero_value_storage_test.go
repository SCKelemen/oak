package evaluator_test

import (
	"fmt"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// Storage declared without a value is zeroed storage on a compiled lane,
// and in the interpreter it holds the zero value of its type, which
// evaluator.zeroValue makes (docs/spec/10-syntax.md section 2,
// docs/spec/125-verification.md section 4.4). Where the interpreter had no
// zero value for the type it bound the name to the unit value, and went
// on: a wildcard arm matched it, `==` compared it and a condition read it
// as false. Both provers refuted a theorem the built program satisfies,
//
//	x: Either
//	x ? | .Left(h) => u32(0) | _ => u32(1)
//
// with `Either: type = | Left: Holder | Right` and a Holder that holds a
// generic record whose field hands its parameter to a generic refinement.
// These tests hold the two halves of the repair: every type the checker
// accepts in such a declaration has its zero value, and where there is
// none the declaration is an error and never a value.

// zeroStorageModel checks source as `oak prove` and a session check it:
// the front end without the restrictions of the compiled lanes.
func zeroStorageModel(t *testing.T, source string) *compiler.SemanticModel {
	t.Helper()
	model, err := compiler.New().WithSource("storage.oak", source).Check().Get()
	if err != nil {
		t.Fatalf("check: %v\n%s", err, source)
	}
	return model
}

// zeroStorageLoad evaluates the checked program whole, as a session does.
func zeroStorageLoad(t *testing.T, source string) *object.Environment {
	t.Helper()
	model := zeroStorageModel(t, source)
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("load: %s\n%s", failed.Message, source)
	}
	return env
}

// zeroStorageCall evaluates the call `name()` in env.
func zeroStorageCall(env *object.Environment, name string) object.Object {
	return evaluator.Eval(parser.New(layout.New(scanner.New(name+"()"))).ParseProgram(), env)
}

// zeroStorageShape is a value written so that two values of one shape read
// the same: the kind of object and what it holds, without the order a
// record keeps its fields in.
func zeroStorageShape(value object.Object) string {
	switch v := value.(type) {
	case nil:
		return "nothing"
	case *object.View:
		elements := make([]string, 0, v.Len)
		for i := 0; i < v.Len; i++ {
			elements = append(elements, zeroStorageShape(v.Array.Elements[v.Start+i]))
		}
		kind := "view"
		if v.Writable {
			kind = "span"
		}
		return kind + "[" + strings.Join(elements, ", ") + "]"
	case *object.Array:
		elements := make([]string, 0, len(v.Elements))
		for _, element := range v.Elements {
			elements = append(elements, zeroStorageShape(element))
		}
		return "array[" + strings.Join(elements, ", ") + "]"
	case *object.Record:
		names := make([]string, 0, len(v.Fields))
		for name := range v.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		fields := make([]string, 0, len(names))
		for _, name := range names {
			fields = append(fields, name+": "+zeroStorageShape(v.Fields[name]))
		}
		return "record{" + strings.Join(fields, ", ") + "}"
	case *object.ADTValue:
		if v.Value == nil {
			return "variant " + v.Variant
		}
		return "variant " + v.Variant + "(" + zeroStorageShape(v.Value) + ")"
	case *object.Float:
		return fmt.Sprintf("float%d%s(%v)", v.Bits, v.Format, v.Value)
	}
	return fmt.Sprintf("%T(%s)", value, value.Inspect())
}

const (
	zeroStorageUnder  = "Under[L: u8]: type = u64 where value != L\n"
	zeroStorageTable  = zeroStorageUnder + "Table[M: u8]: type = struct { slot: Under[M], n: u8 }\n"
	zeroStorageHolder = zeroStorageTable + "Holder: type = struct { t: Table[41], n: u8 }\n"
	zeroStorageTwin   = "Table { slot: Under[41](u64(0)), n: 0 }"
)

// For each kind of type that had no zero value in the interpreter and that
// the checker accepts in a declaration without a value, the storage
// declared without one holds what its twin holds, the same storage with
// its zero written out: as a global and as a field of a record.
func TestStorageDeclaredWithoutAValueHoldsWhatItsTwinHolds(t *testing.T) {
	for _, c := range []struct{ name, declarations, typ, twin string }{
		// A type of the c library is the Oak value it converts from
		// (docs/spec/92-ffi.md section 2.2).
		{"a c integer", "", "c.Int32", "c.Int32(i32(0))"},
		{"a c unsigned integer", "", "c.UInt64", "c.UInt64(u64(0))"},
		{"a c char", "", "c.Char", "c.Char(u8(0))"},
		{"a c int", "", "c.Int", "c.Int(i32(0))"},
		{"a c size", "", "c.Size", "c.Size(u32(0))"},
		{"a c float", "", "c.Float", "c.Float(f32(0.0))"},
		{"a c double", "", "c.Double", "c.Double(f64(0.0))"},
		// A vector of the simd library (docs/spec/93-simd.md section 1.1).
		{"a vector of bytes", "", "simd.U8x16", "simd.splat_u8x16(u8(0))"},
		{"a vector of u16", "", "simd.U16x8", "simd.splat_u16x8(u16(0))"},
		{"a vector of u32", "", "simd.U32x4", "simd.splat_u32x4(u32(0))"},
		{"a vector of u64", "", "simd.U64x2", "simd.splat_u64x2(u64(0))"},
		{"a vector of f32", "", "simd.F32x4", "simd.splat_f32x4(f32(0.0))"},
		{"a vector of f64", "", "simd.F64x2", "simd.splat_f64x2(f64(0.0))"},
		// An application of a generic refinement, written and handed on.
		{"a generic refinement", zeroStorageUnder, "Under[41]", "Under[41](u64(0))"},
		{"a generic record that hands its parameter to a generic refinement", zeroStorageTable, "Table[41]", zeroStorageTwin},
		{"a record that holds one", zeroStorageHolder, "Holder", "Holder { t: " + zeroStorageTwin + ", n: 0 }"},
		{"an array of them", zeroStorageTable, "[2]Table[41]", "[" + zeroStorageTwin + ", " + zeroStorageTwin + "]"},
		{"a sum whose first payload is a record that holds one",
			zeroStorageHolder + "Either: type =\n  | Left: Holder\n  | Right\n", "Either", ".Left(Holder { t: " + zeroStorageTwin + ", n: 0 })"},
		{"a sum whose first payload is one, written as an application",
			zeroStorageTable + "Direct: type =\n  | Left: Table[41]\n  | Right\n", "Direct", ".Left(" + zeroStorageTwin + ")"},
		{"a generic sum at one",
			zeroStorageTable + "Maybe[T]: type =\n  | Just: T\n  | Nothing\n", "Maybe[Table[41]]", ".Just(" + zeroStorageTwin + ")"},
		// A record type written where the storage is declared, and one
		// declared as a composition: the compiled lanes have no layout
		// for either (docs/spec/20-types.md section 3.2), and the
		// interpreter holds the record of the fields.
		{"a record written in place", "", "{ a: u8, b: u8 }", "{ a: u8(0), b: u8(0) }"},
		{"a composition of a record type and one written in place",
			"Point2: type = { x: i32, y: i32 }\nPoint3: type = Point2 & { z: i32 }\n", "Point3", "Point3 { x: 0, y: 0, z: 0 }"},
		{"a composition of two structs", "A: type = struct { x: u8 }\nB: type = struct { y: u8 }\nAB: type = A & B\n", "AB", "AB { x: 0, y: 0 }"},
		{"a composition of a composition, each above what it composes",
			"Point4: type = Point3 & { w: i32 }\nPoint3: type = Point2 & { z: i32 }\nPoint2: type = { x: i32, y: i32 }\n", "Point4", "Point4 { x: 0, y: 0, z: 0, w: 0 }"},
	} {
		t.Run(c.name, func(t *testing.T) {
			env := zeroStorageLoad(t, c.declarations+
				"bare: "+c.typ+"\n"+
				"written: "+c.typ+" = "+c.twin+"\n"+
				"main: (): i32 = 0\n")
			bare, _ := env.Get("bare")
			written, _ := env.Get("written")
			if failed, isErr := bare.(*object.Error); isErr {
				t.Fatalf("bare: %s holds no value: %s", c.typ, failed.Message)
			}
			if bare == nil || written == nil || zeroStorageShape(bare) != zeroStorageShape(written) {
				t.Errorf("bare: %s holds %s, and its twin `%s` holds %s", c.typ, zeroStorageShape(bare), c.twin, zeroStorageShape(written))
			}
		})
	}
}

// A view and a span of zeroed storage are the empty window: no element,
// and `len` 0, which is what the built program reads from the zeroed pair
// of a base and a length. Nothing writes the empty window out, so it has
// no twin to be held to.
func TestAViewDeclaredWithoutAValueIsTheEmptyWindow(t *testing.T) {
	env := zeroStorageLoad(t, `P: type = struct { a: u8, b: u32 }
viewed: []u8
spanned: [*]u8
records: []P
total: (v: []u8): u32 {
  sum: u32 = 0
  i: u32 = 0
  while i < len(v) {
    sum = sum + u32(v[i])
    i = i + 1
  }
  sum
}
local_view: (): u32 {
  x: []u8
  len(x) + total(x)
}
local_span: (): u32 {
  x: [*]u8
  len(x)
}
of_globals: (): u32 = len(viewed) + len(spanned) + len(records)
main: (): i32 = 0
`)
	for name, writable := range map[string]bool{"viewed": false, "spanned": true, "records": false} {
		bound, _ := env.Get(name)
		window, isWindow := bound.(*object.View)
		if !isWindow || window.Len != 0 || window.Start != 0 || window.Writable != writable || window.Array == nil || len(window.Array.Elements) != 0 {
			t.Errorf("%s is %v, want the empty window (writable %v)", name, bound, writable)
		}
	}
	for _, name := range []string{"local_view", "local_span", "of_globals"} {
		result := zeroStorageCall(env, name)
		if number, isInt := result.(*object.Integer); !isInt || number.Value != 0 {
			t.Errorf("%s() is %s, want 0", name, result.Inspect())
		}
	}
}

// The scalable vectors and the active extent are block-local
// (docs/spec/93-simd.md section 4), so each is a local here: zeroed, the
// extent is no lane and a vector has no lane set.
func TestAScalableVectorDeclaredWithoutAValueIsZeroed(t *testing.T) {
	env := zeroStorageLoad(t, `extent: (): u32 {
  a: simd.Active
  simd.count(a)
}
bytes: (): u32 {
  a := simd.active_u8(u32(4))
  x: simd.ScalableU8
  simd.any_active_u8(x, a) ? u32(1) | u32(0)
}
words: (): u32 {
  a := simd.active_u32(u32(4))
  x: simd.ScalableU32
  simd.reduce_add_active_u32(x, a)
}
main: (): i32 = 0
`)
	for _, name := range []string{"extent", "bytes", "words"} {
		result := zeroStorageCall(env, name)
		if number, isInt := result.(*object.Integer); !isInt || number.Value != 0 {
			t.Errorf("%s() is %s, want 0", name, result.Inspect())
		}
	}
}

// Zeroed storage of a foreign pointer is the null pointer, and that null is
// the one foreign pointer the interpreter holds: nothing reads it, and a
// program can copy it and compare it with another, which is the same null
// (docs/spec/92-ffi.md section 4). `c.Long`, `c.ULong` and `c.Bool` convert
// from no Oak value and are zeroed as their C types are. Every member of
// the checker's table of the c library has its zero value, so a member
// added there without one fails here.
func TestEveryTypeOfTheCLibraryHasItsZeroValue(t *testing.T) {
	members := typechecker.CTypeOperands()
	if len(members) < 19 {
		t.Fatalf("the checker's table of the c library has %d types", len(members))
	}
	var source strings.Builder
	names := make([]string, 0, len(members))
	for member := range members {
		names = append(names, member)
	}
	sort.Strings(names)
	for _, member := range names {
		fmt.Fprintf(&source, "g_%s: c.%s\n", member, member)
	}
	source.WriteString(`same: (): u32 {
  p: c.Ptr
  q: c.Ptr
  s: c.String
  r: c.String
  locals: u32 = p == q ? u32(0) | u32(1)
  strings: u32 = s != r ? u32(1) | u32(0)
  global: u32 = g_Ptr == p ? u32(0) | u32(1)
  locals + strings + global
}
main: (): i32 = 0
`)
	env := zeroStorageLoad(t, source.String())
	for _, member := range names {
		bound, _ := env.Get("g_" + member)
		want := "*object.Integer(0)"
		switch member {
		case "Float":
			want = "float32(0)"
		case "Double":
			want = "float64(0)"
		case "Bool":
			want = "*object.Boolean(false)"
		}
		if got := zeroStorageShape(bound); got != want {
			t.Errorf("g: c.%s holds %s, want %s", member, got, want)
		}
	}
	if number, isInt := zeroStorageCall(env, "same").(*object.Integer); !isInt || number.Value != 0 {
		t.Errorf("same() is %v, want 0: two null pointers are equal", zeroStorageCall(env, "same"))
	}
}

// A pointer made any other way is still an error in the interpreter, so
// the twin that writes the null out, `p: c.Ptr = c.null()`, stops where it
// did, and the storage beside it is zeroed.
func TestAForeignPointerIsOnlyTheOneZeroedStorageGives(t *testing.T) {
	env := zeroStorageLoad(t, `written: (): u32 {
  p: c.Ptr = c.null()
  u32(0)
}
bare: (): u32 {
  p: c.Ptr
  u32(0)
}
main: (): i32 = 0
`)
	if failed, isErr := zeroStorageCall(env, "written").(*object.Error); !isErr || !strings.Contains(failed.Message, "c.null requires the native backend") {
		t.Errorf("written() is %v, want the error of c.null", zeroStorageCall(env, "written"))
	}
	if number, isInt := zeroStorageCall(env, "bare").(*object.Integer); !isInt || number.Value != 0 {
		t.Errorf("bare() is %v, want 0", zeroStorageCall(env, "bare"))
	}
}

// noZeroValue is the error of storage declared at a type that has no zero
// value in the interpreter.
func noZeroValue(typ string) string {
	return "storage of type " + typ + " is declared without a value, and the interpreter has no zero value for " + typ + " (docs/spec/125-verification.md section 4.4)"
}

// aboveItsType is the error of storage declared above the declaration of
// the type named, in a load that evaluates the statements in order.
func aboveItsType(typ, name string) string {
	return "storage of type " + typ + " is declared above the declaration of " + name + ", and the interpreter evaluates a package's statements in order (docs/spec/125-verification.md section 4.4)"
}

// zeroStorageUnchecked evaluates a program no checker has seen, as the
// tests of the interpreter do.
func zeroStorageUnchecked(t *testing.T, source string) *object.Environment {
	t.Helper()
	p := parser.New(scanner.New("package main\n" + source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v\n%s", errs, source)
	}
	env := object.NewEnvironment()
	if failed, isErr := evaluator.Eval(program, env).(*object.Error); isErr {
		t.Fatalf("load: %s\n%s", failed.Message, source)
	}
	return env
}

// Every type the checker accepts in a declaration without a value has its
// zero value in the interpreter, so the error is what is left for a type
// it has none for: here a string and a function, which the checker
// refuses in such a declaration (OAK-B0109, OAK-T0801) and the
// interpreter alone is handed. A type has no zero value as soon as a part
// of it has none, and a sum when the payload of its first variant has
// none, however the payload is written. A local stops the evaluation
// where it is declared; a global is a name that holds the error, and the
// rest of the package is evaluated. No name is bound to a value in its
// place.
func TestStorageWithoutAZeroValueIsAnErrorAndNeverAValue(t *testing.T) {
	for _, c := range []struct{ name, declarations, typ string }{
		{"a string", "", "string"},
		{"a function", "", "(u8) -> u8"},
		{"a record that holds one", "R: type = struct {\n  s: string\n  n: u8\n}\n", "R"},
		{"a record of a record that holds one", "R: type = struct {\n  s: string\n}\nOuter: type = struct {\n  r: R\n  n: u8\n}\n", "Outer"},
		{"an array of them", "", "[2]string"},
		{"a sum whose first payload is one", "S: type = P: string | Q\n", "S"},
		{"a sum whose first payload is an array of them", "S: type = P: [2]string | Q\n", "S"},
		{"a sum whose first payload is a function", "S: type = P: (u8) -> u8 | Q\n", "S"},
		{"a generic sum at one", "Maybe[T]: type = Just: T | Nothing\n", "Maybe[string]"},
		{"a generic sum whose first payload holds one", "Box[T]: type = struct {\n  v: T\n}\nMaybe[T]: type = Just: Box[T] | Nothing\n", "Maybe[string]"},
		{"a generic record at one", "Box[T]: type = struct {\n  v: T\n  n: u8\n}\n", "Box[string]"},
	} {
		t.Run(c.name, func(t *testing.T) {
			env := zeroStorageUnchecked(t, c.declarations+
				"held: "+c.typ+"\n"+
				"beside: u32 = 7\n"+
				"local: (): u32 {\n  x: "+c.typ+"\n  u32(0)\n}\n"+
				"reads: (): u32 {\n  y := held\n  u32(0)\n}\n"+
				"other: (): u32 = beside\n")
			want := noZeroValue(c.typ)
			bound, _ := env.Get("held")
			if failed, isErr := bound.(*object.Error); !isErr || failed.Message != want {
				t.Errorf("the global holds %v, want the error:\n%s", bound, want)
			}
			for _, name := range []string{"local", "reads"} {
				if failed, isErr := zeroStorageCall(env, name).(*object.Error); !isErr || failed.Message != want {
					t.Errorf("%s() is %v, want the error:\n%s", name, zeroStorageCall(env, name), want)
				}
			}
			if number, isInt := zeroStorageCall(env, "other").(*object.Integer); !isInt || number.Value != 7 {
				t.Errorf("other() is %v, want 7: the rest of the package is evaluated", zeroStorageCall(env, "other"))
			}
		})
	}
}

// A sum whose first variant carries nothing has its zero value whatever
// the other variants carry.
func TestASumIsZeroedByItsFirstVariantAlone(t *testing.T) {
	env := zeroStorageUnchecked(t, `S: type = Q | P: string
held: S
tag: (): u32 = held ? | .Q => u32(0) | _ => u32(1)
`)
	if number, isInt := zeroStorageCall(env, "tag").(*object.Integer); !isInt || number.Value != 0 {
		t.Errorf("tag() is %v, want 0", zeroStorageCall(env, "tag"))
	}
}

// A declaration with neither a type nor a value has no storage to zero,
// and is an error too. The parser writes none; a tree made by hand could.
func TestADeclarationWithoutATypeOrAValueIsAnError(t *testing.T) {
	env := object.NewEnvironment()
	result := evaluator.Eval(&ast.VariableDeclaration{Name: &ast.Identifier{Value: "x"}}, env)
	if failed, isErr := result.(*object.Error); !isErr || failed.Message != "variable x: no type annotation and no initializer" {
		t.Errorf("the declaration is %v, want an error", result)
	}
	if bound, found := env.Get("x"); found {
		t.Errorf("x is bound to %s", bound.Inspect())
	}
}

// aboveTheirTypes declares storage of every kind of declared type above
// the type's declaration, which the checker accepts: it resolves a
// package's types before it checks an initializer.
const aboveTheirTypes = `a: Pair
b: Color
c: Small
d: Box[u8]
e: Maybe[u8]
f: [2]Pair
g: Outer
h: Either
i: Wide
Wide: type = Narrow & { z: u8 }
Narrow: type = { x: u8 }
Outer: type = struct { p: Pair, n: u8 }
Pair: type = struct { a: u8, b: u8 }
Color: type =
  | Red
  | Green
Small: type = u8 where value < 10
Box[T]: type = struct { v: T, n: u8 }
Maybe[T]: type =
  | Just: T
  | Nothing
Either: type =
  | Left: Pair
  | Right
compared: (): u32 = b == .Red ? u32(0) | u32(1)
matched: (): u32 = h ? | .Left(p) => u32(p.a) | _ => u32(1)
main: (): i32 = 0
`

// zeroStorageAbove is what each global of aboveTheirTypes holds once its
// type is known, and the type it is declared at with the name the load
// reaches first without one.
var zeroStorageAbove = []struct{ name, zero, typ, missing string }{
	{"a", "record{a: *object.Integer(0), b: *object.Integer(0)}", "Pair", "Pair"},
	{"b", "variant Red", "Color", "Color"},
	{"c", "*object.Integer(0)", "Small", "Small"},
	{"d", "record{n: *object.Integer(0), v: *object.Integer(0)}", "Box[u8]", "Box"},
	{"e", "variant Just(*object.Integer(0))", "Maybe[u8]", "Maybe"},
	{"f", "array[record{a: *object.Integer(0), b: *object.Integer(0)}, record{a: *object.Integer(0), b: *object.Integer(0)}]", "[2]Pair", "Pair"},
	{"g", "record{n: *object.Integer(0), p: record{a: *object.Integer(0), b: *object.Integer(0)}}", "Outer", "Outer"},
	{"h", "variant Left(record{a: *object.Integer(0), b: *object.Integer(0)})", "Either", "Either"},
	{"i", "record{x: *object.Integer(0), z: *object.Integer(0)}", "Wide", "Wide"},
}

// A program evaluated whole is told its types before its first statement
// (evaluator.BindTypes), so storage declared above its type holds the
// type's zero value. Both provers refuted `compared() == u32(0)` for the
// global `b` here, which the built program satisfies: the global was
// declared where the interpreter had no `Color` yet, and held the unit
// value.
func TestStorageAboveItsTypeHoldsItsZeroValue(t *testing.T) {
	env := zeroStorageLoad(t, aboveTheirTypes)
	for _, c := range zeroStorageAbove {
		bound, _ := env.Get(c.name)
		if got := zeroStorageShape(bound); got != c.zero {
			t.Errorf("%s: %s holds %s, want %s", c.name, c.typ, got, c.zero)
		}
	}
	for _, name := range []string{"compared", "matched"} {
		if number, isInt := zeroStorageCall(env, name).(*object.Integer); !isInt || number.Value != 0 {
			t.Errorf("%s() is %v, want 0", name, zeroStorageCall(env, name))
		}
	}
}

// zeroStorageRead evaluates the name as an expression, which is how a
// program reads it.
func zeroStorageRead(env *object.Environment, name string) object.Object {
	return evaluator.Eval(parser.New(layout.New(scanner.New(name))).ParseProgram(), env)
}

// zeroStorageInOrder checks source and evaluates its statements one at a
// time in the file's order, as the provers' load does
// (prove/environment.go), after binding the types first when asked.
func zeroStorageInOrder(t *testing.T, source string, bind bool) *object.Environment {
	t.Helper()
	model := zeroStorageModel(t, source)
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if bind {
		evaluator.BindTypes(model.Tree.Root, env)
	}
	for _, statement := range model.Tree.Root.Statements {
		if failed, isErr := evaluator.Eval(statement, env).(*object.Error); isErr {
			t.Fatalf("load: %s", failed.Message)
		}
	}
	return env
}

// A load that evaluates the statements of a package itself, one at a time
// in the file's order, reaches storage declared above its type before the
// type. The zero value does not depend on when it is made: the name waits,
// and the first read of it, which comes when the package is loaded, makes
// the value. So the storage holds its zero value whether the load binds
// the types first or not, and a theorem about it is decided as the built
// program runs. Both provers refuted `compared() == u32(0)` here.
func TestALoadInTheFilesOrderGivesStorageAboveItsTypeItsZeroValue(t *testing.T) {
	for name, bind := range map[string]bool{"in the file's order": false, "with the types bound first": true} {
		t.Run(name, func(t *testing.T) {
			env := zeroStorageInOrder(t, aboveTheirTypes, bind)
			for _, call := range []string{"compared", "matched"} {
				if number, isInt := zeroStorageCall(env, call).(*object.Integer); !isInt || number.Value != 0 {
					t.Errorf("%s() is %v, want 0", call, zeroStorageCall(env, call))
				}
			}
			for _, c := range zeroStorageAbove {
				read := zeroStorageRead(env, c.name)
				if got := zeroStorageShape(read); got != c.zero {
					t.Errorf("%s: %s reads as %s, want %s", c.name, c.typ, got, c.zero)
				}
				// Every read is given the same storage.
				if again := zeroStorageRead(env, c.name); again != read {
					if _, scalar := read.(*object.Integer); !scalar {
						t.Errorf("%s: %s is another object at the second read", c.name, c.typ)
					}
				}
			}
		})
	}
}

// What a global that waits for its type is, read by read: an error while
// the type is not declared, which an initializer that stands between the
// two would get; its zero value from the first read after; the same
// storage at every read, so a store into a field is read back; and
// replaced by a store to the name, as any value is.
func TestAGlobalAboveItsTypeWaitsForItsFirstRead(t *testing.T) {
	model := zeroStorageModel(t, `held: Pair
kept: Pair
swapped: Pair
Pair: type = struct { a: u8, b: u8 }
bump: (): u8 {
  held.a = u8(7)
  held.a
}
swap: (): u8 {
  swapped = Pair { a: u8(3), b: u8(4) }
  swapped.b
}
main: (): i32 = 0
`)
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	statements := model.Tree.Root.Statements
	evalStatement := func(index int) {
		t.Helper()
		if failed, isErr := evaluator.Eval(statements[index], env).(*object.Error); isErr {
			t.Fatalf("statement %d: %s", index, failed.Message)
		}
	}
	evalStatement(0)
	evalStatement(1)
	evalStatement(2)
	early := zeroStorageRead(env, "held")
	if failed, isErr := early.(*object.Error); !isErr || failed.Message != aboveItsType("Pair", "Pair") {
		t.Errorf("read above the declaration of its type, held is %v, want the error:\n%s", early, aboveItsType("Pair", "Pair"))
	}
	for index := 3; index < len(statements); index++ {
		evalStatement(index)
	}
	const zero = "record{a: *object.Integer(0), b: *object.Integer(0)}"
	if got := zeroStorageShape(zeroStorageRead(env, "kept")); got != zero {
		t.Errorf("kept reads as %s, want %s", got, zero)
	}
	if got := zeroStorageShape(zeroStorageRead(env, "held")); got != zero {
		t.Errorf("after an early read, held reads as %s, want %s", got, zero)
	}
	if number, isInt := zeroStorageCall(env, "bump").(*object.Integer); !isInt || number.Value != 7 {
		t.Errorf("bump() is %v, want 7", zeroStorageCall(env, "bump"))
	}
	if got, want := zeroStorageShape(zeroStorageRead(env, "held")), "record{a: *object.Integer(7), b: *object.Integer(0)}"; got != want {
		t.Errorf("after a store into its field, held reads as %s, want %s", got, want)
	}
	// A store to the name before any read of it.
	if number, isInt := zeroStorageCall(env, "swap").(*object.Integer); !isInt || number.Value != 4 {
		t.Errorf("swap() is %v, want 4", zeroStorageCall(env, "swap"))
	}
	if got, want := zeroStorageShape(zeroStorageRead(env, "swapped")), "record{a: *object.Integer(3), b: *object.Integer(4)}"; got != want {
		t.Errorf("after a store to the name, swapped reads as %s, want %s", got, want)
	}
}

// Theorems are decided on several goroutines over one environment
// (prove.TheoremsWith), so the first read of a global that waits may be
// several at once: each is given the same storage.
func TestAGlobalAboveItsTypeIsMadeOnceForEveryReader(t *testing.T) {
	env := zeroStorageInOrder(t, "held: Pair\nPair: type = struct { a: u8, b: u8 }\nmain: (): i32 = 0\n", false)
	const readers = 16
	read := make([]object.Object, readers)
	var wait sync.WaitGroup
	for i := range read {
		wait.Add(1)
		go func() {
			defer wait.Done()
			read[i] = zeroStorageRead(object.NewEnclosedEnvironment(env), "held")
		}()
	}
	wait.Wait()
	for i, value := range read {
		if _, isRecord := value.(*object.Record); !isRecord || value != read[0] {
			t.Fatalf("reader %d was given %v, and reader 0 %v", i, value, read[0])
		}
	}
}

// A local is declared when its body runs, which is after the package is
// loaded, so its type is known; where it is not, the declaration is the
// error, and nothing waits in a scope that ends with its call.
func TestALocalDoesNotWaitForItsType(t *testing.T) {
	env := zeroStorageUnchecked(t, "probe: (): u32 {\n  x: Missing\n  u32(0)\n}\n")
	want := aboveItsType("Missing", "Missing")
	if failed, isErr := zeroStorageCall(env, "probe").(*object.Error); !isErr || failed.Message != want {
		t.Errorf("probe() is %v, want the error:\n%s", zeroStorageCall(env, "probe"), want)
	}
}

// everyTypeDeclaration has one declaration of each form a type is declared
// in, among globals and functions that the declarations could name if a
// type declaration read a value.
const everyTypeDeclaration = `limit: u32 = 9
Pair: type = struct { a: u8, b: u8 }
Shape: type = { w: u32, h: u32 }
Wide: type = Shape & { z: u32 }
Color: type =
  | Red
  | Green
Status: type =
  | Ok: 200
  | Missing: 404
Named: type =
  | Yes: "yes"
  | No: "no"
Either: type =
  | Left: Pair
  | Rows: [2]Pair
  | Right
Meters: type = u32
Small: type = u8 where value < 10
Under[L: u8]: type = u64 where value != L
Table[M: u8]: type = struct { slot: Under[M], n: u8 }
Ring[T, N: u32]: type = struct { items: [N]T, head: u32 }
Maybe[T]: type =
  | Just: T
  | Nothing
Expr[T]: type =
  | IntLit: i32 => Expr[i32]
  | BoolLit: Bool => Expr[Bool]
held: Table[41]
count: (): u32 = limit
main: (): i32 = 0
`

// zeroStorageTypes writes what env has been told of the program's types:
// every sum, record, generic record and refinement, with the syntax each
// was registered from.
func zeroStorageTypes(program *ast.Program, env *object.Environment) string {
	var out []string
	for _, statement := range program.Statements {
		decl, isType := statement.(*ast.ADTType)
		if !isType || decl.Name == nil {
			continue
		}
		name := decl.Name.Value
		line := name + ":"
		if base, refined := env.GetRefinementBase(name); refined {
			line += fmt.Sprintf(" refines %p", base)
		}
		if record, isRecord := env.GetRecordDecl(name); isRecord {
			// A composition's fields are gathered where it is bound, so
			// they are compared by what they are.
			line += " record {"
			for _, field := range record.FieldOrder {
				line += fmt.Sprintf(" %s: %p", field.Name, field.Value)
			}
			line += " }"
		}
		if params, template, isTemplate := env.GetRecordTemplate(name); isTemplate {
			line += fmt.Sprintf(" template %v %p", params, template)
		}
		if sum, isSum := env.GetADTType(name); isSum {
			line += fmt.Sprintf(" sum %v", sum.TypeParams)
			for _, variant := range sum.Variants {
				literal := "none"
				if variant.Literal != nil {
					literal = fmt.Sprintf("%T %s", variant.Literal, variant.Literal.Inspect())
				}
				line += fmt.Sprintf(" | %s payload %q %p result %v literal %s", variant.Name, variant.Payload, variant.PayloadType, variant.ResultIndices, literal)
			}
		}
		out = append(out, line)
	}
	return strings.Join(out, "\n")
}

// The order BindTypes evaluates the type declarations in, ahead of every
// value, is free because a type declaration reads no value of the program.
// What the declarations tell the environment is the same when no value of
// the program exists, when every global and function holds something that
// would be carried into whatever was computed from it, and when the whole
// program was evaluated first; and the declarations bind no name of their
// own but the constructor of each refinement.
func TestATypeDeclarationReadsNoValueOfTheProgram(t *testing.T) {
	model := zeroStorageModel(t, everyTypeDeclaration)
	root := model.Tree.Root
	fresh := func() *object.Environment {
		env := object.NewEnvironment()
		env.SetCheckedTypes(model.TypeChecker)
		return env
	}
	var values []string
	refinements := map[string]bool{}
	for _, statement := range root.Statements {
		switch decl := statement.(type) {
		case *ast.VariableDeclaration:
			values = append(values, decl.Name.Value)
		case *ast.FunctionStatement:
			values = append(values, decl.Name.Value)
		case *ast.ADTType:
			if decl.Refinement != nil {
				refinements[decl.Name.Value] = true
			}
		}
	}
	if len(values) < 4 || len(refinements) < 2 {
		t.Fatalf("the program has %d values and %d refinements; the checker's instances are missing", len(values), len(refinements))
	}

	alone := fresh()
	evaluator.BindTypes(root, alone)
	want := zeroStorageTypes(root, alone)
	for _, name := range values {
		if bound, found := alone.Get(name); found {
			t.Errorf("BindTypes bound %s to %s", name, bound.Inspect())
		}
	}
	for _, statement := range root.Statements {
		decl, isType := statement.(*ast.ADTType)
		if !isType {
			continue
		}
		bound, found := alone.Get(decl.Name.Value)
		_, isFunction := bound.(*object.Function)
		if refinements[decl.Name.Value] != (found && isFunction) {
			t.Errorf("after BindTypes the name %s is bound: %v (%v), want only a refinement's constructor", decl.Name.Value, found, bound)
		}
	}

	marked := fresh()
	for _, name := range values {
		marked.Set(name, &object.Error{Message: "a type declaration read the value " + name})
	}
	evaluator.BindTypes(root, marked)
	if got := zeroStorageTypes(root, marked); got != want {
		t.Errorf("with every value of the program marked, the declarations registered:\n%s\nand with no value:\n%s", got, want)
	}

	loaded := fresh()
	if failed, isErr := evaluator.Eval(root, loaded).(*object.Error); isErr {
		t.Fatalf("load: %s", failed.Message)
	}
	if got := zeroStorageTypes(root, loaded); got != want {
		t.Errorf("after the whole program, the declarations registered:\n%s\nand ahead of it:\n%s", got, want)
	}
	evaluator.BindTypes(root, loaded)
	if got := zeroStorageTypes(root, loaded); got != want {
		t.Errorf("bound a second time, the declarations registered:\n%s\nand the first time:\n%s", got, want)
	}
	if registered := strings.Count(want, "\n") + 1; registered < 14 {
		t.Errorf("the program registered %d types, fewer than the forms it declares:\n%s", registered, want)
	}
}
