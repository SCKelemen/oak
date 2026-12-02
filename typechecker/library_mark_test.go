package typechecker

import (
	"fmt"
	"reflect"
	"sort"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// A call written `arm64.rev32(x)`, `simd.add_u32x4(a, b)` or `c.Int(n)` is a
// call of a compiler-known library when the name before the dot names the
// library, and a method or a uniform call when it names a binding of the
// program (docs/spec/92-ffi.md section 2, docs/spec/10-syntax.md section
// 13). The checker has the scope that tells them apart, and these tests
// hold it to writing down what it found (ast.CallLibrary): every later
// stage has the spelling alone.

// writtenLibraryCall is a call whose callee is written as a member of
// something named like a compiler-known library, with a bracket after the
// member or without.
type writtenLibraryCall struct {
	line, column int
	// text is the callee as written, a bracket after the member as `[]`:
	// `arm64.rev32`, `c.borrow[]`.
	text string
	// marked reports ast.CallLibrary, and method the method the checker
	// resolved the call to, "" when it resolved none.
	marked bool
	method string
}

func (c writtenLibraryCall) String() string {
	what := "not marked"
	if c.marked {
		what = "marked"
	}
	if c.method != "" {
		what += ", the method " + c.method
	}
	return fmt.Sprintf("%d:%d %s (%s)", c.line, c.column, c.text, what)
}

// writtenLibraryCalls lists the calls of a program whose callee is written
// `library.member` or `library.member[...]`, in source order.
func writtenLibraryCalls(program *ast.Program) []writtenLibraryCall {
	seen := map[*ast.InvocationExpression]bool{}
	var calls []writtenLibraryCall
	walkTemplateSyntax(reflect.ValueOf(program), func(node any) {
		call, isCall := node.(*ast.InvocationExpression)
		if !isCall || seen[call] {
			return
		}
		seen[call] = true
		callee, bracket := call.Function, ""
		if index, isIndex := callee.(*ast.IndexExpression); isIndex && !index.Dot {
			callee, bracket = index.Left, "[]"
		}
		access, isAccess := callee.(*ast.IndexExpression)
		if !isAccess || !access.Dot {
			return
		}
		base, isName := access.Left.(*ast.Identifier)
		label, isLabel := access.Index.(*ast.Identifier)
		if !isName || !isLabel || !CompilerKnownLibrary(base.Value) {
			return
		}
		calls = append(calls, writtenLibraryCall{
			line: call.Token.Line, column: call.Token.Column,
			text:   base.Value + "." + label.Value + bracket,
			marked: call.CheckedBinding == ast.CallLibrary,
			method: call.ResolvedMethod,
		})
	})
	sort.SliceStable(calls, func(i, j int) bool {
		if calls[i].line != calls[j].line {
			return calls[i].line < calls[j].line
		}
		return calls[i].column < calls[j].column
	})
	return calls
}

// checkedLibraryCalls checks a program that the checker is to accept and
// lists its calls written like a library's.
func checkedLibraryCalls(t *testing.T, source string) []writtenLibraryCall {
	t.Helper()
	program := parseProgram(source)
	tc := setupTypeChecker(source)
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("the checker refused the program: %v\n%s", errs, source)
	}
	return writtenLibraryCalls(program)
}

// Every form of the three libraries is marked where the checker types it:
// the calls it checks as expressions, the forms it reads only as the
// argument of a foreign call, the definition of an extern binding, the
// initializer of a target constant, and the forms that carry a bracket.
func TestEveryLibraryFormIsMarked(t *testing.T) {
	const source = `
write: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern("write")
puts: (s: c.String): c.Int = c.extern("puts")
getenv: (name: c.String): c.Ptr = c.extern("getenv")
malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")
waitpid: (pid: c.Int, status: c.Ptr, options: c.Int): c.Int = c.extern("waitpid")
execv: (path: c.String, argv: c.Ptr): c.Int = c.extern("execv")
CLOCK_MONOTONIC: c.Int = c.const("CLOCK_MONOTONIC", "<time.h>")

forms: (x: u32, bytes: []u8, buffer: [*]u8, slots: [*]c.Ptr): u32 {
  a: u32 = arm64.rev32(x)
  b: u32 = arm64.rorv32(a, u32(8))
  v: simd.U32x4 = simd.splat_u32x4(b)
  n: c.Int = c.Int(i32(1))
  _ = write(n, c.span_of(bytes))
  _ = write(n, c.span_mut_of(buffer))
  _ = puts(c.cstr(bytes))
  _ = puts(c.String("text"))
  status: c.Int = c.Int(i32(0))
  _ = waitpid(n, c.out(status), c.Int(i32(0)))
  _ = execv(c.cstr(bytes), c.argv_of(bytes, slots))
  p: c.Ptr = getenv(c.String("HOME"))
  q: c.Ptr = c.null()
  total: u32 = 0
  unsafe {
    dir: []u8 = c.borrow_string(p)
    seen: []u8 = c.borrow[u8](p, u32(1))
    held: [*]u8 = c.borrow_mut[u8](p, u32(1))
    owned: Buffer[u8] = c.own[u8](malloc(c.Size(u32(16))), u32(16))
    free(c.disown(owned))
    at: c.Fn[(c.String) -> c.UInt64] = c.fn_at(q)
    sent: c.Ptr = c.msg_send[() -> c.Ptr](p, q)
    total = len(dir) + len(seen) + len(held)
  }
  simd.any_u32x4(v) ? total | u32(0)
}
`
	calls := checkedLibraryCalls(t, source)
	// What the program writes, one of each form: a form the list lacks was
	// not found by the walk, and the test would show nothing about it.
	for _, form := range []string{
		"c.extern", "c.const", "arm64.rev32", "arm64.rorv32", "simd.splat_u32x4", "simd.any_u32x4",
		"c.Int", "c.Size", "c.String", "c.null", "c.span_of", "c.span_mut_of", "c.cstr", "c.out", "c.argv_of",
		"c.borrow_string", "c.borrow[]", "c.borrow_mut[]", "c.own[]", "c.msg_send[]", "c.disown", "c.fn_at",
	} {
		found := false
		for _, call := range calls {
			found = found || call.text == form
		}
		if !found {
			t.Errorf("the program has no call written %s among %v", form, calls)
		}
	}
	for _, call := range calls {
		if !call.marked {
			t.Errorf("%s: a call of the library carries no mark (ast.CallLibrary)", call)
		}
		if call.method != "" {
			t.Errorf("%s: a call of the library is resolved to a method", call)
		}
	}
}

// A binding of the program takes the library's name wherever it is in
// scope: the call through it carries no mark, and a call of the library
// where the binding is not in scope carries one, in the same body where a
// body can hold both.
func TestABindingNamedLikeALibraryIsNotMarked(t *testing.T) {
	const sum = "Arm: type = | Big | Little\nfn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }\n"
	const record = "Arm: type = struct { v: u32 }\nrev32: (a: Arm, x: u32): u32 = x + a.v\n"
	for _, test := range []struct {
		name, source string
		// library and own count the calls written `arm64.rev32`: those of
		// the library, which carry the mark, and those through the
		// binding, which the checker leaves dotted for a method of a sum
		// type and rewrites to a plain call for a function.
		library, own int
	}{
		{"a local of a sum type", sum + `
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: Arm = Arm.Big
  arm64.rev32(y)
}`, 2, 1},
		{"a local of a record type", record + `
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: Arm = Arm { v: 1 }
  arm64.rev32(y)
}`, 2, 0},
		{"a local of a block between two calls of the library", sum + `
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  r: u32 = 0
  {
    arm64: Arm = Arm.Big
    r = arm64.rev32(y)
  }
  r + arm64.rev32(u32(0))
}`, 3, 1},
		{"a parameter", sum + `
f: (arm64: Arm, x: u32): u32 = arm64.rev32(x)
g: (x: u32): u32 = arm64.rev32(x)`, 1, 1},
		{"a parameter of a function literal", sum + `
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  g: (Arm, u32) -> u32 = fn(arm64: Arm, j: u32): u32 { arm64.rev32(j) }
  g(Arm.Big, y)
}`, 2, 1},
		{"the binder of a match arm", sum + `
Slot: type = | Has: Arm | Empty
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  s: Slot = Slot.Has(Arm.Big)
  s ?
    | .Has(arm64) => arm64.rev32(y)
    | .Empty => arm64.rev32(y)
}`, 3, 1},
		{"a local a loop assigns", sum + `
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: Arm = Arm.Little
  i: u32 = 0
  while i < u32(1) {
    arm64 = Arm.Big
    y = arm64.rev32(y)
    i = i + u32(1)
  }
  y
}`, 2, 1},
		{"a binding of the package", sum + `
arm64: Arm = Arm.Big
f: (x: u32): u32 = arm64.rev32(x)`, 0, 1},
		{"a function of the package", `
arm64: (): u32 = u32(1)
rev32: (g: () -> u32, x: u32): u32 = x + g()
f: (x: u32): u32 = arm64.rev32(x)`, 0, 0},
		{"a function declared in the body", `
rev32: (g: () -> u32, x: u32): u32 = x + g()
f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: (): u32 = u32(1)
  arm64.rev32(y)
}`, 2, 0},
	} {
		t.Run(test.name, func(t *testing.T) {
			library, own := 0, 0
			for _, call := range checkedLibraryCalls(t, test.source) {
				switch {
				case call.marked && call.method != "":
					t.Errorf("%s: a call resolved to a method carries the mark of a library call", call)
				case call.marked:
					library++
				case call.method == "":
					t.Errorf("%s: the call is written like a member of the library, and the checker left it neither a call of the library nor a method", call)
				default:
					own++
				}
			}
			if library != test.library || own != test.own {
				t.Errorf("%d calls of the library and %d through the binding, want %d and %d", library, own, test.library, test.own)
			}
		})
	}
}

// An instance of a generic function is checked in the scope of the package,
// not of the body that calls it: its call of the library is marked under a
// caller's local of the library's name, and a call through its own
// parameter of that name is not.
func TestAnInstanceMarksItsOwnLibraryCalls(t *testing.T) {
	const source = `
Arm: type = | Big | Little
fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }
through[T]: (carried: T, x: u32): u32 = arm64.rev32(arm64.rev32(x))
named[T]: (arm64: Arm, carried: T, x: u32): u32 = arm64.rev32(x)
f: (x: u32): u32 {
  arm64: Arm = Arm.Big
  through(arm64, x) + named(arm64, x, x) + arm64.rev32(x)
}
`
	library, own := 0, 0
	for _, call := range checkedLibraryCalls(t, source) {
		switch {
		case call.marked && call.method == "":
			library++
		case !call.marked && call.method == "Arm::rev32":
			own++
		default:
			t.Errorf("%s: neither a call of the library nor the method of Arm", call)
		}
	}
	// The two calls of the instance of `through`, and the calls through
	// the parameter of the instance of `named` and through the local.
	if library != 2 || own != 2 {
		t.Errorf("%d calls of the library and %d of the method, want 2 and 2", library, own)
	}
}

// A member the catalog of `arm64` or of `simd` lacks is refused, and is no
// call of the library for a stage that reads the tree all the same.
func TestAMemberOutsideTheCatalogIsNotMarked(t *testing.T) {
	for _, source := range []string{
		"f: (x: u32): u32 = arm64.no_such_instruction(x)",
		"f: (x: u32): u32 = simd.no_such_operation(x)",
	} {
		program := parseProgram(source)
		tc := setupTypeChecker(source)
		tc.CheckProgram(program)
		if len(tc.Errors()) == 0 {
			t.Errorf("%s: accepted", source)
		}
		calls := writtenLibraryCalls(program)
		if len(calls) != 1 || calls[0].marked {
			t.Errorf("%s: %v, want one call without the mark", source, calls)
		}
	}
}
