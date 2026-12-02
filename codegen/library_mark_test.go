package codegen

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/lowering"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// The emitter lowers a call as a member of a compiler-known library when
// the type checker marked it as one (ast.CallLibrary), and not when its
// callee is only spelled like one: a library's name steps aside for a
// binding of the program (docs/spec/92-ffi.md section 2), and the emitter
// has no scope to ask.

// invocationsOf lists the calls of a program in source order.
func invocationsOf(program *ast.Program) []*ast.InvocationExpression {
	var calls []*ast.InvocationExpression
	seen := map[*ast.InvocationExpression]bool{}
	var walk func(reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			if call, isCall := v.Interface().(*ast.InvocationExpression); isCall {
				if seen[call] {
					return
				}
				seen[call] = true
				calls = append(calls, call)
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(program))
	return calls
}

// A call written like a member of a library is one for the emitter only
// with the checker's mark: the same tree is read before the checker has
// seen it and after.
func TestLibraryCallTargetAsksTheMark(t *testing.T) {
	const source = `
malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")
f: (x: u32): u32 {
  unsafe {
    held: Buffer[u8] = c.own[u8](malloc(c.Size(u32(16))), u32(16))
    free(c.disown(held))
  }
  arm64.rev32(x) + simd.popcount_u32(x)
}
`
	p := parser.New(scanner.New(source))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		t.Fatalf("parser errors: %v", errs)
	}
	written := func() (targets, forms []string) {
		for _, call := range invocationsOf(program) {
			if library, member, ok := libraryCallTarget(call); ok {
				targets = append(targets, library+"."+member)
			}
			if libraryFormCall(call) {
				forms = append(forms, call.Function.String())
			}
		}
		return targets, forms
	}
	if targets, forms := written(); len(targets) != 0 || len(forms) != 0 {
		t.Errorf("before the checker has typed the program, the emitter takes %v and %v for calls of a library: nothing has said that the names are the libraries'", targets, forms)
	}
	tc := typechecker.New(object.NewEnvironment())
	tc.CheckProgram(program)
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("type errors: %v", errs)
	}
	targets, forms := written()
	if got, want := strings.Join(targets, " "), "c.extern c.extern c.Size c.disown arm64.rev32 simd.popcount_u32"; got != want {
		t.Errorf("the calls of a library the emitter knows: %s, want %s", got, want)
	}
	if len(forms) != 1 || !strings.Contains(forms[0], "own") {
		t.Errorf("the bracketed forms the emitter knows: %v, want the one c.own[u8]", forms)
	}
}

// With a local named like the library, the method of the local's type is
// called as the method, and the two calls of the library before the local
// is declared are the instruction's helper: the program of the library
// mark with a local of a sum type (compiler/library_mark_programs_test.go).
// The same holds for a function that takes a record first, which the
// checker rewrites to a plain call.
func TestMethodOfALocalNamedLikeTheLibraryIsEmittedAsTheMethod(t *testing.T) {
	for _, test := range []struct {
		name, source, own string
	}{
		{"a sum type", `
Arm: type = | Big | Little

fn (a: Arm) rev32(x: u32) -> u32 { x + u32(1) }

f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: Arm = Arm.Big
  arm64.rev32(y)
}
`, "oak_3Arm_rev32( arm64, y )"},
		{"a record", `
Arm: type = struct { v: u32 }

rev32: (a: Arm, x: u32): u32 = x + a.v

f: (x: u32): u32 {
  y: u32 = arm64.rev32(arm64.rev32(x))
  arm64: Arm = Arm { v: 1 }
  arm64.rev32(y)
}
`, "oak_rev32( arm64, y )"},
	} {
		t.Run(test.name, func(t *testing.T) {
			p := parser.New(scanner.New(test.source))
			program := p.ParseProgram()
			if errs := p.Errors(); len(errs) != 0 {
				t.Fatalf("parser errors: %v", errs)
			}
			tc := typechecker.New(object.NewEnvironment())
			tc.CheckProgram(program)
			if errs := tc.Errors(); len(errs) != 0 {
				t.Fatalf("type errors: %v", errs)
			}
			lowered := lowering.LowerProgram(program, tc)
			if used := collectUsedIntrinsics(lowered); len(used) != 1 || used[0] != "rev32" {
				t.Errorf("the instruction functions the program uses: %v, want rev32 for the two calls of the library", used)
			}
			generated, err := New("main", tc).Generate(lowered, tc)
			if err != nil {
				t.Fatalf("code generation: %v", err)
			}
			if !strings.Contains(generated, "oak_arm64_rev32( oak_arm64_rev32( x ) )") {
				t.Errorf("the calls of the library are not the instruction's helper:\n%s", linesWith(generated, "rev32"))
			}
			if !strings.Contains(generated, test.own) {
				t.Errorf("the call through the local is not %s:\n%s", test.own, linesWith(generated, "rev32"))
			}
			if got := strings.Count(generated, "oak_arm64_rev32( "); got != 3 {
				t.Errorf("the helper is named %d times, want its definition and the two calls of the library:\n%s", got, linesWith(generated, "rev32"))
			}
		})
	}
}

// linesWith are the lines of a text that hold a word, for a failure.
func linesWith(text, word string) string {
	var lines []string
	for _, line := range strings.Split(text, "\n") {
		if strings.Contains(line, word) {
			lines = append(lines, strings.TrimSpace(line))
		}
	}
	return strings.Join(lines, "\n")
}
