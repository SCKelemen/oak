package compiler

import (
	"path/filepath"
	"strings"
	"testing"
)

// The three builtins of a kernel body in a program that declares no
// kernel (docs/spec/56-kernels.md section 2a, library request D58).
//
// `lane`, `barrier` and `simd_shuffle_xor` belong to a kernel body
// (OAK-K0101), and the rule was asked only of a program that declares a
// kernel. Without one `oak vet` accepted the call, no backend had a
// lowering for it, the C backend wrote the callee as it was spelled, and
// every build stopped in the C compiler on a function nothing declares;
// the interpreter does not know the names, so a theorem that reaches one
// stayed open. The rule is asked of every program, of the calls the
// checker bound to the builtin, and every command reports it at the call.
func TestAKernelBuiltinIsRefusedInAProgramWithoutAKernel(t *testing.T) {
	for _, c := range []struct{ name, source, at, builtin, function string }{
		{"lane", "f: (): u32 = lane(64)\nmain: (): i32 = 0\n", "1:18", "lane", "f"},
		{"barrier", "f: (): u32 {\n  barrier()\n  7\n}\nmain: (): i32 = 0\n", "2:10", "barrier", "f"},
		{"simd_shuffle_xor", "f: (): u32 {\n  v: u32 = 3\n  v + simd_shuffle_xor(v, 4)\n}\nmain: (): i32 = 0\n", "3:23", "simd_shuffle_xor", "f"},
		{"in main", "main: (): i32 = i32(u8_trunc_u32(lane(4)))\n", "1:38", "lane", "main"},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := t.TempDir()
			want := "error[OAK-K0101]: " + filepath.Join(dir, "main.oak") + ":" + c.at + ": " + c.builtin + "() belongs to a kernel body; " + c.function + " is no kernel, and the program declares none"
			comp := calleeCompilation(dir, c.source)
			stages := map[string]func() error{
				"a check that generates nothing": func() error { _, err := comp.Check().Get(); return err },
				"oak vet":                        func() error { _, err := comp.WithCodegenChecks().SemanticModel().Get(); return err },
				"the C backend":                  func() error { _, err := comp.EmitC().Get(); return err },
			}
			for stage, run := range stages {
				err := run()
				if err == nil {
					t.Errorf("%s accepts the program", stage)
					continue
				}
				if !strings.HasPrefix(err.Error(), "kernels failed:") || !strings.Contains(err.Error(), want) {
					t.Errorf("%s: want the kernels phase to say\n  %s\ngot\n%v", stage, want, err)
				}
			}
		})
	}
}

// A declaration of the program under one of the three names is what its
// name calls (docs/spec/83-modules.md section 3.4), in a program without
// a kernel as in one with: the rule reads the checker's binding, and a
// call of the declaration is no call of the builtin.
func TestADeclarationNamedLikeAKernelBuiltinIsCalled(t *testing.T) {
	for _, c := range []struct{ name, source string }{
		{"a function of the package", "lane: (n: u32): u32 = n + 1\nmain: (): i32 = i32(u8_trunc_u32(lane(41)))\n"},
		{"a local that holds a function", "main: (): i32 {\n  barrier := fn(n: u32): u32 = n + 1\n  i32(u8_trunc_u32(barrier(41)))\n}\n"},
		{"a parameter that holds a function", "run: (lane: (u32) -> u32): u32 = lane(41)\ninc: (n: u32): u32 = n + 1\nmain: (): i32 = i32(u8_trunc_u32(run(inc)))\n"},
	} {
		t.Run(c.name, func(t *testing.T) {
			comp := calleeCompilation(t.TempDir(), c.source)
			checked, err := comp.Check().Get()
			if err != nil {
				t.Fatalf("a check that generates nothing refuses the program: %v", err)
			}
			if got := interpretRow(checked); got != "2" {
				t.Fatalf("the interpreter gives %s, want the declaration's value (42)", got)
			}
			if _, err := comp.WithCodegenChecks().SemanticModel().Get(); err != nil {
				t.Fatalf("`oak vet` refuses the program: %v", err)
			}
			if _, code, abnormal := buildAndRunFrom(t, "named", comp); abnormal || code != 42 {
				t.Fatalf("the built program exits (%d, %v), want 42", code, abnormal)
			}
		})
	}
}
