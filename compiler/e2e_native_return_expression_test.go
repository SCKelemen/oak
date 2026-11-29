package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

// Call the functions directly from Clang so each return must leave the
// enclosing Oak function, including when a caller passes a nonconstant flag.
func TestDarwinVerifiedScalarExpressionReturns(t *testing.T) {
	requireDarwinArm64Host(t)
	const functions = `
id: (x: i32): i32 = x
sum3: (a: i32, b: i32, c: i32): i32 = a + b + c
initializer: (b: Bool): i32 { x: i32 = id(b ? { return 42 } | 7); x + 1 }
operand: (b: Bool): i32 = sum3(3, b ? { return 41 } | 7, 5) + 1
nested: (b: Bool): i32 { return 2 + (b ? { return 40 } | 7) }
guarded: (b: Bool): i32 { flag: Bool = b && (b ? { return 39 } | true); flag ? 1 | 9 }
expression: (b: Bool): i32 = b ? { return 38 } | 7
`
	var oakMain, declarations, calls strings.Builder
	oakMain.WriteString("main: (): i32 {\n")
	for i, tc := range []struct {
		function       string
		taken, untaken int
	}{
		{"initializer", 42, 8},
		{"operand", 41, 16},
		{"nested", 40, 9},
		{"guarded", 39, 9},
		{"expression", 38, 7},
	} {
		fmt.Fprintf(&oakMain, "  assert(%s(true) == %d && %s(false) == %d)\n", tc.function, tc.taken, tc.function, tc.untaken)
		fmt.Fprintf(&declarations, "extern int32_t oak_%s(Bool);\n", tc.function)
		fmt.Fprintf(&calls, "  if (oak_%s(1) != %d || oak_%s(0) != %d) return %d;\n", tc.function, tc.taken, tc.function, tc.untaken, i+1)
	}
	source := functions + oakMain.String() + " 42\n}\n"
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("checked interpreter returned %d", got)
	}
	comp := New().WithSource("return_expression.oak", source).WithVerifiedProfile()
	image, err := comp.EmitExecutable().Get()
	if err != nil {
		t.Fatal(err)
	}
	if code, abnormal := runOakMachO(t, "return_expression", image); abnormal || code != 42 {
		t.Fatalf("Oak executable exited %d, abnormal %t", code, abnormal)
	}

	object, err := comp.EmitNativeObject(asm.MachO).Get()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	driver := "#include <stdint.h>\ntypedef enum oak_Bool { oak_Bool_False, oak_Bool_True } Bool;\n" + declarations.String() + "int main(void) {\n" + calls.String() + "  return 0;\n}\n"
	if err := os.WriteFile(filepath.Join(dir, "driver.c"), []byte(driver), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "returns.o"), object, 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("clang", "-std=c99", "-O2", "driver.c", "returns.o", "-o", "driver")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("linking the native object: %v\n%s", err, out)
	}
	if out, err := exec.Command(filepath.Join(dir, "driver")).CombinedOutput(); err != nil {
		t.Fatalf("calling the verified native functions: %v\n%s", err, out)
	}
}

// This source can use the C fallback as a whole. EmitNative then returns the
// C translation unit with no companion object for the system linker.
func TestDarwinMixedReturnInSkippedOperand(t *testing.T) {
	requireDarwinArm64Host(t)
	const source = `main: (): i32 { _ = false && (true ? { return 9 } | true); 42 }`
	comp := New().WithSource("skipped_return.oak", source).WithNativeBodies().WithNativeAsm()
	if _, code, abnormal := buildAndRunFrom(t, "skipped_return", comp); abnormal || code != 42 {
		t.Fatalf("mixed compilation exited %d, abnormal %t", code, abnormal)
	}
}

func TestDarwinVerifiedAggregateExpressionReturns(t *testing.T) {
	requireDarwinArm64Host(t)
	requireOperandOrder(t, `
Pair: type = struct { left: i32, right: i32 }
Maybe: type = None | Some: i32
record: (b: Bool): i32 {
  p: Pair = Pair { right: 1, left: b ? { return 41 } | 3 }
  p.left * 10 + p.right
}
variant: (b: Bool): i32 {
  m: Maybe = .Some(b ? { return 40 } | 3)
  m ? .None => 0 | .Some(x) => x
}
field: (b: Bool): i32 {
  p: Pair = Pair { left: 1, right: 5 }
  p.left = b ? { return 36 } | 3
  p.left
}
main: (): i32 {
  assert(field(true) == 36 && field(false) == 3)
  assert(record(true) == 41 && record(false) == 31)
  assert(variant(true) == 40 && variant(false) == 3)
  42
}
`, 42)
}
