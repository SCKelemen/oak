package nativegen

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
)

func TestPackedLocalByteInitializer(t *testing.T) {
	const elements = "0, u8(1), 2, 3, 124, 128, 254, u8(255), u8(255), 254, 128, 9, 8, 255, 0, 128, x"
	for _, tc := range []struct{ name, src string }{
		{"local", `get: (i: u32, x: u8): u8 { a: [17]u8 = [` + elements + `]; a[i] }`},
		{"result", `get: (x: u8): [17]u8 = [17]u8{` + elements + `}`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			checkPackedByteInitializer(t, tc.src)
		})
	}
}

func checkPackedByteInitializer(t *testing.T, src string) {
	t.Helper()
	fn, funcs, records, tc := checkedFillFunction(t, src, "get")
	body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, funcs, records, nil, nil, tc)
	if err != nil {
		t.Fatal(err)
	}
	if findings := asm.Check(body, fn, map[string]bool{"get": true}); len(findings) != 0 {
		t.Fatal(findings)
	}
	frameByteStores := 0
	for _, item := range body.Items {
		if ins, ok := item.(asm.Instruction); ok && ins.Mnemonic == "strb" {
			// The indirect result also copies the final byte to x8.
			if dst := ins.Operands[1].(asm.Memory); dst.Base.Class == asm.ClassSP {
				frameByteStores++
			}
		}
	}
	if frameByteStores != 1 {
		t.Fatalf("expected one frame byte store for the final parameter, got %d\n%s", frameByteStores, Describe(body))
	}
	if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
		t.Fatalf("packed byte initializer: %s", v.Message)
	}
}

func TestLargeLocalBorrowBounds(t *testing.T) {
	for _, borrow := range []struct{ name, typ string }{{"view", "[]u8"}, {"span", "[*]u8"}} {
		t.Run(borrow.name, func(t *testing.T) {
			// 65 bytes occupy 72 frame bytes. A wrong bound changes only
			// the trap domain because all readable elements are zero.
			src := fmt.Sprintf(`get: (i: u32): u8 {
  bytes: [65]u8
  first: %s = %s(&bytes)
  second: %s = first
  second[i]
}`, borrow.typ, borrow.name, borrow.typ)
			fn, funcs, records, tc := checkedFillFunction(t, src, "get")
			body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, funcs, records, nil, nil, tc)
			if err != nil {
				t.Fatal(err)
			}
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
				t.Fatalf("declared extent: %s", v.Message)
			}
			for _, n := range []string{"66", "72"} {
				other, _, _, _ := checkedFillFunction(t, strings.Replace(src, "[65]", "["+n+"]", 1), "get")
				if v := asm.Verify(body, other, other.Body); v.Kind == asm.VerdictProven {
					t.Fatalf("certified a 65-byte machine guard for a %s-byte source array", n)
				}
			}
		})
	}
}

func TestFixedFrameSubsliceRequiresInBoundsLiterals(t *testing.T) {
	g := generator{}
	parent := &arrayLocal{offset: 8, length: 65, elem: scalars["u32"]}
	src := span{array: parent, elem: parent.elem}
	lit := func(n int64) ast.Expression { return &ast.IntegerLiteral{Value: n} }
	for _, tc := range []struct{ start, count ast.Expression }{
		{lit(64), lit(2)}, {lit(66), lit(0)}, {lit(1), lit(0xffffffff)},
		{lit(0x100000000), lit(1)}, {&ast.Identifier{Value: "start"}, lit(4)},
		{lit(4), &ast.InvocationExpression{Function: &ast.Identifier{Value: "next"}}},
	} {
		if part := g.fixedFrameSubslice(src, tc.start, tc.count); part != nil {
			t.Fatalf("unexpected fixed extent for %v, %v", tc.start, tc.count)
		}
	}
	part := g.fixedFrameSubslice(src, lit(61), lit(4))
	if part == nil || part.offset != 252 || part.length != 4 || parent.offset != 8 || parent.length != 65 {
		t.Fatal("the subview must carry its own byte offset and element extent")
	}
}
