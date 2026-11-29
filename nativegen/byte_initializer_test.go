package nativegen

import (
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestPackedLocalByteInitializer(t *testing.T) {
	const src = `get: (i: u32, x: u8): u8 {
  a: [17]u8 = [0, 1, 2, 3, 124, 128, 254, 255, 255, 254, 128, 9, 8, 255, 0, 128, x]
  a[i]
}`
	fn, funcs, records, tc := checkedFillFunction(t, src, "get")
	body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, funcs, records, nil, nil, tc)
	if err != nil {
		t.Fatal(err)
	}
	if findings := asm.Check(body, fn, map[string]bool{"get": true}); len(findings) != 0 {
		t.Fatal(findings)
	}
	byteStores := 0
	for _, item := range body.Items {
		if ins, ok := item.(asm.Instruction); ok && ins.Mnemonic == "strb" {
			byteStores++
		}
	}
	if byteStores != 1 {
		t.Fatalf("expected a byte store only for the final parameter, got %d\n%s", byteStores, Describe(body))
	}
	if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
		t.Fatalf("packed array read: %s", v.Message)
	}
}
