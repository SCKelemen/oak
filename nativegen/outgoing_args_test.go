package nativegen

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
)

func TestReallocatePreservesOutgoingStackArguments(t *testing.T) {
	const source = `
tail: (a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32, h: u32, i: u32, j: u32, k: u32): u32 {
  total: u32 = i + j
  total = total ^ k
  total
}
caller: (x: u32, y: u32, z: u32): u32 {
  first: u32 = tail(x, y, z, x, y, z, x, y, x, y, z)
  tail(x, y, z, x, y, z, x, y, z, first, x)
}`
	fn, functions, _, tc := checkedFillFunction(t, source, "caller")
	for _, abi := range []struct {
		name   string
		packed bool
	}{{"AAPCS64", false}, {"Darwin", true}} {
		t.Run(abi.name, func(t *testing.T) {
			lane := Lane{Arch: asm.ArchArm64, PackedStackArgs: abi.packed, Reallocate: true}
			body, err := CompileFor(lane, fn, functions, nil, nil, nil, tc)
			if err != nil {
				t.Fatal(err)
			}
			if strings.Count(Describe(body), "bl tail") != 2 {
				t.Fatal("fixture must call the eleven-argument callee twice")
			}
			body.Callees = functions
			if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
				t.Fatalf("reallocated caller: %v", v.Message)
			}
		})
	}
}
