package nativegen

import (
	"errors"
	"fmt"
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

func TestNestedOutgoingStackArguments(t *testing.T) {
	const source = `
mix: (a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32, h: u32, i: u32, j: u32): u32 {
  sum := i + j
  sum = sum ^ u32(0)
  sum
}
outer: (x: u32): u32 {
  zero: u32 = 0
  mix(0,0,0,0,0,0,0,0, x+3, mix(0,0,0,0,0,0,0,0, x+20, zero))
}`
	fn, functions, _, tc := checkedFillFunction(t, source, "outer")
	for _, abi := range []struct {
		name   string
		packed bool
	}{{"AAPCS64", false}, {"Darwin", true}} {
		t.Run(abi.name, func(t *testing.T) {
			for _, reallocate := range []bool{false, true} {
				lane := Lane{Arch: asm.ArchArm64, PackedStackArgs: abi.packed, Reallocate: reallocate}
				body, err := CompileFor(lane, fn, functions, nil, nil, nil, tc)
				if err != nil {
					t.Fatal(err)
				}
				if strings.Count(Describe(body), "bl mix") != 2 {
					t.Fatal("fixture must retain both calls")
				}
				body.Callees = functions
				if v := asm.Verify(body, fn, fn.Body); v.Kind != asm.VerdictProven {
					t.Fatalf("reallocation %v: %s", reallocate, v.Message)
				}
			}
		})
	}
}

func TestLargeOutgoingArgsAvoidUnencodablePairOffsets(t *testing.T) {
	// 76 u64 parameters => 68 on the stack => 544 bytes of outgoing area (> 504).
	// Prologue/epilogue saves for x29/x30 and callee-saved registers sit at or
	// past offset 544 and must use str/ldr rather than stp/ldp (imm7*8 max 504).
	var params, args []string
	for i := 0; i < 76; i++ {
		params = append(params, fmt.Sprintf("p%d: u64", i))
		args = append(args, "x")
	}
	source := fmt.Sprintf(`
sink: (%s): u64 = p0 + p75
caller: (x: u64, y: u64): u64 {
  a: u64 = x + y
  b: u64 = x ^ y
  r: u64 = sink(%s)
  r + a + b
}
`, strings.Join(params, ", "), strings.Join(args, ", "))
	fn, functions, _, tc := checkedFillFunction(t, source, "caller")
	body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, nil, nil, nil, tc)
	if err != nil {
		t.Fatalf("compile caller with 544-byte outgoing area: %v", err)
	}
	if body.OutgoingArgs <= 504 {
		t.Fatalf("expected outgoing area > 504, got %d", body.OutgoingArgs)
	}
	for _, item := range body.Items {
		ins, ok := item.(asm.Instruction)
		if !ok || (ins.Mnemonic != "stp" && ins.Mnemonic != "ldp") {
			continue
		}
		if m, ok := ins.Operands[len(ins.Operands)-1].(asm.Memory); ok && (m.Offset > 504 || m.Offset < -512) {
			t.Fatalf("emitted out-of-range %s at offset %d", ins.Mnemonic, m.Offset)
		}
	}
	if _, _, err := asm.EncodeFunction(body); err != nil {
		t.Fatalf("encode large-outgoing caller: %v", err)
	}
	body.Callees = functions
	if errs := asm.Check(body, fn, map[string]bool{"sink": true}); len(errs) != 0 {
		t.Fatalf("check large-outgoing caller: %v", errs)
	}
}

func TestStackParamLoadImmediateBounds(t *testing.T) {
	// ARM64: frame near 4080 bytes plus u8 stack params puts frame + place.Offset
	// at or past 4096, exceeding ldrb's 12-bit unsigned offset limit (4095).
	t.Run("arm64_ldrb_overflow", func(t *testing.T) {
		var params []string
		for i := 0; i < 8; i++ {
			params = append(params, fmt.Sprintf("r%d: u64", i))
		}
		for i := 0; i < 4; i++ {
			params = append(params, fmt.Sprintf("b%d: u8", i))
		}
		source := fmt.Sprintf(`
f: (%s): u8 {
  buf: [4064]u8
  buf[u32(0)] = b3
  buf[u32(0)]
}
`, strings.Join(params, ", "))
		fn, functions, _, tc := checkedFillFunction(t, source, "f")
		body, err := CompileFor(Lane{Arch: asm.ArchArm64}, fn, functions, nil, nil, nil, tc)
		if err == nil {
			if _, _, encErr := asm.EncodeFunction(body); encErr != nil {
				t.Fatalf("compiled unencodable function instead of returning Unsupported: %v", encErr)
			}
			t.Fatalf("expected Unsupported for ldrb offset > 4095, compiled frame=%d", body.Frame)
		}
		var u Unsupported
		if !errors.As(err, &u) {
			t.Fatalf("expected Unsupported error, got %T: %v", err, err)
		}
	})

	// RV64: frame near 2032 bytes plus 3 stack params puts frame + place.Offset
	// past 2047, exceeding RV64 ld's signed 12-bit immediate.
	t.Run("rv64_ld_overflow", func(t *testing.T) {
		var params []string
		for i := 0; i < 11; i++ {
			params = append(params, fmt.Sprintf("p%d: u64", i))
		}
		// 240 local slots (1920 bytes) + save area puts frame at 2032 bytes,
		// and p10 sits at place.Offset == 16 => frame + 16 == 2048 > 2047.
		var locals strings.Builder
		locals.WriteString("  s: u64 = p10\n")
		for i := 0; i < 245; i++ {
			fmt.Fprintf(&locals, "  v%d: u64 = p0 + u64(%d)\n", i, i)
		}
		locals.WriteString("  s + v244\n")
		source := fmt.Sprintf("f: (%s): u64 {\n%s}\n", strings.Join(params, ", "), locals.String())
		fn, functions, _, tc := checkedFillFunction(t, source, "f")
		body, err := CompileFor(Lane{Arch: asm.ArchRV64}, fn, functions, nil, nil, nil, tc)
		if err == nil {
			if _, _, encErr := asm.EncodeFunction(body); encErr != nil {
				t.Fatalf("compiled unencodable RV64 function instead of returning Unsupported: %v", encErr)
			}
			t.Fatalf("expected Unsupported for RV64 ld offset > 2047, compiled frame=%d", body.Frame)
		}
		var u Unsupported
		if !errors.As(err, &u) {
			t.Fatalf("expected Unsupported error, got %T: %v", err, err)
		}
	})
}
