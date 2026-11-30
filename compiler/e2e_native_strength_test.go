package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/diagnostic"
)

// Strength reduction on the AArch64 lane (docs/spec/90-backend.md §16,
// docs/spec/94-assembler.md §9): a multiplication by a power of two is a
// shift, an unsigned division by one a shift and a remainder a mask, and
// a nonzero constant divisor needs no zero test; a variable divisor keeps
// its test and its division. The verifier proves every body against the
// Oak semantics — the reduction is reported with its count only when the
// verdict is proven — and the C backend's realization is the oracle.
const nativeStrengthProgram = `
midpoint: (lo: u32, hi: u32) -> u32 = lo + (hi - lo) / u32(2)
page_of: (index: u32) -> u32 = index * u32(512) + index % u32(8)
thirds: (n: u32) -> u32 = n / u32(3) + n % u32(3)
halves: (n: i32) -> i32 = n / 4
divide: (n: u32, d: u32) -> u32 = n / d

search: (keys: []u32, target: u32) -> u32 {
  lo: u32 = u32(0)
  hi: u32 = len(keys)
  found: u32 = u32(0)
  while lo < hi && found == u32(0) {
    mid: u32 = midpoint(lo, hi)
    k: u32 = keys[mid]
    k == target ? { found = mid + u32(1) } | {
      k < target ? { lo = mid + u32(1) } | { hi = mid }
    }
  }
  found
}

main: (): i32 {
  keys: [8]u32 = [8]u32{ u32(2), u32(3), u32(5), u32(7), u32(11), u32(13), u32(17), u32(19) }
  assert(search(view(&keys), u32(11)) == u32(5))
  assert(search(view(&keys), u32(4)) == u32(0))
  assert(midpoint(u32(3), u32(10)) == u32(6))
  assert(page_of(u32(13)) == u32(6656) + u32(5))
  assert(thirds(u32(10)) == u32(4))
  assert(halves(-9) == -2)
  assert(divide(u32(9), u32(2)) == u32(4))
  42
}
`

func TestE2ENativeStrengthReduction(t *testing.T) {
	requireArm64Host(t)
	var infos []string
	comp := New().WithSource("strength.oak", nativeStrengthProgram).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			infos = append(infos, d.Message)
		}
	})
	_, code, abnormal := buildAndRunFrom(t, "native_strength", comp)
	joined := strings.Join(infos, "\n")
	if abnormal || code != 42 {
		t.Fatalf("native strength reduction: exit = (%d, abnormal=%v), want 42\n%s", code, abnormal, joined)
	}
	for _, fn := range []string{"midpoint", "page_of", "thirds", "halves", "divide", "search"} {
		if !strings.Contains(joined, "asm unit "+fn+":") {
			t.Errorf("%s was not lowered by the native backend; diagnostics:\n%s", fn, joined)
		}
	}
	// The power-of-two sites rewrite in layer A (nativegen/rewrite.go),
	// each decided at the bit level before it applies; the untested
	// constant divisions by three and the signed division by four stay
	// the lowering's, proven by the verifier.
	for fn, want := range map[string]string{"midpoint": "layer A — strength reduction ×1 decided at the bit level", "page_of": "layer A — strength reduction ×2 decided at the bit level", "thirds": "2 constant operation(s) strength-reduced, proven", "halves": "1 constant operation(s) strength-reduced, proven"} {
		if !strings.Contains(joined, fn+": "+want) {
			t.Errorf("%s: want %q; diagnostics:\n%s", fn, want, joined)
		}
	}
	if strings.Contains(joined, "left as written") {
		t.Errorf("every power-of-two site must decide; diagnostics:\n%s", joined)
	}
	if strings.Contains(joined, "divide: 1 constant operation") || strings.Contains(joined, "keeps its plain arithmetic") {
		t.Errorf("a variable divisor must keep its test, and no body may fall back; diagnostics:\n%s", joined)
	}
	if _, code, abnormal := buildAndRunFrom(t, "native_strength_c", New().WithSource("strength.oak", nativeStrengthProgram)); abnormal || code != 42 {
		t.Fatalf("C backend: exit = (%d, abnormal=%v), want 42", code, abnormal)
	}
}

// Check both operand orders, narrow overflow, the highest encodable W/X shifts
// and a multiplier outside the single-add family.
func TestE2EARM64ShiftedAddProduct(t *testing.T) {
	requireArm64Host(t)
	const program = `
triple: (x: u32): u32 = x * u32(3)
quint: (x: i16): i16 = i16(5) * x
high32: (x: u32): u32 = x * u32(2147483649)
high64: (x: u64): u64 = x * u64(0x8000000000000001)
seven: (x: u32): u32 = x * u32(7)
next: (words: [*]u32): u32 { words[0] = words[0] + u32(1); words[0] }
next_five: (words: [*]u32): u32 = u32(5) * next(words)
main: (): i32 {
  words: [1]u32
  assert(next_five(span(&words)) == u32(5))
  assert(words[0] == u32(1))
  assert(triple(u32(4294967295)) == u32(4294967293))
  assert(quint(i16(32767)) == i16(32763))
  assert(quint(i16(-3)) == i16(-15))
  assert(high32(u32(3)) == u32(2147483651))
  assert(high64(u64(3)) == u64(0x8000000000000003))
  assert(seven(u32(11)) == u32(77))
  42
}
`
	var messages []string
	comp := New().WithSource("shifted_product.oak", program).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
		if d.Source == "native" {
			messages = append(messages, d.Message)
		}
	})
	model, err := comp.SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	expected := map[string]int64{"triple": 1, "quint": 2, "high32": 31, "high64": 63, "seven": -1, "next_five": 2}
	for _, fn := range model.AsmFunctions {
		shift, want := expected[fn.Name]
		if !want {
			continue
		}
		delete(expected, fn.Name)
		seen := false
		for _, it := range fn.Items {
			ins, ok := it.(asm.Instruction)
			if !ok || len(ins.Operands) != 3 {
				continue
			}
			source, shifted := ins.Operands[2].(asm.Shifted)
			if shift == -1 {
				seen = seen || ins.Mnemonic == "mul"
			} else if ins.Mnemonic == "add" && shifted && source.Kind == "lsl" && source.Amount == shift && ins.Operands[1] == source.Reg {
				seen = true
			}
		}
		if !seen || !strings.Contains(strings.Join(messages, "\n"), "asm unit "+fn.Name+": proven") {
			t.Errorf("missing verified product in %s: %v\n%s", fn.Name, fn.Items, strings.Join(messages, "\n"))
		}
	}
	if len(expected) != 0 {
		t.Fatalf("missing native functions %v\n%s", expected, strings.Join(messages, "\n"))
	}
	if _, code, abnormal := buildAndRunFrom(t, "shifted_product", comp); abnormal || code != 42 {
		t.Fatalf("shifted product returned %d, abnormal=%v", code, abnormal)
	}
}
