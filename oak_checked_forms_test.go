package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The checked forms (docs/spec/20-types.md section 11.1a:
// `T_checked_add|sub|mul` and the checked conversions between integers, each
// returning Result[T, Overflow]) are in the Oak solver's subset: the
// serializer makes the Result's sum type and the lowering builds it, Err
// where the exact result (the operand) leaves the range and Ok of the
// wrapped result (the operand) otherwise (prove/solver/syntax.oak
// sr_checked_result, lower.oak step_arithmetic). A theorem over one was
// outside the subset (reasons 113 and 142) and open under --solver self; now
// each is decided or refuted as the Go ladder decides it. The saturating
// row between integers keeps its own, and no other row is read as it.
func TestOakSolverTakesTheCheckedForms(t *testing.T) {
	const source = `Result[T, E]: type = Ok: T | Err: E
Overflow: type = | Overflow
safe_add: theorem (a: u8, b: u8) { u8_checked_add(a, b) ? | .Ok(s) => s == a + b && s >= a | .Err(e) => a + b < a }
overflowing: theorem () { (i16_checked_add(i16(32767), i16(1)) ? | .Ok(v) => u64(u16_bits_i16(v)) | .Err(e) => u64(0xeeee0000eeee)) == u64(0xeeee0000eeee) }
fits: theorem () { (u32_checked_mul(u32(3), u32(5)) ? | .Ok(v) => v | .Err(e) => u32(0)) == u32(15) }
sub_wide: theorem (a: u32, b: u32) { u32_checked_sub(a, b) ? | .Ok(d) => d + b == a | .Err(e) => a < b }
add_never_errs: theorem (a: u32, b: u32) { u32_checked_add(a, b) ? | .Ok(s) => s == a + b | .Err(e) => false }
signed_mul: theorem (a: i8, b: i8) { i8_checked_mul(a, b) ? | .Ok(p) => i16(p) == i16(a) * i16(b) | .Err(e) => i16(a) * i16(b) > i16(127) || i16(a) * i16(b) < i16(-128) }
conv_fits: theorem (x: u16) { u8_checked_u16(x) ? | .Ok(v) => u16(v) == x | .Err(e) => x > u16(255) }
conv_signed: theorem (x: i16) { i8_checked_i16(x) ? | .Ok(v) => i16(v) == x | .Err(e) => x > i16(127) || x < i16(-128) }
conv_wrong: theorem (x: u32) { u16_checked_u32(x) ? | .Ok(v) => true | .Err(e) => x < u32(70000) }
sat_still: theorem (x: u16) { u8_saturating_u16(x) == (x > u16(255) ? u8(255) | u8_trunc_u16(x)) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "checked.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "go", file)
	for _, want := range []string{"decided   safe_add:", "decided   overflowing:", "decided   fits:", "decided   sub_wide:", "refuted   add_never_errs:", "decided   signed_mul:", "decided   conv_fits:", "decided   conv_signed:", "refuted   conv_wrong:", "decided   sat_still:", "the Go ladder agrees on 10 of 10 rows"} {
		if !strings.Contains(text, want) {
			t.Fatalf("want %q in:\n%s", want, text)
		}
	}
}
