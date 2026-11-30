package prove

import (
	"strings"
	"testing"
)

// Instances of generic sum types and the checked arithmetic forms at the
// bit level (docs/spec/30-adts-patterns.md section 1a, docs/spec/20-types.md
// sections 11.1 and 11.1a). A local, a callee's result, or a match
// scrutinee of Option[u32] or Result[u32, E] is an aggregate of leaves, as
// a declared sum type is: the decider takes each instantiation the checker
// recorded under the name the backends give it (Option_u32). A checked form
// is its Result[T, Overflow], Err(.Overflow) exactly when the exact result
// is outside T. Each claim states the exact result at a wider type, or by a
// test of the wrapped result other than the lowering's. The operands are 32
// and 64 bits wide, past the exhaustive rung, so these rows are the bit
// level's; before, each was open with `a local of type Option[u32]` or
// `u32_checked_add(a, b) as a place`.
func TestGenericInstancesAndCheckedForms(t *testing.T) {
	src := `
import(std)

ParseError: type = Empty | TooLong

find: (x: u32): Option[u32] = x < u32(128) ? .Some(x) | .None

parse: (x: u32): Result[u32, ParseError] = x == u32(0) ? .Err(.Empty) | (x > u32(1000) ? .Err(.TooLong) | .Ok(x))

option_call: theorem (x: u32) {
  find(x) ? | .Some(at) => at == x && x < u32(128) | .None => x >= u32(128)
}

option_local: theorem (x: u32) {
  got: Option[u32] = find(x)
  got ? | .Some(at) => at == x | .None => x >= u32(128)
}

result_local: theorem (x: u32) {
  r: Result[u32, ParseError] = parse(x)
  r ? | .Ok(v) => v == x && x != u32(0) && x <= u32(1000) | .Err(e) => x == u32(0) || x > u32(1000)
}

add_u32: theorem (a: u32, b: u32) {
  u32_checked_add(a, b) ? | .Ok(s) => u64(s) == u64(a) + u64(b) | .Err(e) => u64(a) + u64(b) > u64(4294967295)
}

sub_local: theorem (a: u32, b: u32) {
  r: Result[u32, Overflow] = u32_checked_sub(a, b)
  r ? | .Ok(d) => d == a - b && a >= b | .Err(e) => a < b
}

sub_i32: theorem (a: i32, b: i32) {
  i32_checked_sub(a, b) ? | .Ok(d) => i64(d) == i64(a) - i64(b) | .Err(e) => i64(a) - i64(b) > i64(2147483647) || i64(a) - i64(b) < i64(0) - i64(2147483648)
}

add_i64: theorem (a: i64, b: i64) {
  i64_checked_add(a, b) ? | .Ok(s) => s == a + b && (b >= i64(0)) == (s >= a) | .Err(e) => (b >= i64(0)) != (a + b >= a)
}

narrow_u8: theorem (x: u32) {
  u8_checked_u32(x) ? | .Ok(v) => u32(v) == x | .Err(e) => x > u32(255)
}

narrow_i16: theorem (x: i64) {
  i16_checked_i64(x) ? | .Ok(v) => i64(v) == x | .Err(e) => x > i64(32767) || x < i64(0) - i64(32768)
}

add_never_fails: theorem (a: u32, b: u32) {
  u32_checked_add(a, b) ? | .Ok(s) => true | .Err(e) => false
}

narrow_off_by_one: theorem (x: u32) {
  u8_checked_u32(x) ? | .Ok(v) => x < u32(255) | .Err(e) => true
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]Status{
		"option_call": Decided, "option_local": Decided, "result_local": Decided,
		"add_u32": Decided, "sub_local": Decided, "sub_i32": Decided, "add_i64": Decided,
		"narrow_u8": Decided, "narrow_i16": Decided,
		"add_never_fails": Refuted, "narrow_off_by_one": Refuted,
	}
	if len(results) != len(want) {
		t.Fatalf("got %d results, want %d: %+v", len(results), len(want), results)
	}
	for _, r := range results {
		if r.Status != want[r.Name] {
			t.Errorf("%s: status %s (%s), want %s", r.Name, r.Status, r.Detail, want[r.Name])
			continue
		}
		if r.Status == Decided && !strings.Contains(r.Detail, "bit level") {
			t.Errorf("%s: decided by %q, want the bit level", r.Name, r.Detail)
		}
		if r.Name == "narrow_off_by_one" && !strings.Contains(r.Detail, "x=255") {
			t.Errorf("narrow_off_by_one: %q, want the counterexample x=255", r.Detail)
		}
	}
}

// The checked forms over 8- and 16-bit operands, decided twice: by the
// exhaustive rung, which runs the interpreter (evaluator/arithmetic.go,
// evaluator/conversions.go), and at the bit level with the exhaustive rung
// held to one case. The two agreeing on every row checks the lowering's
// overflow tests against the interpreter's exact arithmetic, the signed
// product and the narrowing conversions among them.
func TestCheckedFormsAgreeWithTheInterpreter(t *testing.T) {
	src := `
import(std)

mul_u8: theorem (a: u8, b: u8) {
  u8_checked_mul(a, b) ? | .Ok(p) => u16(p) == u16(a) * u16(b) | .Err(e) => u16(a) * u16(b) > u16(255)
}

mul_i8: theorem (a: i8, b: i8) {
  i8_checked_mul(a, b) ? | .Ok(p) => i16(p) == i16(a) * i16(b) | .Err(e) => i16(a) * i16(b) > i16(127) || i16(a) * i16(b) < i16(0) - i16(128)
}

add_i8: theorem (a: i8, b: i8) {
  i8_checked_add(a, b) ? | .Ok(s) => i16(s) == i16(a) + i16(b) | .Err(e) => i16(a) + i16(b) > i16(127) || i16(a) + i16(b) < i16(0) - i16(128)
}

sub_u8: theorem (a: u8, b: u8) {
  u8_checked_sub(a, b) ? | .Ok(d) => d == a - b && a >= b | .Err(e) => a < b
}

narrow_i8: theorem (x: i16) {
  i8_checked_i16(x) ? | .Ok(v) => i16(v) == x | .Err(e) => x > i16(127) || x < i16(0) - i16(128)
}

narrow_u8: theorem (x: u16) {
  u8_checked_u16(x) ? | .Ok(v) => u16(v) == x | .Err(e) => x > u16(255)
}

mul_i8_wrong: theorem (a: i8, b: i8) {
  i8_checked_mul(a, b) ? | .Ok(p) => true | .Err(e) => i16(a) * i16(b) > i16(127)
}

main: (): i32 = 0
`
	model := check(t, src)
	exhaustive, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	blasted, err := Theorems(model, 1)
	if err != nil {
		t.Fatal(err)
	}
	if len(exhaustive) != 7 || len(blasted) != 7 {
		t.Fatalf("got %d and %d results, want 7 each", len(exhaustive), len(blasted))
	}
	for i, r := range exhaustive {
		b := blasted[i]
		want := Decided
		if r.Name == "mul_i8_wrong" {
			want = Refuted
		}
		if r.Status != want || !strings.Contains(r.Detail, "cases") && want == Decided {
			t.Errorf("%s: exhaustively %s (%s), want %s over all cases", r.Name, r.Status, r.Detail, want)
		}
		if b.Status != want || !strings.Contains(b.Detail, "bit level") && want == Decided {
			t.Errorf("%s: with one case %s (%s), want %s at the bit level", b.Name, b.Status, b.Detail, want)
		}
	}
}
