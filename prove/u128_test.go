package prove

import (
	"strings"
	"testing"
)

func TestU128WordLevelTheorems(t *testing.T) {
	src := `
pack: (upper: u64, lower: u64): u128 = (u128(upper) << u128(64)) | u128(lower)
high: (value: u128): u64 = u64_trunc_u128(value >> u128(64))
low: (value: u128): u64 = u64_trunc_u128(value)

t_u128_comm: theorem (a: u64, b: u64) {
  x: u128 = u128(a) + u128(b)
  x == u128(b) + u128(a)
}

t_u128_add_assoc: theorem (x: u128, y: u128, z: u128) {
  (x + y) + z == x + (y + z)
}

t_u128_add_sub_cancel: theorem (a: u64, b: u64) {
  (u128(a) + u128(b)) - u128(b) == u128(a)
}

t_u128_mul_comm: theorem (a: u64, b: u64) {
  u128(a) * u128(b) == u128(b) * u128(a)
}

t_u128_mul_distrib: theorem (x: u128, y: u128, z: u128) {
  x * (y + z) == x * y + x * z
}

t_u128_trunc_roundtrip_u64: theorem (a: u64) {
  u64_trunc_u128(u128(a)) == a
}

t_u128_trunc_roundtrip_u32: theorem (a: u32) {
  u32_trunc_u128(u128(a)) == a
}

t_u128_trunc_roundtrip_u16: theorem (a: u16) {
  u16_trunc_u128(u128(a)) == a
}

t_u128_trunc_roundtrip_u8: theorem (a: u8) {
  u8_trunc_u128(u128(a)) == a
}

t_u128_carry_free_add: theorem (a: u64, b: u64) {
  u128(a) + u128(b) >= u128(a) && u128(a) + u128(b) >= u128(b)
}

t_u128_bitwise_identities: theorem (x: u128, y: u128) {
  ((x ^ y) ^ y == x) &&
  ((x & ^x) == u128(0)) &&
  ((x | ^x) == ^u128(0)) &&
  ((^^x) == x) &&
  ((^x + u128(1)) == -x) &&
  ((x & y) <= x) &&
  (x <= (x | y))
}

t_u128_pack_halves: theorem (a: u64, b: u64) {
  high(pack(a, b)) == a && low(pack(a, b)) == b
}

t_u128_rshift_bound: theorem (x: u128, s: u128) {
  s >= u128(128) || (x >> s) <= x
}

t_u128_div_rem_identity: theorem (x: u128, d: u128) {
  d == u128(0) || (x / d) * d + (x % d) == x
}

t_u128_div_rem_bounds: theorem (x: u128, d: u128) {
  d == u128(0) || ((x % d) < d && (x / d) <= x)
}

t_u128_pow2_div_rem: theorem (x: u128) {
  (x / u128(8)) == (x >> u128(3)) && (x % u128(16)) == (x & u128(15))
}

main: (): i32 = 0
`
	model := check(t, src)
	// Test both direct Go ladder and deferred solver ladder.
	for _, deferred := range []bool{false, true} {
		results, err := TheoremsWith(model, 0, deferred)
		if err != nil {
			t.Fatalf("deferred=%v: %v", deferred, err)
		}
		if deferred {
			results = ResolvePending(results, nil,
				func(name string) (Result, bool) { return GoDecision(model, name, "") },
				func(name string) (Result, bool) { return GoWitness(model, name) })
		}
		for _, r := range results {
			if r.Status != Decided {
				t.Errorf("deferred=%v %s: got %s (%s), want decided", deferred, r.Name, r.Status, r.Detail)
				continue
			}
			// Wide theorems (not u8/u16) must discharge at word level in 0 BDD nodes.
			if r.Name != "t_u128_trunc_roundtrip_u8" && r.Name != "t_u128_trunc_roundtrip_u16" {
				if r.Nodes != 0 || !strings.Contains(r.Detail, "word-level") {
					t.Errorf("deferred=%v %s: got Nodes=%d detail=%q, want 0 BDD nodes word-level", deferred, r.Name, r.Nodes, r.Detail)
				}
			}
		}
	}
}

func TestU128BitLevelTheorems(t *testing.T) {
	src := `
import(std)

pack: (upper: u64, lower: u64): u128 = (u128(upper) << u128(64)) | u128(lower)
high: (value: u128): u64 = u64_trunc_u128(value >> u128(64))
low: (value: u128): u64 = u64_trunc_u128(value)

WidePair: type = struct { hi: u64, lo: u64, full: u128 }
Small128: type = u128 where value < u128(1000)

// types-as-proofs F5 probe: exact 128-bit specification of u64_saturating_add.
spec64_exact: theorem (a: u64, b: u64) {
  exact: u128 = u128(a) + u128(b)
  sat: u64 = u64_saturating_add(a, b)
  exact > u128(18446744073709551615) ? sat == u64(18446744073709551615) | u128(sat) == exact
}

checked64_exact: theorem (a: u64, b: u64) {
  exact: u128 = u128(a) + u128(b)
  u64_checked_add(a, b) ? | .Ok(s) => u128(s) == exact | .Err(_) => exact > u128(18446744073709551615)
}

carry_detect: theorem (a: u64, b: u64) {
  (u128(a) + u128(b) >= (u128(1) << u128(64))) == (a + b < a)
}

unpack_pack: theorem (x: u128) {
  pack(high(x), low(x)) == x
}

saturating_narrow_u64: theorem (x: u128) {
  s: u64 = u64_saturating_u128(x)
  x > u128(18446744073709551615) ? s == u64(18446744073709551615) | u128(s) == x
}

saturating_narrow_u32: theorem (x: u128) {
  s: u32 = u32_saturating_u128(x)
  x > u128(4294967295) ? s == u32(4294967295) | u128(s) == x
}

checked_narrow_u64: theorem (x: u128) {
  u64_checked_u128(x) ? | .Ok(v) => u128(v) == x | .Err(_) => x > u128(18446744073709551615)
}

var_shift_roundtrip: theorem (x: u128, s: u128) {
  s >= u128(128) || ((x << s) >> s) <= x
}

local_mutation: theorem (a: u64, b: u64) {
  acc: u128 = u128(a)
  res: u128 = b > u64(0) ? { acc = acc + u128(b); acc } | { acc }
  res == u128(a) + u128(b)
}

struct_u128: theorem (p: WidePair) {
  p.full != pack(p.hi, p.lo) || (high(p.full) == p.hi && low(p.full) == p.lo)
}

refined_u128: theorem (s: Small128) {
  s + u128(1) > s && u64_trunc_u128(s) < u64(1000)
}

add128: (a: u128, b: u128): u128 laws { associative, commutative, identity(u128(0)) } = a + b
sub128: (a: u128, b: u128): u128 laws { associative, commutative } = a - b

main: (): i32 = 0
`
	model := check(t, src)
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	byName := map[string]Result{}
	for _, r := range results {
		byName[r.Name] = r
	}
	wantDecided := []string{
		"spec64_exact", "checked64_exact", "carry_detect", "unpack_pack",
		"saturating_narrow_u64", "saturating_narrow_u32", "checked_narrow_u64",
		"var_shift_roundtrip", "local_mutation", "struct_u128", "refined_u128",
		"law_add128_associative", "law_add128_commutative",
		"law_add128_identity_left", "law_add128_identity_right",
	}
	for _, name := range wantDecided {
		r, ok := byName[name]
		if !ok || r.Status != Decided {
			t.Errorf("%s: got %+v, want decided", name, r)
		}
	}
	for _, name := range []string{"law_sub128_associative", "law_sub128_commutative"} {
		r, ok := byName[name]
		if !ok || r.Status != Refuted {
			t.Errorf("%s: got %+v, want refuted", name, r)
		}
	}
}

func TestU128FalseTheoremsAreRefuted(t *testing.T) {
	src := `
false_inc_gt: theorem (x: u128) { x + u128(1) > x }
false_add_ge: theorem (x: u128, y: u128) { x + y >= x }
false_sub_lt: theorem (x: u128) { x - u128(1) < x }
false_trunc_lossless: theorem (x: u128) { u128(u64_trunc_u128(x)) == x }
false_mul2_ge: theorem (x: u128) { x * u128(2) >= x }
false_shl_shr_id: theorem (x: u128) { ((x << u128(1)) >> u128(1)) == x }
false_sat_strict: theorem (x: u128) { u64_saturating_u128(x) < u64(18446744073709551615) }
false_wide_mul_fits64: theorem (a: u64, b: u64) { u128(a) * u128(b) < (u128(1) << u128(64)) }
false_max_lt: theorem (x: u128) { x < (u128(0) - u128(1)) }
false_narrow_u8_add: theorem (a: u64, b: u64) {
  s: u128 = u128(a) + u128(b)
  u64_trunc_u128(s) >= a
}
main: (): i32 = 0
`
	model := check(t, src)
	for _, deferred := range []bool{false, true} {
		results, err := TheoremsWith(model, 0, deferred)
		if err != nil {
			t.Fatalf("deferred=%v: %v", deferred, err)
		}
		if len(results) != 10 {
			t.Fatalf("got %d results, want 10", len(results))
		}
		for _, r := range results {
			if r.Status != Refuted {
				t.Errorf("deferred=%v %s: got %s (%s), want refuted", deferred, r.Name, r.Status, r.Detail)
			}
			if !strings.Contains(r.Detail, "counterexample ") {
				t.Errorf("deferred=%v %s: detail %q missing counterexample", deferred, r.Name, r.Detail)
			}
		}
	}
}

func TestU128TrappingTheoremsAreRefuted(t *testing.T) {
	src := `
shift_helper: (x: u128, s: u128): u128 = x << s

trap_shl_128: theorem (x: u128) { (x << u128(128)) == u128(0) }
trap_shr_129: theorem (x: u128) { (x >> u128(129)) == u128(0) }
trap_shl_var: theorem (x: u128, s: u128) { (x << s) == (x << s) }
trap_shl_off_by_one: theorem (x: u128, s: u128) { s > u128(128) || (x << s) == (x << s) }
trap_div_zero: theorem (x: u128) { (x / u128(0)) == u128(0) }
trap_rem_zero: theorem (x: u128) { (x % u128(0)) == u128(0) }
trap_div_var: theorem (x: u128, d: u128) { (x / d) <= x }
trap_div_wrong_guard: theorem (x: u128, d: u128) { d != u128(0) || (x / d) <= x }
trap_in_helper: theorem (x: u128) { shift_helper(x, u128(128)) == u128(0) }
trap_no_params: theorem () {
  s: u128 = u128(128)
  (u128(1) << s) == u128(0)
}
trap_narrow_param: theorem (k: u8) { (u128(k) / u128(0)) == u128(0) }
trap_assert: theorem (x: u128) {
  assert(x < u128(10))
  true
}

main: (): i32 = 0
`
	model := check(t, src)
	for _, deferred := range []bool{false, true} {
		results, err := TheoremsWith(model, 0, deferred)
		if err != nil {
			t.Fatalf("deferred=%v: %v", deferred, err)
		}
		if deferred {
			results = ResolvePending(results, nil,
				func(name string) (Result, bool) { return GoDecision(model, name, "") },
				func(name string) (Result, bool) { return GoWitness(model, name) })
		}
		if len(results) != 12 {
			t.Fatalf("got %d results, want 12", len(results))
		}
		for _, r := range results {
			if r.Status != Refuted {
				t.Errorf("deferred=%v %s: got %s (%s), want refuted", deferred, r.Name, r.Status, r.Detail)
			}
			if !strings.Contains(r.Detail, "traps") {
				t.Errorf("deferred=%v %s: detail %q should report a trap", deferred, r.Name, r.Detail)
			}
		}
	}
}
