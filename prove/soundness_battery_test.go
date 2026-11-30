package prove

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// TestSoundnessFalseTheoremBattery is the B9 / G13 release gate: a corpus of
// 45+ distinct false, trapping, non-inductive, and stateful theorems spanning
// every prover rung (finite enumeration, word-level normalization, bit-level
// ROBDD, u128, quantifiers, refinements, constant tables, laws, protocols,
// floats, and package state).
//
// Invariant: NO case in this battery may EVER be reported Decided or Proved,
// under either the Go ladder (Theorems) or the deferred solver path
// (TheoremsWith + ResolvePending), with the Obligations syntax rewrite active.
func TestSoundnessFalseTheoremBattery(t *testing.T) {
	type batteryCase struct {
		name           string
		src            string
		target         string // theorem or liveness row name to inspect
		wantStatus     Status // expected exact status (Refuted or Open)
		wantDetailSub  string // optional substring expected in Detail
		skipObligation bool   // if true, compile without Obligations rewrite as well
	}

	cases := []batteryCase{
		// --- 1. Wrapping unsigned & signed arithmetic (u8..u128, i8..i64) ---
		{
			name:       "wrap_u8_add",
			src:        "t: theorem (x: u8) { x + u8(1) > x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_u16_sub",
			src:        "t: theorem (x: u16) { x - u16(1) < x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_u32_add",
			src:        "t: theorem (a: u32, b: u32) { a + b >= a }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_u64_mul",
			src:        "t: theorem (x: u64) { x * u64(2) >= x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_u128_inc",
			src:        "t: theorem (x: u128) { x + u128(1) > x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_i8_neg_min",
			src:        "t: theorem (x: i8) { x >= i8(0) || -x > i8(0) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_i16_add",
			src:        "t: theorem (x: i16) { x + i16(1) > x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "wrap_i32_div_min_neg1",
			src:        "t: theorem (x: i32) { x >= i32(0) || (x / i32(-1)) > i32(0) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:          "trap_i32_div_zero",
			src:           "t: theorem (x: i32) { (x / i32(0)) == i32(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:       "wrap_i64_sub",
			src:        "t: theorem (x: i64) { x - i64(1) < x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:          "trap_u32_trapping_add",
			src:           "t: theorem (a: u32, b: u32) { u32_trapping_add(a, b) >= a }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_i32_trapping_sub",
			src:           "t: theorem (a: i32, b: i32) { i32_trapping_sub(a, b) == a - b }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},

		// --- 2. Shift-count traps (== width, > width, variable count) ---
		{
			name:          "trap_shift_u8_eq_width",
			src:           "t: theorem (x: u8, s: u8) { s != u8(8) || (x << s) == u8(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_shift_u32_gt_width",
			src:           "t: theorem (x: u32) { (x << u32(33)) == u32(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_shift_u32_var",
			src:           "t: theorem (x: u32, s: u32) { (x >> s) <= x }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_shift_u64_eq_width",
			src:           "t: theorem (x: u64) { (x >> u64(64)) == u64(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_shift_u128_eq_width",
			src:           "t: theorem (x: u128) { (x << u128(128)) == u128(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_shift_u128_var_off_by_one",
			src:           "t: theorem (x: u128, s: u128) { s > u128(128) || (x << s) == (x << s) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},

		// --- 3. Division & remainder by zero ---
		{
			name:          "trap_div_zero_direct",
			src:           "t: theorem (x: u32) { (x / u32(0)) == u32(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_rem_zero_u128",
			src:           "t: theorem (x: u128) { (x % u128(0)) == u128(0) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_div_wrong_guard",
			src:           "t: theorem (x: u64, d: u64) { d != u64(0) || (x / d) <= x }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "trap_div_in_helper",
			src:           "div_h: (a: u32, b: u32): u32 = a / b\nt: theorem (x: u32, d: u32) { div_h(x, d) <= x }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:       "trap_div_in_quantifier",
			src:        "t: theorem (x: u32) { forall (d: u8) { (x / u32(d)) <= x } }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Open, // possible trap in quantifier body leaves bit-level open, never decided
		},

		// --- 4. Mixed-width signed/unsigned & narrowing truncation ---
		{
			name:       "mixed_i64_plus_i32_neg1",
			src:        "t: theorem (x: i32) { x >= i32(0) || i64(0) + x > i64(0) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "narrow_u8_trunc_u32_loss",
			src:        "t: theorem (x: u32) { u32(u8_trunc_u32(x)) == x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "narrow_u64_trunc_u128_loss",
			src:        "t: theorem (x: u128) { u128(u64_trunc_u128(x)) == x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},

		// --- 5. Quantifier refutations (shallow, deep > 100, nested, trapping) ---
		{
			name:       "quant_shallow_false",
			src:        "t: theorem () { forall (x: u8) { x < u8(5) } }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "quant_deep_past_100",
			src:        "t: theorem () { forall (x: u8) { x < u8(200) } }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "quant_nested_false",
			src:        "t: theorem (y: u32) { forall (i: u8) { exists (j: u8) { u32(i) + u32(j) == y } } }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "quant_trapping_array_body",
			src:        "t: theorem (a: [4]u32) { forall (i: u8) { a[u32(i)] == a[u32(i)] } }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Open,
		},

		// --- 6. Refinement construction traps & false where assumptions ---
		{
			name:          "refine_construct_trap",
			src:           "Small: type = u32 where value < u32(10)\nt: theorem (x: u32) { u32(Small(x)) < u32(10) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:       "refine_param_false_claim",
			src:        "Small: type = u32 where value < u32(10)\nt: theorem (s: Small) { s < u32(5) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "refine_field_false_claim",
			src:        "Head: type = u32 where value < u32(8)\nCursor: type = struct { at: Head, n: u32 }\nt: theorem (c: Cursor) { c.at < u32(4) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},

		// --- 7. Out-of-bounds array & constant-table indexing ---
		{
			name:          "oob_array_index",
			src:           "t: theorem (a: [4]u32, i: u32) { a[i] == a[i] }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},
		{
			name:          "oob_const_table_index",
			src:           "TBL: [4]u32 = [4]u32{ 10, 20, 30, 40 }\nt: theorem (i: u32) { TBL[i] >= u32(10) }\nmain: (): i32 = 0\n",
			target:        "t",
			wantStatus:    Refuted,
			wantDetailSub: "traps",
		},

		// --- 8. False scalar and record laws ---
		{
			name:       "false_scalar_law_assoc",
			src:        "bad_sub: (a: u32, b: u32): u32 laws { associative } = a - b\nmain: (): i32 = 0\n",
			target:     "law_bad_sub_associative",
			wantStatus: Refuted,
		},
		{
			name:       "false_u128_law_comm",
			src:        "bad_sub128: (a: u128, b: u128): u128 laws { commutative } = a - b\nmain: (): i32 = 0\n",
			target:     "law_bad_sub128_commutative",
			wantStatus: Refuted,
		},
		{
			name:       "false_record_law_idempotent",
			src:        "Box: type = struct { v: u8 }\nbad_add: (a: Box, b: Box): Box laws { idempotent } = Box { v: a.v + b.v }\nmain: (): i32 = 0\n",
			target:     "law_bad_add_idempotent",
			wantStatus: Refuted,
		},

		// --- 9. User-spoofed __base/__step obligations beside a false theorem ---
		{
			name:           "spoofed_base_step_false_theorem",
			src:            "p: theorem (x: u8) { x == u8(0) }\np__base: theorem () { true }\np__step: theorem () { true }\nmain: (): i32 = 0\n",
			target:         "p",
			wantStatus:     Refuted,
			skipObligation: true,
		},

		// --- 10. Protocol safety & liveness ---
		{
			name: "proto_false_reachable_invariant",
			src: `
Step: protocol = {
  data { n: u8 }
  init { n: u8(0) }
  initial Run
  inc: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }
}
too_tight: theorem (s: StepState, d: StepData) { d.n < u8(2) }
main: (): i32 = 0
`,
			target:     "too_tight",
			wantStatus: Refuted,
		},
		{
			name: "proto_true_non_inductive_invariant",
			src: `
NonInd: protocol = {
  data { n: u32, ok: Bool, flag: u8 }
  init { n: u32(0), ok: true, flag: u8(0) }
  initial Run
  bump(k: u32): Run -> Run when data.ok then { data.n = data.n + k }
  corrupt: Run -> Run when !data.ok then { data.flag = u8(1) }
}
true_non_inductive: theorem (s: NonIndState, d: NonIndData) { d.flag == u8(0) }
main: (): i32 = 0
`,
			target:        "true_non_inductive",
			wantStatus:    Open,
			wantDetailSub: NotInductive,
		},
		{
			name: "proto_unfair_liveness",
			src: `
Spin: protocol = {
  initial Wait
  spin: Wait -> Wait
  finish: Wait -> Done
  eventually Done
}
main: (): i32 = 0
`,
			target:        "spin_live1",
			wantStatus:    Refuted,
			wantDetailSub: "eventually Done",
		},

		// --- 11. Floating-point NaN / -0.0 / non-associativity false theorems ---
		{
			name:       "float_f32_nan_eq",
			src:        "t: theorem (x: f32) { x == x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "float_f64_nan_eq",
			src:        "t: theorem (x: f64) { x == x }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "float_f64_neg_zero_bits",
			src:        "t: theorem (x: f64) { x != f64(0.0) || u64_bits_f64(x) == u64(0) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},
		{
			name:       "float_f64_non_associative",
			src:        "t: theorem (a: f64, b: f64, c: f64) { (a + b) + c == a + (b + c) }\nmain: (): i32 = 0\n",
			target:     "t",
			wantStatus: Refuted,
		},

		// --- 12. Package-state-reading theorems (must be Open, never Decided) ---
		{
			name: "state_mutable_global",
			src: `
counter: u32 = 0
bump: (): u32 {
  counter = counter + u32(1)
  counter
}
t: theorem () { bump() == u32(1) }
main: (): i32 = 0
`,
			target:     "t",
			wantStatus: Open,
		},
		{
			name: "state_measured_constant",
			src: `
TILE: u32 (measured: 1, 16) = 4
t: theorem (x: u32) { x == x && TILE == u32(4) }
main: (): i32 = 0
`,
			target:     "t",
			wantStatus: Open,
		},
	}

	if len(cases) < 35 {
		t.Fatalf("soundness battery has only %d cases, require at least 35", len(cases))
	}

	checkResult := func(t *testing.T, mode string, tc batteryCase, results []Result) {
		t.Helper()
		var found *Result
		for i := range results {
			if results[i].Name == tc.target {
				found = &results[i]
				break
			}
		}
		if found == nil {
			t.Fatalf("%s: target row %q not found in %+v", mode, tc.target, results)
		}
		if found.Status == Decided || found.Status == Proved {
			t.Fatalf("SOUNDNESS VIOLATION (%s): %s reported %s (%s)", mode, tc.name, found.Status, found.Detail)
		}
		if found.Status != tc.wantStatus {
			t.Errorf("%s: %s got status %s (%s), want %s", mode, tc.name, found.Status, found.Detail, tc.wantStatus)
		}
		if tc.wantDetailSub != "" && !strings.Contains(found.Detail, tc.wantDetailSub) {
			t.Errorf("%s: %s detail %q does not contain %q", mode, tc.name, found.Detail, tc.wantDetailSub)
		}
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			// Compile with Obligations syntax rewrite.
			model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("battery.oak", tc.src).Check().Get()
			if err != nil {
				t.Fatalf("check (with Obligations) failed: %v", err)
			}

			// 1. Direct Go ladder: prove.Theorems(model, 0).
			goResults, err := Theorems(model, 0)
			if err != nil {
				t.Fatalf("Theorems: %v", err)
			}
			checkResult(t, "Theorems(go)", tc, goResults)

			// 2. Deferred solver path: TheoremsWith(model, 0, true) + ResolvePending
			// (declining each Pending row with Status 3 so goWitness & goDecider run).
			defResults, err := TheoremsWith(model, 0, true)
			if err != nil {
				t.Fatalf("TheoremsWith(deferred): %v", err)
			}
			verdicts := map[string]SolverVerdict{}
			for _, r := range defResults {
				if r.Status == Pending {
					verdicts[r.Name] = SolverVerdict{Status: 3}
				}
			}
			defResults = ResolvePending(defResults, verdicts,
				func(name string) (Result, bool) { return GoDecision(model, name, "") },
				func(name string) (Result, bool) { return GoWitness(model, name) })
			checkResult(t, "TheoremsWith(deferred)", tc, defResults)

			// 3. Also verify without Obligations rewrite when requested.
			if tc.skipObligation {
				rawModel, err := compiler.New().WithSource("battery_raw.oak", tc.src).Check().Get()
				if err != nil {
					t.Fatalf("check (raw) failed: %v", err)
				}
				rawResults, err := Theorems(rawModel, 0)
				if err != nil {
					t.Fatalf("Theorems(raw): %v", err)
				}
				checkResult(t, "Theorems(raw)", tc, rawResults)
			}
		})
	}
}

// TestProverFiftyRunDeterminism is the B9 determinism release gate: it runs a
// multi-rung theorem suite (finite enumeration, word-level algebra over u64
// and u128, bit-level ROBDD over u32 and u128, bounded quantifier, scalar law,
// protocol invariant, and concrete/trap refutations) 50 consecutive times and
// asserts byte-for-byte identical verdicts, statuses, counterexamples, and BDD
// node counts on every run.
func TestProverFiftyRunDeterminism(t *testing.T) {
	const src = `
// 1. Finite enumeration
enum_u8_xor: theorem (a: u8) { (a ^ a) == u8(0) }

// 2. Word-level algebra (u64 and u128)
word_u64_mul: theorem (a: u64, b: u64) { a * b == b * a }
word_u128_comm: theorem (a: u64, b: u64) {
  x: u128 = u128(a) + u128(b)
  x == u128(b) + u128(a)
}

// 3. Bit-level ROBDD (u32 and u128)
bdd_u32_carry: theorem (a: u32, b: u32) {
  (u64(a) + u64(b) >= (u64(1) << u64(32))) == (a + b < a)
}
bdd_u128_sat64: theorem (a: u64, b: u64) {
  exact: u128 = u128(a) + u128(b)
  sat: u64 = u64_saturating_add(a, b)
  exact > u128(18446744073709551615) ? sat == u64(18446744073709551615) | u128(sat) == exact
}

// 4. Bounded quantifier
quant_low_byte: theorem (y: u32) { exists (x: u8) { u32(x) == (y & u32(255)) } }

// 5. Scalar law (via Obligations)
join32: (a: u32, b: u32): u32 laws { associative, commutative } = a | b

// 6. Protocol invariant (via Obligations)
Counter: protocol = {
  data { n: u32 }
  init { n: u32(0) }
  initial On
  inc: On -> On when data.n < u32(10) then { data.n = data.n + u32(1) }
}
counter_bound: theorem (s: CounterState, d: CounterData) { d.n <= u32(10) }

// 7. Refutations (wrapping & trapping)
refute_u32_inc: theorem (x: u32) { x + u32(1) > x }
refute_u128_inc: theorem (x: u128) { x + u128(1) > x }
refute_shift_trap: theorem (x: u32, s: u32) { (x << s) == (x << s) }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("determinism.oak", src).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}

	serialize := func(results []Result) string {
		var b strings.Builder
		for _, r := range results {
			fmt.Fprintf(&b, "%s|%s|%v|%v|%s|%d|%s\n", r.Name, r.Status, r.Advisory, r.Invariant, r.Order, r.Nodes, r.Detail)
		}
		return b.String()
	}

	baseline, err := Theorems(model, 0)
	if err != nil {
		t.Fatalf("run 0: %v", err)
	}
	wantStatuses := map[string]Status{
		"enum_u8_xor":            Decided,
		"word_u64_mul":           Decided,
		"word_u128_comm":         Decided,
		"bdd_u32_carry":          Decided,
		"bdd_u128_sat64":         Decided,
		"quant_low_byte":         Decided,
		"law_join32_associative": Decided,
		"law_join32_commutative": Decided,
		"counter_bound":          Decided,
		"refute_u32_inc":         Refuted,
		"refute_u128_inc":        Refuted,
		"refute_shift_trap":      Refuted,
	}
	byName := map[string]Result{}
	for _, r := range baseline {
		byName[r.Name] = r
	}
	for name, want := range wantStatuses {
		if r, ok := byName[name]; !ok || r.Status != want {
			t.Fatalf("baseline %s: got %+v, want %s", name, r, want)
		}
	}

	expected := serialize(baseline)
	for run := 1; run < 50; run++ {
		got, err := Theorems(model, 0)
		if err != nil {
			t.Fatalf("run %d: %v", run, err)
		}
		actual := serialize(got)
		if actual != expected {
			t.Fatalf("run %d diverged from run 0:\n--- run 0 ---\n%s--- run %d ---\n%s", run, expected, run, actual)
		}
	}
}
