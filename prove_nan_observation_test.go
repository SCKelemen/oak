package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// Where a theorem is outside both lowerings, the exhaustive rung rests on
// the interpreter, whose NaN for an operation is one choice of the many
// the language allows (docs/spec/20-types.md section 11.3.3). It holds
// each such NaN as some NaN and counts every use that could tell which it
// is (evaluator/nan_observation.go): a case with such a use is open, and a
// case without one is the language's for every NaN. These probes pin both
// sides: what is now decided — and is true compiled at --opt 0 and --opt 1
// and in the interpreter — and what must stay open, a NaN reaching every
// kind of use that is not on the allowlist, directly and through every
// way of carrying it there.

// nanObservationPrelude is the program the probes share. keep() compares
// two u128 values, which neither lowering takes, so every theorem that
// calls it is settled by the interpreter. (It compared two records until
// both lowerings took a record comparison, asm/verify.go aggregateEqual.)
const nanObservationPrelude = `
putchar: (ch: c.Int): c.Int = c.extern("putchar")

R: type = struct { x: f64, n: u8 }
P: type = struct { a: f64, b: f64 }
Maybe: type = | Some: f64 | None

mk: (x: f64): R {
  r: R
  r.x = x
  r.n = u8(1)
  r
}
keep: (): Bool = u128(1) == u128(1)

// An operation's NaN, at run time and in every lane: 0/0.
zero: (): f64 = 0.0
zero32: (): f32 = 0.0
nan: (): f64 = zero() / zero()
nan32: (): f32 = zero32() / zero32()

// The ways a value is carried without computing.
pass: (x: f64): f64 = x
first: (x: f64): f64 {
  a: [2]f64 = [2]f64{x, 1.0}
  a[0]
}
viewed: (x: f64): f64 {
  a: [2]f64 = [2]f64{x, 1.0}
  v: []f64 = view(&a)
  v[0]
}
flat: (x: f64): f64 {
  ps: [1]P = [1]P{P { a: x, b: 1.0 }}
  v: []f64 = view_as[f64](view(&ps))
  v[0]
}
some: (x: f64): Maybe {
  m: Maybe = .Some(x)
  m
}
unwrap: (m: Maybe): f64 = m ? | .Some(v) => v | .None => 0.0

// A package global whose initializer's operation yields a NaN.
G: f64 = f64(0.0) / f64(0.0)

mark: (ok: Bool): () {
  _ = putchar(c.Int(ok ? 49 | 48))
}
`

// nanObservationDecided hold for every NaN: nothing reads which one.
var nanObservationDecided = []struct{ name, body string }{
	// The gap: a record comparison is IEEE field by field, so two records
	// holding a NaN differ, whichever NaNs they are.
	{"nan_differs", "!(mk(f64(0.0) / f64(0.0)) == mk(f64(0.0) / f64(0.0)))"},
	{"scalar_twin", "!(f64(0.0) / f64(0.0) == f64(0.0) / f64(0.0))"},
	{"record_ne", "mk(nan()) != mk(nan())"},
	{"sum_ne", "some(nan()) != some(nan())"},
	{"record_field_is_nan", "keep() && is_nan(mk(nan()).x)"},
	{"array_element_is_nan", "keep() && is_nan(first(nan()))"},
	{"view_element_is_nan", "keep() && is_nan(viewed(nan()))"},
	{"scalar_view_is_nan", "keep() && is_nan(flat(nan()))"},
	{"payload_is_nan", "keep() && is_nan(unwrap(some(nan())))"},
	{"returned_is_nan", "keep() && is_nan(pass(nan()))"},
	{"arithmetic_is_nan", "keep() && is_nan(sqrt(abs(-(nan() + 1.0) * 2.0)))"},
	{"fma_is_nan", "keep() && is_nan(fma(nan(), 2.0, 1.0)) && is_nan(floor(nan())) && is_nan(round_even(nan()))"},
	{"min_max_are_nan", "keep() && is_nan(min(nan(), 1.0)) && is_nan(max(1.0, nan()))"},
	{"widths_are_nan", "keep() && is_nan(f32_round_f64(nan())) && is_nan(f64(nan32()))"},
	{"comparisons_are_false", "keep() && !(nan() < 1.0) && !(nan() <= 1.0) && !(nan() > 1.0) && !(nan() >= 1.0) && !(nan() == nan()) && nan() != nan()"},
	{"classes", "keep() && !is_finite(nan()) && !is_infinite(nan()) && !is_normal(nan())"},
	{"saturates_to_zero", "keep() && u8_saturating_f64(nan()) == u8(0) && i32_saturating_f64(nan()) == i32(0)"},
	{"quantified_is_nan", "keep() && forall (b: Bool) { is_nan(nan()) || b }"},
	{"global_is_nan", "keep() && is_nan(G) && G != G"},
	{"case_split", "keep() && (is_nan(f64_round_u8(k) / f64_round_u8(k)) == (k == u8(0)))"},
}

// nanObservationSites are the uses that are not on the allowlist, each a
// claim about $V that some NaN satisfies and some does not, or that the
// language leaves to the lane.
var nanObservationSites = []struct{ name, claim string }{
	{"bits", "(u64_bits_f64($V) >> u64(63)) == u64(0)"},
	{"copysign", "copysign(f64(1.0), $V) == f64(1.0)"},
	{"total_order", "total_order(f64(1.0), $V)"},
	{"min_num", "min_num($V, f64(1.0)) == f64(1.0)"},
	{"max_num", "max_num(f64(1.0), $V) == f64(1.0)"},
	{"simd_lane", "(u64_bits_f64(simd.extract_f64x2(simd.splat_f64x2($V), 0)) >> u64(63)) == u64(0)"},
	{"simd_insert", "total_order(f64(1.0), simd.extract_f64x2(simd.insert_f64x2(simd.splat_f64x2(1.0), 1, $V), 1))"},
}

// nanObservationCarriers are the ways an operation's NaN reaches a use.
var nanObservationCarriers = []struct{ name, value string }{
	{"direct", "nan()"},
	{"record_field", "mk(nan()).x"},
	{"array_element", "first(nan())"},
	{"call_return", "pass(nan())"},
	{"width_conversion", "f64(f32_round_f64(nan()))"},
	{"view", "viewed(nan())"},
	{"scalar_view", "flat(nan())"},
	{"payload", "unwrap(some(nan()))"},
	{"arithmetic", "(nan() + 1.0)"},
	{"sign_copies", "(-abs(nan()))"},
	{"global", "G"},
}

// nanObservationOpen are the other claims that must stay open.
var nanObservationOpen = []struct{ name, body string }{
	// Two applications' NaNs, compared by their bits after each passed
	// through a record.
	{"two_records_bitwise", "keep() && u64_bits_f64(mk(nan()).x) == u64_bits_f64(mk(nan()).x)"},
	{"two_payloads_bitwise", "keep() && u64_bits_f64(unwrap(some(nan()))) == u64_bits_f64(unwrap(some(nan())))"},
	{"narrow_bits", "keep() && (u32_bits_f32(f32_round_f64(nan())) >> u32(31)) == u32(0)"},
	{"widen_bits", "keep() && (u64_bits_f64(f64(nan32())) >> u64(63)) == u64(0)"},
	{"negated_bits", "keep() && (u64_bits_f64(-nan()) >> u64(63)) == u64(1)"},
	{"abs_payload", "keep() && (u64_bits_f64(abs(nan())) & u64(1)) == u64(0)"},
	{"copysign_onto_nan", "keep() && (u64_bits_f64(copysign(nan(), f64(1.0))) & u64(1)) == u64(0)"},
	{"half_bits", "keep() && (u16_bits_f16(f16_round_f32(nan32())) >> u16(15)) == u16(0)"},
	{"half_widened_bits", "keep() && (u32_bits_f32(f32(f16_round_f32(nan32()))) >> u32(31)) == u32(0)"},
	{"foreign_double_bits", "keep() && (u64_bits_f64(f64(c.Double(nan()))) >> u64(63)) == u64(0)"},
	{"quantified_bits", "keep() && forall (b: Bool) { (u64_bits_f64(nan()) >> u64(63)) == u64(0) || b }"},
	{"simd_operation", "keep() && (u64_bits_f64(simd.extract_f64x2(simd.div_f64x2(simd.splat_f64x2(0.0), simd.splat_f64x2(0.0)), 0)) >> u64(63)) == u64(0)"},
	// A global read in a body the lowering takes.
	{"global_bits_lowered", "(u64_bits_f64(G) >> u64(63)) == u64(0)"},
}

func TestProveNaNObservationProbes(t *testing.T) {
	if testing.Short() {
		t.Skip("proves about a hundred theorems and compiles the program twice")
	}
	var src strings.Builder
	src.WriteString(nanObservationPrelude)
	var decided, open []string
	for _, probe := range nanObservationDecided {
		fmt.Fprintf(&src, "%s: theorem (k: u8) { %s }\n", probe.name, probe.body)
		decided = append(decided, probe.name)
	}
	for _, site := range nanObservationSites {
		for _, carrier := range nanObservationCarriers {
			// One underscore joins the parts: a source cannot write two
			// (docs/spec/83-modules.md section 7).
			name := site.name + "_" + carrier.name
			fmt.Fprintf(&src, "%s: theorem (k: u8) { keep() && %s }\n", name, strings.ReplaceAll(site.claim, "$V", carrier.value))
			open = append(open, name)
		}
	}
	for _, probe := range nanObservationOpen {
		fmt.Fprintf(&src, "%s: theorem (k: u8) { %s }\n", probe.name, probe.body)
		open = append(open, probe.name)
	}
	theorems := src.String()

	verdicts, out := proveVerdicts(t, "observation.oak", theorems+"\nmain: (): i32 = 0\n")
	if len(verdicts) != len(decided)+len(open) {
		t.Fatalf("oak prove reported %d of %d theorems:\n%s", len(verdicts), len(decided)+len(open), out)
	}
	for _, name := range decided {
		if verdicts[name] != "decided" {
			t.Errorf("%s is %q, want decided: it holds whichever NaN the operations yield", name, verdicts[name])
		}
	}
	for _, name := range open {
		if verdicts[name] != "open" {
			t.Errorf("%s is %q, want open: the claim reads which NaN an operation yields", name, verdicts[name])
		}
	}
	if t.Failed() {
		t.Logf("oak prove:\n%s", out)
	}
	// The probes exist to exercise the tracked interpreter: keep() must
	// still keep a theorem out of both lowerings. This package loads a
	// NaN into a global, where a tracked observation stands on either
	// path, so the sentinels run over the prelude without it.
	const global = "G: f64 = f64(0.0) / f64(0.0)\n"
	if strings.Count(nanObservationPrelude, global) != 1 {
		t.Fatalf("the prelude no longer declares its NaN global as %q", global)
	}
	keepStaysOutOfTheLowerings(t, strings.Replace(nanObservationPrelude, global, "", 1))
	// And the decided probes are the exhaustive rung's.
	_, rows := nanReachRows(out)
	for _, name := range decided {
		if !strings.Contains(rows[name], "all 256 cases") {
			t.Errorf("%s is not decided by the exhaustive rung over all 256 cases:\n%s", name, rows[name])
		}
	}

	// Every decided probe, in every lane, at the case that makes the NaN
	// and at two that do not.
	samples := []int{0, 1, 255}
	var calls []string
	src.WriteString("\nmain: (): i32 {\n")
	for _, name := range decided {
		for _, k := range samples {
			call := fmt.Sprintf("%s(u8(%d))", name, k)
			calls = append(calls, call)
			fmt.Fprintf(&src, "  mark(%s)\n", call)
		}
	}
	src.WriteString("  _ = putchar(c.Int(10))\n  0\n}\n")
	program := src.String()
	path := filepath.Join(t.TempDir(), "program.oak")
	if err := os.WriteFile(path, []byte(program), 0o600); err != nil {
		t.Fatal(err)
	}
	lanes := map[string]string{}
	for _, level := range []string{"0", "1"} {
		code, printed := oak(t, "run", "--opt", level, path)
		if code != 0 {
			t.Fatalf("oak run --opt %s: exit %d\n%s", level, code, printed)
		}
		lanes["compiled at --opt "+level] = strings.TrimSpace(printed)
	}
	model, err := compiler.New().WithSource("observation.oak", program).Check().Get()
	if err != nil {
		t.Fatalf("check: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if failed, isErr := evaluator.Eval(model.Tree.Root, env).(*object.Error); isErr {
		t.Fatalf("interpreter: %s", failed.Message)
	}
	var interpreted strings.Builder
	for _, call := range calls {
		result := evaluator.Eval(parser.New(layout.New(scanner.New(call))).ParseProgram(), env)
		truth, isBool := result.(*object.Boolean)
		if !isBool {
			t.Fatalf("interpreter: %s is %s", call, result.Inspect())
		}
		if truth.Value {
			interpreted.WriteByte('1')
		} else {
			interpreted.WriteByte('0')
		}
	}
	lanes["the interpreter"] = interpreted.String()
	for lane, marks := range lanes {
		if len(marks) != len(calls) {
			t.Errorf("%s printed %d results, want %d: %q", lane, len(marks), len(calls), marks)
			continue
		}
		for i, mark := range marks {
			if mark != '1' {
				t.Errorf("%s is decided, and false in %s", calls[i], lane)
			}
		}
	}
	t.Logf("%d probes decided and true in %d lanes at %d cases each; %d open", len(decided), len(lanes), len(samples), len(open))
}
