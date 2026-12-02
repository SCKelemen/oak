package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The NaN an operation yields is some NaN (docs/spec/20-types.md section
// 11.3.3): its sign, quiet bit, and payload are the implementation's,
// evaluation by evaluation, and it is signaling only if an operand is. A
// theorem is a claim about every conforming lane, so `oak prove` decides a
// claim about an operation's NaN only when it holds for every NaN the rule
// allows, and refutes one only when it fails for every such NaN
// (asm/floats_nan.go; docs/spec/125-verification.md section 3).

// proveVerdicts runs `oak prove` on the source and returns each theorem's
// verdict (decided, refuted, open) and the whole output.
func proveVerdicts(t *testing.T, name, src string) (map[string]string, string) {
	t.Helper()
	path := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	_, out := oak(t, "prove", "--cross", "go", path)
	if strings.Contains(out, "disagrees") {
		t.Fatalf("the lowerings or the rungs disagree:\n%s", out)
	}
	verdicts := map[string]string{}
	row := regexp.MustCompile(`(?m)^(decided|refuted|open|proved)\s+([A-Za-z0-9_]+):`)
	for _, m := range row.FindAllStringSubmatch(out, -1) {
		verdicts[m[2]] = m[1]
	}
	return verdicts, out
}

// TestProveSomeNaNProbes holds the four statements `oak prove` once
// decided and the compiled program falsifies. Each is a claim about which
// NaN an operation yields; the program below computes the same expressions
// and, compiled at the default optimization level, yields the NaN that
// makes each claim false: the C compiler removes x * 1.0 and the sum
// inside min, and the f16 widening helper shifts the fraction without
// setting the quiet bit. None may be decided, and none refuted: each
// holds in some lane (the interpreter quiets every NaN result).
func TestProveSomeNaNProbes(t *testing.T) {
	const theorems = `
// floatSomeNaN forced the quiet bit of the NaN a min yields.
min_nan_is_quiet: theorem (x: f32, y: f32) {
  !(is_nan(x) || is_nan(y)) || (u32_bits_f32(min(x, y)) & u32(0x00400000)) != u32(0)
}

// An operation over known operand bits folded to Arm's NaN.
fold_payload: theorem (u: u32) {
  u32_bits_f32(f32_bits_u32(u32(0x7fa00000)) * f32_bits_u32(u32(0x3f800000))) == u32(0x7fe00000)
}

// The exhaustive rung evaluated with the interpreter's NaN.
widen_quiet: theorem (p: u16) {
  x: u32 = u32_bits_f32(f32(f16_bits_u16(p)))
  (x & u32(0x7f800000)) != u32(0x7f800000) || (x & u32(0x007fffff)) == u32(0) || (x & u32(0x00400000)) != u32(0)
}

mul_one_quiet: theorem (p: u16) {
  o: f32 = 1.0
  x: u32 = u32_bits_f32(f32_bits_u32(u32(0x7f800000) | u32(p)) * o)
  (x & u32(0x00400000)) != u32(0) || p == u16(0)
}

// Two applications of one operation to the same operands are two NaNs.
two_applications: theorem (x: f32, y: f32) { u32_bits_f32(x + y) == u32_bits_f32(x + y) }

// The word-level rung (asm/wordlevel.go) folds an operation whose operands
// its forms make constant and substitutes a parameter an equality
// hypothesis fixes or equates: neither may bring back Arm's NaN or one NaN
// for two applications. Each of the three was decided by word-level
// normalization before the lowering gave an application its own NaN.
fold_payload_by_cancellation: theorem (n: u32) {
  u32_bits_f32(f32_bits_u32((n ^ n) | u32(0x7fa00000)) * f32_bits_u32(u32(0x3f800000))) == u32(0x7fe00000)
}
fold_payload_under_hypothesis: theorem (p: u32) {
  p != u32(0x7fa00000) || u32_bits_f32(f32_bits_u32(p) * f32_bits_u32(u32(0x3f800000))) == u32(0x7fe00000)
}
equal_operands_two_applications: theorem (x: f32, y: f32) {
  u32_bits_f32(x) != u32_bits_f32(y) || u32_bits_f32(x * x) == u32_bits_f32(y * y)
}
equal_operands_same: theorem (x: f32, y: f32) {
  a: f32 = x * x
  b: f32 = y * y
  u32_bits_f32(x) != u32_bits_f32(y) || (is_nan(a) && is_nan(b)) || u32_bits_f32(a) == u32_bits_f32(b)
}
is_nan_under_hypothesis: theorem (p: u32) {
  p != u32(0x7fa00000) || is_nan(f32_bits_u32(p) * f32_bits_u32(u32(0x3f800000)))
}

// What stays decided: whether the result is a NaN; the quiet bit where no
// operand is a signaling NaN; one bound value against itself; two
// applications up to the NaN.
min_nan_is_nan: theorem (x: f32, y: f32) { !(is_nan(x) || is_nan(y)) || is_nan(min(x, y)) }
fold_is_nan: theorem (u: u32) { is_nan(f32_bits_u32(u32(0x7fa00000)) * f32_bits_u32(u32(0x3f800000))) }
mul_one_is_nan: theorem (p: u16) {
  o: f32 = 1.0
  is_nan(f32_bits_u32(u32(0x7f800000) | u32(p)) * o) == (p != u16(0))
}
zero_over_zero_is_quiet: theorem () {
  z: f32 = 0.0
  (u32_bits_f32(z / z) & u32(0x7fc00000)) == u32(0x7fc00000)
}
quiet_in_quiet_out: theorem (p: u16) {
  o: f32 = 1.0
  (u32_bits_f32(f32_bits_u32(u32(0x7fc00000) | u32(p)) * o) & u32(0x00400000)) != u32(0)
}
numbers_make_quiet: theorem (x: f32, y: f32) {
  is_nan(x) || is_nan(y) || !is_nan(x - y) || (u32_bits_f32(x - y) & u32(0x00400000)) != u32(0)
}
one_binding: theorem (x: f32, y: f32) {
  s: f32 = x + y
  u32_bits_f32(s) == u32_bits_f32(s)
}
same_up_to_nan: theorem (x: f32, y: f32) {
  a: f32 = x + y
  b: f32 = x + y
  (is_nan(a) && is_nan(b)) || u32_bits_f32(a) == u32_bits_f32(b)
}

// A body that traps is refuted at the trapping input (the exhaustive
// rung's trap verdict and the bit level's trap obligations), and a trap is
// settled like a claim: it refutes when it fires whichever NaN the
// operations yield. Here the shift count is 7 plus the quiet bit of an
// operation's NaN, so the shift traps exactly when that NaN is quiet:
// beside a signaling operand the bit is the lane's and the theorem is
// neither decided nor refuted; beside a quiet operand every NaN is quiet
// and the trap is a refutation. The Oak side refutes none of them: it
// stands down over NaN leaves before its trap verdict.
trap_for_every_nan: theorem (p: u8, s: u8) {
  o: f32 = 1.0
  r: u32 = u32_bits_f32(f32_bits_u32(u32(0x7f800000) | u32(p)) * o)
  s != u8(8) || ((u8(1) << s) == u8(0) && r != u32(0))
}
trap_for_some_nan: theorem (p: u8) {
  o: f32 = 1.0
  r: u32 = u32_bits_f32(f32_bits_u32(u32(0x7f800001) | u32(p)) * o)
  (u8(1) << (u8(7) + u8_trunc_u32((r >> u32(22)) & u32(1)))) != u8(3)
}
trap_for_quiet_nan: theorem (p: u8) {
  o: f32 = 1.0
  r: u32 = u32_bits_f32(f32_bits_u32(u32(0x7fc00000) | u32(p)) * o)
  (u8(1) << (u8(7) + u8_trunc_u32((r >> u32(22)) & u32(1)))) != u8(3)
}
wide_trap_for_every_nan: theorem (x: f32, s: u8) {
  r: u32 = u32_bits_f32(x * x)
  s != u8(8) || ((u8(1) << s) == u8(0) && r != u32(0))
}

// What is refuted: false for every NaN the operation may yield.
sum_equals_itself: theorem (x: f32, y: f32) { x + y == x + y }
nan_times_one_is_a_number: theorem (p: u16) {
  o: f32 = 1.0
  !is_nan(f32_bits_u32(u32(0x7fc00000) | u32(p)) * o)
}
`
	// The expressions of the four probes, computed by the program.
	const program = `
putchar: (ch: c.Int): c.Int = c.extern("putchar")

hex: (v: u32): () {
  shift: u32 = 32
  i: u32 = 0
  while i < 8 {
    shift = shift - 4
    d: u32 = (v >> shift) & 15
    ch: u32 = d < 10 ? d + 48 | d + 87
    _ = putchar(c.Int(i32_bits_u32(ch)))
    i = i + 1
  }
  _ = putchar(c.Int(10))
}

min_neg_zero: (x: f32): u32 {
  z: f32 = -0.0
  u32_bits_f32(min(x, z))
}

folded: (): u32 = u32_bits_f32(f32_bits_u32(u32(0x7fa00000)) * f32_bits_u32(u32(0x3f800000)))

widened: (p: u16): u32 = u32_bits_f32(f32(f16_bits_u16(p)))

times_one: (p: u16): u32 {
  o: f32 = 1.0
  u32_bits_f32(f32_bits_u32(u32(0x7f800000) | u32(p)) * o)
}

main: (): i32 {
  hex(min_neg_zero(f32_bits_u32(u32(0x7fa00000))))
  hex(folded())
  hex(widened(u16(0x7d00)))
  hex(times_one(u16(1)))
  0
}
`
	verdicts, out := proveVerdicts(t, "probes.oak", theorems+"\nmain: (): i32 = 0\n")
	for _, name := range []string{"min_nan_is_quiet", "fold_payload", "widen_quiet", "mul_one_quiet", "two_applications", "fold_payload_by_cancellation", "fold_payload_under_hypothesis", "equal_operands_two_applications", "trap_for_some_nan"} {
		if verdicts[name] != "open" {
			t.Errorf("%s is %q, want open: the claim is about which NaN an operation yields", name, verdicts[name])
		}
	}
	for _, name := range []string{"min_nan_is_nan", "fold_is_nan", "mul_one_is_nan", "zero_over_zero_is_quiet", "quiet_in_quiet_out", "numbers_make_quiet", "one_binding", "same_up_to_nan", "equal_operands_same", "is_nan_under_hypothesis"} {
		if verdicts[name] != "decided" {
			t.Errorf("%s is %q, want decided: it holds for every NaN the rule allows", name, verdicts[name])
		}
	}
	for _, name := range []string{"sum_equals_itself", "nan_times_one_is_a_number"} {
		if verdicts[name] != "refuted" {
			t.Errorf("%s is %q, want refuted: it fails for every NaN the rule allows", name, verdicts[name])
		}
	}
	for _, name := range []string{"trap_for_every_nan", "trap_for_quiet_nan", "wide_trap_for_every_nan"} {
		if verdicts[name] != "refuted" || !regexp.MustCompile(`(?m)^refuted\s+`+name+`: the body traps`).MatchString(out) {
			t.Errorf("%s is %q, want refuted by its trap: it fires for every NaN the rule allows", name, verdicts[name])
		}
	}
	if t.Failed() {
		t.Logf("oak prove:\n%s", out)
	}

	// The compiled counterexamples: at --opt 1 every probe's NaN is
	// signaling, so each of the four claims is false in that lane.
	path := filepath.Join(t.TempDir(), "program.oak")
	if err := os.WriteFile(path, []byte(program), 0o600); err != nil {
		t.Fatal(err)
	}
	code, optimized := oak(t, "run", "--opt", "1", path)
	if code != 0 {
		t.Fatalf("oak run --opt 1: exit %d\n%s", code, optimized)
	}
	got := strings.Fields(optimized)
	if len(got) != 4 {
		t.Fatalf("oak run --opt 1 printed %q, want four patterns", optimized)
	}
	// min(sNaN, -0.0), sNaN * 1.0 folded, f32(f16 sNaN), sNaN * 1.0.
	want := []string{"7fa00000", "7fa00000", "7fa00000", "7f800001"}
	for k := range want {
		if got[k] == want[k] {
			continue
		}
		// The patterns are what clang produces for arm64 at -O1; another
		// compiler may compute an operation it removes here, which is the
		// freedom the rule gives it.
		if runtime.GOOS == "darwin" && runtime.GOARCH == "arm64" {
			t.Errorf("probe %d at --opt 1: %s, want the signaling NaN %s", k, got[k], want[k])
		} else {
			t.Logf("probe %d at --opt 1: %s on this host (%s on darwin/arm64)", k, got[k], want[k])
		}
	}
}

// someNaNOperation is an expression over x: f32 whose result may be a NaN.
type someNaNOperation struct{ name, expr string }

// someNaNClaim is a Bool over the operand x and the operation's result,
// spelled $R wherever the claim applies the operation.
type someNaNClaim struct{ name, body string }

// TestProveSomeNaNSoundness is the differential for the rule: over a
// family of small claims about the results of NaN-yielding operations —
// every operation against every way of observing its result, at the
// bit-level rung (a u32 pattern) and at the exhaustive rung (a u8 placed
// in the NaN range, the quiet NaN range, and beside one) — whatever `oak
// prove` decides must be true in the compiled program at --opt 0 and at
// --opt 1 and in the interpreter, on patterns that include signaling and
// quiet NaNs of both signs. A claim about which NaN that only one lane
// satisfies must be left open.
func TestProveSomeNaNSoundness(t *testing.T) {
	if testing.Short() {
		t.Skip("proves a few hundred theorems and compiles the program twice")
	}
	someNaNSoundness(t, "", false)
}

// TestProveNaNObservationSoundness is the same differential over the
// rung the family above never reaches: every claim guarded by a u128
// comparison, which neither lowering takes, so the exhaustive rung rests
// each u8 theorem on the interpreter with the NaNs of its operations
// tracked (evaluator/nan_observation.go) — and then again with every
// result carried through a record field before the claim reads it. What
// the tracked evaluation decides must be true in every lane, and what it
// refutes false in every lane, exactly as above.
func TestProveNaNObservationSoundness(t *testing.T) {
	if testing.Short() {
		t.Skip("proves a few hundred theorems and compiles the program twice, two times over")
	}
	t.Run("tracked", func(t *testing.T) { someNaNSoundness(t, "keep() && ", false) })
	t.Run("tracked through a record", func(t *testing.T) { someNaNSoundness(t, "keep() && ", true) })
}

// someNaNSoundness runs the differential. Every claim is prefixed by
// guard, and with carried set every result passes through a record field
// before the claim reads it.
func someNaNSoundness(t *testing.T, guard string, carried bool) {
	operations := []someNaNOperation{
		{"mul_one", "x * one()"},
		{"div_one", "x / one()"},
		{"add_neg_zero", "x + neg_zero()"},
		{"sub_zero", "x - zero()"},
		{"add_zero", "x + zero()"},
		{"sub_self", "x - x"},
		{"div_self", "x / x"},
		{"sqrt", "sqrt(x)"},
		{"fma", "fma(x, one(), neg_zero())"},
		{"min_one", "min(x, one())"},
		{"max_neg_zero", "max(x, neg_zero())"},
		{"min_num_one", "min_num(x, one())"},
		{"max_num_one", "max_num(x, one())"},
		{"round_trip", "f32_round_f64(f64(x))"},
	}
	claims := []someNaNClaim{
		{"nan_iff_operand", "is_nan($R) == is_nan(x)"},
		{"nan_if_operand", "!is_nan(x) || is_nan($R)"},
		{"number_if_operand", "is_nan(x) || !is_nan($R)"},
		{"nan_is_quiet", "!is_nan($R) || (u32_bits_f32($R) & u32(0x00400000)) != u32(0)"},
		{"quiet_unless_signaling_operand", "(is_nan(x) && (u32_bits_f32(x) & u32(0x00400000)) == u32(0)) || !is_nan($R) || (u32_bits_f32($R) & u32(0x00400000)) != u32(0)"},
		{"nan_is_positive", "!is_nan($R) || (u32_bits_f32($R) & u32(0x80000000)) == u32(0)"},
		{"nan_is_canonical", "!is_nan($R) || u32_bits_f32($R) == u32(0x7fc00000)"},
		{"nan_keeps_payload", "!is_nan(x) || (u32_bits_f32($R) & u32(0x003fffff)) == (u32_bits_f32(x) & u32(0x003fffff))"},
		{"is_operand", "u32_bits_f32($R) == u32_bits_f32(x)"},
		{"is_operand_on_numbers", "is_nan(x) || u32_bits_f32($R) == u32_bits_f32(x)"},
		{"equals_itself", "$R == $R"},
		{"two_applications_one_pattern", "u32_bits_f32($R) == u32_bits_f32($R)"},
		{"two_applications_same", "(is_nan($R) && is_nan($R)) || u32_bits_f32($R) == u32_bits_f32($R)"},
		{"total_order_reflexive", "total_order($R, $R)"},
		{"sorts_at_an_end", "!is_nan($R) || total_order($R, f32_bits_u32(u32(0xff800000))) || total_order(f32_bits_u32(u32(0x7f800000)), $R)"},
	}
	// The operand of an exhaustive-rung theorem: a u8 in a base pattern.
	bases := []struct {
		name string
		bits uint32
	}{{"nan", 0x7f800000}, {"quiet", 0x7fc00000}, {"one", 0x3f800000}}
	patterns := []uint32{
		0x7fc00000, 0x7fc00001, 0x7fffffff, 0xffc00000, 0xffd55555, // quiet NaNs
		0x7f800001, 0x7fa00000, 0x7fbfffff, 0xff800001, 0xffa00000, // signaling NaNs
		0x7f800000, 0xff800000, 0x00000000, 0x80000000, // infinities and zeros
		0x3f800000, 0xbf800000, 0x40200000, 0x00000001, 0x7f7fffff, 0xc1700000,
	}
	narrow := []uint32{0, 1, 2, 0x12, 0x55, 0x7f, 0x80, 0xff}

	var src strings.Builder
	src.WriteString(`putchar: (ch: c.Int): c.Int = c.extern("putchar")

// The constants an operation combines with, behind calls: the lanes may
// or may not see through them.
one: (): f32 = 1.0
zero: (): f32 = 0.0
neg_zero: (): f32 = -0.0

mark: (ok: Bool): () {
  _ = putchar(c.Int(ok ? 49 | 48))
}

// A u128 comparison, which keeps a theorem out of both lowerings (a
// record comparison did until the lowerings took aggregate equality), and
// a record that carries a result.
H: type = struct { x: f32, n: u8 }
held: (x: f32): H {
  h: H
  h.x = x
  h.n = u8(1)
  h
}
keep: (): Bool = u128(1) == u128(1)

`)
	type family struct {
		name   string
		narrow bool
		base   uint32
	}
	var families []family
	for _, op := range operations {
		for _, claim := range claims {
			result := "(" + op.expr + ")"
			if carried {
				result = "held(" + op.expr + ").x"
			}
			body := guard + "(" + strings.ReplaceAll(claim.body, "$R", result) + ")"
			// A name is its parts joined by one underscore: a source cannot
			// write two (docs/spec/83-modules.md section 7). The count of
			// verdicts below fails when two theorems share a name.
			wide := fmt.Sprintf("%s_%s", op.name, claim.name)
			fmt.Fprintf(&src, "%s: theorem (p: u32) {\n  x: f32 = f32_bits_u32(p)\n  %s\n}\n\n", wide, body)
			families = append(families, family{name: wide})
			for _, base := range bases {
				name := fmt.Sprintf("%s_%s_%s", op.name, claim.name, base.name)
				fmt.Fprintf(&src, "%s: theorem (q: u8) {\n  x: f32 = f32_bits_u32(u32(%d) | u32(q))\n  %s\n}\n\n", name, base.bits, body)
				families = append(families, family{name: name, narrow: true, base: base.bits})
			}
		}
	}
	theorems := src.String()

	verdicts, out := proveVerdicts(t, "family.oak", theorems+"\nmain: (): i32 = 0\n")
	if len(verdicts) != len(families) {
		t.Fatalf("oak prove reported %d of %d theorems:\n%s", len(verdicts), len(families), out)
	}
	// The family exists to exercise one path of the prover; a change to
	// what the lowerings take can move it to another, on which every
	// assertion below still passes. Hold it to its path.
	wideNames, narrowNames := map[string]bool{}, map[string]bool{}
	for _, f := range families {
		if f.narrow {
			narrowNames[f.name] = true
		} else {
			wideNames[f.name] = true
		}
	}
	if guard == "" {
		onLoweredPath(t, out, wideNames, narrowNames)
	} else {
		onTrackedPath(t, out, wideNames, narrowNames)
	}
	// A refuted theorem's counterexample: the claim must be false there in
	// every lane, since it is refuted only when it fails for every NaN.
	counterexample := regexp.MustCompile(`(?m)^refuted\s+([A-Za-z0-9_]+): counterexample [pq] ?= ?(\d+)`)
	var refutations []string
	for _, m := range counterexample.FindAllStringSubmatch(out, -1) {
		kind := "u32"
		if narrowNames[m[1]] {
			kind = "u8"
		}
		refutations = append(refutations, fmt.Sprintf("%s(%s(%s))", m[1], kind, m[2]))
	}

	// The program: every theorem at every sample, one character each, a
	// line per theorem.
	var calls []string
	const chunk = 40
	for start := 0; start < len(families); start += chunk {
		fmt.Fprintf(&src, "run_%d: (): () {\n", start/chunk)
		for _, f := range families[start:min(start+chunk, len(families))] {
			if f.narrow {
				for _, q := range narrow {
					call := fmt.Sprintf("%s(u8(%d))", f.name, q)
					calls = append(calls, call)
					fmt.Fprintf(&src, "  mark(%s)\n", call)
				}
			} else {
				for _, p := range patterns {
					call := fmt.Sprintf("%s(u32(%d))", f.name, p)
					calls = append(calls, call)
					fmt.Fprintf(&src, "  mark(%s)\n", call)
				}
			}
			src.WriteString("  _ = putchar(c.Int(10))\n")
		}
		src.WriteString("}\n\n")
	}
	for start := 0; start < len(refutations); start += chunk {
		fmt.Fprintf(&src, "refuted_%d: (): () {\n", start/chunk)
		for _, call := range refutations[start:min(start+chunk, len(refutations))] {
			fmt.Fprintf(&src, "  mark(%s)\n", call)
		}
		src.WriteString("}\n\n")
	}
	src.WriteString("main: (): i32 {\n")
	for start := 0; start < len(families); start += chunk {
		fmt.Fprintf(&src, "  run_%d()\n", start/chunk)
	}
	for start := 0; start < len(refutations); start += chunk {
		fmt.Fprintf(&src, "  refuted_%d()\n", start/chunk)
	}
	src.WriteString("  _ = putchar(c.Int(10))\n  0\n}\n")
	program := src.String()

	// Each lane's results: a line of 0/1 per theorem.
	lanes := map[string][]string{}
	path := filepath.Join(t.TempDir(), "program.oak")
	if err := os.WriteFile(path, []byte(program), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, level := range []string{"0", "1"} {
		code, printed := oak(t, "run", "--opt", level, path)
		if code != 0 {
			t.Fatalf("oak run --opt %s: exit %d\n%s", level, code, printed)
		}
		lines := strings.Fields(printed)
		if len(refutations) == 0 {
			lines = append(lines, "")
		}
		if len(lines) != len(families)+1 {
			t.Fatalf("oak run --opt %s printed %d lines, want %d", level, len(lines), len(families)+1)
		}
		lanes["compiled at --opt "+level] = lines
	}
	model, err := compiler.New().WithSource("family.oak", program).Check().Get()
	if err != nil {
		t.Fatalf("check: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter: %s", e.Message)
		}
	}
	interpreted := make([]string, 0, len(families))
	next := 0
	for _, f := range families {
		samples := len(patterns)
		if f.narrow {
			samples = len(narrow)
		}
		var line strings.Builder
		for k := 0; k < samples; k++ {
			call := parser.New(layout.New(scanner.New(calls[next]))).ParseProgram()
			next++
			result := evaluator.Eval(call, env)
			truth, isBool := result.(*object.Boolean)
			if !isBool {
				t.Fatalf("interpreter: %s is %s", calls[next-1], result.Inspect())
			}
			if truth.Value {
				line.WriteByte('1')
			} else {
				line.WriteByte('0')
			}
		}
		interpreted = append(interpreted, line.String())
	}
	var refuted strings.Builder
	for _, text := range refutations {
		call := parser.New(layout.New(scanner.New(text))).ParseProgram()
		truth, isBool := evaluator.Eval(call, env).(*object.Boolean)
		if !isBool {
			t.Fatalf("interpreter: %s is not a Bool", text)
		}
		if truth.Value {
			refuted.WriteByte('1')
		} else {
			refuted.WriteByte('0')
		}
	}
	interpreted = append(interpreted, refuted.String())
	lanes["the interpreter"] = interpreted
	for lane, lines := range lanes {
		for k, holds := range lines[len(families)] {
			if holds != '0' {
				t.Errorf("%s is refuted at its counterexample, and true there in %s", refutations[k], lane)
			}
		}
	}

	counts := map[string]int{}
	laneSplit := 0
	for k, f := range families {
		verdict := verdicts[f.name]
		counts[verdict]++
		agree := true
		for lane, lines := range lanes {
			if lines[k] != lanes["the interpreter"][k] {
				agree = false
			}
			if verdict == "decided" && strings.Contains(lines[k], "0") {
				t.Errorf("%s is decided, and false in %s (samples %s)", f.name, lane, lines[k])
			}
		}
		if !agree {
			laneSplit++
		}
	}
	t.Logf("%d claims: %d decided, %d refuted (%d counterexamples run in every lane), %d open; the lanes disagree on %d, none of them decided", len(families), counts["decided"], counts["refuted"], len(refutations), counts["open"], laneSplit)
	if counts["decided"] == 0 || counts["open"] == 0 || laneSplit == 0 {
		t.Errorf("the family does not exercise the rule: %v decided/refuted/open, %d lane splits", counts, laneSplit)
	}
}

// The two paths of the differential's families, told apart by what only
// one of them does. A u32 theorem is decided or refuted at the bit level
// when a lowering takes it, and is open with the lowering's refusal when
// none does. A u8 theorem is settled by the exhaustive rung either way,
// but on the lowered claim the rung knows what the tracked interpreter
// alone cannot: that the NaN of an operation over a quiet operand is quiet
// (nanPathSentinel), and so decides a claim the tracked path leaves open.

const (
	// nanPathSentinel is decided on the lowered path and open on the
	// tracked one: sNaN * 1.0 over a quiet operand yields a quiet NaN.
	nanPathSentinel = "mul_one_nan_is_quiet_quiet"
	// nanPathWideSentinel is decided at the bit level when a lowering
	// takes the family, and open when none does.
	nanPathWideSentinel = "mul_one_two_applications_same"

	exhaustiveDecided = "all 256 cases"
	exhaustiveDepends = "an operation yields a NaN and the claim depends on which"
	bitLevelDecided   = "at the bit level"
	bitLevelRefused   = "(bit-level: the body contains"
)

// pathRows counts, among the named theorems, the rows whose text holds
// each of the given marks.
func pathRows(out string, names map[string]bool, marks ...string) map[string]int {
	counts := map[string]int{}
	_, rows := nanReachRows(out)
	for name, row := range rows {
		if !names[name] {
			continue
		}
		for _, mark := range marks {
			if strings.Contains(row, mark) {
				counts[mark]++
			}
		}
	}
	return counts
}

// onTrackedPath fails when the family is not settled by the tracked
// interpreter alone: no lowering may take its theorems.
func onTrackedPath(t *testing.T, out string, wide, narrow map[string]bool) {
	t.Helper()
	verdicts, rows := nanReachRows(out)
	wideRows := pathRows(out, wide, bitLevelDecided, bitLevelRefused, "word-level")
	if wideRows[bitLevelDecided] != 0 || wideRows["word-level"] != 0 {
		t.Errorf("the family left the tracked path: %d of its u32 theorems are settled at the bit level and %d by word-level normalization, so a lowering takes them (is the guard still something neither lowering takes?)", wideRows[bitLevelDecided], wideRows["word-level"])
	}
	if wideRows[bitLevelRefused] != len(wide) {
		t.Errorf("the family left the tracked path: %d of its %d u32 theorems carry a lowering's refusal, want all of them", wideRows[bitLevelRefused], len(wide))
	}
	narrowRows := pathRows(out, narrow, exhaustiveDecided, exhaustiveDepends)
	if narrowRows[exhaustiveDecided] < 100 || narrowRows[exhaustiveDepends] < 100 {
		t.Errorf("the family left the tracked path: the exhaustive rung decided %d of its u8 theorems over all 256 cases and left %d open on a NaN, want at least 100 of each", narrowRows[exhaustiveDecided], narrowRows[exhaustiveDepends])
	}
	if verdicts[nanPathSentinel] != "open" || !strings.Contains(rows[nanPathSentinel], exhaustiveDepends) {
		t.Errorf("the family left the tracked path: %s is %q, which only the lowered claim can tell (a NaN over a quiet operand is quiet); the tracked interpreter leaves it open:\n%s", nanPathSentinel, verdicts[nanPathSentinel], rows[nanPathSentinel])
	}
	if verdicts[nanPathWideSentinel] != "open" {
		t.Errorf("the family left the tracked path: %s is %q, so a lowering takes it:\n%s", nanPathWideSentinel, verdicts[nanPathWideSentinel], rows[nanPathWideSentinel])
	}
}

// onLoweredPath fails when the family is not settled on the lowered claim:
// both lowerings must take its theorems.
func onLoweredPath(t *testing.T, out string, wide, narrow map[string]bool) {
	t.Helper()
	verdicts, rows := nanReachRows(out)
	wideRows := pathRows(out, wide, bitLevelDecided, bitLevelRefused)
	if wideRows[bitLevelDecided] < 20 || wideRows[bitLevelRefused] != 0 {
		t.Errorf("the family left the lowered path: %d of its u32 theorems are decided at the bit level (want at least 20) and %d carry a lowering's refusal (want none)", wideRows[bitLevelDecided], wideRows[bitLevelRefused])
	}
	narrowRows := pathRows(out, narrow, exhaustiveDecided, exhaustiveDepends, bitLevelRefused)
	if narrowRows[exhaustiveDecided] < 100 || narrowRows[bitLevelRefused] != 0 {
		t.Errorf("the family left the lowered path: the exhaustive rung decided %d of its u8 theorems over all 256 cases (want at least 100) and %d carry a lowering's refusal (want none)", narrowRows[exhaustiveDecided], narrowRows[bitLevelRefused])
	}
	if verdicts[nanPathSentinel] != "decided" || !strings.Contains(rows[nanPathSentinel], exhaustiveDecided) {
		t.Errorf("the family left the lowered path: %s is %q, and the lowered claim decides it (a NaN over a quiet operand is quiet); only the tracked interpreter leaves it open:\n%s", nanPathSentinel, verdicts[nanPathSentinel], rows[nanPathSentinel])
	}
	if verdicts[nanPathWideSentinel] != "decided" || !strings.Contains(rows[nanPathWideSentinel], bitLevelDecided) {
		t.Errorf("the family left the lowered path: %s is %q, want decided at the bit level:\n%s", nanPathWideSentinel, verdicts[nanPathWideSentinel], rows[nanPathWideSentinel])
	}
}

// keepStaysOutOfTheLowerings holds a probe family's guard to its purpose.
// prelude defines keep(), which the family's theorems call so that neither
// lowering takes them, and nan(), an operation's NaN made from numbers.
// Two sentinels over that prelude (which must load no NaN into a global:
// in such a package a tracked observation stands on either path) tell the
// paths apart: the quiet bit of nan() is decided on the lowered claim — a
// NaN made from numbers is quiet — and open to the tracked interpreter,
// which only sees its bits read; and a u64 theorem is decided at the bit
// level when a lowering takes it, and carries the lowering's refusal when
// none does.
func keepStaysOutOfTheLowerings(t *testing.T, prelude string) {
	t.Helper()
	const sentinels = `
path_sentinel_quiet: theorem (k: u8) { keep() && (u64_bits_f64(nan()) & u64(0x0008000000000000)) != u64(0) }
path_sentinel_wide: theorem (x: u64) { keep() && (is_nan(nan()) || x == u64(5)) }
main: (): i32 = 0
`
	_, out := proveVerdicts(t, "path.oak", prelude+sentinels)
	verdicts, rows := nanReachRows(out)
	if verdicts["path_sentinel_quiet"] != "open" || !strings.Contains(rows["path_sentinel_quiet"], exhaustiveDepends) {
		t.Errorf("the family left the tracked path: keep() no longer keeps a theorem out of the lowerings. path_sentinel_quiet is %q, which only the lowered claim can tell (a NaN made from numbers is quiet); the tracked interpreter leaves it open:\n%s", verdicts["path_sentinel_quiet"], rows["path_sentinel_quiet"])
	}
	if verdicts["path_sentinel_wide"] != "open" || !strings.Contains(rows["path_sentinel_wide"], bitLevelRefused) {
		t.Errorf("the family left the tracked path: keep() no longer keeps a theorem out of the lowerings. path_sentinel_wide is %q, want open with a lowering's refusal:\n%s", verdicts["path_sentinel_wide"], rows["path_sentinel_wide"])
	}
}
