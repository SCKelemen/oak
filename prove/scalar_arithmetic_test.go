package prove

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
)

// The oracle compares against the remaining distance to each bound before
// operating. The source checker instead examines the order after wrapping.
func TestScalarAddSubOverflow(t *testing.T) {
	solve, checker := evidenceTestSolver(t)
	for _, width := range []int{8, 16, 32, 64} {
		for _, sign := range []string{"u", "i"} {
			word := fmt.Sprint(sign, width)
			high := ^uint64(0) >> (64 - width)
			low := "0"
			if sign == "i" {
				high >>= 1
				low = "-high - " + word + "(1)"
			}
			for _, op := range []string{"add", "sub"} {
				t.Run(word+"_"+op, func(t *testing.T) {
					operator, under, over := "+", "false", "a > high - b"
					if op == "sub" {
						operator, under, over = "-", "a < b", "false"
					}
					if sign == "i" && op == "add" {
						under, over = "b < zero && a < low - b", "b >= zero && a > high - b"
					}
					if sign == "i" && op == "sub" {
						under, over = "b >= zero && a < low + b", "b < zero && a > high + b"
					}
					src := fmt.Sprintf(`arithmetic: theorem (a: %[1]s, b: %[1]s) {
  zero: %[1]s = 0
  high: %[1]s = %[3]d
  low: %[1]s = %[2]s
  under: Bool = %[4]s
  over: Bool = %[5]s
  expected: %[1]s = under ? low | (over ? high | a %[6]s b)
  %[1]s_saturating_%[7]s(a, b) == expected &&
    (under || over || %[1]s_trapping_%[7]s(a, b) == expected)
}

main: (): i32 = 0
`, word, low, high, under, over, operator, op)
					source := compiler.SourceText{Path: "arithmetic.oak", Text: src}
					ev, err := ProduceEvidence(source, "arithmetic", SynthesisOptions{}, solve)
					if err != nil {
						t.Fatal(err)
					}
					if row, err := ReplayEvidence(source, "arithmetic", ev, 1, checker); err != nil || row.Status != Decided {
						t.Fatal(row, err)
					}
				})
			}
		}
	}
}

func TestArithmeticTranslationRejectsDroppedTrap(t *testing.T) {
	model := check(t, `partial: theorem (a: i8, b: i8) { i8_trapping_add(a, b) == a + b }
product: theorem (a: i8, b: i8) { i8_trapping_mul(a, b) == a * b }
total: theorem (a: i8, b: i8) { true }
main: (): i32 = 0
`)
	total, reason, err := CNFFor(model, "total")
	if reason != "" || err != nil {
		t.Fatal(reason, err)
	}
	agreement, err := ScalarTranslationFor(model, "partial", total)
	if err != nil {
		t.Fatal(err)
	}
	product, err := ScalarTranslationFor(model, "product", total)
	if err != nil {
		t.Fatal(err)
	}
	for _, a := range []int{-128, -127, -1, 0, 1, 126, 127} {
		for b := -128; b <= 127; b++ {
			inputs := map[string]uint64{"a": uint64(uint8(a)), "b": uint64(uint8(b))}
			if differs := agreement.Evaluate(inputs); differs != (a+b < -128 || a+b > 127) {
				t.Fatalf("a=%d b=%d: translation differs=%t", a, b, differs)
			}
			if differs := product.Evaluate(inputs); differs != (a*b < -128 || a*b > 127) {
				t.Fatalf("a=%d b=%d: product translation differs=%t", a, b, differs)
			}
		}
	}
}

func TestProtocolArithmeticOverflow(t *testing.T) {
	source := compiler.SourceText{Path: "counter.oak", Text: `Counter: protocol = {
  data { n: u8, copy: u8 }
  init { n: u8(0), copy: u8(0) }
  initial Run
  select(k: u8): Run -> Run when k < u8(255) then {
    data.n = u8_trapping_add(k, 1)
    data.copy = u8_saturating_add(k, 1)
  }
}
consistent: invariant (s: CounterState, d: CounterData) { d.n == d.copy }
main: (): i32 = 0
`}
	solve, checker := evidenceTestSolver(t)
	ev, err := ProduceEvidence(source, "consistent", SynthesisOptions{Cases: 1}, solve)
	if err != nil || ev.Kind != "induction" || ev.Version != currentEvidenceVersion || len(ev.Obligations) != 6 || ev.Obligations[4].Name != "scalar_step_0" {
		t.Fatal(ev.Kind, ev.Version, len(ev.Obligations), err)
	}
	ev.Version = 5
	if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
	ev.Obligations = ev.Obligations[:3]
	if _, err := ReplayEvidence(source, "consistent", ev, 1, checker); err == nil {
		t.Fatal("accepted missing arithmetic obligations")
	}
	ev.Version = 4
	if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
	// Admit 255 and use a saturating call in the invariant as well.
	source.Text = strings.Replace(source.Text, "k < u8(255)", "k <= u8(255)", 1)
	source.Text = strings.Replace(source.Text, "d.n == d.copy", "u8_saturating_sub(d.n, d.copy) == u8(0)", 1)
	forms, err := inductionFormulas(source, "consistent", nil, currentEvidenceVersion)
	if err != nil || len(forms) != 6 || forms[4].name != "scalar_step_0" {
		t.Fatal(len(forms), err)
	}
	for _, k := range []uint64{254, 255} {
		inputs := map[string]uint64{"f0": 0, "f1": 0, "payload_value": k}
		if fails, trapped := forms[4].cnf.CounterexampleAt(inputs); fails != (k == 255) || trapped != fails {
			t.Fatalf("k=%d: fails=%v trapped=%v", k, fails, trapped)
		}
	}
}

func TestScalarProducts(t *testing.T) {
	solve, checker := evidenceTestSolver(t)
	for _, w := range []int{8, 16, 32} {
		for _, sign := range []string{"u", "i"} {
			word, wide := fmt.Sprint(sign, w), fmt.Sprint(sign, 2*w)
			t.Run(word, func(t *testing.T) {
				src := fmt.Sprintf(`product: theorem (a: %[1]s, b: %[1]s) {
  exact: %[2]s = %[2]s(a) * %[2]s(b)
  wrapped: %[1]s = a * b
  sat: %[1]s = %[1]s_saturating_%[2]s(exact)
  wrapped == %[1]s_trunc_%[2]s(exact) && %[1]s_saturating_mul(a, b) == sat &&
    (%[2]s(sat) != exact || %[1]s_trapping_mul(a, b) == wrapped)
}
main: (): i32 = 0
`, word, wide)
				source := compiler.SourceText{Path: "product.oak", Text: src}
				ev, err := ProduceEvidence(source, "product", SynthesisOptions{}, solve)
				if err != nil {
					t.Fatal(err)
				}
				if row, err := ReplayEvidence(source, "product", ev, 1, checker); err != nil || row.Status != Decided {
					t.Fatal(row, err)
				}
			})
		}
	}
}

func TestProductProtocolVersions(t *testing.T) {
	solve, checker := evidenceTestSolver(t)
	for _, operation := range []string{"k * u8(2)", "u8_saturating_mul(k, 2)", "u8_trapping_mul(k, 2)"} {
		t.Run(operation, func(t *testing.T) {
			src := fmt.Sprintf(`Counter: protocol = {
  data { n: u8, copy: u8 }
  init { n: u8(0), copy: u8(0) }
  initial Run
  scale(k: u8): Run -> Run when k < u8(128) then {
    data.n = %s
    data.copy = data.n
  }
}
consistent: invariant (s: CounterState, d: CounterData) { d.n == d.copy }
main: (): i32 = 0
`, operation)
			source := compiler.SourceText{Path: "counter.oak", Text: src}
			ev, err := ProduceEvidence(source, "consistent", SynthesisOptions{Cases: 1}, solve)
			if err != nil || ev.Kind != "induction" || ev.Version != currentEvidenceVersion || len(ev.Obligations) != 6 ||
				ev.Obligations[4].Name != "scalar_step_0" {
				t.Fatal(ev.Kind, ev.Version, len(ev.Obligations), err)
			}
			ev.Version = 6
			if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
				t.Fatal(row, err)
			}
			ev.Obligations = ev.Obligations[:3]
			if _, err := ReplayEvidence(source, "consistent", ev, 1, checker); err == nil {
				t.Fatal("accepted missing multiplication obligations")
			}
			ev.Version = 5
			if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
				t.Fatal(row, err)
			}
		})
	}
}

func TestScalarProductWidthLimit(t *testing.T) {
	for _, word := range []string{"i64", "u64"} {
		for _, mode := range []string{"trapping", "saturating"} {
			src := fmt.Sprintf("product: theorem (a: %[1]s, b: %[1]s) { %[1]s_%[2]s_mul(a, b) == a * b }\nmain: (): i32 = 0\n", word, mode)
			model := check(t, src)
			if _, err := scalarFormula(model, "product"); !errors.Is(err, asm.ErrScalarFragment) {
				t.Fatalf("%s %s: got %v, want unsupported full product", word, mode, err)
			}
		}
	}
}
