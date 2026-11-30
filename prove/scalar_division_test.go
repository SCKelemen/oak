package prove

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
)

func TestSignedDivisionAtEveryPowerOfTwo(t *testing.T) {
	for _, w := range []int{8, 16, 32, 64} {
		mask := ^uint64(0) >> (64 - w)
		signed := func(v uint64) int64 { return int64(v<<(64-w)) >> (64 - w) }
		for k := range w {
			magnitude := uint64(1) << k
			divisors := []uint64{-magnitude & mask}
			if k < w-1 {
				divisors = append(divisors, magnitude)
			}
			for _, bits := range divisors {
				src := fmt.Sprintf(`split: theorem (x: i%[1]d, q: i%[1]d, r: i%[1]d) {
  d: i%[1]d = i%[1]d_bits_u%[1]d(u%[1]d(%[2]d))
  x / d == q && x %% d == r
}
main: (): i32 = 0`, w, bits)
				model := check(t, src)
				source, err := scalarFormula(model, "split")
				if err != nil {
					t.Fatal(w, bits, err)
				}
				lowered, reason, err := CNFFor(model, "split")
				if err != nil || reason != "" {
					t.Fatal(w, bits, reason, err)
				}
				top := uint64(1) << (w - 1)
				inputs := []uint64{0, 1, mask, top, top - 1, top + 1, magnitude - 1, magnitude, magnitude + 1, -magnitude - 1, -magnitude, -magnitude + 1}
				if w == 8 {
					inputs = make([]uint64, 256)
					for i := range inputs {
						inputs[i] = uint64(i)
					}
				}
				for _, input := range inputs {
					x, d := signed(input), signed(bits)
					q, r := uint64(x/d)&mask, uint64(x%d)&mask
					for _, pair := range [][2]uint64{{q, r}, {q ^ 1, r}, {q, r ^ 1}} {
						values := map[string]uint64{"x": input, "q": pair[0], "r": pair[1]}
						wantFailure := pair != [2]uint64{q, r}
						sourceFails, loweredFails := source.cnf.Evaluate(values), lowered.Evaluate(values)
						if sourceFails != wantFailure || loweredFails != wantFailure {
							t.Fatalf("i%d %d / %d: supplied %v, want (%d,%d), source failure=%t lowered failure=%t", w, x, d, pair, signed(q), signed(r), sourceFails, loweredFails)
						}
					}
				}
			}
		}
	}
}

func TestUnsignedByteDivisionTrapPaths(t *testing.T) {
	for _, op := range []string{"/", "%"} {
		for _, guard := range []string{"", "d == u8(0) || "} {
			model := check(t, fmt.Sprintf(`bounded: theorem (x: u8, d: u8) { %su16(x %s d) <= u16(255) }
main: (): i32 = 0`, guard, op))
			source, err := scalarFormula(model, "bounded")
			if err != nil {
				t.Fatal(err)
			}
			lowered, reason, err := CNFFor(model, "bounded")
			if err != nil || reason != "" {
				t.Fatal(reason, err)
			}
			for x := range uint64(256) {
				for _, d := range []uint64{0, 1, 3, 255} {
					values := map[string]uint64{"x": x, "d": d}
					want := guard == "" && d == 0
					sf, st := source.cnf.CounterexampleAt(values)
					lf, lt := lowered.CounterexampleAt(values)
					if sf != want || st != want || lf != want || lt != want {
						t.Fatalf("guard=%q x=%d %s d=%d: source=(%t,%t), lowered=(%t,%t), want failure and trap=%t", guard, x, op, d, sf, st, lf, lt, want)
					}
				}
			}
		}
	}
}

func TestSignedDivisionProtocolEvidence(t *testing.T) {
	checkDivisionProtocolEvidence(t, "signed-division-protocol", "nonpositive", "v8")
}

func TestUnsignedByteDivisionProtocolEvidence(t *testing.T) {
	checkDivisionProtocolEvidence(t, "unsigned-byte-division-protocol", "bounded", "v9")
}

func TestUnsignedByteDivisionEvidenceBoundary(t *testing.T) {
	for _, tc := range []struct {
		word    string
		version int
		admits  bool
	}{
		{"u8", 10, true},
		{"u8", 9, false},
		{"u16", 10, false},
		{"i8", 10, false},
	} {
		model := check(t, fmt.Sprintf(`bounded: theorem (x: %[1]s, d: %[1]s) { d == %[1]s(0) || x %% d < d }
main: (): i32 = 0`, tc.word))
		_, err := scalarProofFormulas(model, "bounded", tc.version)
		if tc.admits && err != nil || !tc.admits && !errors.Is(err, asm.ErrScalarFragment) {
			t.Fatalf("%s evidence v%d: %v", tc.word, tc.version, err)
		}
	}
}

func checkDivisionProtocolEvidence(t *testing.T, fixture, property, version string) {
	t.Helper()
	path := "testdata/" + fixture + ".oak"
	body, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	source := compiler.SourceText{Path: path, Text: string(body)}
	solve, checker := evidenceTestSolver(t)
	original, err := os.ReadFile("testdata/" + fixture + "-" + version + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var old Evidence
	if err := json.Unmarshal(original, &old); err != nil {
		t.Fatal(err)
	}
	if row, err := ReplayEvidence(source, property, old, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
	ev, err := ProduceEvidence(source, property, SynthesisOptions{Cases: 1}, solve)
	if err != nil || ev.Kind != "induction" || len(ev.Obligations) != 6 || ev.Obligations[4].Name != "scalar_step_0" {
		t.Fatal(ev.Kind, len(ev.Obligations), err)
	}
	if row, err := ReplayEvidence(source, property, ev, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
	step := ev.Obligations[1]
	ev.Obligations[1] = old.Obligations[1]
	if _, err := ReplayEvidence(source, property, ev, 1, checker); err == nil {
		t.Fatal("accepted the opaque preservation proof for the exact quotient")
	}
	ev.Obligations[1] = step
	ev.Obligations = ev.Obligations[:3]
	if _, err := ReplayEvidence(source, property, ev, 1, checker); err == nil {
		t.Fatal("accepted missing division obligations")
	}
	old.Version = ev.Version
	if _, err := ReplayEvidence(source, property, old, 1, checker); err == nil {
		t.Fatal("accepted the earlier evidence as a current proof")
	}
}

func TestScalarDivisionAtEveryPowerOfTwo(t *testing.T) {
	for _, w := range []int{8, 16, 32, 64} {
		maxWord := ^uint64(0) >> (64 - w)
		for k := range w {
			d := uint64(1) << k
			src := fmt.Sprintf(`split: theorem (x: u%[1]d, q: u%[1]d, r: u%[1]d) {
  d: u%[1]d = u%[1]d(1) << u%[1]d(%[2]d)
  x / d == q && x %% d == r
}
main: (): i32 = 0
`, w, k)
			model := check(t, src)
			source, err := scalarFormula(model, "split")
			if err != nil {
				t.Fatal(w, k, err)
			}
			inputs := []uint64{0, d - 1, d, d + 1, maxWord - 1, maxWord}
			if w == 8 {
				inputs = make([]uint64, 256)
				for i := range inputs {
					inputs[i] = uint64(i)
				}
			}
			for _, x := range inputs {
				q, r := x/d, x%d
				for _, pair := range [][2]uint64{{q, r}, {q ^ 1, r}, {q, r ^ 1}} {
					values := map[string]uint64{"x": x, "q": pair[0], "r": pair[1]}
					if fails := source.cnf.Evaluate(values); fails != (pair[0] != q || pair[1] != r) {
						t.Fatalf("u%d x=%d d=%d supplied=%v want=(%d,%d) refuted=%t", w, x, d, pair, q, r, fails)
					}
				}
			}
		}
	}
}

func TestDivisionTranslationRejectsChangedRemainderAndMissingTrap(t *testing.T) {
	model := check(t, `eight: theorem (x: u8) { x % u8(8) == u8(0) }
four: theorem (x: u8) { x % u8(4) == u8(0) }
partial: theorem (x: u8) { x != u8(255) || x / u8(0) == x }
total: theorem (x: u8) { true }
narrow: theorem (x: u8) { x != u8(17) || x % u16(u8(255) + u8(1)) == u16(x) }
wide: theorem (x: u8) { x != u8(17) || x % (u16(255) + u16(1)) == u16(x) }
main: (): i32 = 0
`)
	for _, tc := range []struct {
		source, lowered string
		differs         func(uint64) bool
	}{
		{"eight", "four", func(x uint64) bool { return x%8 == 4 }},
		{"partial", "total", func(x uint64) bool { return x == 255 }},
		{"narrow", "wide", func(x uint64) bool { return x == 17 }},
	} {
		wrong, reason, err := CNFFor(model, tc.lowered)
		if err != nil || reason != "" {
			t.Fatal(reason, err)
		}
		agreement, err := ScalarTranslationFor(model, tc.source, wrong)
		if err != nil {
			t.Fatal(err)
		}
		for x := range uint64(256) {
			if fails := agreement.Evaluate(map[string]uint64{"x": x}); fails != tc.differs(x) {
				t.Fatalf("%s at x=%d: translation differs=%t", tc.source, x, fails)
			}
		}
	}
}

func TestDivisionProtocolEvidenceVersions(t *testing.T) {
	source := compiler.SourceText{Path: "split.oak", Text: `Split: protocol = {
  data { quot: u8, rem: u8, original: u8 }
  init { quot: u8(0), rem: u8(0), original: u8(0) }
  initial Run
  split(k: u8): Run -> Run then {
    data.quot = k / u8(8)
    data.rem = k % u8(8)
    data.original = k
  }
}
consistent: theorem (s: SplitState, d: SplitData) {
  d.rem < u8(8) && d.quot * u8(8) + d.rem == d.original
}
main: (): i32 = 0
`}
	solve, checker := evidenceTestSolver(t)
	for _, tc := range []struct {
		name, divisor string
		version       int
	}{
		{"literal", "u8(8)", 7},
		{"computed", "(u8(1) << u8(3))", 8},
	} {
		t.Run(tc.name, func(t *testing.T) {
			protocol := source
			protocol.Text = strings.ReplaceAll(source.Text, "k / u8(8)", "k / "+tc.divisor)
			ev, err := ProduceEvidence(protocol, "consistent", SynthesisOptions{Cases: 1}, solve)
			if err != nil || ev.Kind != "induction" || ev.Version != currentEvidenceVersion || len(ev.Obligations) != 6 || ev.Obligations[4].Name != "scalar_step_0" {
				t.Fatal(ev.Kind, ev.Version, len(ev.Obligations), err)
			}
			ev.Version = tc.version
			if row, err := ReplayEvidence(protocol, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
				t.Fatal(row, err)
			}
			ev.Obligations = ev.Obligations[:3]
			if _, err := ReplayEvidence(protocol, "consistent", ev, 1, checker); err == nil {
				t.Fatal("accepted missing division obligations")
			}
			ev.Version--
			if row, err := ReplayEvidence(protocol, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
				t.Fatal(row, err)
			}
		})
	}
	source.Text = strings.Replace(source.Text, "k / u8(8)", "k / u8(4)", 1)
	forms, err := inductionFormulas(source, "consistent", nil, currentEvidenceVersion)
	if err != nil || len(forms) != 6 || forms[4].name != "scalar_step_0" {
		t.Fatal(len(forms), err)
	}
	for _, k := range []uint64{3, 4} {
		values := map[string]uint64{"payload_value": k, "f0": 0, "f1": 0, "f2": 0}
		if fails, trapped := forms[4].cnf.CounterexampleAt(values); fails != (k == 4) || trapped {
			t.Fatalf("k=%d: refuted=%t trapped=%t", k, fails, trapped)
		}
	}
}
