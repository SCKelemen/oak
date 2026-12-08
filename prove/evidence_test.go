package prove

import (
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
)

//go:embed testdata/unreachable-cycle.oak
var cycleSource string

//go:embed testdata/scalar-widening.oak
var scalarWideningSource string

func scalarFormula(model *compiler.SemanticModel, property string) (evidenceFormula, error) {
	fns, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return evidenceFormula{}, err
	}
	cnf, err := asm.ScalarSourceCNF(fns[property], model.TypeChecker)
	return evidenceFormula{property, cnf}, err
}

func TestSignedTranslationRejectsZeroExtension(t *testing.T) {
	const source = `negative: theorem (x: i8) { i64(x) < i64(0) }
changed: theorem (x: i8) { i64(u8_bits_i8(x)) < i64(0) }
main: (): i32 = 0
`
	model := check(t, source)
	changed, why, err := CNFFor(model, "changed")
	if err != nil || why != "" {
		t.Fatal(why, err)
	}
	equivalence, err := ScalarTranslationFor(model, "negative", changed)
	if err != nil {
		t.Fatal(err)
	}
	for x := range uint64(256) {
		values := map[string]uint64{"x": x}
		if differs := equivalence.Evaluate(values); differs != (x >= 128) {
			t.Fatalf("x=%#x, translation differs=%t", x, differs)
		}
	}
	if _, err := ReplayScalarCounterexample(model, "negative", changed, map[string]uint64{"x": 128}); err == nil {
		t.Fatal("accepted a clause witness at which the source returns true")
	}
}

func TestUnreachableStepDoesNotRefuteInvariant(t *testing.T) {
	model := check(t, cycleSource)
	for _, deferSolver := range []bool{true, false} {
		for _, cases := range []int{1, 16} {
			rows, err := TheoremsWith(model, cases, deferSolver)
			if err != nil {
				t.Fatal(err)
			}
			want := Open
			if cases == 16 {
				want = Decided
			}
			if rows[0].Name != "bounded" || rows[0].Status != want || rows[0].Trace != nil {
				t.Fatalf("cases %d: %+v", cases, rows[0])
			}
		}
	}
	source := compiler.SourceText{Path: "cycle.oak", Text: cycleSource}
	if _, err := ProduceEvidence(source, "bounded", SynthesisOptions{Cases: 1}, nil); !errors.Is(err, ErrEvidenceOpen) {
		t.Fatalf("budget-limited production: %v", err)
	}
}

func TestReplayRejectsAlteredPathAndMissingSuccessor(t *testing.T) {
	broken := strings.Replace(cycleSource, "n <= u8(2)", "n < u8(2)", 1)
	source := compiler.SourceText{Path: "cycle.oak", Text: broken}
	ev, err := ProduceEvidence(source, "bounded", SynthesisOptions{Cases: 16}, nil)
	if err != nil || ev.Trace == nil || !slices.Equal(ev.Trace.Actions, []int64{0}) {
		t.Fatal(ev, err)
	}
	r, err := ReplayEvidence(source, "bounded", ev, 16, nil)
	if err != nil || r.Status != Refuted || !strings.Contains(r.Detail, "n: 2") {
		t.Fatal(r, err)
	}
	for _, actions := range [][]int64{{}, {0, 0}, {-1}, {1}} {
		ev.Trace = &ProtocolTrace{Actions: actions}
		if _, err := ReplayEvidence(source, "bounded", ev, 16, nil); err == nil {
			t.Fatal("accepted actions", actions)
		}
	}
	source.Text = cycleSource
	ev, err = ProduceEvidence(source, "bounded", SynthesisOptions{Cases: 16}, nil)
	if err != nil || ev.Kind != "closure" || len(ev.Tree) != 1 {
		t.Fatal(ev, err)
	}
	ev.Tree = nil
	if _, err := ReplayEvidence(source, "bounded", ev, 16, nil); err == nil {
		t.Fatal("accepted incomplete closure")
	}
}

func TestClosureEvidenceTwoPhaseCommit(t *testing.T) {
	data, err := os.ReadFile("../golden/quint/two_phase_commit.oak")
	if err != nil {
		t.Fatal(err)
	}
	source := compiler.SourceText{Path: "two_phase_commit.oak", Text: string(data)}
	ev, err := ProduceEvidence(source, "consistency", SynthesisOptions{Cases: DefaultCases}, nil)
	if err != nil || ev.Kind != "closure" || len(ev.Tree) != 287 {
		t.Fatal(ev.Kind, len(ev.Tree), err)
	}
	r, err := ReplayEvidence(source, "consistency", ev, DefaultCases, nil)
	if err != nil || r.Status != Decided {
		t.Fatal(r, err)
	}
	ev, err = ProduceEvidence(source, "never_all_committed", SynthesisOptions{Cases: DefaultCases}, nil)
	if err != nil || ev.Trace == nil || len(ev.Trace.Actions) < 3 {
		t.Fatal(ev, err)
	}
	r, err = ReplayEvidence(source, "never_all_committed", ev, 1, nil)
	if err != nil || r.Status != Refuted {
		t.Fatal(r, err)
	}
}

func evidenceTestSolver(t *testing.T) (EvidenceSolver, EvidenceLRATChecker) {
	t.Helper()
	path, err := exec.LookPath("cadical")
	if err != nil {
		t.Skip("requires an LRAT producer")
	}
	solve := func(cnf asm.CNF) (SATOutcome, error) { return RunSolver(path, cnf, SolverTimeout) }
	checkLRAT := func(formula, proof string) error { _, err := CheckLRAT(formula, proof); return err }
	return solve, checkLRAT
}

func TestScalarEvidenceAndInductionReplay(t *testing.T) {
	solve, checkLRAT := evidenceTestSolver(t)
	source := compiler.SourceText{Path: "source.oak", Text: scalarWideningSource}
	for _, name := range []string{"no_wrap", "widen_add", "wide", "ordered", "consistent"} {
		switch name {
		case "ordered":
			source.Text = synthesisCounters
		case "consistent":
			source.Text = guardedShiftProtocol
		}
		ev, err := ProduceEvidence(source, name, SynthesisOptions{Cases: 1}, solve)
		if err != nil {
			t.Fatal(err)
		}
		row, err := ReplayEvidence(source, name, ev, 1, checkLRAT)
		if err != nil {
			t.Fatal(name, err)
		}
		if name == "no_wrap" {
			if row.Status != Refuted || !strings.Contains(row.Detail, "4294967295") {
				t.Fatal(row)
			}
		} else if row.Status != Decided {
			t.Fatal(row)
		}
		if name == "ordered" {
			if len(ev.Obligations) != 6 || ev.Obligations[4].Name != "scalar_step_0" {
				t.Fatal(ev.Obligations)
			}
			changed := ev
			changed.Predicates = nil
			if _, err := ReplayEvidence(source, name, changed, 1, checkLRAT); err == nil {
				t.Fatal("dropped strengthening")
			}
		}
		if name == "consistent" {
			if ev.Version != currentEvidenceVersion || len(ev.Obligations) != 6 {
				t.Fatal("missing transition checks:", ev.Version, len(ev.Obligations))
			}
			older := ev
			older.Obligations = older.Obligations[:3]
			if _, err := ReplayEvidence(source, name, older, 1, checkLRAT); err == nil {
				t.Fatal("accepted missing version 2 transition checks")
			}
			older.Version = 1
			if row, err := ReplayEvidence(source, name, older, 1, checkLRAT); err != nil || row.Status != Decided {
				t.Fatal("version 1 induction:", row, err)
			}
		}
		changed := source
		changed.Text = strings.ReplaceAll(source.Text, "u32", "u16") + "\n"
		if _, err := ReplayEvidence(changed, name, ev, 1, checkLRAT); err == nil {
			t.Fatal("stale source")
		}
		if name == "wide" {
			rebound := ev
			rebound.SourceSHA256 = digest(changed.Text)
			if _, err := ReplayEvidence(changed, name, rebound, 1, checkLRAT); err == nil {
				t.Fatal("accepted the old obligations for new widths")
			}
		}
		if name == "widen_add" {
			// Keep the parameter and output widths; only the inner addition wraps earlier.
			narrow := source
			narrow.Text = strings.Replace(source.Text, "u32(x) + u32(1)", "u16(x) + u16(1)", 1)
			rebound := ev
			rebound.SourceSHA256 = digest(narrow.Text)
			if _, err := ReplayEvidence(narrow, name, rebound, 1, checkLRAT); err == nil || !strings.Contains(err.Error(), "wrong obligation") {
				t.Fatalf("replayed evidence after changing the adder width: %v", err)
			}
		}
		if _, err := ReplayEvidence(source, name+"x", ev, 1, checkLRAT); err == nil {
			t.Fatal("wrong theorem")
		}
		ev.Obligations = ev.Obligations[1:]
		if _, err := ReplayEvidence(source, name, ev, 1, checkLRAT); err == nil {
			t.Fatal("missing obligation")
		}
	}
}

//go:embed testdata/scalar-shifts.oak
var scalarShiftSource string

func TestScalarSourceTrapDomains(t *testing.T) {
	m := check(t, scalarShiftSource)
	for _, tc := range []struct {
		name         string
		trapsAtEight bool
	}{{"guarded_shift", false}, {"boundary_shift", true}, {"guarded_assert", false}, {"boundary_assert", true}} {
		t.Run(tc.name, func(t *testing.T) {
			src, err := scalarFormula(m, tc.name)
			if err != nil {
				t.Fatal(err)
			}
			for k := range 256 {
				want := k == 8 && tc.trapsAtEight
				values := map[string]uint64{"k": uint64(k)}
				refuted, trapped := src.cnf.CounterexampleAt(values)
				if refuted != want || trapped != want {
					t.Fatalf("k=%d: refuted=%t, trapped=%t, want %t", k, refuted, trapped, want)
				}
				if want {
					if _, err := confirmScalarViolation(m, tc.name, values, true); err != nil {
						t.Fatal(err)
					}
					if _, err := confirmScalarViolation(m, tc.name, values, false); err == nil {
						t.Fatal("accepted a trap as a false Boolean")
					}
				}
			}
		})
	}
}

func TestScalarCertificateRejectsUnsupportedEffects(t *testing.T) {
	for _, body := range []string{
		"(x / u32(3)) == x",
		"(x / (u32(1) + u32(2))) == x",
		"(x % x) == x",
		"(x % (u32(1) << (x & u32(3)))) == x",
		"i64(x) / i64(-3) == i64(x)",
		"assert_eq(x, x)\ntrue",
		"x = u32(0)\ntrue",
	} {
		m := check(t, "claim: theorem (x: u32) { "+body+" }\nmain: (): i32 = 0\n")
		if _, err := scalarFormula(m, "claim"); err == nil {
			t.Fatalf("accepted %s", body)
		}
	}
}

//go:embed testdata/guarded-shift-protocol.oak
var guardedShiftProtocol string

func TestInductionCertifiesGuardedShiftEffects(t *testing.T) {
	source := compiler.SourceText{Path: "guarded-shift.oak", Text: guardedShiftProtocol}
	forms, err := inductionFormulas(source, "consistent", nil, currentEvidenceVersion)
	if err != nil {
		t.Fatal(err)
	}
	check := func(forms []evidenceFormula, trapped bool) {
		t.Helper()
		for _, form := range forms {
			if form.name == "scalar_step_0" {
				values := map[string]uint64{"f0": 1, "f1": 1, "payload_value": 8}
				refuted, actualTrap := form.cnf.CounterexampleAt(values)
				if refuted != trapped || actualTrap != trapped {
					t.Fatalf("refuted=%t trapped=%t, want %t", refuted, actualTrap, trapped)
				}
				return
			}
		}
		t.Fatal("missing scalar preservation obligation")
	}
	check(forms, false)
	legacy, err := inductionFormulas(source, "consistent", nil, 1)
	if err != nil || len(legacy) != 3 || len(forms) != 6 {
		t.Fatal("version-specific obligations:", len(legacy), len(forms), err)
	}
	for i, f := range legacy {
		if f.name != forms[i].name || f.cnf.Text != forms[i].cnf.Text {
			t.Fatal("changed original induction obligation", f.name)
		}
	}

	source.Text = strings.Replace(guardedShiftProtocol, "when k < u8(8) ", "", 1)
	forms, err = inductionFormulas(source, "consistent", nil, currentEvidenceVersion)
	if err != nil {
		t.Fatal(err)
	}
	check(forms, true)
}

func TestReplayOneLargeAction(t *testing.T) {
	const src = `Pair: type = struct { first: u16, last: u16 }
Wide: protocol = {
  initial Ready
  ignore: Ready -> Ready
  select(p: Pair): Ready -> Failed when p.first == u16(0xffff) && p.last == u16(0xfffe)
}
safe: invariant (s: WideState) { s == .Ready }
main: (): i32 = 0
`
	source := compiler.SourceText{Path: "large-action.oak", Text: src}
	const action int64 = 1 + 0xfffffffe // one nullary action, then the record's mixed-radix rank
	var trace ProtocolTrace
	if err := json.Unmarshal([]byte(`{"actions":[4294967295]}`), &trace); err != nil {
		t.Fatal(err)
	}
	ev := Evidence{Version: 1, SourceSHA256: digest(src), Property: "safe", Kind: "trace", Trace: &trace}
	row, err := ReplayEvidence(source, "safe", ev, 1, nil)
	if err != nil || row.Status != Refuted || !strings.Contains(row.Detail, "Failed") {
		t.Fatal(row, err)
	}
	for _, rank := range []int64{-1, 0, action - 1, action + 1, 4294967297} {
		ev.Trace.Actions[0] = rank
		if _, err := ReplayEvidence(source, "safe", ev, 1, nil); err == nil {
			t.Fatalf("accepted rank %d", rank)
		}
	}
	ev.Kind, ev.Trace = "closure", nil
	if _, err := ReplayEvidence(source, "safe", ev, 1, nil); err == nil || !strings.Contains(err.Error(), "4294967297 actions") {
		t.Fatal("closure must check every action:", err)
	}
}

func TestCheckedShiftBoundaryAtEachWidth(t *testing.T) {
	for _, w := range []int{8, 16, 32, 64} {
		src := fmt.Sprintf(`short: theorem (k: u%[1]d) {
  k < u%[1]d(%[1]d) && (u%[1]d(1) << k) != u%[1]d(0)
}
strict: theorem (k: u%[1]d) {
  k < u%[1]d(%[1]d) ? true | (u%[1]d(1) >> k) == u%[1]d(0)
}
main: (): i32 = 0
`, w)
		m := check(t, src)
		for _, name := range []string{"short", "strict"} {
			source, err := scalarFormula(m, name)
			if err != nil {
				t.Fatal(err)
			}
			compiled, why, err := CNFFor(m, name)
			if why != "" || err != nil {
				t.Fatal(why, err)
			}
			for _, k := range []uint64{0, uint64(w - 1), uint64(w), uint64(w + 1), ^uint64(0) >> (64 - w)} {
				values := map[string]uint64{"k": k}
				fails := k >= uint64(w)
				traps := fails && name == "strict"
				for _, cnf := range []asm.CNF{source.cnf, compiled} {
					refuted, trapped := cnf.CounterexampleAt(values)
					if refuted != fails || trapped != traps {
						t.Fatalf("%s u%d k=%d: refuted=%t trapped=%t", name, w, k, refuted, trapped)
					}
				}
				if fails {
					trap, err := confirmScalarViolation(m, name, values, traps)
					if err != nil {
						t.Fatal(name, w, k, err)
					}
					if traps && !strings.HasSuffix(trap, fmt.Sprintf("(shift count out of range: %d)", k)) {
						t.Fatal(name, w, k, trap)
					}
				}
			}
		}
	}
}

func TestCheckedIntegerWidthPairs(t *testing.T) {
	for _, from := range []int{8, 16, 32} {
		for _, to := range []int{16, 32, 64} {
			if from >= to {
				continue
			}
			t.Run(fmt.Sprintf("%d_to_%d", from, to), func(t *testing.T) {
				src := fmt.Sprintf(`signed: theorem (x: i%[1]d, bits: u%[2]d) {
  w: i%[2]d = x
  u%[2]d_bits_i%[2]d(w) == bits && i%[1]d_trunc_i%[2]d(w) == x &&
    (x < i%[2]d(0)) == (w < i%[2]d(0)) && (x + i%[2]d(0)) == w &&
    x <= w && x >= w && !(x > w) && (x - i%[2]d(0)) == w
}
unsigned: theorem (x: u%[1]d, bits: u%[2]d) {
  (u%[2]d_bits_i%[2]d(i%[2]d(x)) == bits) && u%[1]d_trunc_u%[2]d(u%[2]d(x)) == x
}
narrow: theorem (x: i%[2]d, bits: u%[1]d) { u%[1]d_bits_i%[1]d(i%[1]d_trunc_i%[2]d(x)) == bits }
main: (): i32 = 0
`, from, to)
				m := check(t, src)
				low := ^uint64(0) >> (64 - from)
				wide := ^uint64(0) >> (64 - to)
				sign := uint64(1) << (from - 1)
				samples := []uint64{0, 1, sign - 1, sign, sign + 1, low - 1, low}
				if from == 8 {
					samples = make([]uint64, 256)
					for i := range samples {
						samples[i] = uint64(i)
					}
				}
				for _, name := range []string{"signed", "unsigned", "narrow"} {
					source, err := scalarFormula(m, name)
					if err != nil {
						t.Fatal(name, err)
					}
					compiled, why, err := CNFFor(m, name)
					if err != nil || why != "" {
						t.Fatal(name, why, err)
					}
					for _, sample := range samples {
						input, bits := sample, sample
						switch name {
						case "signed":
							if sample&sign != 0 {
								bits |= wide &^ low
							}
						case "narrow":
							input |= wide &^ low
						}
						for _, different := range []uint64{0, 1} {
							values := map[string]uint64{"x": input, "bits": bits ^ different}
							for _, cnf := range []asm.CNF{source.cnf, compiled} {
								refuted, trapped := cnf.CounterexampleAt(values)
								if refuted != (different == 1) || trapped {
									t.Fatalf("%s x=%#x bits=%#x: refuted=%t trapped=%t", name, input, values["bits"], refuted, trapped)
								}
							}
							if sample == sign && different == 1 {
								if _, err := confirmScalarViolation(m, name, values, false); err != nil {
									t.Fatal(name, err)
								}
							}
						}
					}
				}
			})
		}
	}
}

//go:embed testdata/signed-protocol.oak
var signedProtocol string

func TestSignedProtocolEvidenceVersions(t *testing.T) {
	source := compiler.SourceText{Path: "signed-protocol.oak", Text: signedProtocol}
	solve, checker := evidenceTestSolver(t)
	ev, err := ProduceEvidence(source, "consistent", SynthesisOptions{Cases: 1}, solve)
	if err != nil || ev.Kind != "induction" || ev.Version != currentEvidenceVersion || len(ev.Obligations) != 6 {
		t.Fatal(ev.Kind, ev.Version, len(ev.Obligations), err)
	}
	ev.Version = 3
	if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
	ev.Obligations = ev.Obligations[:3]
	if _, err := ReplayEvidence(source, "consistent", ev, 1, checker); err == nil {
		t.Fatal("version 3 accepted an omitted signed preservation check")
	}
	for _, version := range []int{1, 2} {
		ev.Version = version
		if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
			t.Fatal(version, row, err)
		}
	}
	// Reinterpret the signed byte as unsigned before assigning the copy.
	// The scalar preservation obligation must now fail on payload 128.
	source.Text = strings.Replace(signedProtocol, "i64(data.small)", "i64(u8_bits_i8(data.small))", 1)
	forms, err := inductionFormulas(source, "consistent", nil, currentEvidenceVersion)
	if err != nil || len(forms) != 6 || forms[4].name != "scalar_step_0" {
		t.Fatal(len(forms), err)
	}
	for _, payload := range []uint64{127, 128, 255, 256} {
		params := map[string]uint64{"f0": 0, "f1": 0, "payload_value": payload}
		if refuted, trapped := forms[4].cnf.CounterexampleAt(params); refuted != (payload&128 != 0) || trapped {
			t.Fatalf("payload %d: refuted=%t trapped=%t", payload, refuted, trapped)
		}
	}
	// The same conversions can appear in the invariant itself.
	source.Text = strings.Replace(signedProtocol, "i64(d.small) == d.copy", "u64_bits_i64(i64(d.small)) == u64_bits_i64(d.copy)", 1)
	ev, err = ProduceEvidence(source, "consistent", SynthesisOptions{Cases: 1}, solve)
	if err != nil || len(ev.Obligations) != 6 {
		t.Fatal(len(ev.Obligations), err)
	}
	if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
}

func TestScalarSaturatingWidths(t *testing.T) {
	solve, checker := evidenceTestSolver(t)
	for _, src := range []int{16, 32, 64} {
		for _, dst := range []int{8, 16, 32} {
			if src <= dst {
				continue
			}
			for _, sign := range []string{"i", "u"} {
				wide, narrow := fmt.Sprint(sign, src), fmt.Sprint(sign, dst)
				t.Run(wide+"_to_"+narrow, func(t *testing.T) {
					bound := int64(1)<<dst - 1
					low := "x"
					if sign == "i" {
						bound >>= 1
						low = fmt.Sprintf("x < %[1]s(%[2]d) ? %[1]s(%[2]d) | x", wide, -bound-1)
					}
					body := fmt.Sprintf(`clamp: theorem (x: %[1]s) {
  low: %[1]s = %[3]s
  expected: %[1]s = low > %[1]s(%[4]d) ? %[1]s(%[4]d) | low
  %[1]s(%[2]s_saturating_%[1]s(x)) == expected
}
main: (): i32 = 0
`, wide, narrow, low, bound)
					source := compiler.SourceText{Path: "clamp.oak", Text: body}
					ev, err := ProduceEvidence(source, "clamp", SynthesisOptions{}, solve)
					if err != nil {
						t.Fatal(err)
					}
					if row, err := ReplayEvidence(source, "clamp", ev, 1, checker); err != nil || row.Status != Decided {
						t.Fatal(row, err)
					}
				})
			}
		}
	}
}

func TestSaturatingProtocolEvidenceVersions(t *testing.T) {
	source := compiler.SourceText{Path: "saturating.oak", Text: strings.Replace(signedProtocol, "i8_trunc_i32", "i8_saturating_i32", 1)}
	solve, checker := evidenceTestSolver(t)
	ev, err := ProduceEvidence(source, "consistent", SynthesisOptions{Cases: 1}, solve)
	if err != nil || ev.Kind != "induction" || ev.Version != currentEvidenceVersion || len(ev.Obligations) != 6 || ev.Obligations[4].Name != "scalar_step_0" {
		t.Fatal(ev.Kind, ev.Version, len(ev.Obligations), err)
	}
	ev.Version = 4
	if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
		t.Fatal(row, err)
	}
	ev.Obligations = ev.Obligations[:3]
	if _, err := ReplayEvidence(source, "consistent", ev, 1, checker); err == nil {
		t.Fatal("version 4 accepted an omitted saturating conversion check")
	}
	for _, v := range []int{1, 2, 3} {
		ev.Version = v
		if row, err := ReplayEvidence(source, "consistent", ev, 1, checker); err != nil || row.Status != Decided {
			t.Fatal(v, row, err)
		}
	}
	// The transition wraps, while the requested invariant clamps. An input
	// of 128 stores -128 in small and 128 in copy.
	source.Text = strings.Replace(signedProtocol, "i64(data.small)", "i64(i32_bits_u32(value))", 1)
	source.Text = strings.Replace(source.Text, "i64(d.small) == d.copy", "d.small == i8_saturating_i64(d.copy)", 1)
	forms, err := inductionFormulas(source, "consistent", nil, currentEvidenceVersion)
	if err != nil || len(forms) != 6 || forms[4].name != "scalar_step_0" {
		t.Fatal(len(forms), err)
	}
	for _, value := range []uint64{127, 128} {
		params := map[string]uint64{"f0": 0, "f1": 0, "payload_value": value}
		if refuted, trapped := forms[4].cnf.CounterexampleAt(params); refuted != (value == 128) || trapped {
			t.Fatalf("payload %d: refuted=%t trapped=%t", value, refuted, trapped)
		}
	}
}

// A supplied path and a supplied closed state set are both checked against
// the language's NaN semantics, including data stored by an earlier action.
func TestEvidenceReplayObservesProtocolNaNs(t *testing.T) {
	source := compiler.SourceText{Path: "nan-protocols.oak", Text: nanProtocols}
	for _, tc := range []struct {
		property string
		evidence Evidence
	}{
		{"sign_set", Evidence{Kind: "trace", Trace: &ProtocolTrace{Actions: []int64{0}}}},
		{"sign_clear", Evidence{Kind: "closure", Tree: []Discovery{{Parent: 0, Action: 0}}}},
		{"never_negative", Evidence{Kind: "trace", Trace: &ProtocolTrace{Actions: []int64{0, 2}}}},
	} {
		e := tc.evidence
		e.Property, e.SourceSHA256, e.Version = tc.property, digest(source.Text), currentEvidenceVersion
		row, err := ReplayEvidence(source, tc.property, e, DefaultCases, nil)
		if err == nil || row.Status != Open || !strings.Contains(err.Error(), "which NaN") {
			t.Fatalf("%s %s: %v, %v", tc.property, e.Kind, row, err)
		}
	}
}
