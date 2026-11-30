package main

import (
	"bytes"
	"context"
	"encoding/binary"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/prove"
)

// cnfOf builds an asm.CNF from clauses over `variables` DIMACS variables,
// with an evaluator over full assignments for the brute-force check.
func cnfOf(variables int, clauses [][]int) asm.CNF {
	var b strings.Builder
	fmt.Fprintf(&b, "p cnf %d %d\n", variables, len(clauses))
	for _, c := range clauses {
		for _, l := range c {
			fmt.Fprintf(&b, "%d ", l)
		}
		b.WriteString("0\n")
	}
	return asm.CNF{Variables: variables, Clauses: len(clauses), Text: b.String()}
}

func satisfies(clauses [][]int, model []int) bool {
	value := map[int]bool{}
	for _, l := range model {
		if l > 0 {
			value[l] = true
		} else {
			value[-l] = false
		}
	}
	for _, c := range clauses {
		ok := false
		for _, l := range c {
			v, set := value[abs(l)]
			if set && v == (l > 0) {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

// bruteForce decides satisfiability over every assignment (small only).
func bruteForce(variables int, clauses [][]int) bool {
	for bits := 0; bits < 1<<uint(variables); bits++ {
		model := make([]int, variables)
		for v := 1; v <= variables; v++ {
			if bits>>uint(v-1)&1 == 1 {
				model[v-1] = v
			} else {
				model[v-1] = -v
			}
		}
		if satisfies(clauses, model) {
			return true
		}
	}
	return false
}

// checkBoth requires the certificate accepted by the Go checker and the
// checker written in Oak.
func checkBoth(t *testing.T, name string, cnf asm.CNF, certificate string) {
	if _, err := prove.CheckLRAT(cnf.Text, certificate); err != nil {
		t.Fatalf("%s: the Go checker refused the certificate: %v\n%s", name, err, certificate)
	}
	oak, err := runOakLRAT(cnf.Text, certificate)
	if err != nil {
		t.Fatalf("%s: %v", name, err)
	}
	if oak.Status != 0 {
		t.Fatalf("%s: the Oak checker refused the certificate (status %d)\n%s", name, oak.Status, certificate)
	}
}

// pigeonhole is the unsatisfiable formula placing n+1 pigeons in n holes:
// every pigeon has a hole, no hole has two pigeons. It needs learning.
func pigeonhole(n int) (int, [][]int) {
	pigeons := n + 1
	variable := func(p, h int) int { return p*n + h + 1 }
	var clauses [][]int
	for p := 0; p < pigeons; p++ {
		var c []int
		for h := 0; h < n; h++ {
			c = append(c, variable(p, h))
		}
		clauses = append(clauses, c)
	}
	for h := 0; h < n; h++ {
		for p := 0; p < pigeons; p++ {
			for q := p + 1; q < pigeons; q++ {
				clauses = append(clauses, []int{-variable(p, h), -variable(q, h)})
			}
		}
	}
	return pigeons * n, clauses
}

func TestOakSATFixtures(t *testing.T) {
	// The four sign patterns over two variables: unsatisfiable.
	unsat := cnfOf(2, [][]int{{1, 2}, {-1, 2}, {1, -2}, {-1, -2}})
	outcome, err := runOakSAT(unsat)
	if err != nil {
		t.Fatal(err)
	}
	if !outcome.Unsatisfiable {
		t.Fatalf("four sign patterns: want unsatisfiable, got %+v", outcome)
	}
	checkBoth(t, "four sign patterns", unsat, outcome.Certificate)
	// A satisfiable chain.
	sat := cnfOf(3, [][]int{{1, 2}, {-1, 3}, {-2, -3}, {2, 3}})
	outcome, err = runOakSAT(sat)
	if err != nil {
		t.Fatal(err)
	}
	if !outcome.Satisfiable || !satisfies([][]int{{1, 2}, {-1, 3}, {-2, -3}, {2, 3}}, outcome.Model) {
		t.Fatalf("chain: want a satisfying model, got %+v", outcome)
	}
	// Two contradicting units: found at load, refuted with a certificate.
	units := cnfOf(2, [][]int{{1}, {-1, 2}, {-2}})
	outcome, err = runOakSAT(units)
	if err != nil || !outcome.Unsatisfiable {
		t.Fatalf("contradicting units: want unsatisfiable, got %+v %v", outcome, err)
	}
	checkBoth(t, "contradicting units", units, outcome.Certificate)
	direct := cnfOf(1, [][]int{{1}, {-1}})
	outcome, err = runOakSAT(direct)
	if err != nil || !outcome.Unsatisfiable {
		t.Fatalf("direct contradiction: want unsatisfiable, got %+v %v", outcome, err)
	}
	checkBoth(t, "direct contradiction", direct, outcome.Certificate)
	// An empty clause in the formula.
	empty := cnfOf(1, [][]int{{}})
	outcome, err = runOakSAT(empty)
	if err != nil || !outcome.Unsatisfiable {
		t.Fatalf("empty clause: want unsatisfiable, got %+v %v", outcome, err)
	}
	checkBoth(t, "empty clause", empty, outcome.Certificate)
	// Pigeonhole 4 into 3 and 7 into 6; the second learns past the
	// reduction limit and its certificate carries a deletion line.
	for _, n := range []int{3, 6} {
		variables, clauses := pigeonhole(n)
		cnf := cnfOf(variables, clauses)
		outcome, err := runOakSAT(cnf)
		if err != nil {
			t.Fatal(err)
		}
		if !outcome.Unsatisfiable {
			t.Fatalf("pigeonhole %d: want unsatisfiable, got %+v", n, outcome)
		}
		checkBoth(t, fmt.Sprintf("pigeonhole %d", n), cnf, outcome.Certificate)
		if n == 6 && !strings.Contains(outcome.Certificate, " d ") {
			t.Fatalf("pigeonhole %d: the run learned enough to reduce, but the certificate has no deletion line", n)
		}
	}
}

// A pending unit conflict is a physical clause index. Loading can set it
// directly, and either preprocessing pass can set it while deriving a unit.
// Its clause and antecedent must still have their original IDs at analysis.
func TestOakSATPreprocessingPendingConflict(t *testing.T) {
	for _, tc := range []struct {
		name      string
		variables int
		clauses   [][]int
		drop      int
		additions int
		hints     []int
	}{
		// Eliminating variable 2 used to move an unrelated binary resolvent
		// into the slot of clause 3. This is the core of random case 5520.
		{"input", 4, [][]int{{2, -4}, {1}, {-1}, {-2, -3}}, 2, 1, []int{2, 3}},
		// The resolvent of clauses 2 and 3 contradicts clause 1.
		{"elimination", 2, [][]int{{2}, {1, -2}, {-1, -2}}, 0, 2, []int{1, 4}},
		// Both variables are assigned. Clause 3 strengthens clause 4 to -1.
		{"strengthening", 2, [][]int{{1}, {2}, {-1, 2}, {-1, -2}}, 0, 2, []int{1, 5}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cnf := cnfOf(tc.variables, tc.clauses)
			outcome, err := runOakSAT(cnf)
			if err != nil || !outcome.Unsatisfiable || bruteForce(tc.variables, tc.clauses) {
				t.Fatalf("expected an unsatisfiable formula and certificate, got %+v, %v", outcome, err)
			}
			checkBoth(t, t.Name(), cnf, outcome.Certificate)
			steps := certificateSteps(outcome.Certificate)
			if len(steps) != tc.additions || !slices.Equal(steps[len(steps)-1].hints, tc.hints) || strings.Contains(outcome.Certificate, " d ") {
				t.Fatalf("expected the pending conflict from %v before compaction:\n%s", tc.hints, outcome.Certificate)
			}
			neighbor := slices.Delete(slices.Clone(tc.clauses), tc.drop, tc.drop+1)
			sat, err := runOakSAT(cnfOf(tc.variables, neighbor))
			if err != nil || !sat.Satisfiable || !satisfies(neighbor, sat.Model) {
				t.Fatalf("removing clause %d should admit a model, got %+v, %v", tc.drop+1, sat, err)
			}
		})
	}
}

// The last root in the implication chain gates a pigeonhole clause. Removing
// its unit or either implication makes the guarded problem satisfiable, so the
// proof has to account for the entire chain. The other roots are independent.
func TestOakSATRootHintPrefix(t *testing.T) {
	for _, guarded := range []bool{false, true} {
		t.Run(fmt.Sprintf("guarded=%t", guarded), func(t *testing.T) {
			vars, clauses := pigeonhole(4)
			unit := vars + 1
			if guarded {
				clauses[0] = append(clauses[0], -(unit + 2))
			}
			clauses = append(clauses, []int{unit}, []int{-unit, unit + 1}, []int{-(unit + 1), unit + 2})
			for v := unit + 3; v < unit+64; v++ {
				clauses = append(clauses, []int{v})
			}
			cnf := cnfOf(unit+63, clauses)
			outcome, err := runOakSAT(cnf)
			if err != nil || !outcome.Unsatisfiable {
				t.Fatalf("want an UNSAT proof: %v", err)
			}
			checkBoth(t, t.Name(), cnf, outcome.Certificate)
		})
	}
}

// Probing runs before the search: a failed literal is learned as a unit
// with its hints, and a literal implied by both polarities of a variable
// through two recorded implications, deleted once the unit stands. The
// formulas are unsatisfiable so the certificate is kept and checked, and
// the probing steps come first.
func TestOakSATProbing(t *testing.T) {
	// x forces a and b, they force c, and x forbids c; not x forces d
	// and e, they force f, and not x forbids f. Both polarities fail (and
	// no pair of clauses subsumes or strengthens another): the first probe
	// learns a unit of x, whose propagation at level zero closes the
	// derivation.
	variables, failed := padded([][]int{{-1, 2}, {-1, 3}, {-2, -3, 4}, {-1, -4}, {1, 5}, {1, 6}, {-5, -6, 7}, {1, -7}}, 7, 1, 2, 3, 4, 5, 6, 7)
	cnf := cnfOf(variables, failed)
	outcome, err := runOakSAT(cnf)
	if err != nil {
		t.Fatal(err)
	}
	if !outcome.Unsatisfiable {
		t.Fatalf("failed literal: want unsatisfiable, got %+v", outcome)
	}
	steps := certificateSteps(outcome.Certificate)
	if len(steps) != 2 || len(steps[0].literals) != 1 || abs(steps[0].literals[0]) != 1 || len(steps[1].literals) != 0 {
		t.Fatalf("failed literal: want a unit of x then the empty clause, got %+v\n%s", steps, outcome.Certificate)
	}
	checkBoth(t, "failed literal", cnf, outcome.Certificate)
	// u follows from x through a and from not x through b, so u is a
	// unit though neither polarity fails; beside it the pigeonhole formula
	// on fresh variables keeps the whole unsatisfiable without any pair of
	// clauses subsuming or strengthening another.
	variables, both := bothPolarityProbeFormula()
	cnf = cnfOf(variables, both)
	outcome, err = runOakSAT(cnf)
	if err != nil {
		t.Fatal(err)
	}
	if !outcome.Unsatisfiable {
		t.Fatalf("both polarities: want unsatisfiable, got %+v", outcome)
	}
	steps = certificateSteps(outcome.Certificate)
	if len(steps) < 4 {
		t.Fatalf("both polarities: want two implications, a unit, and more, got %+v\n%s", steps, outcome.Certificate)
	}
	if len(steps[0].literals) != 2 || len(steps[1].literals) != 2 || len(steps[2].literals) != 1 || steps[2].literals[0] != 4 {
		t.Fatalf("both polarities: want x|u and -x|u, then the unit u, got %+v\n%s", steps, outcome.Certificate)
	}
	if len(steps[2].hints) != 2 || steps[2].hints[0] != steps[0].id || steps[2].hints[1] != steps[1].id {
		t.Fatalf("both polarities: the unit's hints must be the two implications, got %+v", steps[2])
	}
	if !strings.Contains(outcome.Certificate, fmt.Sprintf(" d %d %d 0", steps[0].id, steps[1].id)) {
		t.Fatalf("both polarities: the implications are not deleted after the unit\n%s", outcome.Certificate)
	}
	if len(steps[len(steps)-1].literals) != 0 {
		t.Fatalf("both polarities: want the empty clause last, got %+v", steps[len(steps)-1])
	}
	checkBoth(t, "both polarities", cnf, outcome.Certificate)
}

func bothPolarityProbeFormula() (int, [][]int) {
	holes, pigeons := pigeonhole(3)
	core := [][]int{{-1, 2}, {1, 3}, {-2, 4}, {-3, 4}}
	protect := []int{1, 2, 3, 4}
	for _, c := range pigeons {
		shifted := make([]int, len(c))
		for i, l := range c {
			if l > 0 {
				shifted[i] = l + 4
			} else {
				shifted[i] = l - 4
			}
		}
		core = append(core, shifted)
	}
	for v := 5; v <= 4+holes; v++ {
		protect = append(protect, v)
	}
	return padded(core, 4+holes, protect...)
}

// Subsumption at load: a clause holding another is deleted, and a clause
// holding another but for one negated literal loses that literal through
// a two-hint addition, before anything else is derived.
func TestOakSATSubsumption(t *testing.T) {
	// {1,2} subsumes {1,2,3} and strengthens {-1,2,4} to {2,4}; the
	// two implication chains refute both polarities of 2 during search.
	// Neither chain derives a pending unit during the subsumption pass, so
	// its normal deletion and compaction path runs.
	variables, clauses := padded([][]int{
		{1, 2}, {1, 2, 3}, {-1, 2, 4},
		{-2, 5}, {-5, 6}, {-6, -2}, {2, 7}, {-7, 8}, {-8, 2},
	}, 8, 1, 2, 3, 4, 5, 6, 7, 8)
	cnf := cnfOf(variables, clauses)
	outcome, err := runOakSAT(cnf)
	if err != nil {
		t.Fatal(err)
	}
	if !outcome.Unsatisfiable {
		t.Fatalf("subsumption: want unsatisfiable, got %+v", outcome)
	}
	steps := certificateSteps(outcome.Certificate)
	if len(steps) == 0 || len(steps[0].literals) != 2 || steps[0].literals[0] != 2 || steps[0].literals[1] != 4 || len(steps[0].hints) != 2 || steps[0].hints[0] != 3 || steps[0].hints[1] != 1 {
		t.Fatalf("subsumption: want the first step to strengthen clause 3 by clause 1 into 2 4, got %+v\n%s", steps, outcome.Certificate)
	}
	deleted := false
	for _, line := range strings.Split(outcome.Certificate, "\n") {
		fields := strings.Fields(line)
		if len(fields) > 2 && fields[1] == "d" {
			has := map[string]bool{}
			for _, f := range fields[2:] {
				has[f] = true
			}
			if has["2"] && has["3"] {
				deleted = true
			}
		}
	}
	if !deleted {
		t.Fatalf("subsumption: the subsumed clause 2 and the strengthened clause 3 must be deleted together:\n%s", outcome.Certificate)
	}
	checkBoth(t, "subsumption", cnf, outcome.Certificate)
}

// A late match completes the first two candidate actions. Missing two
// matches must leave the neighboring row untouched.
func TestOakSATSubsumptionSuffix(t *testing.T) {
	rows := [][]int{
		{1, 2, 3, 4, 5, 6, 7, 8},
		{9, 8, 7, 6, 5, 4, 3, 2, 1},
		{-2, 9, 8, 7, 6, 5, 4, 3, 1},
		{1, -2, -3, 4, 5, 6, 7, 8},
		{-10, 11}, {-11, 12}, {-12, -10}, {10, 13}, {-13, 14}, {-14, 10},
	}
	variables, clauses := padded(rows, 14, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14)
	cnf := cnfOf(variables, clauses)
	outcome, err := runOakSAT(cnf)
	if err != nil || !outcome.Unsatisfiable {
		t.Fatalf("expected a checked refutation: %v, UNSAT %v", err, outcome.Unsatisfiable)
	}
	steps := certificateSteps(outcome.Certificate)
	if len(steps) == 0 || !slices.Equal(steps[0].hints, []int{3, 1}) ||
		!slices.Equal(steps[0].literals, []int{9, 8, 7, 6, 5, 4, 3, 1}) {
		t.Fatalf("missing one-flip strengthening at the last possible match: %v", steps)
	}
	for _, line := range strings.Split(outcome.Certificate, "\n") {
		fields := strings.Fields(line)
		if len(fields) >= 3 && fields[1] == "d" {
			if !slices.Contains(fields[2:], "2") || !slices.Contains(fields[2:], "3") || slices.Contains(fields[2:], "4") {
				t.Fatalf("wrong original rows deleted: %s", line)
			}
			checkBoth(t, "wide subsumption", cnf, outcome.Certificate)
			return
		}
	}
	t.Fatal("missing preprocessing deletion")
}

// padded appends, for each listed variable, eleven clauses holding it
// positively beside two of twelve frame variables, and every three-literal
// positive clause over the frame, so bounded variable elimination (at most
// ten occurrences on each side) passes over the listed variables and the
// frame alike. The frame is satisfied by any assignment making it true
// and constrains nothing else.
func padded(clauses [][]int, variables int, protect ...int) (int, [][]int) {
	frame := make([]int, 12)
	for i := range frame {
		frame[i] = variables + 1 + i
	}
	for _, v := range protect {
		for i := 0; i < 11; i++ {
			clauses = append(clauses, []int{v, frame[i], frame[i+1]})
		}
	}
	for i := 0; i < 12; i++ {
		for j := i + 1; j < 12; j++ {
			for k := j + 1; k < 12; k++ {
				clauses = append(clauses, []int{frame[i], frame[j], frame[k]})
			}
		}
	}
	return variables + 12, clauses
}

type certificateStep struct {
	id       int
	literals []int
	hints    []int
}

// certificateSteps reads the addition lines of an LRAT text.
func certificateSteps(text string) []certificateStep {
	var steps []certificateStep
	for _, line := range strings.Split(text, "\n") {
		fields := strings.Fields(line)
		if len(fields) < 3 || fields[1] == "d" {
			continue
		}
		var step certificateStep
		fmt.Sscan(fields[0], &step.id)
		i := 1
		for ; i < len(fields) && fields[i] != "0"; i++ {
			var l int
			fmt.Sscan(fields[i], &l)
			step.literals = append(step.literals, l)
		}
		for i++; i < len(fields) && fields[i] != "0"; i++ {
			var h int
			fmt.Sscan(fields[i], &h)
			step.hints = append(step.hints, h)
		}
		steps = append(steps, step)
	}
	return steps
}

// Random 3-SAT near the threshold, against brute force: the verdict agrees,
// a model satisfies the clauses, a certificate passes both checkers.
func TestOakSATAgainstBruteForce(t *testing.T) {
	rng := rand.New(rand.NewSource(20260913))
	variables := 12
	countCases := 24
	if value := os.Getenv("OAK_SAT_DIFFERENTIAL_CASES"); value != "" {
		parsed, err := strconv.Atoi(value)
		if err != nil || parsed < 1 {
			t.Fatalf("case count %q", value)
		}
		countCases = parsed
	}
	sat, unsat, rejected, limitedUnknown := 0, 0, 0, 0
	for seed := 0; seed < countCases; seed++ {
		count := 40 + rng.Intn(25)
		clauses := make([][]int, count)
		for i := range clauses {
			c := make([]int, 3)
			for j := range c {
				c[j] = rng.Intn(variables) + 1
				if rng.Intn(2) == 0 {
					c[j] = -c[j]
				}
			}
			clauses[i] = c
		}
		cnf := cnfOf(variables, clauses)
		outcome, err := runOakSAT(cnf)
		if err != nil {
			t.Fatalf("instance %d: %v", seed, err)
		}
		want := bruteForce(variables, clauses)
		if outcome.Satisfiable != want {
			t.Fatalf("instance %d: solver says satisfiable=%v, brute force %v", seed, outcome.Satisfiable, want)
		}
		if outcome.Satisfiable {
			sat++
			if !satisfies(clauses, outcome.Model) {
				t.Fatalf("instance %d: the model does not satisfy the clauses", seed)
			}
		} else {
			unsat++
			checkBoth(t, fmt.Sprintf("instance %d", seed), cnf, outcome.Certificate)
			if unsat%16 == 1 {
				// Preserve every clause number and width, but make the same
				// formula satisfiable by assigning every variable true.
				positive := make([][]int, len(clauses))
				for i, c := range clauses {
					for _, lit := range c {
						positive[i] = append(positive[i], abs(lit))
					}
				}
				other := cnfOf(variables, positive)
				if _, err := prove.CheckLRAT(other.Text, outcome.Certificate); err == nil {
					t.Fatalf("instance %d: the Go checker admitted an UNSAT proof of a satisfiable formula", seed)
				}
				checked, err := runOakLRAT(other.Text, outcome.Certificate)
				if err != nil || checked.Status == 0 {
					t.Fatalf("instance %d: Oak checker result %+v for a satisfiable formula: %v", seed, checked, err)
				}
				rejected++
			}
		}
		if seed%32 == 0 {
			limited, err := runOakSATWithin(cnf, 1)
			if err != nil {
				if !strings.Contains(err.Error(), "s UNKNOWN 3 ") {
					t.Fatalf("instance %d, limit 1: %v", seed, err)
				}
				limitedUnknown++
			} else if limited.Satisfiable != want {
				t.Fatalf("instance %d, limit 1: incorrect verdict", seed)
			}
		}
		if (seed+1)%256 == 0 || seed+1 == countCases {
			t.Logf("%d instances: %d SAT models, %d dual-checked UNSAT proofs, %d satisfiable substitutions rejected by both kernels, %d unknown at one conflict", seed+1, sat, unsat, rejected, limitedUnknown)
		}
	}
}

func unitChain(n int) [][]int {
	chain := make([][]int, n)
	chain[0] = []int{1}
	for i := 1; i < len(chain); i++ {
		chain[i] = []int{-i, i + 1}
	}
	return chain
}

func TestOakSATInputFrame(t *testing.T) {
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	unit, err := encodeOakSATInput(cnfOf(1, [][]int{{1}}), 10)
	if err != nil {
		t.Fatal(err)
	}
	run := func(name string, input []byte, verdict string) {
		t.Helper()
		t.Run(name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, solver)
			cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=sat")
			cmd.Stdin = bytes.NewReader(input)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, out)
			}
			var verdicts []string
			for _, line := range strings.Split(string(out), "\n") {
				if strings.HasPrefix(line, "s ") {
					verdicts = append(verdicts, line)
				}
			}
			if len(verdicts) != 1 || verdicts[0] != verdict {
				t.Fatalf("%s", out)
			}
		})
	}
	run("unit", unit, "s SATISFIABLE")
	run("short header", unit[:31], "s UNKNOWN 4 0")
	run("short body", unit[:len(unit)-1], "s UNKNOWN 4 0")
	run("trailing byte", append(bytes.Clone(unit), 0), "s UNKNOWN 4 0")
	for _, tc := range []struct {
		name    string
		word    int
		value   uint32
		outcome string
	}{
		{"proof words", 4, 1, "s UNKNOWN 4 0"},
		{"unconsumed clause body", 2, 0, "s UNKNOWN 4 0"},
		{"incomplete clause", 8, 2, "s UNKNOWN 4 0"},
		{"variable footprint", 1, ^uint32(0), "s UNKNOWN 5 0"},
		{"clause capacity", 5, ^uint32(0), "s UNKNOWN 5 0"},
		{"store capacity", 6, ^uint32(0), "s UNKNOWN 5 0"},
	} {
		input := bytes.Clone(unit)
		binary.LittleEndian.PutUint32(input[tc.word*4:], tc.value)
		run(tc.name, input, tc.outcome)
	}
	taut, err := encodeOakSATInput(cnfOf(1, [][]int{{1, -1, 1}}), 10)
	if err != nil {
		t.Fatal(err)
	}
	binary.LittleEndian.PutUint32(taut[len(taut)-4:], 2)
	run("invalid literal after tautology", taut, "s UNKNOWN 4 0")
	limited, err := encodeOakSATInput(cnfOf(1, [][]int{{1}, {}}), 10)
	if err != nil {
		t.Fatal(err)
	}
	binary.LittleEndian.PutUint32(limited[5*4:], 0) // one live clause fits
	run("clause store exhausted", limited, "s UNKNOWN 5 0")
	chain := unitChain(1025)
	multipleBlocks, err := encodeOakSATInput(cnfOf(len(chain), chain), 10)
	if err != nil {
		t.Fatal(err)
	}
	run("multiple read blocks", multipleBlocks, "s SATISFIABLE")
}

func TestOakSATEliminationStack(t *testing.T) {
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	run := func(t *testing.T, variables int, rows [][]int, capacity uint32) string {
		t.Helper()
		frame, err := encodeOakSATInput(cnfOf(variables, rows), 100)
		if err != nil {
			t.Fatal(err)
		}
		binary.LittleEndian.PutUint32(frame[6*4:], capacity-1) // The reader adds one slot.
		cmd := exec.CommandContext(t.Context(), solver)
		cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=sat")
		cmd.Stdin = bytes.NewReader(frame)
		output, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("%v: %s", err, output)
		}
		outcome, err := prove.ParseSolverOutput(string(output), true)
		if err != nil || !outcome.Satisfiable || !satisfies(rows, outcome.Model) {
			t.Fatalf("expected a model of every input clause: %v\n%s", err, output)
		}
		return string(output)
	}
	// The two positive parents need four words each. Saving just (x | z)
	// loses the parent that forces x when y is false.
	rows := [][]int{{1, 2}, {1, 3}, {-2}, {3}}
	for _, capacity := range []uint32{7, 8, 9} {
		t.Run(fmt.Sprint(capacity), func(t *testing.T) {
			output := run(t, 3, rows, capacity)
			deleted := slices.Contains(strings.Split(output, "\n"), "4 d 1 2 0")
			if deleted != (capacity >= 8) {
				t.Fatalf("unexpected parent deletion with %d reconstruction words:\n%s", capacity, output)
			}
		})
	}
	t.Run("later pivot", func(t *testing.T) {
		// After an earlier elimination has used the stack, partially
		// deleting the next group used to report this satisfiable input UNSAT.
		run(t, 4, [][]int{{-4}, {3, -4}, {-3, 4}, {-2, -3, 1}, {1, -4}}, 11)
	})
}

// A clause can contain more literals than declared variables. The solver's
// learnt buffer holds distinct variables; the checkers see the original CNF.
func TestOakSATRepeatedLiterals(t *testing.T) {
	unit := make([]int, 2049)
	for i := range unit {
		unit[i] = 1
	}
	clauses := [][]int{{1, -1, 2, -2, 1, 2}, unit, {-1, 2, -1, 2}}
	sat, err := runOakSAT(cnfOf(2, clauses))
	if err != nil || !sat.Satisfiable || !satisfies(clauses, sat.Model) {
		t.Fatalf("repeated literals: %+v, %v", sat, err)
	}
	formula := cnfOf(2, append(clauses, []int{-2}))
	unsat, err := runOakSAT(formula)
	if err != nil || !unsat.Unsatisfiable {
		t.Fatalf("conflicting units: %+v, %v", unsat, err)
	}
	checkBoth(t, "repeated original literals", formula, unsat.Certificate)
}
