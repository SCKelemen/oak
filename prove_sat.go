package main

// The certificate rung of `oak prove` (docs/spec/125-verification.md §3,
// §4): every bit-level obligation as clauses (asm.ExportCNF), an external
// SAT solver run on them when one is installed, and its LRAT certificate
// checked by the Go kernel (internal/lrat/lrat.go, exposed through prove) and
// the checker written in Oak (prove/solver/lrat.oak) before a row changes.
// The solver is untrusted: an unsatisfiable verdict counts only with an
// accepted certificate, a model only when the clause engine's own evaluation
// confirms it is a counterexample. Where the ladder already decided, the
// rung is a cross-check, and a disagreement makes the row open naming
// both, as the Oak-solver cross-check does.

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/prove"
)

// read is what the command read: the file of each theorem's clauses under
// --cnf is held to it before it is written (internal/outpath). A refusal
// ends the rung with the rows as they stand, and so does a directory that
// cannot be made or a file that cannot be written: the error is the
// command's, which reports it on standard error and exits 2, as it does
// for a projection of --lean that it cannot write. The rung used to print
// such an error on standard output and go on, and a command that had
// written none of what it was asked for exited with the status of its
// theorems.
func certificateRung(model *compiler.SemanticModel, results []prove.Result, run bool, cnfDir string, read *outpath.Inputs, conflicts int, stdout io.Writer) ([]prove.Result, error) {
	// The solver: the one written in Oak (prove/solver/sat.oak) behind the
	// clause engine written in Oak (prove/solver/cnf.oak), unless
	// OAK_SAT_SOLVER names an external one, which then takes the Go clause
	// engine's clauses; a named solver that is not found skips the rung by
	// name.
	var solve func(asm.CNF) (prove.SATOutcome, error)
	oakPath := false
	if run {
		external, found := prove.FindSolver()
		switch {
		case !found:
			fmt.Fprintf(stdout, "oak prove: the certificate rung was skipped: OAK_SAT_SOLVER names %q, which is not on PATH\n", os.Getenv("OAK_SAT_SOLVER"))
		case external != "":
			solve = func(cnf asm.CNF) (prove.SATOutcome, error) {
				return prove.RunSolver(external, cnf, prove.SolverTimeout)
			}
		default:
			oakPath = true
			solve = func(cnf asm.CNF) (prove.SATOutcome, error) { return runOakSATWithin(cnf, conflicts) }
		}
	}
	if cnfDir != "" {
		if err := os.MkdirAll(cnfDir, 0o755); err != nil {
			return results, fmt.Errorf("--cnf %s: %w", cnfDir, err)
		}
	}
	// An invariant candidate's own row summarizes its generated base and
	// step obligations (prove/protocols.go); the predicate alone is not a
	// theorem over every state, so the rung reads the obligations instead.
	var sourceChecked []int
	for i, r := range results {
		if r.Advisory || r.Invariant {
			continue
		}
		cnf, reason, err := prove.CNFFor(model, r.Name)
		if err != nil || reason != "" {
			continue // not a bit-level obligation; the rung has nothing to say
		}
		if cnfDir != "" && cnf.Text != "" {
			file := filepath.Join(cnfDir, r.Name+".cnf")
			if err := read.Check(outpath.Derived("the clauses", file, "--cnf "+cnfDir)); err != nil {
				return results, err
			}
			if err := os.WriteFile(file, []byte(cnf.Text), 0o644); err != nil {
				return results, fmt.Errorf("--cnf %s: %w", cnfDir, err)
			}
		}
		if solve == nil {
			continue
		}
		var replay scalarReplay
		agreement, err := checkScalarTranslation(model, r.Name, cnf, solve)
		switch {
		case errors.Is(err, asm.ErrScalarFragment):
			// The ordinary rung also serves non-scalar obligations.
		case err != nil:
			results[i].Detail += "; scalar translation check gave no verdict (" + err.Error() + ")"
			continue
		case agreement == clauseSAT:
			results[i].Status = prove.Open
			results[i].Detail = "the translated SAT obligation disagrees with the checked scalar expression"
			continue
		case agreement == clauseUNSAT:
			sourceChecked = append(sourceChecked, i)
			replay = func(params map[string]uint64) (string, error) {
				return prove.ReplayScalarCounterexample(model, r.Name, cnf, params)
			}
		}
		if oakPath {
			results[i] = oakClauseRung(model, r, cnf, conflicts, replay)
			continue
		}
		if cnf.Settled != nil {
			results[i] = agreeSettled(r, cnf.Settled)
			continue
		}
		outcome, err := solve(cnf)
		if err != nil {
			results[i].Detail += "; the certificate rung gave no verdict (" + err.Error() + ")"
			continue
		}
		switch {
		case outcome.Unsatisfiable:
			checked, goErr := prove.CheckLRAT(cnf.Text, outcome.Certificate)
			var oak OakLRATVerdict
			var oakErr error
			if goErr == nil {
				oak, oakErr = runOakLRAT(cnf.Text, outcome.Certificate)
			}
			refusal := ""
			switch {
			case goErr != nil:
				refusal = "the Go checker: " + goErr.Error()
			case oakErr != nil:
				refusal = "the Oak checker: " + oakErr.Error()
			case oak.Status != 0:
				refusal = fmt.Sprintf("the Oak checker refused it (status %d)", oak.Status)
			}
			if refusal != "" {
				results[i].Detail += "; the SAT solver's certificate was refused, so its verdict does not count (" + refusal + ")"
				continue
			}
			note := fmt.Sprintf("an LRAT certificate of %d steps, checked in Go and in Oak", checked.Additions+checked.Deletions)
			switch r.Status {
			case prove.Decided:
				results[i].Detail += "; the certificate rung agrees (" + note + ")"
			case prove.Refuted:
				results[i].Status = prove.Open
				results[i].Detail = fmt.Sprintf("the certificate rung disagrees with the ladder: the ladder refuted it (%s), the SAT solver proved it (%s)", r.Detail, note)
			default:
				results[i].Status = prove.Decided
				results[i].Detail = "at the bit level (" + note + ")"
			}
		case outcome.Satisfiable:
			holds, err := prove.ModelSatisfies(cnf.Text, outcome.Model)
			params := cnf.ModelParams(outcome.Model)
			if err != nil || !holds || !cnf.Evaluate(params) {
				results[i].Detail += "; the SAT solver's model is not a counterexample under the clause engine's evaluation, so its verdict does not count"
				continue
			}
			if replay == nil && !cnf.Confirms(params) {
				// The model falsifies the clauses' abstraction of an
				// uninterpreted operation, not the claim: no counterexample.
				results[i].Detail += "; the SAT solver's model is not a counterexample on the terms (it falsifies only the abstraction of an uninterpreted operation), so its verdict does not count"
				continue
			}
			counterexample, ok := replay.witness(&results[i], params, cnf.Counterexample(outcome.Model))
			if !ok {
				continue
			}
			switch r.Status {
			case prove.Refuted:
				results[i].Detail += "; the certificate rung agrees (counterexample " + counterexample + ")"
			case prove.Decided:
				results[i].Status = prove.Open
				results[i].Detail = fmt.Sprintf("the certificate rung disagrees with the ladder: the ladder decided it (%s), the SAT solver's model %s refutes it and the clause engine confirms it", r.Detail, counterexample)
			default:
				results[i].Status = prove.Refuted
				results[i].Detail = "counterexample " + counterexample + " (the SAT solver's model, confirmed by the clause engine)"
			}
		}
	}
	for _, i := range sourceChecked {
		results[i].Detail += "; scalar source translation checked"
	}
	return results, nil
}

// Check equivalence at every input before accepting the ordinary SAT result.
func checkScalarTranslation(model *compiler.SemanticModel, name string, produced asm.CNF, solve clauseSolver) (clauseEvidence, error) {
	cnf, err := prove.ScalarTranslationFor(model, name, produced)
	if err != nil {
		return clauseUnknown, err
	}
	if cnf.Settled != nil {
		switch cnf.Settled.Kind {
		case asm.DecisionProven:
			return clauseUNSAT, nil
		case asm.DecisionRefuted:
			return clauseSAT, nil
		default:
			return clauseUnknown, fmt.Errorf("inconclusive scalar translation fold")
		}
	}
	outcome, err := solve(cnf)
	if err != nil {
		return clauseUnknown, err
	}
	return checkedClauseOutcome(cnf, outcome, runOakLRAT)
}

// agreeSettled compares a ladder row with an obligation the clause engine
// folded to a constant.
func agreeSettled(r prove.Result, settled *asm.Decision) prove.Result {
	proven := settled.Kind == asm.DecisionProven
	switch {
	case proven && r.Status == prove.Decided:
		r.Detail += "; the certificate rung agrees (the obligation folds to a constant)"
	case !proven && r.Status == prove.Refuted:
		r.Detail += "; the certificate rung agrees (" + settled.Message + ")"
	case r.Status == prove.Decided || r.Status == prove.Refuted:
		r.Status = prove.Open
		r.Detail = fmt.Sprintf("the certificate rung disagrees with the ladder: the ladder said %s (%s), the clause engine folds the obligation to %s", r.Status, r.Detail, settled.Message)
	case proven:
		r.Status = prove.Decided
		r.Detail = settled.Message
	default:
		r.Status = prove.Refuted
		r.Detail = settled.Message
	}
	return r
}

// oakClauseRung decides one row through the Oak path: the problem table
// lowered to clauses in Oak, solved in Oak, the certificate checked in Go
// and in Oak against the Oak formula, a model confirmed against it. The
// Go clause engine's lowering (goCNF) is the cross-check: exact initial
// database identity reuses checked evidence; a different encoding must have
// its own checked answer. Unchecked or unknown answers cannot advance a row.
func oakClauseRung(model *compiler.SemanticModel, r prove.Result, goCNF asm.CNF, conflicts int, replay scalarReplay) prove.Result {
	problem, reason, err := prove.ProblemFor(model, r.Name, "interleaved", asm.NodeBudget)
	if err != nil || reason != "" {
		return r
	}
	run, err := runOakClausesWithin(problem, conflicts)
	if err != nil {
		r.Detail += "; the certificate rung gave no verdict (" + err.Error() + ")"
		return r
	}
	return reconcileOakClauseRun(replay, r, goCNF, problem, run,
		func(cnf asm.CNF) (prove.SATOutcome, error) { return runOakSATWithin(cnf, conflicts) }, runOakLRAT)
}

func reconcileOakClauseRun(replay scalarReplay, r prove.Result, goCNF asm.CNF, problem asm.Problem, run OakClauseRun, solve clauseSolver, checkOak clauseProofChecker) prove.Result {
	if run.Constant != 0 {
		if run.Constant != 1 && run.Constant != 2 {
			r.Detail += "; the clause engine returned an invalid constant outcome"
			return r
		}
		kind := asm.DecisionRefuted
		message := "the obligation folds to true in Oak's clause engine"
		if run.Constant == 1 {
			kind = asm.DecisionProven
			message = "at the bit level (the obligation folds to a constant, lowered in Oak)"
		}
		if goCNF.Settled == nil ||
			(goCNF.Settled.Kind != asm.DecisionProven && goCNF.Settled.Kind != asm.DecisionRefuted) ||
			(goCNF.Settled.Kind == asm.DecisionProven) != (kind == asm.DecisionProven) {
			r.Status = prove.Open
			r.Detail = fmt.Sprintf("the clause engines disagree: Oak folds the obligation to a constant (%s), Go does not", message)
			return r
		}
		return agreeSettled(r, &asm.Decision{Kind: kind, Message: message})
	}
	if run.Outcome.Satisfiable == run.Outcome.Unsatisfiable {
		r.Detail += "; the Oak solver gave no unambiguous verdict"
		return r
	}
	switch {
	case run.Outcome.Unsatisfiable:
		// The certificate is the solver's word record: the checker written
		// in Oak checked it in the solver's process, the Go checker reads
		// the same words here.
		var checked prove.LRATResult
		goErr := fmt.Errorf("the solver wrote no certificate record")
		if run.Record != nil {
			checked, goErr = prove.CheckLRATWordsAgainst(run.Formula, run.Record)
		}
		oak := run.OakCheck
		refusal := ""
		switch {
		case !run.Checked:
			refusal = "the Oak checker gave no verdict"
		case oak.Status != 0:
			refusal = fmt.Sprintf("the Oak checker refused it (status %d)", oak.Status)
		case goErr != nil:
			refusal = "the Go checker: " + goErr.Error()
		case oak.Additions != checked.Additions || oak.Deletions != checked.Deletions:
			refusal = fmt.Sprintf("the checkers counted differently (Oak %d additions and %d deletions, Go %d and %d)", oak.Additions, oak.Deletions, checked.Additions, checked.Deletions)
		}
		if refusal != "" {
			r.Detail += "; the Oak solver's certificate was refused, so its verdict does not count (" + refusal + ")"
			return r
		}
		agreement, engines := checkClauseAgreement(goCNF, run.Formula, clauseUNSAT, solve, checkOak)
		if agreement != clauseAgrees {
			return refuseClauseAgreement(r, agreement, engines)
		}
		engines = "; " + engines
		note := fmt.Sprintf("an LRAT certificate of %d steps, lowered to clauses in Oak, checked in Go and in Oak%s", checked.Additions+checked.Deletions, engines)
		switch r.Status {
		case prove.Decided:
			r.Detail += "; the certificate rung agrees (" + note + ")"
		case prove.Refuted:
			r.Status = prove.Open
			r.Detail = fmt.Sprintf("the certificate rung disagrees with the ladder: the ladder refuted it (%s), the Oak solver proved it (%s)", r.Detail, note)
		default:
			r.Status = prove.Decided
			r.Detail = "at the bit level (" + note + ")"
		}
	case run.Outcome.Satisfiable:
		holds, err := prove.ModelSatisfies(run.Formula, run.Outcome.Model)
		if err != nil || !holds {
			r.Detail += "; the Oak solver's model does not satisfy its own clauses, so its verdict does not count"
			return r
		}
		var set []uint32
		for _, lit := range run.Outcome.Model {
			if lit > 0 {
				if variable, isInput := run.Inputs[lit]; isInput {
					set = append(set, variable)
				}
			}
		}
		params := problem.Params(set)
		if replay == nil && !goCNF.Confirms(params) {
			// The model falsifies the clauses' abstraction of an
			// uninterpreted operation, not the claim: no counterexample.
			r.Detail += "; the Oak solver's model is not a counterexample on the terms (it falsifies only the abstraction of an uninterpreted operation), so its verdict does not count"
			return r
		}
		counterexample, ok := replay.witness(&r, params, problem.Counterexample(set))
		if !ok {
			return r
		}
		agreement, engines := checkClauseAgreement(goCNF, run.Formula, clauseSAT, solve, checkOak)
		if agreement != clauseAgrees {
			return refuseClauseAgreement(r, agreement, engines)
		}
		engines = "; " + engines
		switch r.Status {
		case prove.Refuted:
			r.Detail += "; the certificate rung agrees (counterexample " + counterexample + ", lowered to clauses in Oak" + engines + ")"
		case prove.Decided:
			r.Status = prove.Open
			r.Detail = fmt.Sprintf("the certificate rung disagrees with the ladder: the ladder decided it (%s), the Oak solver's model %s refutes its clauses", r.Detail, counterexample)
		default:
			r.Status = prove.Refuted
			r.Detail = "counterexample " + counterexample + " (the Oak solver's model over clauses lowered in Oak, confirmed against them" + engines + ")"
		}
	}
	return r
}

type scalarReplay func(map[string]uint64) (string, error)

// For a checked scalar translation the interpreter must reach the predicted
// outcome. Other fragments retain their bit-level model diagnostics.
func (replay scalarReplay) witness(r *prove.Result, params map[string]uint64, raw string) (string, bool) {
	if replay == nil {
		return raw, true
	}
	witness, err := replay(params)
	if err != nil {
		r.Status = prove.Open
		r.Detail = "scalar counterexample replay failed: " + err.Error()
		return "", false
	}
	return witness, true
}

func refuseClauseAgreement(r prove.Result, agreement clauseAgreement, detail string) prove.Result {
	if agreement == clauseDisagrees {
		r.Status = prove.Open
		r.Detail = "the clause engines disagree: " + detail
	} else {
		r.Detail += "; the certificate rung gave no checked cross-engine verdict (" + detail + ")"
	}
	return r
}
