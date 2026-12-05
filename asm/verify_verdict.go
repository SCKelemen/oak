package asm

import "fmt"

// This file owns verifier outcomes, not the decision procedures that produce
// them. A witnessed match is never promoted to a proof by this layer.

// Verdict is the outcome of verifying one asm function against its Oak body.
type Verdict struct {
	Kind    VerdictKind
	Message string
	// Callees are the program functions the verdict took at their Oak
	// bodies (call summaries, docs/spec/94-assembler.md §8): a proven
	// verdict is relative to theirs, so the verified profile accepts the
	// body only when every one of them is proven too (compiler.verifiedProfile).
	Callees []string
	// Rules names the spelling rules that fired while the verdict was
	// decided (asm/rules.go), and those a realized callee was proved under.
	// Each is a value identity whose algebra is machine-checked and whose
	// Go implementation is not, so the verdict rests on it; Beyond reports
	// one the decider could not itself confirm.
	Rules []string
	// SystemEffects names, in order, the system instructions of a body
	// proven under the system-effect model (asm/system_effects.go): the
	// body performs exactly these, with the Oak body's operand values, in
	// order with its stores. What each instruction does, its encoding and
	// its register name are not proven; a consumer that admits only proof
	// without such a trusted part (compiler.verifiedProfile) holds the
	// body back. Empty for every other verdict.
	SystemEffects []string
	// trapsAdmitted records that the two-way trap-domain obligation was
	// decided for every execution this verdict rests on: on every
	// well-typed input the machine reaches a trap end exactly where the Oak
	// body traps (asm/trap_domain.go; docs/spec/94-assembler.md §8,
	// "Two-way trap-domain admission"). It is set only where that obligation
	// is decided and is lost by any verdict built without it, so a proof
	// path that never decided the obligation cannot report proof
	// (requireTrapAdmission, the last gate of Verify).
	trapsAdmitted bool
	// orderingDecided: the body's atomic fences and the strength of its
	// atomic accesses were decided for this proof (asm/ordering.go); a
	// proof of a body that reaches either without it is not reported.
	orderingDecided bool
	// counterexample is the input a refuting decision names (decideEqual):
	// the values of the unknowns under which its two terms differ. It is
	// the decision's model, not a run of either side; the trap witnesses
	// run both sides on it (trapWitnessInputs).
	counterexample map[string]uint64
}

// requireTrapAdmission is the last gate of the trap-domain rule: a verdict
// of proof that does not carry the two-way admission decided nothing about
// the inputs on which the Oak body traps, and "unknown" is not proof. The
// value/effect comparison stands as evidence.
func requireTrapAdmission(name string, verdict Verdict) Verdict {
	if verdict.Kind != VerdictProven || verdict.trapsAdmitted {
		return verdict
	}
	return Verdict{Kind: VerdictWitnessed, Callees: verdict.Callees, Rules: verdict.Rules,
		Message: fmt.Sprintf("asm unit %s: value/effect comparison proven (evidence, not proof: this proof path does not decide the two-way trap-domain obligation, that the machine traps exactly where Oak traps)", name)}
}

// verdictWithCallees attaches the exact dependency union accumulated by
// independent verifier runs (result chunks or vector halves). First occurrence
// determines the stable order; the returned slice never aliases an executor.
func verdictWithCallees(verdict Verdict, groups ...[]string) Verdict {
	seen := make(map[string]bool)
	callees := make([]string, 0)
	for _, group := range groups {
		for _, callee := range group {
			if seen[callee] {
				continue
			}
			seen[callee] = true
			callees = append(callees, callee)
		}
	}
	verdict.Callees = callees
	return verdict
}

type VerdictKind int

const (
	VerdictTrusted   VerdictKind = iota // not verified; trusted per §5
	VerdictProven                       // canonical normal forms agree
	VerdictWitnessed                    // witnesses agree; no proof
	VerdictMismatch                     // a witness disagrees: definite bug
)

func (k VerdictKind) String() string {
	switch k {
	case VerdictProven:
		return "proven"
	case VerdictWitnessed:
		return "witness-checked"
	case VerdictMismatch:
		return "mismatch"
	}
	return "trusted"
}
