package asm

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
	// orderingDecided: the body's atomic fences and the strength of its
	// atomic accesses were decided for this proof (asm/ordering.go); a
	// proof of a body that reaches either without it is not reported.
	orderingDecided bool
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
