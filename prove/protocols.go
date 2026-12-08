package prove

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// Protocol invariants (docs/spec/125-verification.md §2a). An explicit
// `invariant` declaration whose parameter types are the protocol's
// projected state and data — in either order — is an invariant candidate.
// A plain `theorem` is universal, whatever its parameters are named; it
// is never inferred to be an invariant from the spelling of its types.
// The prover writes the two obligations the declaration determines, as
// ordinary theorems over the projections, and checks them on the same
// ladder:
//
//	inv__base: theorem () { inv(name_initial(), name_initial_data()) }
//	inv__step: theorem (s: NameState, d: NameData, step: NameStep) {
//	  buf: [1]NameData = [1]NameData{ d }
//	  !(inv(s, d) && name_legal(s, d, step)) || inv(name_next(s, span(&buf), step), buf[0])
//	}
//
// Nothing is added to the language: the obligations are the theorems a
// programmer would write, generated so the preservation shape is never
// misspelled.

// ObligationSuffixes name the two generated theorems of an invariant.
const (
	BaseSuffix = "__base"
	StepSuffix = "__step"
)

// invariantCandidates pairs each explicit invariant with its protocol.
// The protocol is found by the projected parameter types, not by a suffix
// of their spellings, and parameter order is irrelevant.
func invariantCandidates(tree *compiler.SyntaxTree) map[string]*ast.ProtocolDeclaration {
	protocols := compiler.Protocols(tree)
	candidates := map[string]*ast.ProtocolDeclaration{}
	for _, stmt := range tree.Root.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || !fn.Invariant || fn.ProtocolProof != nil || fn.Name == nil {
			continue
		}
		for _, decl := range protocols {
			if _, ok := compiler.InvariantParameterRoles(fn, decl); ok {
				candidates[fn.Name.Value] = decl
				break
			}
		}
	}
	return candidates
}

// obligationSource writes the two obligations of one invariant.
func obligationSource(theorem string, decl *ast.ProtocolDeclaration) string {
	name := decl.Name.Value
	prefix := compiler.ProtocolPrefix(name)
	var out strings.Builder
	if decl.Data == nil {
		fmt.Fprintf(&out, "%s%s: theorem () { %s(%s_initial()) }\n", theorem, BaseSuffix, theorem, prefix)
		fmt.Fprintf(&out, "%s%s: theorem (s: %sState, step: %sStep) { !(%s(s) && %s_legal(s, step)) || %s(%s_next(s, step)) }\n",
			theorem, StepSuffix, name, name, theorem, prefix, theorem, prefix)
		return out.String()
	}
	fmt.Fprintf(&out, "%s%s: theorem () { %s(%s_initial(), %s_initial_data()) }\n", theorem, BaseSuffix, theorem, prefix, prefix)
	fmt.Fprintf(&out, "%s%s: theorem (s: %sState, d: %sData, step: %sStep) {\n", theorem, StepSuffix, name, name, name)
	// Only a legal transition from an invariant state needs a successor.
	// Its writable data copy is private to that branch.
	fmt.Fprintf(&out, "  (%s(s, d) && %s_legal(s, d, step)) ? {\n", theorem, prefix)
	fmt.Fprintf(&out, "    buf: [1]%sData = [1]%sData{ d }\n", name, name)
	fmt.Fprintf(&out, "    %s(%s_next(s, span(&buf), step), buf[0])\n", theorem, prefix)
	out.WriteString("  } | true\n}\n")
	return out.String()
}

// ProtocolObligations is the syntax rewrite that adds the obligations of
// every invariant candidate to the program, in source order of the
// candidates, right after the last declaration.
func ProtocolObligations(tree *compiler.SyntaxTree) error {
	// The order an invariant's parameters are written in is not meaning:
	// canonicalize it before generating the obligations.
	compiler.NormalizeInvariantParameters(tree.Root, compiler.Protocols(tree))
	candidates := invariantCandidates(tree)
	if len(candidates) == 0 {
		return nil
	}
	var source strings.Builder
	for _, stmt := range tree.Root.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil {
			continue
		}
		if decl, isCandidate := candidates[fn.Name.Value]; isCandidate {
			source.WriteString(obligationSource(fn.Name.Value, decl))
		}
	}
	p := parser.New(layout.New(scanner.New(source.String())))
	program := p.ParseProgram()
	if errs := p.Errors(); len(errs) != 0 {
		return fmt.Errorf("prove: protocol obligations: %s", strings.Join(errs, "; "))
	}
	for _, stmt := range program.Statements {
		fn := stmt.(*ast.FunctionStatement)
		owner, ok := IsObligation(fn.Name.Value)
		if !ok || candidates[owner] == nil {
			return fmt.Errorf("prove: missing owner for generated invariant obligation %s", fn.Name.Value)
		}
		fn.ProtocolProof = &ast.ProtocolProofOrigin{Invariant: owner}
	}
	return appendGeneratedTheorems(tree, program.Statements)
}

// IsObligation splits the conventional spelling of an invariant obligation.
// Only the generator sets the declaration’s ProtocolProof origin.
func IsObligation(name string) (string, bool) {
	for _, suffix := range []string{BaseSuffix, StepSuffix} {
		if strings.HasSuffix(name, suffix) {
			return strings.TrimSuffix(name, suffix), true
		}
	}
	return "", false
}
