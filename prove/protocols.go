package prove

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// Protocol invariants (docs/spec/125-verification.md §2a). A theorem whose
// parameters are exactly a protocol's projected state and data — `(s:
// NameState, d: NameData)`, or `(s: NameState)` for a machine without data
// — is an invariant candidate. The prover writes the two obligations the
// declaration determines, as ordinary theorems over the projections, and
// checks them on the same ladder:
//
//	inv__base: theorem () { inv(name_initial(), name_initial_data()) }
//	inv__step: theorem (s: NameState, d: NameData, step: NameStep) {
//	  buf: [1]NameData = [1]NameData{ d }
//	  !(inv(s, d) && name_legal(s, d, step)) || inv(name_next(s, span(&buf), step), buf[0])
//	}
//
// Nothing is added to the language: the obligations are the theorems a
// programmer would write, generated so the preservation shape is never
// misspelled. Their binders `s`, `d`, `step` and `buf` are the prover's
// (binders.go): a global of the program under one of those names is not
// met by them.

// ObligationSuffixes name the two generated theorems of an invariant.
const (
	BaseSuffix = "__base"
	StepSuffix = "__step"
)

// invariantCandidates pairs each candidate theorem with its protocol.
func invariantCandidates(tree *compiler.SyntaxTree) map[string]*ast.ProtocolDeclaration {
	protocols := map[string]*ast.ProtocolDeclaration{}
	for _, decl := range compiler.Protocols(tree) {
		if decl.Name != nil {
			protocols[decl.Name.Value] = decl
		}
	}
	candidates := map[string]*ast.ProtocolDeclaration{}
	for _, stmt := range tree.Root.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || !fn.Theorem || fn.Name == nil || len(fn.Parameters) == 0 || len(fn.Parameters) > 2 {
			continue
		}
		state, isIdent := fn.Parameters[0].Type.(*ast.Identifier)
		if !isIdent || !strings.HasSuffix(state.Value, "State") {
			continue
		}
		name := strings.TrimSuffix(state.Value, "State")
		decl, isProtocol := protocols[name]
		if !isProtocol {
			continue
		}
		hasData := decl.Data != nil
		if hasData != (len(fn.Parameters) == 2) {
			continue
		}
		if hasData {
			data, isIdent := fn.Parameters[1].Type.(*ast.Identifier)
			if !isIdent || data.Value != name+"Data" {
				continue
			}
		}
		candidates[fn.Name.Value] = decl
	}
	return candidates
}

// obligationSource writes the two obligations of one invariant, each
// binder under its placeholder (binder).
func obligationSource(theorem string, decl *ast.ProtocolDeclaration) string {
	name := decl.Name.Value
	prefix := compiler.ProtocolPrefix(name)
	s, d, step, buf := binder("s"), binder("d"), binder("step"), binder("buf")
	var out strings.Builder
	if decl.Data == nil {
		fmt.Fprintf(&out, "%s%s: theorem () { %s(%s_initial()) }\n", theorem, BaseSuffix, theorem, prefix)
		fmt.Fprintf(&out, "%s%s: theorem (%s: %sState, %s: %sStep) { !(%s(%s) && %s_legal(%s, %s)) || %s(%s_next(%s, %s)) }\n",
			theorem, StepSuffix, s, name, step, name, theorem, s, prefix, s, step, theorem, prefix, s, step)
		return out.String()
	}
	fmt.Fprintf(&out, "%s%s: theorem () { %s(%s_initial(), %s_initial_data()) }\n", theorem, BaseSuffix, theorem, prefix, prefix)
	fmt.Fprintf(&out, "%s%s: theorem (%s: %sState, %s: %sData, %s: %sStep) {\n", theorem, StepSuffix, s, name, d, name, step, name)
	// Only a legal transition from an invariant state needs a successor.
	// Its writable data copy is private to that branch.
	fmt.Fprintf(&out, "  (%s(%s, %s) && %s_legal(%s, %s, %s)) ? {\n", theorem, s, d, prefix, s, d, step)
	fmt.Fprintf(&out, "    %s: [1]%sData = [1]%sData{ %s }\n", buf, name, name, d)
	fmt.Fprintf(&out, "    %s(%s_next(%s, span(&%s), %s), %s[0])\n", theorem, prefix, s, buf, step, buf)
	out.WriteString("  } | true\n}\n")
	return out.String()
}

// ProtocolObligations is the syntax rewrite that adds the obligations of
// every invariant candidate to the program, in source order of the
// candidates, right after the last declaration.
func ProtocolObligations(tree *compiler.SyntaxTree) error {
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
			if text, spelled := spelledByProgram(fn.Name.Value, decl.Name.Value); spelled {
				return fmt.Errorf("prove: protocol obligations: the name %s writes the prover's placeholder %s", text, binderPlaceholder)
			}
			source.WriteString(obligationSource(fn.Name.Value, decl))
		}
	}
	program, errs := parseGenerated(source.String())
	if len(errs) != 0 {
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
