package prove

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
)

// Declared operator laws become theorems (docs/spec/10-syntax.md section
// 14a; docs/notes/algebraic-semantics-2026-09.md): `laws { associative }`
// on `operator(+) add` states `law_add_associative: theorem (a: T, b: T,
// c: T) = add(add(a, b), c) == add(a, add(b, c))`, and the ladder decides
// it over a small domain, refutes it with a counterexample, or leaves it
// for Lean — the author's claim put to the same test as any theorem.
//
// The obligations are generated where `==` is the equality the law means:
// an operand type that is a fixed-width integer or Bool, or a declared
// record whose fields are. A float operand keeps its laws stated by the
// REPL's :lean alone, and so does a record with a float or view field:
// IEEE `==` is no equality of values (a NaN equals nothing), and a float
// law is the author's permission to regroup, not a fact
// (docs/spec/10-syntax.md section 14a).

// lawTheoremSuffixes are the theorem names a law states, per law.
var lawTheoremSuffixes = map[string][]string{
	"associative": {"associative"},
	"commutative": {"commutative"},
	"idempotent":  {"idempotent"},
	"identity":    {"identity_left", "identity_right"},
}

// IsLawObligation reports whether a theorem name is a generated law
// theorem, and the operator function it is about.
func IsLawObligation(name string) (string, bool) {
	if !strings.HasPrefix(name, "law_") {
		return "", false
	}
	rest := strings.TrimPrefix(name, "law_")
	for _, suffixes := range lawTheoremSuffixes {
		for _, suffix := range suffixes {
			if strings.HasSuffix(rest, "_"+suffix) {
				return strings.TrimSuffix(rest, "_"+suffix), true
			}
		}
	}
	return "", false
}

var decidableFieldTypes = map[string]bool{"u8": true, "u16": true, "u32": true, "u64": true, "u128": true, "i8": true, "i16": true, "i32": true, "i64": true, "Bool": true}

// lawOperandDecidable reports whether the operand type is a decidable
// scalar, or a declared record of decidable scalar fields, so `==` is the
// equality the law means.
func lawOperandDecidable(typ ast.Expression, records map[string]*ast.RecordLiteral) bool {
	name, isIdent := typ.(*ast.Identifier)
	if !isIdent {
		return false
	}
	if decidableFieldTypes[name.Value] {
		return true
	}
	record, isRecord := records[name.Value]
	if !isRecord || len(record.FieldOrder) == 0 {
		return false
	}
	for _, field := range record.FieldOrder {
		fieldType, ok := field.Value.(*ast.Identifier)
		if !ok || !decidableFieldTypes[fieldType.Value] {
			return false
		}
	}
	return true
}

// lawSource is the theorem text for one function's laws — an operator
// definition or a plain binary function (docs/spec/10-syntax.md section 14a).
// Its operands `a`, `b` and `c` are the prover's binders (binder): a
// global of the program under one of those names, and one a law's element
// names, is not met by them.
func lawSource(fn *ast.FunctionStatement) string {
	name := fn.Name.Value
	typ := fn.Parameters[0].Type.String()
	a, b, c := binder("a"), binder("b"), binder("c")
	var out strings.Builder
	for _, law := range fn.Laws {
		switch law.Name {
		case "associative":
			fmt.Fprintf(&out, "law_%s_associative: theorem (%s: %s, %s: %s, %s: %s) = %s(%s(%s, %s), %s) == %s(%s, %s(%s, %s))\n", name, a, typ, b, typ, c, typ, name, name, a, b, c, name, a, name, b, c)
		case "commutative":
			fmt.Fprintf(&out, "law_%s_commutative: theorem (%s: %s, %s: %s) = %s(%s, %s) == %s(%s, %s)\n", name, a, typ, b, typ, name, a, b, name, b, a)
		case "idempotent":
			fmt.Fprintf(&out, "law_%s_idempotent: theorem (%s: %s) = %s(%s, %s) == %s\n", name, a, typ, name, a, a, a)
		case "identity":
			if law.Argument == nil {
				continue
			}
			element := law.Argument.String()
			fmt.Fprintf(&out, "law_%s_identity_left: theorem (%s: %s) = %s(%s, %s) == %s\n", name, a, typ, name, element, a, a)
			fmt.Fprintf(&out, "law_%s_identity_right: theorem (%s: %s) = %s(%s, %s) == %s\n", name, a, typ, name, a, element, a)
		}
	}
	return out.String()
}

// lawProgramText is the program's text that lawSource writes beside its
// binders: the function's name, the operand type, and each law's element.
func lawProgramText(fn *ast.FunctionStatement) []string {
	texts := []string{fn.Name.Value, fn.Parameters[0].Type.String()}
	for _, law := range fn.Laws {
		if law.Argument != nil {
			texts = append(texts, law.Argument.String())
		}
	}
	return texts
}

// LawObligations is the syntax rewrite that states every declared operator
// law over a decidable record type as a theorem, right after the last
// declaration.
func LawObligations(tree *compiler.SyntaxTree) error {
	records := compiler.RecordDeclarations(tree.Root)
	var source strings.Builder
	for _, stmt := range tree.Root.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || fn.Name == nil || len(fn.Laws) == 0 || len(fn.Parameters) != 2 || fn.Parameters[0] == nil {
			continue
		}
		if !lawOperandDecidable(fn.Parameters[0].Type, records) {
			continue
		}
		if text, spelled := spelledByProgram(lawProgramText(fn)...); spelled {
			return fmt.Errorf("prove: law obligations: %s writes the prover's placeholder %s", text, binderPlaceholder)
		}
		source.WriteString(lawSource(fn))
	}
	if source.Len() == 0 {
		return nil
	}
	program, errs := parseGenerated(source.String())
	if len(errs) != 0 {
		return fmt.Errorf("prove: law obligations: %s", strings.Join(errs, "; "))
	}
	return appendGeneratedTheorems(tree, program.Statements)
}

// Obligations is every generated theorem the prover adds before checking:
// the protocol invariants' base and step obligations, then the operator
// laws.
func Obligations(tree *compiler.SyntaxTree) error {
	if _, err := proofFunctions(tree.Root); err != nil {
		return err
	}
	if err := ProtocolObligations(tree); err != nil {
		return err
	}
	// Guard exclusivity: one theorem per pair of guarded lines of a step
	// from one state (compiler.ProtocolGuardExclusivity), so a protocol
	// learns whether its first-line reading and the model checker's
	// every-line reading coincide.
	if err := appendGeneratedTheorems(tree, compiler.ProtocolGuardExclusivity(tree)); err != nil {
		return err
	}
	return LawObligations(tree)
}

// Check the shared function namespace before adding proof obligations. Each
// generated name must denote exactly the body the generator constructed.
func appendGeneratedTheorems(tree *compiler.SyntaxTree, generated []ast.Statement) error {
	if len(generated) == 0 {
		return nil
	}
	names := make(map[string]bool)
	for _, stmt := range tree.Root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil && fn.Receiver == nil {
			names[fn.Name.Value] = true
		}
	}
	for _, stmt := range generated {
		name := stmt.(*ast.FunctionStatement).Name.Value
		if names[name] {
			return fmt.Errorf("prove: generated theorem %s conflicts with an existing declaration", name)
		}
		names[name] = true
	}
	tree.Root.Statements = append(tree.Root.Statements, generated...)
	return nil
}
