package typechecker

import "github.com/SCKelemen/oak/ast"

// The expected types of watched expressions.
//
// The checker types an expression against the type of the position it
// stands in: a declaration's annotation, the type of the name it is
// assigned to, the declared result of the function whose body ends in it,
// the share of that type an arm of a conditional takes
// (checkExpressionContext). The position decides the type of a literal in
// the expression and the conversion its value takes on the way out
// (docs/spec/20-types.md section 3.1), so a rewrite that moves an
// expression to another position can change what the program computes
// without making it ill-typed.
//
// The source-level inliner (compiler/inline.go) moves a helper's tail
// expression to where its call stood, and an argument to where its
// parameter is bound (docs/spec/90-backend.md section 9). It names the
// expressions it moved; the checker records here what each one was
// checked against, and the compiler holds that to the helper's declared
// types before a backend reads the program.

// WatchExpectedTypes makes the checker record, for each of the given
// expression nodes, the expected type of every check of that node. It is
// called before CheckProgram; a checker that watches nothing records
// nothing.
func (tc *TypeChecker) WatchExpectedTypes(nodes []ast.Expression) {
	if len(nodes) == 0 {
		return
	}
	if tc.watchedExpected == nil {
		tc.watchedExpected = make(map[ast.Expression][]Type, len(nodes))
	}
	for _, node := range nodes {
		if node != nil {
			if _, watched := tc.watchedExpected[node]; !watched {
				tc.watchedExpected[node] = nil
			}
		}
	}
}

// noteExpectedType records one check of a watched node.
func (tc *TypeChecker) noteExpectedType(expr ast.Expression, expected Type) {
	if seen, watched := tc.watchedExpected[expr]; watched {
		tc.watchedExpected[expr] = append(seen, expected)
	}
}

// ExpectedTypes returns the expected type of each check of a watched node,
// in order: nil for a check with no expected type (the initializer of an
// unannotated declaration, an operand, a statement). The result is empty
// for a node the checker did not reach: one in an unconstrained generic
// function, which is checked only as its instances (docs/spec/20-types.md
// section 11.2), or one that another rewrite replaced.
func (tc *TypeChecker) ExpectedTypes(node ast.Expression) []Type {
	return tc.watchedExpected[node]
}

// SameValueType reports whether two checked types are one type of value:
// the identity the lattice gives its atoms (latticeAtomIdentical), or a
// sum type and the same sum type narrowed to one variant by the arm of a
// match (NarrowType). A narrowed scrutinee is a value of its sum type with
// one more fact known of it, so a name read inside the arm stands for a
// value of the sum type where one is declared.
func SameValueType(left, right Type) bool {
	if latticeAtomIdentical(left, right) {
		return true
	}
	return narrowedFrom(left, right) || narrowedFrom(right, left)
}

func narrowedFrom(narrowed, sum Type) bool {
	variant, isNarrowed := narrowed.(*NarrowedADTVariantType)
	if !isNarrowed {
		return false
	}
	if _, alsoNarrowed := sum.(*NarrowedADTVariantType); alsoNarrowed {
		return false
	}
	name, _, args, isADT := adtInstantiation(sum)
	return isADT && name == variant.ADTName && latticeTypeListsIdentical(args, variant.TypeArgs, false)
}
