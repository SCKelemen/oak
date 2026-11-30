package typechecker

import "github.com/SCKelemen/oak/ast"

// Expressions that did not check (docs/spec/15-diagnostics.md section 9).
//
// One cause is one diagnostic. An expression the checker refuses has said
// why, and it has no type. What depends on it has nothing to check it
// against, and used to report the same cause again in its own words: the
// conversion `i32(s.n)` of a `u32` is "cannot widen u32 to i32", and was
// followed by "undefined variable: i32", because the call was then looked
// up as a function, and by "function main: expected return type i32, got
// ()", because a body without a value read as the unit value.
//
// The checker remembers which expressions failed. An expression has failed
// when it has no type and either reported an error or holds an expression
// that failed; a block has failed when the expression that is its value
// has. A place that would report against a type the expression does not
// have asks first, and says nothing: the cause is already on the page.

// markFailed records that an expression, or the block that is one, did not
// check and has said why.
func (tc *TypeChecker) markFailed(node ast.Node) {
	if node == nil {
		return
	}
	if tc.failed == nil {
		tc.failed = make(map[ast.Node]bool)
	}
	if !tc.failed[node] {
		tc.failed[node] = true
		tc.failures++
	}
}

// valueFailed reports whether an expression, or a block read for its
// value, did not check: it has no type to hold anything else to, and the
// reason has been reported.
func (tc *TypeChecker) valueFailed(node ast.Node) bool {
	if node == nil {
		return false
	}
	if block, isBlock := node.(*ast.BlockExpression); isBlock && block != nil && block.Block != nil && tc.failed[block.Block] {
		return true
	}
	return tc.failed[node]
}
