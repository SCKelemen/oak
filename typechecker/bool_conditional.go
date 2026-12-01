package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// conditionalArm reports whether a literal pattern is an arm of the Bool
// conditional `c ? a | b`. The parser writes the conditional as a match on
// `true` and `false` (docs/spec/10-syntax.md section 3a), and gives each of
// the two patterns the `?` itself for its token; a pattern the program
// wrote carries its own literal.
//
// The checker types the conditional as it types any match, so a condition
// that is not Bool is found where a literal pattern is checked against its
// scrutinee. It is a condition that is not Bool all the same
// (CodeConditionNotBool), and the program wrote no pattern for a message to
// name.
func conditionalArm(pattern *ast.LiteralPattern) bool {
	return pattern != nil && pattern.Token.TokenKind == token.QMARK
}
