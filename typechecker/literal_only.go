package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/internal/stats"
)

// literalOnlyVisits counts the nodes the literal-only question has visited,
// by either road (IsLiteralOnlyExpression, LiteralOnly.Is). Like
// generalizationWalks, the count depends on the programs compiled and not on
// the machine, so a test can hold the cost of the question to the size of
// an expression without timing anything. It is one of the process's
// counters (internal/stats), and counts the static assertions' form of the
// question as well (compiler/static_assert.go).
var literalOnlyVisits = &stats.LiteralOnlyVisits

// LiteralOnlyVisits reports the nodes the literal-only question has visited
// in this process, for the scaling tests of the packages that ask it.
func LiteralOnlyVisits() uint64 {
	return literalOnlyVisits.Load()
}

// operatorAnswersKept is the number of nodes one question may visit before
// the answers it finds are kept. An operand of ordinary code is a few nodes
// and is walked each time it is asked about, as it always was; nothing is
// kept for it.
const operatorAnswersKept = 32

// OperatorAnswers keeps what a pass has found out about the operators of
// one tree, for a question whose answer for an operator follows from its
// operands: is it built from literals alone. A pass that asks such a
// question of the operands of every operator it visits walks an operand
// once for every operator above it, and a chain of n additions costs n
// squared. With the answers of a long operand kept, for each operator the
// walk decided, a later question about any of them is a lookup.
//
// The answers belong to one pass over one tree, and the pass must not
// rewrite the operands of an operator in place while it asks: the checker,
// the C backend and the static assertions do not. The zero value is ready.
type OperatorAnswers struct {
	known map[ast.Expression]bool
}

// Kept returns the answer kept for an operator, if there is one.
func (a *OperatorAnswers) Kept(operator ast.Expression) (answer, kept bool) {
	if len(a.known) == 0 {
		return false, false
	}
	answer, kept = a.known[operator]
	return answer, kept
}

// Keep records the answer a walk has decided for an operator, once the walk
// has visited more nodes than are cheap to visit again. An operator decided
// before that is small, and so is whatever the walk saw of it.
func (a *OperatorAnswers) Keep(operator ast.Expression, answer bool, visited int) {
	if visited < operatorAnswersKept {
		return
	}
	if a.known == nil {
		a.known = make(map[ast.Expression]bool)
	}
	a.known[operator] = answer
}

// Forget drops what was kept: the pass is over, or the tree is about to
// change.
func (a *OperatorAnswers) Forget() {
	a.known = nil
}

// LiteralOnly answers IsLiteralOnlyExpression for a pass that asks it of the
// operands of every operator it visits: the checker, which types a
// literal-only operand from its peer (docs/spec/25-type-inference.md
// section 3a), and the C backend and the static assertions, which fold one.
// The answers are the plain walk's; a long operand is walked once.
type LiteralOnly struct {
	answers OperatorAnswers
}

// Is reports IsLiteralOnlyExpression(expr).
func (l *LiteralOnly) Is(expr ast.Expression) bool {
	visited := 0
	answer := l.walk(expr, &visited)
	literalOnlyVisits.Add(uint64(visited))
	return answer
}

// Forget drops what was kept (OperatorAnswers.Forget).
func (l *LiteralOnly) Forget() {
	l.answers.Forget()
}

func (l *LiteralOnly) walk(expr ast.Expression, visited *int) bool {
	*visited++
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral:
		return true
	case *ast.PrefixExpression:
		if answer, kept := l.answers.Kept(e); kept {
			return answer
		}
		answer := (e.Operator == "-" || e.Operator == "+") && l.walk(e.Right, visited)
		l.answers.Keep(e, answer, *visited)
		return answer
	case *ast.InfixExpression:
		if answer, kept := l.answers.Kept(e); kept {
			return answer
		}
		answer := false
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			answer = l.walk(e.Left, visited) && l.walk(e.Right, visited)
		}
		l.answers.Keep(e, answer, *visited)
		return answer
	}
	return false
}
