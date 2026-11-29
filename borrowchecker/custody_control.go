package borrowchecker

import (
	"fmt"
	"maps"
	"slices"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// The only change an iteration can make to an existing Buffer binding is to
// consume it. Locals introduced within the iteration have fresh custody.
type custodyLoop struct {
	outerOwners   map[string]bool
	breakConsumed map[string]ast.Node
}

// Empty snapshots need no map, including a branch that only reads buffers.
func copyConsumed(state map[string]ast.Node) map[string]ast.Node {
	if len(state) == 0 {
		return nil
	}
	return maps.Clone(state)
}

func (bc *BorrowChecker) markConsumed(name string, site ast.Node) {
	if bc.consumedOwners == nil {
		bc.consumedOwners = make(map[string]ast.Node)
	}
	bc.consumedOwners[name] = site
}

// Both operands of this union are completed paths owned by the join.
func joinConsumed(a, b map[string]ast.Node) map[string]ast.Node {
	if len(a) == 0 {
		return b
	}
	maps.Copy(a, b)
	return a
}

func (bc *BorrowChecker) breakCustody() {
	loop := bc.custodyLoop
	if loop == nil {
		return
	}
	for name := range bc.consumedOwners {
		if loop.outerOwners[name] {
			if loop.breakConsumed == nil {
				loop.breakConsumed = make(map[string]ast.Node)
			}
			loop.breakConsumed[name] = bc.consumedOwners[name]
		}
	}
	bc.custodyStopped = true
}

// Alternatives start with the same incoming ownership. Join only paths that
// reach the following statement. A breaking arm already joined its loop exit.
func (bc *BorrowChecker) checkCustodyChoices(count int, visit func(int)) {
	if bc.custodyStopped || count == 0 {
		return
	}
	if len(bc.bufferOwners) == 0 && bc.custodyLoop == nil {
		for i := range count {
			visit(i)
		}
		return
	}
	incoming := bc.consumedOwners
	var joined map[string]ast.Node
	reachable := false
	for i := range count {
		bc.consumedOwners = copyConsumed(incoming)
		bc.custodyStopped = false
		visit(i)
		if !bc.custodyStopped {
			if !reachable {
				joined = bc.consumedOwners
			} else {
				joined = joinConsumed(joined, bc.consumedOwners)
			}
			reachable = true
		}
	}
	if reachable {
		bc.consumedOwners = joined
	} else {
		bc.consumedOwners = incoming
	}
	bc.custodyStopped = !reachable
}

func (bc *BorrowChecker) checkIfStatement(stmt *ast.IfStatement, env *typechecker.TypeEnvironment) {
	bc.checkExpression(stmt.Condition, env)
	bc.checkCustodyChoices(2, func(i int) {
		if i == 0 {
			if stmt.Consequence != nil {
				bc.checkBlockStatement(stmt.Consequence, env)
			}
			return
		}
		if stmt.Alternative != nil {
			bc.checkStatement(stmt.Alternative, env)
		}
	})
}

func (bc *BorrowChecker) checkWhileStatement(stmt *ast.WhileStatement, env *typechecker.TypeEnvironment) {
	if len(bc.bufferOwners) == 0 {
		bc.checkExpression(stmt.Condition, env)
		bc.checkBlockStatement(stmt.Body, env)
		return
	}
	outer := bc.custodyLoop
	frame := custodyLoop{outerOwners: maps.Clone(bc.bufferOwners)}
	bc.custodyLoop = &frame
	incoming := copyConsumed(bc.consumedOwners)
	bc.checkExpression(stmt.Condition, env)
	// Leaving on the condition includes its effects, even on the first test.
	exit := copyConsumed(bc.consumedOwners)
	bc.checkBlockStatement(stmt.Body, env)
	if !bc.custodyStopped {
		bc.rejectRepeatedMoves(stmt, incoming, "the loop repeats")
		exit = joinConsumed(exit, bc.consumedOwners)
	}
	bc.consumedOwners = joinConsumed(exit, frame.breakConsumed)
	bc.custodyLoop, bc.custodyStopped = outer, false
}

func (bc *BorrowChecker) rejectRepeatedMoves(site ast.Node, incoming map[string]ast.Node, when string) {
	var repeated []string
	for name := range bc.consumedOwners {
		if bc.bufferOwners[name] && incoming[name] == nil {
			repeated = append(repeated, name)
		}
	}
	slices.Sort(repeated)
	for _, name := range repeated {
		bc.reportConsumed(site, name, fmt.Sprintf("buffer %q may already be moved when %s", name, when))
	}
}

func (bc *BorrowChecker) checkQuantifier(q *ast.QuantifierExpression, env *typechecker.TypeEnvironment) {
	if q.Body == nil || q.Body.Block == nil {
		return
	}
	repeats := false
	for _, binder := range q.Binders {
		if id, ok := binder.Type.(*ast.Identifier); ok {
			n, known := env.EnumDomainSize(id.Value)
			if known && n == 0 {
				return
			}
			repeats = repeats || !known || n > 1
		}
	}
	if literal, ok := q.Body.Result().(*ast.Boolean); ok && literal.Value != q.Universal {
		repeats = false
	}
	if bc.quantifierScalars == nil {
		bc.quantifierScalars = make(map[string]int)
	}
	for _, binder := range q.Binders {
		bc.quantifierScalars[binder.Name.Value]++
	}
	defer func() {
		for _, binder := range q.Binders {
			name := binder.Name.Value
			bc.quantifierScalars[name]--
			if bc.quantifierScalars[name] == 0 {
				delete(bc.quantifierScalars, name)
			}
		}
	}()
	var incoming map[string]ast.Node
	track := repeats && len(bc.bufferOwners) > 0
	if track {
		incoming = copyConsumed(bc.consumedOwners)
	}
	bc.checkBlockStatement(q.Body.Block, env)
	if track && !bc.custodyStopped {
		bc.rejectRepeatedMoves(q, incoming, "the quantifier visits another assignment")
	}
}
