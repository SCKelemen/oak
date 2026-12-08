package parser

import (
	"reflect"

	"github.com/SCKelemen/oak/ast"
)

// Conditionals more than one arm of which goes on (docs/spec/10-syntax.md
// sections 2e and 15).
//
// A return puts the statements after its conditional into the arm that
// goes on. Where more than one arm goes on, each needs them: the last
// takes the statements and every other one a copy (nestInExpression). A
// copy holds the conditionals after it, which copy in turn, so a body of
// n conditionals of two such arms is 2^n copies of its end:
//
//	has > 0 ? { x == 0 ? { return 1 } }
//	has > 1 ? { x == 1 ? { return 2 } }
//	...
//
// eighteen lines of a validator's optional fields took `oak vet` a minute
// and 5.7 GB.
//
// The copies of one body are therefore held to the size of the body: all
// of them together may hold as many nodes as the body does, so the
// lowered body is at most twice what was written. A conditional whose
// copies would pass that is joined instead, and so is every such
// conditional the lowering reaches after it in the body. Joined, its
// returns set the function's cell and flag, as a return in an unsafe
// block does (return_blocks.go), nothing is put into its arms, and the
// test of the flag follows it and takes the statements, once:
//
//	c ? { g ? { return e } } | { other }; rest
//
// is
//
//	c ? { g ? { return__value = e; return__done = true } } | { other }
//	return__done ? { return__value } | { rest }
//
// That costs a flag where copying costs none (a guard clause, with one arm
// that goes on, is never joined), and it needs what a return in a loop
// needs: a cell of the function's result type, which is declared with its
// zero value and assigned. Not every type has a zero value, and a value
// that borrows may not be assigned to a binding that exists
// (docs/spec/50-borrowing.md), so joining is not what every function can
// be given: a function that builds today because its returns are copied
// would be refused. The lowering therefore joins where the cell is known
// to stand: in a function without a value, which needs the flag alone,
// and in one whose declared result is a scalar, as the returns of two
// operands of one call are joined (return_join.go). Every other function
// has its copies as before, with no bound; whether those are to be
// joined, and refused where the cell cannot stand, is not settled
// (section 15).

// loweringCopies is what the lowering of one body may still copy for the
// arms after the first that go on.
type loweringCopies struct {
	counted bool // left is set: a conditional needed a copy
	left    int  // nodes the copies may still hold
	spent   bool // a conditional's copies passed it: the rest are joined
}

// joinable reports a function whose returns can be joined: one without a
// value, or one whose declared result is a scalar, which has a zero and
// holds no loan (scalarReturnJoinType, the types the returns of two
// operands are joined for: return_join.go).
func (lr *returnLowering) joinable() bool {
	return lr.unit || scalarReturnJoinType(lr.returnType)
}

// joins reports whether a conditional that needs extra copies of k is
// joined instead: the copies would hold more nodes than the body's copies
// may still hold, or an earlier conditional's did. When it reports false
// the copies are taken off what is left.
func (lr *returnLowering) joins(k []ast.Statement, extra int) bool {
	copies := lr.copies
	if copies == nil || lr.body == nil || !lr.joinable() {
		return false
	}
	if copies.spent {
		return true
	}
	if !copies.counted {
		// As many nodes as the body holds, counted the first time a
		// conditional of the body needs a copy: a body without one is
		// not counted.
		var whole nodeCount
		whole.count(reflect.ValueOf(lr.body))
		copies.counted, copies.left = true, whole.nodes
	}
	// The count stops where the copies no longer fit, so a body that is
	// long is not read again for each of its conditionals. k holds a
	// statement, which is a node: with room for none, no copy fits.
	room := copies.left / extra
	if room == 0 {
		copies.spent = true
		return true
	}
	each := nodeCount{limit: room}
	for _, stmt := range k {
		if each.count(reflect.ValueOf(stmt)); each.over() {
			copies.spent = true
			return true
		}
	}
	copies.left -= extra * each.nodes
	return false
}

// joinArms lowers a conditional more than one arm of which goes on to k
// without a copy of k: the returns in its arms are saved, and the test of
// the flag follows the conditional and takes k. The two stand in a block
// of the lowering's own in the conditional's place, which
// flattenReturnTails splices into the block around it.
func (lr *returnLowering) joinArms(e *ast.MatchExpression, k []ast.Statement, slot *ast.Expression, owned bool) {
	outer := lr.joinExit
	lr.joinExit = lr.saveReturn
	for _, arm := range e.Arms {
		if arm == nil {
			continue
		}
		// The arm is a node between the conditional and its body.
		if !lr.descend(1) {
			lr.tooDeep(&arm.Token)
			break
		}
		lr.nestInExpression(arm.Body, nil, &arm.Body, owned)
		lr.ascend(1)
	}
	lr.joinExit = outer
	// The test is a guard clause like any other: k goes into its arm that
	// goes on, and where this conditional stands in one that is joined
	// itself, the test saves nothing more and that one's test follows. k
	// is handed to the test as it is: a list of the test and k, made for
	// each conditional of a body, was the square of the body in entries.
	//
	// The test stands beside the conditional and not inside it, so what it
	// holds is not below the conditional and its statement, the two nodes
	// the lowering stepped down to get here: a row of joined conditionals
	// nests what follows them as a row of guard clauses does
	// (return_depth.go).
	test := lr.propagatedReturn(e.Token)
	lr.ascend(2)
	lr.nestInStatement(test, k, true)
	lr.depth.open += 2
	*slot = returnValueBlock(e.Token, &ast.ExpressionStatement{Token: e.Token, Expression: e}, test)
}

// nodeCount counts the nodes of syntax as the cloner counts the ones it
// copies: the values reached through a pointer, in the fields the cloner
// copies. With a limit it stops once it has counted more. The value of a
// record literal's field counts in both of the literal's views, as it did
// when the cloner copied each (cloner.record copies it once): what a body
// may copy is kept in this count, which a copy never passes, so the
// conditionals that are joined are the ones that were.
type nodeCount struct {
	nodes, limit int
}

// over reports a count that passed its limit.
func (nc *nodeCount) over() bool { return nc.limit > 0 && nc.nodes > nc.limit }

func (nc *nodeCount) count(v reflect.Value) {
	if nc.over() {
		return
	}
	switch v.Kind() {
	case reflect.Ptr:
		if !v.IsNil() {
			nc.nodes++
			nc.count(v.Elem())
		}
	case reflect.Interface:
		if !v.IsNil() {
			nc.count(v.Elem())
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() {
				nc.count(v.Field(i))
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			nc.count(v.Index(i))
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			nc.count(iter.Value())
		}
	}
}
