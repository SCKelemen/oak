package parser

import (
	"fmt"
	"reflect"
	"sort"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// The depth of a function whose returns were lowered (docs/spec/10-syntax.md
// sections 2e and 15). The lowering nests the statements after an early
// return into the branch that did not return, so a body that is flat as it
// is written, a thousand guard clauses one under another, is a tree a
// thousand conditionals deep when the lowering is done. None of that is
// nesting the source wrote, and the nesting limit, which is counted as the
// source is read, counts none of it (limits.go). But the passes behind the
// parser descend that tree by recursion as they do any other, so it has
// a limit of its own, MaxReturnChain, held in two places:
//
//   - while a body is lowered, the nodes that stand between the body and
//     the continuation being built are counted (loweringDepth), so the
//     lowering's own recursion is bounded whatever the body holds, and a
//     run of guard clauses is refused at the first that stands too deep;
//   - when a body is lowered, its tree is measured (holdLoweredDepth), with
//     the function literals in it, which were lowered before it. A body
//     over the bound is reported once, OAK-P1008, and emptied, so no pass
//     ever walks it.
//
// Function literals are lowered innermost first, and the height of each is
// kept, so a body is measured once however many bodies stand around it.
// The operators of a line are counted where the parser reads them
// (limits.go), and they are nodes of the tree this measures;
// holdRunsTogether holds a file in which a line stands over a lowered
// function.

// loweringDepth is what the lowering of one function body counts, shared
// with the lowerings it starts for the bodies of its quantifiers.
type loweringDepth struct {
	open   int  // nodes between the body and the continuation being built
	limit  int  // the most there may be
	passed bool // the limit was passed, and reported
}

// descend steps levels nodes down the tree on the way to a continuation: a
// block, a statement, a conditional, one of its arms. It reports false
// when that is deeper than a continuation may stand, or once was: the
// lowering then builds nothing further, and the body is emptied when it
// returns. The caller names the node that stands too deep with one of the
// functions below. They are kept out of line, so that the place of a node,
// a token, takes no room in the frames of the lowering's recursion.
func (lr *returnLowering) descend(levels int) bool {
	depth := lr.depth
	if depth.passed || depth.open+levels > depth.limit {
		return false
	}
	depth.open += levels
	return true
}

// ascend steps back up the levels descend went down.
func (lr *returnLowering) ascend(levels int) { lr.depth.open -= levels }

// tooDeep reports the limit at the place of the node descend refused, the
// first time it refuses one.
//
//go:noinline
func (lr *returnLowering) tooDeep(at *token.Token) {
	if depth := lr.depth; !depth.passed {
		depth.passed = true
		lr.p.returnsNestTooDeep(*at)
	}
}

//go:noinline
func (lr *returnLowering) blockTooDeep(block *ast.BlockStatement) {
	at := block.Token
	if at.Line == 0 && len(block.Statements) > 0 {
		at = statementStart(block.Statements[0])
	}
	lr.tooDeep(&at)
}

//go:noinline
func (lr *returnLowering) statementTooDeep(stmt ast.Statement) {
	at := statementStart(stmt)
	lr.tooDeep(&at)
}

//go:noinline
func (lr *returnLowering) expressionTooDeep(expr ast.Expression) {
	at, _ := ast.ExpressionToken(expr)
	lr.tooDeep(&at)
}

// returnChainLimit is how far below the body of its function the lowering
// may put the statements that follow a return, in nodes: where a run of
// MaxReturnChain guard clauses puts the last of them.
func (p *Parser) returnChainLimit() int {
	return returnLevels * p.maxReturnChain
}

// loweredTreeLimit is the deepest tree a function body may be once its
// returns are lowered, in nodes: the chain of its returns, and what the
// nesting limit lets the statements at the end of that chain hold.
func (p *Parser) loweredTreeLimit() int {
	return p.returnChainLimit() + treeLevels*p.maxDepth
}

// returnsNestTooDeep reports a function whose lowered returns pass their
// limit, at the place that stands too deep, and stops the parser.
func (p *Parser) returnsNestTooDeep(at token.Token) {
	p.addCodedErrorAtToken(&at, CodeNestingLimit, fmt.Sprintf("the early returns of this function nest what follows them deeper here than %d in a row would, the limit of the parser, which reads no further: a return puts the statements after it into the branch that did not return (docs/spec/10-syntax.md sections 2e and 15)", p.maxReturnChain))
	p.stop()
}

// holdLoweredDepth measures the body the lowering rebuilt and empties it
// when it is deeper than a lowered body may be.
func (p *Parser) holdLoweredDepth(body *ast.BlockStatement, depth *loweringDepth) {
	if p.loweredHeights == nil {
		p.loweredHeights = make(map[*ast.BlockStatement]int)
	}
	if !depth.passed {
		measure := treeMeasure{limit: p.loweredTreeLimit(), bodies: p.loweredHeights, seen: make(map[uintptr]int), at: body.Token}
		height := measure.height(reflect.ValueOf(body), 0)
		if !measure.passed {
			p.loweredHeights[body] = height
			return
		}
		p.returnsNestTooDeep(measure.at)
	}
	// The file is in error and nothing compiles it. A tool that still
	// reads the tree finds a body of no statements, never one that is
	// deeper than a pass can walk.
	body.Statements, body.DeferredFrom, body.DeferredAt = nil, 0, nil
	p.loweredHeights[body] = 1
}

// holdRunsTogether holds a file to the depth a lowered function may have
// where a line of operators stands over a function whose returns were
// lowered. Each is within its limit where it was counted, the operators as
// the parser read them and the returns as they were lowered, but the two
// are on one path of the tree, which neither count sees whole. Only a file
// whose longest line and deepest lowered body could pass that depth
// together is looked at: its tree is measured, and when it is deeper the
// file is reported once and every lowered body of it emptied, which leaves
// a tree that the line alone bounds.
func (p *Parser) holdRunsTogether(program *ast.Program) {
	tallest := 0
	for _, height := range p.loweredHeights {
		tallest = max(tallest, height)
	}
	if p.longestRun+tallest <= p.loweredTreeLimit() {
		return
	}
	measure := treeMeasure{limit: p.loweredTreeLimit() + treeLevels*p.maxDepth, bodies: p.loweredHeights, seen: make(map[uintptr]int)}
	measure.height(reflect.ValueOf(program), 0)
	if !measure.passed {
		return
	}
	p.returnsNestTooDeep(measure.at)
	for body := range p.loweredHeights {
		body.Statements, body.DeferredFrom, body.DeferredAt = nil, 0, nil
		p.loweredHeights[body] = 1
	}
}

// treeMeasure measures a syntax tree: the number of nodes on its longest
// path. It keeps its place in a list of its own, so the depth of the tree
// costs it no stack; it reads no deeper than its limit; and it visits a
// node once: the two places a record literal holds each field value in
// (ast.RecordLiteral) are one node.
type treeMeasure struct {
	limit  int
	bodies map[*ast.BlockStatement]int // the lowered bodies measured before
	seen   map[uintptr]int             // the nodes measured in this walk
	passed bool                        // a path is longer than limit
	at     token.Token                 // the place where it passes it
}

// measured is a node, or a list of nodes, whose children the measure is
// visiting.
type measured struct {
	value   reflect.Value   // a struct of the tree, a slice or a map
	keys    []reflect.Value // the keys of a map, in order
	pointer uintptr         // the pointer value was reached through, if any
	next    int             // the child to visit next
	depth   int             // the nodes above each child
	tallest int             // the height of the tallest child visited
	node    bool            // value is a node, and counts one
}

var (
	baseNodeType       = reflect.TypeOf(ast.BaseNode{})
	blockStatementType = reflect.TypeOf((*ast.BlockStatement)(nil))
	tokenType          = reflect.TypeOf(token.Token{})
)

// height returns the height of the tree under root, which stands depth
// nodes below the root of the measurement. It returns 0 for a tree that
// passes the limit: passed says so.
func (m *treeMeasure) height(root reflect.Value, depth int) int {
	var open []measured
	height, opened := m.enter(&open, root, depth)
	for opened && !m.passed {
		top := &open[len(open)-1]
		var child reflect.Value
		switch {
		case top.node && top.next < top.value.NumField():
			child = top.value.Field(top.next)
		case top.keys != nil && top.next < len(top.keys):
			child = top.value.MapIndex(top.keys[top.next])
		case !top.node && top.keys == nil && top.next < top.value.Len():
			child = top.value.Index(top.next)
		default:
			// Every child is measured: the height goes to what holds it.
			height = top.tallest
			if top.node {
				height++
			}
			// A node that holds next to nothing is measured again where
			// it is reached again: that is cheaper than remembering it.
			if top.pointer != 0 && height > 2 {
				m.seen[top.pointer] = height
			}
			open = open[:len(open)-1]
			if len(open) == 0 {
				return height
			}
			if holder := &open[len(open)-1]; height > holder.tallest {
				holder.tallest = height
			}
			continue
		}
		top.next++
		under := top.depth
		if height, opened := m.enter(&open, child, under); !opened {
			// enter may have moved the list: top is read again.
			if holder := &open[len(open)-1]; height > holder.tallest {
				holder.tallest = height
			}
		}
	}
	if m.passed {
		return 0
	}
	return height
}

// enter looks at one value of the tree, depth nodes down. A value with
// children to visit is put on the list and enter reports true; any other
// has the height enter returns: nothing for a token or an absent child,
// what was measured before for a node reached a second time or a lowered
// body.
func (m *treeMeasure) enter(open *[]measured, v reflect.Value, depth int) (height int, opened bool) {
	var pointer uintptr
	for v.Kind() == reflect.Interface || v.Kind() == reflect.Pointer {
		if v.IsNil() {
			return 0, false
		}
		if v.Kind() == reflect.Pointer {
			pointer = v.Pointer()
			height, known := m.seen[pointer]
			if !known && v.Type() == blockStatementType && v.CanInterface() {
				height, known = m.bodies[v.Interface().(*ast.BlockStatement)]
			}
			if known {
				if depth+height > m.limit {
					m.pass(v.Elem())
				}
				return height, false
			}
		}
		v = v.Elem()
	}
	switch v.Kind() {
	case reflect.Struct:
		node := v.Type()
		if node.PkgPath() != baseNodeType.PkgPath() || node == baseNodeType {
			return 0, false // a token, or the trivia of a node: neither holds one
		}
		if depth >= m.limit {
			m.pass(v)
			return 1, false
		}
		*open = append(*open, measured{value: v, pointer: pointer, depth: depth + 1, node: true})
		return 0, true
	case reflect.Slice:
		if v.Len() == 0 {
			return 0, false
		}
		*open = append(*open, measured{value: v, pointer: pointer, depth: depth})
		return 0, true
	case reflect.Map:
		if v.Len() == 0 {
			return 0, false
		}
		// In the order of the keys, so that the place a tree passes the
		// limit at is the same from run to run.
		keys := v.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return keys[i].String() < keys[j].String() })
		*open = append(*open, measured{value: v, keys: keys, pointer: pointer, depth: depth})
		return 0, true
	}
	return 0, false
}

// pass records the node that stands one level too deep. Its place is its
// own token when the source wrote it, and the place the measurement began
// at for a node the lowering made.
func (m *treeMeasure) pass(node reflect.Value) {
	m.passed = true
	if node.Kind() != reflect.Struct {
		return
	}
	for i := 0; i < node.NumField(); i++ {
		field := node.Field(i)
		if field.Type() == tokenType && field.CanInterface() {
			if tok := field.Interface().(token.Token); tok.Line > 0 {
				m.at = tok
			}
			return
		}
	}
}
