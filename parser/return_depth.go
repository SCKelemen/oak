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
// thousand conditionals deep when the lowering is done. The parser counted
// none of that: the statements were siblings when it read them. Two things
// hold the lowered tree to the bound the parser gives every other one
// (limits.go):
//
//   - while a body is lowered, the nodes that stand between the body and
//     the continuation being built are counted (loweringDepth), so the
//     lowering's own recursion is bounded whatever the body holds, and a
//     body of nothing but guard clauses is refused at the first that
//     stands too deep;
//   - when a body is lowered, its tree is measured (holdLoweredDepth). A
//     body over the bound is reported once, OAK-P1008, and emptied, so no
//     pass ever walks it.
//
// Function literals are lowered innermost first, and the height of each is
// kept, so a body is measured once however many bodies stand around it.

// loweringDepth is what the lowering of one function body counts, shared
// with the lowerings it starts for the bodies of its quantifiers.
type loweringDepth struct {
	open   int  // nodes between the body and the continuation being built
	limit  int  // the most there may be: the deepest tree the body may be
	passed bool // the limit was passed, and reported
}

// descend steps levels nodes down the tree on the way to a continuation: a
// block, a statement, a conditional, one of its arms. It reports false
// when that is deeper than the body may be, or once was: the lowering then
// builds nothing further, and the body is emptied when it returns. at is
// the place of the node.
func (lr *returnLowering) descend(at token.Token, levels int) bool {
	depth := lr.depth
	if depth.passed {
		return false
	}
	if depth.open+levels > depth.limit {
		depth.passed = true
		lr.p.returnsNestTooDeep(at)
		return false
	}
	depth.open += levels
	return true
}

// ascend steps back up the levels descend went down.
func (lr *returnLowering) ascend(levels int) { lr.depth.open -= levels }

// loweredDepthLimit is the deepest tree a function body may be once its
// returns are lowered, for a function that stands depth levels of nesting
// into its file: what the rest of the file's bound leaves it.
func (p *Parser) loweredDepthLimit(depth int) int {
	return treeLevels * (p.maxDepth - depth)
}

// returnsNestTooDeep reports a function whose lowered returns pass the
// nesting limit, at the place that is one level too deep, and stops the
// parser.
func (p *Parser) returnsNestTooDeep(at token.Token) {
	p.addCodedErrorAtToken(&at, CodeNestingLimit, fmt.Sprintf("the early returns of this function nest what follows them deeper than %d levels here, the limit of the parser, which reads no further: a return puts the statements after it into the branch that did not return (docs/spec/10-syntax.md sections 2e and 15)", p.maxDepth))
	p.stop()
}

// holdLoweredDepth measures the body the lowering rebuilt and empties it
// when it is deeper than its file allows.
func (p *Parser) holdLoweredDepth(pending pendingReturnBody, depth *loweringDepth) {
	body := pending.body
	if p.loweredHeights == nil {
		p.loweredHeights = make(map[*ast.BlockStatement]int)
	}
	if !depth.passed {
		measure := treeMeasure{limit: depth.limit, bodies: p.loweredHeights, seen: make(map[uintptr]int), at: body.Token}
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

// treeMeasure measures a syntax tree: the number of nodes on its longest
// path. It descends no further than its limit, so measuring is itself
// bounded, and it visits a node once: the two places a record literal
// holds each field value in (ast.RecordLiteral) are one node.
type treeMeasure struct {
	limit  int
	bodies map[*ast.BlockStatement]int // the lowered bodies measured before
	seen   map[uintptr]int             // the nodes measured in this walk
	passed bool                        // a path is longer than limit
	at     token.Token                 // the place where it passes it
}

var (
	baseNodeType       = reflect.TypeOf(ast.BaseNode{})
	blockStatementType = reflect.TypeOf((*ast.BlockStatement)(nil))
	tokenType          = reflect.TypeOf(token.Token{})
)

// height returns the height of the tree under v, whose root stands depth
// nodes below the root of the measurement.
func (m *treeMeasure) height(v reflect.Value, depth int) int {
	if m.passed {
		return 0
	}
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			return m.height(v.Elem(), depth)
		}
	case reflect.Pointer:
		if v.IsNil() {
			return 0
		}
		key := v.Pointer()
		height, known := m.seen[key]
		if !known && v.Type() == blockStatementType && v.CanInterface() {
			height, known = m.bodies[v.Interface().(*ast.BlockStatement)]
		}
		if known {
			if depth+height > m.limit {
				m.pass(v.Elem())
			}
			return height
		}
		height = m.height(v.Elem(), depth)
		if !m.passed {
			m.seen[key] = height
		}
		return height
	case reflect.Struct:
		node := v.Type()
		if node.PkgPath() != baseNodeType.PkgPath() || node == baseNodeType {
			return 0 // a token, or the trivia of a node: neither holds one
		}
		if depth >= m.limit {
			m.pass(v)
			return 1
		}
		deepest := 0
		for i := 0; i < v.NumField(); i++ {
			if height := m.height(v.Field(i), depth+1); height > deepest {
				deepest = height
			}
		}
		return deepest + 1
	case reflect.Slice:
		deepest := 0
		for i := 0; i < v.Len(); i++ {
			if height := m.height(v.Index(i), depth); height > deepest {
				deepest = height
			}
		}
		return deepest
	case reflect.Map:
		// In the order of the keys, so that the place a tree passes the
		// limit at is the same from run to run.
		keys := v.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return keys[i].String() < keys[j].String() })
		deepest := 0
		for _, key := range keys {
			if height := m.height(v.MapIndex(key), depth); height > deepest {
				deepest = height
			}
		}
		return deepest
	}
	return 0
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
