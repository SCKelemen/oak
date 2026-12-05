package compiler

import (
	"fmt"
	"reflect"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// An effect, read in order (docs/spec/112-protocols.md section 1; library
// request D102).
//
// The statements of an effect are ordinary Oak, and the projection runs
// them one after the other: a statement reads what the earlier ones
// stored. Two readers of a line wrote an expression of the effect again
// at another place, where it read something else:
//
//   - the bound of an index (lineGuard) is a term of the line's guard,
//     which is evaluated before the effect. `data.pos = data.pos + 1;
//     data.cells[data.pos] = v` was bounded by the `pos` before the step:
//     at the last cell name_legal admitted the step and name_next trapped
//     on the store. An index that an arm of the effect binds was another
//     binding's name there: undefined, or a global of the program.
//   - the model-checker module wrote every right-hand side and every
//     index over the record before the step, so for an effect that reads
//     its own stores it was the module of another machine, and TLC
//     decided of that one.
//
// So an effect is read here once, in order, and both take what they write
// from the reading: every index and every stored value as an expression
// over the record BEFORE the effect and the payload. A read of a path the
// effect stored is the stored expression; a read of `f[j]` after `f[i] =
// e` is `j == i ? e | f[j]`; a local of the effect is its value.
//
// Two things keep such an expression the one the statement evaluates:
//
//   - its type. A store gives its value the type of its place: a literal
//     takes it, and a value of a narrower type is widened to it. Where the
//     read stood there is no such place, so the value is written there as
//     the construction of the place's type (typed).
//   - when it is evaluated. A statement of the effect is evaluated under
//     the line's guard, so what it stored is too: the bound of an index
//     of the effect stands behind the guard (lineGuard).
//
// The reading is the one the program has: whether the language means the
// statements of an effect in order or at once is not decided, and nothing
// here decides it (the chapter says so).

// effectStore is one store of an effect: the path as written, with its
// indexes read in order, and the value read in order.
type effectStore struct {
	target *ast.IndexExpression
	value  ast.Expression
}

// effectRefusal is an index of an effect that a line cannot bound in its
// guard: where it stands, the index as the effect writes it, and why.
type effectRefusal struct {
	node    ast.Node
	index   string
	message string
}

// effectReading is what the statements of an effect leave.
type effectReading struct {
	// stores are the stores at the top of the effect, in order.
	stores []effectStore
	// indexes are the indexes into [N]T data paths that the effect uses,
	// inner before outer, in the order of the statements, each over the
	// record before the effect.
	indexes []dataIndex
	// other is the first statement that is neither a store nor a local:
	// one that the model-checker module does not translate.
	other ast.Statement
	// refusals are the indexes that no bound in the line's guard can say.
	refusals []effectRefusal
	// written is every index into an [N]T data path that the reader has
	// read, as the effect writes it and with N: each has its bound among
	// indexes or its refusal. A walk of the effect finds no other
	// (TestTheReaderOfAnEffectReadsItsEveryIndex).
	written map[string]bool
	// unreadable is a path that a right-hand side reads and whose value
	// the reading cannot write: one a branch of the effect may have
	// stored, or one stored as a whole and read in part.
	unreadable string
}

// effectPart is a store the reading has passed: the shape of its path
// (the path with its indexes left out, `data.cells[]`), its indexes and
// its value, all in order. unsaid marks a store whose value the reader
// cannot say: one in a branch or a loop, which the effect may not make,
// or one whose value holds what the reader cannot say.
type effectPart struct {
	shape   string
	indexes []ast.Expression
	value   ast.Expression
	unsaid  bool
}

// effectReader reads the statements of an effect in order.
//
// What it can say is an expression over the record before the effect and
// the payload: a path of the record with what the statements before it
// stored (parts), and a local of the effect with its value (locals).
//
// What it cannot say is a name of the effect that means something no
// such expression does (unsaid, each with why): a name an arm binds, a
// parameter of a function the effect declares, a local declared with no
// value or with a value the reader cannot say, a function the effect
// declares, a name the effect assigns where the reader cannot follow it
// (in a branch or a loop, or a name that is no local of the effect); a
// path that a statement in a branch or a loop may have stored, or one
// stored as a whole and read in part; and the record as a whole after a
// store into it. Whatever holds one
// of these is not said either: a local that is given it is unsaid, a
// store of it is a part with no value, and an index that holds it is
// refused. Every statement is walked for its indexes, so an index that
// reads the payload alone has its bound wherever it stands.
type effectReader struct {
	m   *protocolMachine
	s   *synth
	out *effectReading

	locals map[string]ast.Expression
	// localTypes are the types the effect declares its locals with, nil
	// for a local declared without one.
	localTypes map[string]ast.Expression
	parts      []effectPart
	unsaid     map[string]string
	// scopes are the scopes the reader stands in, the effect's own first:
	// a name ends with the scope that declared it. declaredIn is the
	// scope of each name the effect declares.
	scopes     []*effectScope
	declaredIn map[string]*effectScope
	// branch counts the arms, blocks and bodies the reader stands in: a
	// store there is one the effect may not make.
	branch int
	// after is what a statement does that the reader sees while it reads
	// an expression of it, and that holds from the next statement on.
	after []func()

	// index is the index of a data path the reader stands in, nil outside
	// one, and indexText is that index as the effect writes it.
	index     ast.Expression
	indexText string
	seen      map[string]bool
	// reads counts the reads the reader has written as something else:
	// what a statement before them stored, or the value of a local.
	reads int
	// cannot counts what the reader met outside an index and cannot say.
	cannot int
	// placed counts the values written where a read stood that have their
	// type from the place they were given at, and no construction that
	// says it (typed). placedAs is the last of them, and told is the count
	// at the last index that was refused for one.
	placed   int
	placedAs string
	told     int
}

// effectScope is a scope of the effect: what puts back the names it
// declared when it ends.
type effectScope struct {
	undo []func()
}

// What the reader says of a name or a path it cannot say, after "names
// k, which" or "reads data.pos, which".
const (
	effectArm       = "an arm of the effect binds"
	effectFunction  = "the effect declares"
	effectParameter = "a function declared in the effect takes as a parameter"
	effectNoValue   = "the effect declares with no value"
	effectNoSaying  = "the effect gives a value that the line's guard cannot say"
	effectBranch    = "the effect assigns in a branch or a loop"
	effectNoLocal   = "the effect assigns, and that is no local of the effect"
	effectForgotten = "a statement before it may assign in a way the line's guard cannot follow"
	effectStoredIn  = "a statement before it stores into"
	effectUnread    = "a statement before it stores in a way the line's guard cannot say (in a branch or a loop, or as a whole and in part)"
)

// readEffect reads the effect of a line in order.
func (m *protocolMachine) readEffect(s *synth, line *ast.ProtocolTransition) *effectReading {
	out := &effectReading{written: map[string]bool{}}
	if line == nil || line.Effects == nil {
		return out
	}
	r := &effectReader{m: m, s: s, out: out, locals: map[string]ast.Expression{}, localTypes: map[string]ast.Expression{}, unsaid: map[string]string{}, declaredIn: map[string]*effectScope{}, seen: map[string]bool{}}
	r.scopes = []*effectScope{{}}
	r.statements(line.Effects.Statements)
	return out
}

func (r *effectReader) notSayable(stmt ast.Statement) {
	if r.out.other == nil {
		r.out.other = stmt
	}
}

func (r *effectReader) statements(list []ast.Statement) {
	for _, stmt := range list {
		r.statement(stmt)
		for _, do := range r.after {
			do()
		}
		r.after = nil
	}
}

func (r *effectReader) statement(stmt ast.Statement) {
	switch n := stmt.(type) {
	case nil:
	case *ast.IndexAssignmentStatement:
		r.store(n)
	case *ast.VariableDeclaration:
		r.declaration(n)
	case *ast.AssignmentStatement:
		r.assignment(n)
	case *ast.FunctionStatement:
		// A function the effect declares: a store in its body is made
		// when the effect calls it, with the parameters' values.
		r.notSayable(stmt)
		if n.Name != nil {
			r.bind(n.Name.Value, effectFunction)
		}
		r.inBranch(func() {
			for _, name := range parameterNames(n) {
				r.bind(name, effectParameter)
			}
			if block, isBlock := n.Body.(*ast.BlockExpression); isBlock && block.Block != nil {
				r.statements(block.Block.Statements)
			} else {
				r.rewrite(n.Body)
			}
		})
	case *ast.ExpressionStatement:
		r.notSayable(stmt)
		r.does(n.Expression)
	case *ast.BlockStatement:
		r.notSayable(stmt)
		r.inBranch(func() { r.statements(n.Statements) })
	case *ast.UnsafeBlock:
		r.notSayable(stmt)
		if n.Body != nil {
			r.inBranch(func() { r.statements(n.Body.Statements) })
		}
	case *ast.IfStatement:
		r.notSayable(stmt)
		r.rewrite(n.Condition)
		if n.Consequence != nil {
			r.inBranch(func() { r.statements(n.Consequence.Statements) })
		}
		if n.Alternative != nil {
			r.inBranch(func() { r.statements([]ast.Statement{n.Alternative}) })
		}
	case *ast.WhileStatement:
		// A loop runs its body again: what the body stores and assigns
		// is stored and assigned before the body's own reads, and before
		// the condition's.
		r.notSayable(stmt)
		r.forget()
		r.rewrite(n.Condition)
		if n.Body != nil {
			r.inBranch(func() { r.statements(n.Body.Statements) })
		}
	case *ast.DeferStatement:
		r.notSayable(stmt)
		r.forget()
		r.inBranch(func() { r.statements([]ast.Statement{n.Body}) })
	default:
		// A statement the reader has no reading of: it is walked for its
		// indexes, and what it leaves is not said.
		r.notSayable(stmt)
		r.forget()
		if copied, isStatement := cloneSyntax(reflect.ValueOf(stmt)).Interface().(ast.Statement); isStatement {
			r.fields(reflect.ValueOf(copied))
		}
	}
}

// store reads a store through a path.
func (r *effectReader) store(n *ast.IndexAssignmentStatement) {
	if n.Target == nil {
		r.notSayable(n)
		return
	}
	target, _ := cloneExpression(n.Target).(*ast.IndexExpression)
	shape, isPath := r.shape(target)
	if !isPath {
		// A store through something else than a path of the record: into
		// a local of the effect, or through a name the reader has no
		// reading of. Its indexes and its value are read, and what it
		// stores into is not said from here on.
		r.notSayable(n)
		root := rootName(target)
		r.visit(target)
		r.rewrite(n.Value)
		if root == "data" {
			r.forget()
		} else if root != "" {
			r.lose(root, effectStoredIn)
		}
		return
	}
	cannot := r.cannot
	indexes := r.pathIndexes(target)
	value := r.rewrite(n.Value)
	if r.branch == 0 {
		r.out.stores = append(r.out.stores, effectStore{target: target, value: value})
	}
	r.parts = append(r.parts, effectPart{shape: shape, indexes: indexes, value: value, unsaid: r.branch > 0 || r.cannot > cannot})
}

// declaration reads a local of the effect.
func (r *effectReader) declaration(n *ast.VariableDeclaration) {
	if r.branch > 0 || n.Value == nil {
		r.notSayable(n)
	}
	cannot := r.cannot
	var value ast.Expression
	if n.Value != nil {
		value = r.rewrite(n.Value)
	}
	name := nameOf(n.Name)
	switch {
	case name == "":
	case n.Value == nil:
		r.bind(name, effectNoValue)
		r.localTypes[name] = n.Type
	case r.cannot > cannot:
		r.bind(name, effectNoSaying)
		r.localTypes[name] = n.Type
	default:
		r.bind(name, "")
		r.locals[name], r.localTypes[name] = value, n.Type
	}
}

// assignment reads an assignment to a name. A local of the effect that
// is assigned in the scope that declared it, with a value the reader can
// say, has that value from here on. Any other assignment leaves a name
// the reader cannot say: one in a branch or a loop may not be made, and a
// name that is no local of the effect is read by the guard before the
// effect assigns it.
func (r *effectReader) assignment(n *ast.AssignmentStatement) {
	cannot := r.cannot
	value := r.rewrite(n.Value)
	name := nameOf(n.Name)
	scope, declared := r.declaredIn[name]
	switch {
	case name == "":
	case name == "data":
		r.notSayable(n)
		r.forget()
	case declared && scope == r.scopes[len(r.scopes)-1] && r.cannot == cannot:
		if r.branch > 0 {
			r.notSayable(n)
		}
		delete(r.unsaid, name)
		r.locals[name] = value
	case declared && r.cannot > cannot && scope == r.scopes[len(r.scopes)-1]:
		r.notSayable(n)
		r.lose(name, effectNoSaying)
	case declared:
		r.notSayable(n)
		r.lose(name, effectBranch)
	default:
		r.notSayable(n)
		r.lose(name, effectNoLocal)
	}
}

// does reads an expression that stands as a statement: a conditional or
// a match whose arms hold statements, a block, a call.
func (r *effectReader) does(e ast.Expression) {
	switch n := e.(type) {
	case nil:
	case *ast.BlockExpression:
		if n.Block != nil {
			r.inBranch(func() { r.statements(n.Block.Statements) })
		}
	case *ast.MatchExpression:
		r.rewrite(n.Scrutinee)
		for _, arm := range n.Arms {
			if arm == nil {
				continue
			}
			r.inBranch(func() {
				for _, name := range patternNames(arm.Pattern) {
					r.bind(name, effectArm)
				}
				r.does(arm.Body)
			})
		}
	default:
		// A call, or another expression that stands for what it does. The
		// record and the locals are values: a call changes one only
		// through a reference to it, which the reader sees where it is
		// taken (visit).
		r.rewrite(e)
	}
}

// inBranch reads what f reads as a branch of the effect, in a scope of
// its own.
func (r *effectReader) inBranch(f func()) {
	r.branch++
	scope := &effectScope{}
	r.scopes = append(r.scopes, scope)
	f()
	for i := len(scope.undo) - 1; i >= 0; i-- {
		scope.undo[i]()
	}
	r.scopes = r.scopes[:len(r.scopes)-1]
	r.branch--
}

// bind declares a name in the scope the reader stands in: one the reader
// cannot say, with why, or, with no why, one whose value the caller gives.
// The name is what it was before when the scope ends.
func (r *effectReader) bind(name, why string) {
	scope := r.scopes[len(r.scopes)-1]
	value, wasLocal := r.locals[name]
	typ, hadType := r.localTypes[name]
	said, wasUnsaid := r.unsaid[name]
	in, wasDeclared := r.declaredIn[name]
	if len(r.scopes) > 1 {
		scope.undo = append(scope.undo, func() {
			delete(r.locals, name)
			delete(r.localTypes, name)
			delete(r.unsaid, name)
			delete(r.declaredIn, name)
			if wasLocal {
				r.locals[name] = value
			}
			if hadType {
				r.localTypes[name] = typ
			}
			if wasUnsaid {
				r.unsaid[name] = said
			}
			if wasDeclared {
				r.declaredIn[name] = in
			}
		})
	}
	delete(r.locals, name)
	delete(r.unsaid, name)
	r.declaredIn[name] = scope
	if why != "" {
		r.unsaid[name] = why
	}
}

// lose says that the reader cannot say a name from here on.
func (r *effectReader) lose(name, why string) {
	delete(r.locals, name)
	r.unsaid[name] = why
}

// forget says that the reader cannot say, from here on, any path of the
// record or any local it could say: a statement stores and assigns in a
// way the reader does not follow.
func (r *effectReader) forget() {
	r.parts = append(r.parts, effectPart{shape: "data", unsaid: true})
	for name := range r.locals {
		r.lose(name, effectForgotten)
	}
}

// cannotSay records something the reader cannot say where it stands: an
// index that holds it is refused, and outside an index what holds it is
// not said.
func (r *effectReader) cannotSay(format string, args ...interface{}) {
	if r.index != nil {
		r.refuse(format, args...)
		return
	}
	r.cannot++
}

func nameOf(id *ast.Identifier) string {
	if id == nil {
		return ""
	}
	return id.Value
}

// rootName is the name a path starts at.
func rootName(e ast.Expression) string {
	for {
		switch n := e.(type) {
		case *ast.IndexExpression:
			e = n.Left
		case *ast.Identifier:
			return n.Value
		default:
			return ""
		}
	}
}

func parameterNames(fn *ast.FunctionStatement) []string {
	var names []string
	for _, param := range fn.Parameters {
		if param != nil && param.Name != nil {
			names = append(names, param.Name.Value)
		}
	}
	return names
}

// patternNames are the names a pattern binds.
func patternNames(pattern ast.Pattern) []string {
	switch p := pattern.(type) {
	case *ast.BindingPattern:
		if p.Name != nil && p.Name.Value != "_" {
			return []string{p.Name.Value}
		}
	case *ast.VariantPattern:
		return patternNames(p.Payload)
	}
	return nil
}

// rewrite returns e as an expression over the record before the effect.
func (r *effectReader) rewrite(e ast.Expression) ast.Expression {
	if e == nil {
		return nil
	}
	return r.visit(cloneExpression(e))
}

// visit rewrites a copy in place and returns what stands for it.
func (r *effectReader) visit(e ast.Expression) ast.Expression {
	switch n := e.(type) {
	case nil:
		return nil
	case *ast.Identifier:
		if why, isUnsaid := r.unsaid[n.Value]; isUnsaid {
			r.cannotSay("names %s, which %s", n.Value, why)
			return n
		}
		if _, hidden := r.declaredIn["data"]; n.Value == "data" && !hidden && len(r.parts) > 0 {
			// The record as a whole, after a store into it: the guard has
			// the record before the effect.
			r.cannotSay("reads the record whole, which a statement before it stores into")
			return n
		}
		if value, isLocal := r.locals[n.Value]; isLocal {
			r.reads++
			return r.typed(cloneExpression(value), r.localTypes[n.Value], n.Value)
		}
		return n
	case *ast.IndexExpression:
		if shape, isPath := r.shape(n); isPath {
			return r.read(n, shape, r.pathIndexes(n))
		}
		n.Left = r.visit(n.Left)
		if !n.Dot {
			n.Index = r.visit(n.Index)
		}
		return n
	case *ast.InvocationExpression:
		if callee, named := n.Function.(*ast.Identifier); named {
			// A name the effect declares is no name of the guard: a
			// function of the effect, a local that holds one, an arm's
			// binder.
			if why, isUnsaid := r.unsaid[callee.Value]; isUnsaid {
				r.cannotSay("calls %s, which %s", callee.Value, why)
			} else if _, own := r.declaredIn[callee.Value]; own {
				r.cannotSay("calls %s, which is a local of the effect", callee.Value)
			}
		} else {
			n.Function = r.visit(n.Function)
		}
		for i := range n.Arguments {
			n.Arguments[i] = r.visit(n.Arguments[i])
		}
		return n
	case *ast.PrefixExpression:
		if n.Operator == "&" {
			// A reference to a place: what is done through it is not
			// said. The place is the record's or a local's from the next
			// statement on.
			switch root := rootName(n.Right); {
			case root == "data":
				r.after = append(r.after, r.forget)
			case root != "":
				r.after = append(r.after, func() { r.lose(root, effectForgotten) })
			}
		}
		n.Right = r.visit(n.Right)
		return n
	case *ast.MatchExpression:
		n.Scrutinee = r.visit(n.Scrutinee)
		for _, arm := range n.Arms {
			if arm == nil {
				continue
			}
			scope := &effectScope{}
			r.scopes = append(r.scopes, scope)
			for _, name := range patternNames(arm.Pattern) {
				r.bind(name, effectArm)
			}
			arm.Body = r.visit(arm.Body)
			for i := len(scope.undo) - 1; i >= 0; i-- {
				scope.undo[i]()
			}
			r.scopes = r.scopes[:len(r.scopes)-1]
		}
		return n
	}
	r.fields(reflect.ValueOf(e))
	return e
}

// fields visits the expressions a node holds, for the nodes visit has no
// case of. A statement that an expression holds (in a block that is an
// arm) and that stores or assigns is done when the expression is
// evaluated: what holds it is not said, and neither is the record or a
// local from the next statement on.
func (r *effectReader) fields(v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.CanInterface() {
			// The target of a store stands where no other expression can
			// be put: a path of the record there is read for its indexes,
			// which have their bounds.
			if target, isIndex := v.Interface().(*ast.IndexExpression); isIndex {
				if _, isPath := r.shape(target); isPath {
					r.pathIndexes(target)
					return
				}
			}
		}
		r.fields(v.Elem())
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		if v.Type() == expressionType && v.CanSet() {
			v.Set(reflect.ValueOf(r.visit(v.Interface().(ast.Expression))))
			return
		}
		if v.CanInterface() {
			r.held(v.Interface())
		}
		r.fields(v.Elem())
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			if v.Field(i).CanSet() {
				r.fields(v.Field(i))
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			r.fields(v.Index(i))
		}
	}
}

// held reads a statement that an expression holds, in a block that is an
// arm or a value. One that stores or assigns is done when the expression
// is evaluated, and the guard cannot follow it: what holds it is not
// said, and neither, from the next statement on, is what it stores into
// or assigns.
func (r *effectReader) held(node interface{}) {
	const cannot = "holds a statement that stores or assigns, which the line's guard cannot follow"
	switch n := node.(type) {
	case *ast.IndexAssignmentStatement:
		r.cannotSay(cannot)
		if n.Target == nil {
			return
		}
		if shape, isPath := r.shape(n.Target); isPath {
			r.after = append(r.after, func() { r.parts = append(r.parts, effectPart{shape: shape, unsaid: true}) })
		} else if root := rootName(n.Target); root == "data" {
			r.after = append(r.after, r.forget)
		} else if root != "" {
			r.after = append(r.after, func() { r.lose(root, effectStoredIn) })
		}
	case *ast.AssignmentStatement:
		r.cannotSay(cannot)
		if name := nameOf(n.Name); name == "data" {
			r.after = append(r.after, r.forget)
		} else if name != "" {
			r.after = append(r.after, func() { r.lose(name, effectBranch) })
		}
	case *ast.WhileStatement, *ast.FunctionStatement, *ast.ReturnStatement, *ast.BreakStatement, *ast.DeferStatement, *ast.UnsafeBlock:
		r.cannotSay(cannot)
		r.after = append(r.after, r.forget)
	}
}

// shape returns the shape of a data path: the path with its indexes left
// out. A path under a binder of the effect that is spelled `data` is the
// binder's.
func (r *effectReader) shape(e *ast.IndexExpression) (string, bool) {
	if _, hidden := r.declaredIn["data"]; hidden {
		return "", false
	}
	var parts []string
	var at ast.Expression = e
	for {
		switch n := at.(type) {
		case *ast.IndexExpression:
			if n.Dot {
				field, isField := n.Index.(*ast.Identifier)
				if !isField {
					return "", false
				}
				parts = append(parts, "."+field.Value)
			} else {
				parts = append(parts, "[]")
			}
			at = n.Left
			continue
		case *ast.Identifier:
			if n.Value != "data" || len(parts) == 0 || parts[len(parts)-1] == "[]" {
				return "", false
			}
			shape := "data"
			for i := len(parts) - 1; i >= 0; i-- {
				shape += parts[i]
			}
			return shape, true
		}
		return "", false
	}
}

// pathIndexes rewrites the indexes of a data path in place, the innermost
// first, records the bound of each that indexes an array of the record,
// and returns them in the order of the path.
func (r *effectReader) pathIndexes(path *ast.IndexExpression) []ast.Expression {
	var chain []*ast.IndexExpression
	for at := path; at != nil; {
		chain = append(chain, at)
		next, _ := at.Left.(*ast.IndexExpression)
		at = next
	}
	var indexes []ast.Expression
	for i := len(chain) - 1; i >= 0; i-- {
		n := chain[i]
		if n.Dot {
			continue
		}
		outer, outerText := r.index, r.indexText
		r.index, r.indexText = n.Index, n.Index.String()
		reads, placed := r.reads, r.placed
		n.Index = r.visit(n.Index)
		if placed < r.told {
			// An index inside this one was refused for it already.
			placed = r.told
		}
		// An index that is a constant is bounded where the declaration is
		// read, and written nowhere else: its type is no one's question.
		if _, constant := literalIndex(n.Index); r.placed > placed && !constant {
			r.refuse("reads %s", r.placedAs)
			r.told = r.placed
		}
		use := dataIndex{index: n.Index, inOrder: r.reads > reads, written: r.index, writtenAs: r.indexText}
		r.index, r.indexText = outer, outerText
		indexes = append(indexes, n.Index)
		if length, _, isArray := arrayShape(r.m.dataPathType(n.Left)); isArray {
			use.length = length
			r.out.written[fmt.Sprintf("%s<%d", use.writtenAs, length)] = true
			key := fmt.Sprintf("%s<%d", n.Index.String(), length)
			if !r.seen[key] {
				r.seen[key] = true
				r.out.indexes = append(r.out.indexes, use)
			}
		}
	}
	return indexes
}

// read is a data path as the statements before it leave it. The stores
// are passed in order. One the reader cannot say, a store over the path
// or under it, and a statement after which no path is said (forget)
// leave the path unsaid; a later store of the path itself, with a value
// the reader can say, is its value again.
func (r *effectReader) read(path *ast.IndexExpression, shape string, indexes []ast.Expression) ast.Expression {
	var result ast.Expression = path
	unsaid := false
	for _, part := range r.parts {
		switch {
		case part.shape == shape:
			if part.unsaid {
				unsaid = true
				continue
			}
			conditions, never := r.sameIndexes(indexes, part.indexes)
			switch {
			case never:
				// Another element, by two constants.
			case len(conditions) == 0:
				// The path itself: its value from here on.
				r.reads++
				result, unsaid = r.typed(cloneExpression(part.value), r.m.dataPathType(path), shape), false
			default:
				r.reads++
				result = r.s.cond(r.s.and(conditions...), r.typed(cloneExpression(part.value), r.m.dataPathType(path), shape), result)
			}
		case under(shape, part.shape) || under(part.shape, shape):
			// A store of the whole that the path reads a part of, a store
			// into what the path reads whole, or a statement after which
			// no path is said.
			unsaid = true
		}
	}
	if unsaid {
		r.cannotRead(shape)
		return path
	}
	return result
}

// sameIndexes is what makes the indexes of a read those of a store: the
// comparisons that are not settled by two constants or one spelling.
// never reports two constants that differ.
func (r *effectReader) sameIndexes(read, stored []ast.Expression) (conditions []ast.Expression, never bool) {
	for i := range stored {
		if i >= len(read) {
			break
		}
		a, aLiteral := literalIndex(read[i])
		b, bLiteral := literalIndex(stored[i])
		switch {
		case aLiteral && bLiteral && a == b, read[i].String() == stored[i].String():
			continue
		case aLiteral && bLiteral:
			return nil, true
		}
		conditions = append(conditions, r.s.eq(cloneExpression(read[i]), cloneExpression(stored[i])))
	}
	return conditions, false
}

// refuse refuses the index the reader stands in.
func (r *effectReader) refuse(format string, args ...interface{}) {
	r.out.refusals = append(r.out.refusals, effectRefusal{node: r.index, index: r.indexText, message: fmt.Sprintf(format, args...)})
}

// typed is a value written where a read of a place of type typ stood: a
// path of the record, or a local of the effect (typ is nil for a local
// declared without a type). The value was given to the place, and the
// place gave it its type: a literal took the place's, and a value of a
// narrower type was widened to it. Where the read stood nothing does
// that, so:
//
//   - for a builtin type with a construction that every lane lowers, the
//     value is written as the construction, `u32(v)`: the builtin's,
//     whatever the program declares under the name (docs/spec/20-types.md
//     section 11.0c);
//   - a Bool and a string are written as they are, since a place of
//     either is given no other type;
//   - any other value is written as it is where it says its type itself,
//     and is counted where it does not (placed), with what it stands for:
//     an index cannot read it (pathIndexes).
func (r *effectReader) typed(value, typ ast.Expression, what string) ast.Expression {
	if name, named := typ.(*ast.Identifier); named && typechecker.BuiltinType(name.Value) {
		_, unlowered := typechecker.BuiltinWithoutLowering(name.Value)
		switch {
		case typechecker.ConstructorTypeName(name.Value) && !unlowered:
			return r.s.conv(name.Value, value)
		case name.Value == "Bool" || name.Value == "string":
			return value
		case r.isOfType(value, name.Value):
			return value
		}
	} else if saysItsType(value) {
		return value
	}
	r.placed++
	r.placedAs = fmt.Sprintf("%s, and the value a statement before it gives it (%s) has its type from where it is given", what, value.String())
	return value
}

// isOfType reports a value that is of the builtin type name by what it
// reads: a path of the record declared with the type, or arithmetic over
// one.
func (r *effectReader) isOfType(e ast.Expression, name string) bool {
	switch n := e.(type) {
	case *ast.IndexExpression:
		typ, named := r.m.dataPathType(n).(*ast.Identifier)
		return named && typ.Value == name
	case *ast.PrefixExpression:
		return n.Operator == "-" && r.isOfType(n.Right, name)
	case *ast.InfixExpression:
		switch n.Operator {
		case "+", "-", "*", "/", "%":
			return r.isOfType(n.Left, name) || r.isOfType(n.Right, name)
		}
	}
	return false
}

// saysItsType reports a value whose type is its own wherever it stands: a
// name, a path, a call, a comparison, arithmetic over one of them. The
// type of a literal is given by its place, and so is that of a
// conditional or a block over literals.
func saysItsType(e ast.Expression) bool {
	switch n := e.(type) {
	case *ast.Identifier, *ast.IndexExpression, *ast.InvocationExpression:
		return true
	case *ast.PrefixExpression:
		return n.Operator == "!" || saysItsType(n.Right)
	case *ast.InfixExpression:
		switch n.Operator {
		case "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return true
		}
		return saysItsType(n.Left) || saysItsType(n.Right)
	}
	return false
}

// cannotRead says that the reader cannot say a path where it stands: one
// a statement in a branch or a loop may have stored, or one stored as a
// whole and read in part.
func (r *effectReader) cannotRead(shape string) {
	if r.index == nil && r.out.unreadable == "" {
		r.out.unreadable = shape
	}
	r.cannotSay("reads %s, which %s", shape, effectUnread)
}

// under reports that shape is a path below prefix.
func under(shape, prefix string) bool {
	return len(shape) > len(prefix) && strings.HasPrefix(shape, prefix) && (shape[len(prefix)] == '.' || shape[len(prefix)] == '[')
}

// adopt gives an expression that another builder wrote the tokens of this
// one: every token the other minted is minted anew here, in the order the
// expression is walked, and an identifier that names a declaration stays
// one (name). The other builder is one whose text is not all used, and
// what is left out mints nothing here. A copy of a node the other wrote
// that stands twice in the text takes tokens of its own each time, so no
// two nodes of a function share one (synth).
func (s *synth) adopt(from *synth, e ast.Expression) ast.Expression {
	tokenType := reflect.TypeOf(token.Token{})
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Struct:
			if v.Type() == tokenType {
				if !v.CanSet() {
					return
				}
				if tok := v.Interface().(token.Token); tok.Synthetic && tok.SemanticContext == from.context {
					minted := s.tok(tok.TokenKind, tok.Literal)
					if from.declared[tok.ByteStart] {
						if s.declared == nil {
							s.declared = map[int]bool{}
						}
						s.declared[minted.ByteStart] = true
					}
					v.Set(reflect.ValueOf(minted))
				}
				return
			}
			for i := 0; i < v.NumField(); i++ {
				walk(v.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(&e))
	return e
}
