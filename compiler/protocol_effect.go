package compiler

import (
	"fmt"
	"reflect"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// An effect, read in order (docs/spec/112-protocols.md section 1; library
// request D102).
//
// The statements of an effect are ordinary Oak, and the projection runs
// them one after the other: a statement reads what the earlier ones
// stored. Two readers of a line wrote an expression of the effect again
// at another place, where it read something else:
//
//   - the bound of an index (lineGuard) stands in front of the line's
//     guard, which is evaluated before the effect. `data.pos = data.pos +
//     1; data.cells[data.pos] = v` was bounded by the `pos` before the
//     step: at the last cell name_legal admitted the step and name_next
//     trapped on the store. An index that an arm of the effect binds was
//     another binding's name there: undefined, or a global of the program.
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
// The reading is the one the program has: whether the language means the
// statements of an effect in order or at once is not decided, and nothing
// here decides it (the chapter says so).

// effectStore is one store of an effect: the path as written, with its
// indexes read in order, and the value read in order.
type effectStore struct {
	target *ast.IndexExpression
	value  ast.Expression
}

// effectRefusal is something of an effect that a line cannot say in front
// of its guard.
type effectRefusal struct {
	node    ast.Node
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
	// refusals are the indexes that no bound in front of the guard can
	// say.
	refusals []effectRefusal
	// unreadable is a path that a right-hand side reads and whose value
	// the reading cannot write: one a branch of the effect may have
	// stored, or one stored as a whole and read in part.
	unreadable string
}

// effectPart is a store the reading has passed: the shape of its path
// (the path with its indexes left out, `data.cells[]`), its indexes and
// its value, all in order.
type effectPart struct {
	shape       string
	indexes     []ast.Expression
	value       ast.Expression
	conditional bool
}

type effectReader struct {
	m      *protocolMachine
	s      *synth
	out    *effectReading
	locals map[string]ast.Expression
	parts  []effectPart
	// bound are the names that an arm or a function of the effect binds
	// where the reader stands, with what binds each.
	bound map[string]string
	// functions are the functions the effect declares.
	functions map[string]bool
	// branch counts the arms and bodies the reader stands in: a store
	// there is one the effect may not make.
	branch int
	// index is the index of a data path the reader stands in, nil outside
	// one.
	index ast.Expression
	seen  map[string]bool
}

// readEffect reads the effect of a line in order.
func (m *protocolMachine) readEffect(s *synth, line *ast.ProtocolTransition) *effectReading {
	out := &effectReading{}
	if line == nil || line.Effects == nil {
		return out
	}
	r := &effectReader{m: m, s: s, out: out, locals: map[string]ast.Expression{}, bound: map[string]string{}, functions: map[string]bool{}, seen: map[string]bool{}}
	for _, stmt := range line.Effects.Statements {
		r.statement(stmt)
	}
	return out
}

func (r *effectReader) notSayable(stmt ast.Statement) {
	if r.out.other == nil {
		r.out.other = stmt
	}
}

func (r *effectReader) statement(stmt ast.Statement) {
	switch n := stmt.(type) {
	case nil:
	case *ast.IndexAssignmentStatement:
		if n.Target == nil {
			r.notSayable(stmt)
			return
		}
		target, _ := cloneExpression(n.Target).(*ast.IndexExpression)
		shape, isPath := r.shape(target)
		var indexes []ast.Expression
		if isPath {
			indexes = r.pathIndexes(target)
		}
		value := r.rewrite(n.Value)
		if !isPath {
			r.notSayable(stmt)
			return
		}
		if r.branch == 0 {
			r.out.stores = append(r.out.stores, effectStore{target: target, value: value})
		}
		r.parts = append(r.parts, effectPart{shape: shape, indexes: indexes, value: value, conditional: r.branch > 0})
	case *ast.VariableDeclaration:
		if n.Name == nil || n.Value == nil || r.branch > 0 {
			r.notSayable(stmt)
			if n.Value != nil {
				r.rewrite(n.Value)
			}
			return
		}
		r.locals[n.Name.Value] = r.rewrite(n.Value)
	case *ast.AssignmentStatement:
		if _, isLocal := r.locals[nameOf(n.Name)]; !isLocal || r.branch > 0 {
			r.notSayable(stmt)
			r.rewrite(n.Value)
			return
		}
		r.locals[n.Name.Value] = r.rewrite(n.Value)
	case *ast.FunctionStatement:
		// A function the effect declares: a store in its body is made
		// when the effect calls it, with the parameters' values.
		r.notSayable(stmt)
		if n.Name != nil {
			r.functions[n.Name.Value] = true
		}
		restore := r.bind("a parameter of a function declared in the effect", parameterNames(n)...)
		r.branch++
		r.body(n.Body)
		r.branch--
		restore()
	case *ast.ExpressionStatement:
		r.notSayable(stmt)
		r.body(n.Expression)
	case *ast.BlockStatement:
		r.notSayable(stmt)
		r.branch++
		for _, inner := range n.Statements {
			r.statement(inner)
		}
		r.branch--
	default:
		r.notSayable(stmt)
	}
}

// body reads an expression that stands as a statement: a conditional or a
// match whose arms hold statements, a block, a call.
func (r *effectReader) body(e ast.Expression) {
	switch n := e.(type) {
	case nil:
	case *ast.BlockExpression:
		if n.Block != nil {
			r.branch++
			for _, inner := range n.Block.Statements {
				r.statement(inner)
			}
			r.branch--
		}
	case *ast.MatchExpression:
		r.rewrite(n.Scrutinee)
		for _, arm := range n.Arms {
			if arm == nil {
				continue
			}
			restore := r.bind("an arm of the effect", patternNames(arm.Pattern)...)
			r.branch++
			r.body(arm.Body)
			r.branch--
			restore()
		}
	default:
		r.rewrite(e)
	}
}

// bind says that the names are bound by kind where the reader goes next,
// and returns what puts the reader back.
func (r *effectReader) bind(kind string, names ...string) func() {
	type was struct {
		kind  string
		bound bool
	}
	before := map[string]was{}
	for _, name := range names {
		k, bound := r.bound[name]
		before[name] = was{k, bound}
		r.bound[name] = kind
	}
	return func() {
		for name, w := range before {
			if w.bound {
				r.bound[name] = w.kind
			} else {
				delete(r.bound, name)
			}
		}
	}
}

func nameOf(id *ast.Identifier) string {
	if id == nil {
		return ""
	}
	return id.Value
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
		if kind, isBound := r.bound[n.Value]; isBound {
			if r.index != nil {
				r.refuse(r.index, "names %s, which %s binds", n.Value, kind)
			}
			return n
		}
		if value, isLocal := r.locals[n.Value]; isLocal {
			return cloneExpression(value)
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
			if r.functions[callee.Value] && r.index != nil {
				r.refuse(r.index, "calls %s, which the effect declares", callee.Value)
			}
		} else {
			n.Function = r.visit(n.Function)
		}
		for i := range n.Arguments {
			n.Arguments[i] = r.visit(n.Arguments[i])
		}
		return n
	case *ast.MatchExpression:
		n.Scrutinee = r.visit(n.Scrutinee)
		for _, arm := range n.Arms {
			if arm == nil {
				continue
			}
			restore := r.bind("an arm of the effect", patternNames(arm.Pattern)...)
			arm.Body = r.visit(arm.Body)
			restore()
		}
		return n
	}
	r.fields(reflect.ValueOf(e))
	return e
}

// fields visits the expressions a node holds, for the nodes visit has no
// case of.
func (r *effectReader) fields(v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if !v.IsNil() {
			r.fields(v.Elem())
		}
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		if v.Type() == expressionType && v.CanSet() {
			v.Set(reflect.ValueOf(r.visit(v.Interface().(ast.Expression))))
			return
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

// shape returns the shape of a data path: the path with its indexes left
// out. A path under a binder of the effect that is spelled `data` is the
// binder's.
func (r *effectReader) shape(e *ast.IndexExpression) (string, bool) {
	if _, hidden := r.bound["data"]; hidden {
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
		outer := r.index
		r.index = n.Index
		n.Index = r.visit(n.Index)
		r.index = outer
		indexes = append(indexes, n.Index)
		if length, _, isArray := arrayShape(r.m.dataPathType(n.Left)); isArray {
			key := fmt.Sprintf("%s<%d", n.Index.String(), length)
			if !r.seen[key] {
				r.seen[key] = true
				r.out.indexes = append(r.out.indexes, dataIndex{index: n.Index, length: length})
			}
		}
	}
	return indexes
}

// read is a data path as the statements before it leave it.
func (r *effectReader) read(path *ast.IndexExpression, shape string, indexes []ast.Expression) ast.Expression {
	var result ast.Expression = path
	for _, part := range r.parts {
		switch {
		case part.shape == shape:
			if part.conditional {
				r.refuseRead(path, shape)
				return path
			}
			result = r.choose(indexes, part.indexes, cloneExpression(part.value), result)
		case under(shape, part.shape) || under(part.shape, shape):
			// A store of the whole that the path reads a part of, or a
			// store into what the path reads whole.
			r.refuseRead(path, shape)
			return path
		}
	}
	return result
}

// choose is `then` where the indexes of a read are those of a store, and
// `otherwise` where they are not.
func (r *effectReader) choose(read, stored []ast.Expression, then, otherwise ast.Expression) ast.Expression {
	var conditions []ast.Expression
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
			return otherwise
		}
		conditions = append(conditions, r.s.eq(cloneExpression(read[i]), cloneExpression(stored[i])))
	}
	if len(conditions) == 0 {
		return then
	}
	return r.s.cond(r.s.and(conditions...), then, otherwise)
}

func (r *effectReader) refuse(node ast.Node, format string, args ...interface{}) {
	r.out.refusals = append(r.out.refusals, effectRefusal{node: node, message: fmt.Sprintf(format, args...)})
}

// refuseRead refuses an index that reads a path whose value the reading
// cannot write: one a branch of the effect may have stored, or one stored
// as a whole and read in part.
func (r *effectReader) refuseRead(path *ast.IndexExpression, shape string) {
	if r.index != nil {
		r.refuse(r.index, "reads %s, which a statement before it stores in a way the line's guard cannot say (in a branch, or as a whole and in part)", shape)
	} else if r.out.unreadable == "" {
		r.out.unreadable = shape
	}
}

// under reports that shape is a path below prefix.
func under(shape, prefix string) bool {
	return len(shape) > len(prefix) && strings.HasPrefix(shape, prefix) && (shape[len(prefix)] == '.' || shape[len(prefix)] == '[')
}
