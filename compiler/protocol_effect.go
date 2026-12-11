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
	// the reading cannot write, and unreadableWhy what is said of the
	// read: one a branch of the effect may have stored, one stored as a
	// whole and read in part, any after a statement the reader does not
	// follow.
	unreadable    string
	unreadableWhy string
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
	// why is what is said of a read after a statement that leaves every
	// path unsaid (shape "data"): a reference to the record, a statement
	// the reader does not read.
	why string
	// called marks a store in the body of a function the effect declares:
	// it is made when the function is called, so no later store says the
	// path again.
	called bool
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
// store into it. Whatever holds one of these is not said either: a local
// that is given it is unsaid, a store of it is a part with no value, and
// an index that holds it is refused. Every statement is walked for its
// indexes, so an index that reads the payload alone has its bound
// wherever it stands.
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
	scopes     []*effectReaderScope
	declaredIn map[string]*effectReaderScope
	// branch counts the arms, blocks and bodies the reader stands in: a
	// store there is one the effect may not make.
	branch int
	// kept is the depth of the scopes where the text the reader keeps
	// began, noDepth outside one. A text is kept where it is written
	// again: an index, whose bound stands in the line's guard, and the
	// value of a store, of a local or of an assignment, which stands
	// where a later statement reads it. A name declared deeper is one the
	// text binds itself (an arm of a match in it, a binder of a
	// quantifier, a parameter of a function, a local of a block): the
	// text's own, which stays as written (owns).
	kept int
	// lowOwn is the shallowest scope of the names of its own that the
	// text being read has named, and lowOwnSaid what is said of that
	// name: a value that names one bound outside it is not said outside
	// the text that binds the name (value).
	lowOwn     int
	lowOwnSaid string
	// reason is the first thing the reader met outside an index, in the
	// value it reads, that it cannot say.
	reason string
	// blind is what the reader says of an index that stands in something
	// it does not read (unread), empty outside one.
	blind string
	// called counts the bodies of functions the reader stands in, and
	// calledDepth is the depth of the scope of the innermost: a name
	// declared in a shallower scope is one the function has from outside
	// itself. The body runs when the function is called (function).
	called      int
	calledDepth int
	// whenCalled are the names that a function of the effect assigns when
	// it is called: none is said again.
	whenCalled map[string]bool
	// effect is the effect as the line has it, assigned the names a
	// statement the reader has read assigns, and ever what the statements
	// of the whole effect store and assign (everywhere), read when the
	// body of a function is.
	effect   []ast.Statement
	assigned map[string]bool
	named    map[string]bool
	ever     *effectEver
	// aheadOnly marks the reader that reads the effect for ever: it keeps
	// what the body of every function stores, called or not.
	aheadOnly bool
	// ahead marks a first reading of what runs more than once (twice):
	// it is read for what it stores and assigns, and what else it leaves
	// is set aside.
	ahead bool

	// index is the index of a data path the reader stands in, nil outside
	// one, and indexText is that index as the effect writes it.
	index     ast.Expression
	indexText string
	seen      map[string]bool
	// reads counts the reads the reader has written as something else:
	// what a statement before them stored, or the value of a local.
	reads int
	// viewed is the `&place` that a call of the builtin `view` is handed,
	// from where the call is read to where its argument is: nothing is
	// stored through a view, so it is a read of the place (lends). lent
	// counts the views the reader has read of a place that the text which
	// takes them does not declare: a name that is given one is that place
	// where the name is read, and no value (plainValue).
	viewed *ast.PrefixExpression
	lent   int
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

// effectEver is what the statements of an effect store and assign,
// wherever they stand: the stores as parts, and the names.
type effectEver struct {
	parts    []effectPart
	assigned map[string]bool
	// named are the names an expression of the effect names: a function
	// the effect declares and never names is never called.
	named map[string]bool
}

// effectReaderScope is a scope of the effect: its depth, the effect's own
// being 1, and what puts back the names it declared when it ends.
type effectReaderScope struct {
	depth int
	undo  []func()
}

// noDepth is the depth of no scope: deeper than any.
const noDepth = int(^uint(0) >> 1)

// What the reader says of a name or a path it cannot say, after "names
// k, which" or "reads data.pos, which".
const (
	effectArm       = "an arm of the effect binds"
	effectFunction  = "the effect declares"
	effectParameter = "a function declared in the effect takes as a parameter"
	effectBinder    = "a quantifier of the effect binds"
	effectNoValue   = "the effect declares with no value"
	effectNoSaying  = "the effect gives a value that the line's guard cannot say: the value %s"
	effectBranch    = "the effect assigns in a branch or a loop"
	effectNoLocal   = "the effect assigns, and that is no local of the effect"
	effectReferred  = "a statement before it takes a reference to"
	effectStoredIn  = "a statement before it stores into"
	effectMayStore  = "a statement before it may store into: it stands in a branch, in a loop or in a block of a value"
	effectGiven     = "a statement before it gives a value that the line's guard cannot say: the value %s"
	effectPartOf    = "is a part of what a statement before it stores whole"
	effectHasPart   = "a statement before it stores a part of"
	// And of a path after a statement the reader does not follow.
	effectWhole     = "a statement before it stores into, by assigning the record whole"
	effectThrough   = "a statement before it stores into, through something that is no path of the record"
	effectReference = "a statement before it may store into through a reference to the record"
	// And of a name that is given a value which takes a view of a place,
	// after "the value".
	effectHeldView = "takes a view of a place, and a view is that place where it is read"
	// And of what a function the effect declares reads, stores and
	// assigns: its body runs when the function is called.
	effectStoredAndCalled    = "a statement of the effect stores into, and the function it stands in reads it when the function is called"
	effectAssignedAndCalled  = "a statement of the effect assigns, and the function it stands in reads it when the function is called"
	effectStoredWhenCalled   = "a function the effect declares stores into when it is called"
	effectAssignedWhenCalled = "a function the effect declares assigns when it is called"
)

// The reader's rule, kind by kind.
//
// A statement of an effect is read where it stands (the top of the
// effect, a branch, a block that a value holds) and in the order the
// effect runs it. What the reader does with a store, an assignment and an
// index in it depends on its kind, and on the kinds of the expressions
// and of the patterns it holds. The three lists below say it for every
// kind package ast declares. statement, visit and patternKind read them:
// a kind that is not on its list is read as one that may store or assign
// anything (unread), and what is refused for it says the kind and that
// the projection does not read it. TestTheReaderOfAnEffectReadsItsEveryIndex
// holds each list against the kinds the package declares, so a kind the
// language grows fails the test until the list says what the reader does
// with it.

// effectHow is how the reader reads a kind of statement.
type effectHow int

const (
	// effectUnreadKind is a kind the reader does not read, and the zero
	// value: a kind that is not on the list is one. It may store or
	// assign anything, so from it on no path of the record and no local
	// is said, and an index in it is refused.
	effectUnreadKind effectHow = iota
	// effectReadKind is a kind statement has a case for.
	effectReadKind
	// effectDeclaringKind is a declaration: it stores and assigns
	// nothing. The name it declares is no name of the guard, and it is
	// walked for its indexes.
	effectDeclaringKind
	// effectClosedKind is a declaration whose bodies are its own (a
	// module, a protocol, a concurrent test). It stores and assigns
	// nothing of the effect's, the name it declares is no name of the
	// guard, and what it holds is not the effect's to read. The checker
	// refuses one in a body (OAK-T0000).
	effectClosedKind
)

// effectStatementKind is the reader's rule for a kind of statement.
type effectStatementKind struct {
	how effectHow
	// body says that the parser makes the kind in a body, so that an
	// effect can hold one.
	body bool
	// rule is what the reader does with a store, an assignment and an
	// index in a statement of the kind.
	rule string
}

var effectStatements = map[reflect.Type]effectStatementKind{
	reflect.TypeOf((*ast.IndexAssignmentStatement)(nil)): {effectReadKind, true, "a store, `p = v` or `p[i] = v`: the indexes of p are read from left to right, then v. At the top of the effect and with a value the reader can say, the path is that value from here on; in a branch, or with another value, the path is not said from here on. A store through something that is no path of the record leaves the record, or the local it stores into, unsaid"},
	reflect.TypeOf((*ast.VariableDeclaration)(nil)):      {effectReadKind, true, "a local: its value is read. The local is its value until its block ends; with no value, or with one the reader cannot say, it is not said"},
	reflect.TypeOf((*ast.AssignmentStatement)(nil)):      {effectReadKind, true, "an assignment to a name: its value is read. A local assigned in the block that declares it, with a value the reader can say, is that value from here on. Any other name is not said from here on: a local assigned in a branch or a loop, a name that is no local of the effect, the record assigned whole"},
	reflect.TypeOf((*ast.ExpressionStatement)(nil)):      {effectReadKind, true, "an expression that stands as a statement (a conditional, a match, a block, a call): read as an expression (effectExpressions)"},
	reflect.TypeOf((*ast.BlockStatement)(nil)):           {effectReadKind, true, "a block: a branch. Its statements are read in order; a store in it is one the effect may not make, and a local of it ends with it"},
	reflect.TypeOf((*ast.UnsafeBlock)(nil)):              {effectReadKind, true, "an unsafe block: a block"},
	reflect.TypeOf((*ast.WhileStatement)(nil)):           {effectReadKind, true, "a loop: read twice. What its condition and its body store and assign is unsaid in the condition, in the body and after the loop, and nothing else is"},
	reflect.TypeOf((*ast.BreakStatement)(nil)):           {effectReadKind, true, "a break: it stores, assigns and indexes nothing"},
	reflect.TypeOf((*ast.FunctionStatement)(nil)):        {effectReadKind, true, "a function the effect declares: its name and its parameters are no names of the guard. Its body runs when the function is called: in it a path some statement of the effect stores and a local some statement assigns are not said, and what it stores into or assigns outside itself is unsaid from the declaration on, for good. One that no expression of the effect names is not called"},
	reflect.TypeOf((*ast.ReturnStatement)(nil)):          {effectReadKind, false, "a return, in a function the effect declares: its value is read. The parser writes an early return as the value of its block, and leaves none"},
	reflect.TypeOf((*ast.IfStatement)(nil)):              {effectReadKind, false, "the branch statement lowering makes of a conditional, after the projection: its condition is read, and its two sides are alternatives"},
	reflect.TypeOf((*ast.DeferStatement)(nil)):           {effectUnreadKind, false, "a deferred statement: the parser moves the statement to where it runs and leaves none, and one that stands in an effect is not read"},
	reflect.TypeOf((*ast.ADTType)(nil)):                  {effectDeclaringKind, true, "a type the effect declares"},
	reflect.TypeOf((*ast.InterfaceType)(nil)):            {effectDeclaringKind, true, "an interface the effect declares"},
	reflect.TypeOf((*ast.ImportStatement)(nil)):          {effectDeclaringKind, true, "an import"},
	reflect.TypeOf((*ast.TagDeclaration)(nil)):           {effectDeclaringKind, true, "a tag schema the effect declares"},
	reflect.TypeOf((*ast.LiteralsDeclaration)(nil)):      {effectDeclaringKind, true, "a set of literals the effect declares"},
	reflect.TypeOf((*ast.ModuleDeclaration)(nil)):        {effectClosedKind, true, "a module the effect declares"},
	reflect.TypeOf((*ast.ProtocolDeclaration)(nil)):      {effectClosedKind, true, "a protocol the effect declares"},
	reflect.TypeOf((*ast.ConcurrentDeclaration)(nil)):    {effectClosedKind, true, "a concurrent test the effect declares"},
	reflect.TypeOf((*ast.InterfaceMethod)(nil)):          {effectUnreadKind, false, "a method of an interface: a part of its declaration, and no statement of a body"},
	reflect.TypeOf((*ast.TypeParameter)(nil)):            {effectUnreadKind, false, "a type parameter: a part of a declaration, and no statement of a body"},
	reflect.TypeOf((*ast.PackageStatement)(nil)):         {effectUnreadKind, false, "the package clause of a file, and no statement of a body"},
	reflect.TypeOf((*ast.REPLCommand)(nil)):              {effectUnreadKind, false, "a command of the interactive session, and no statement of a body"},
}

// effectExpressions is the reader's rule for each kind of expression:
// what visit does with it. Its operands are read from left to right
// (docs/spec/10-syntax.md section 3d).
var effectExpressions = map[reflect.Type]string{
	reflect.TypeOf((*ast.Identifier)(nil)):              "a name: the payload, the record and a name of the program are themselves; a local of the effect is its value; a name the effect binds or declares otherwise is no name of the guard, unless the text the reader keeps binds it itself",
	reflect.TypeOf((*ast.IndexExpression)(nil)):         "a path of the record (`data.f`, `data.f[i]`, `data.f[i].g`): its indexes are read from left to right, each is given its bound or refused, and the path is what the statements before it left in it. Anything else that is indexed or selected: its operands",
	reflect.TypeOf((*ast.InvocationExpression)(nil)):    "a call: the callee, then the arguments in order; a call stores nothing of the effect's. A quantifier form of the projection (count, all, any, none over a field of the record) stays as written: it reads the field and what its predicate reads, and its binder is its own. The builtin's `view(&place)` is a read of the place",
	reflect.TypeOf((*ast.PrefixExpression)(nil)):        "`&place`: a reference that can be stored through, and from it on the place (the record, or the name) is not said; a text the reader keeps that takes one to what it does not declare itself is not said either. Under the builtin `view` it is a read of the place: the place stays said, and a name that is given the view is not. Any other operator: its operand",
	reflect.TypeOf((*ast.InfixExpression)(nil)):         "the left operand, then the right",
	reflect.TypeOf((*ast.MatchExpression)(nil)):         "a match, and a conditional, which is one: the scrutinee, then the arms as alternatives, each a branch in which the names of its pattern are the arm's",
	reflect.TypeOf((*ast.BlockExpression)(nil)):         "a block that is a value: a branch, as a block that is a statement",
	reflect.TypeOf((*ast.FunctionLiteral)(nil)):         "a function written in an expression: its parameters are its own, and its body runs when it is called, as that of a function the effect declares",
	reflect.TypeOf((*ast.QuantifierExpression)(nil)):    "`forall` and `exists`: the binders are the quantifier's own, and the body is read twice, as a loop's is",
	reflect.TypeOf((*ast.RecordLiteral)(nil)):           "the values of the fields in order; both places that hold a value hold what stands for it",
	reflect.TypeOf((*ast.ArrayLiteral)(nil)):            "the elements in order",
	reflect.TypeOf((*ast.SliceExpression)(nil)):         "the sequence, then the bounds; the bounds of a slice are no indexes that a line bounds",
	reflect.TypeOf((*ast.TryExpression)(nil)):           "its operand",
	reflect.TypeOf((*ast.VariantExpression)(nil)):       "its payload",
	reflect.TypeOf((*ast.ImportExpression)(nil)):        "its arguments",
	reflect.TypeOf((*ast.FieldAccessorExpression)(nil)): "the name of a field: nothing to read",
	reflect.TypeOf((*ast.FunctionTypeExpression)(nil)):  "a type: nothing to read",
	reflect.TypeOf((*ast.IntegerLiteral)(nil)):          "a literal",
	reflect.TypeOf((*ast.FloatLiteral)(nil)):            "a literal",
	reflect.TypeOf((*ast.StringLiteral)(nil)):           "a literal",
	reflect.TypeOf((*ast.Boolean)(nil)):                 "a literal",
}

// effectPatternKind is the reader's rule for a kind of pattern: whether
// the parser makes one in an arm, and the names it binds there
// (patternNames).
type effectPatternKind struct {
	body bool
	rule string
}

var effectPatterns = map[reflect.Type]effectPatternKind{
	reflect.TypeOf((*ast.LiteralPattern)(nil)):  {true, "binds nothing"},
	reflect.TypeOf((*ast.BindingPattern)(nil)):  {true, "binds its name; `_` binds nothing"},
	reflect.TypeOf((*ast.VariantPattern)(nil)):  {true, "binds what the pattern of its payload binds"},
	reflect.TypeOf((*ast.WildcardPattern)(nil)): {false, "binds nothing; the rewrite of `try` makes one, after the projection, and the parser writes `_` as a binding"},
}

// readEffect reads the effect of a line in order.
func (m *protocolMachine) readEffect(s *synth, line *ast.ProtocolTransition) *effectReading {
	out := &effectReading{written: map[string]bool{}}
	if line == nil || line.Effects == nil {
		return out
	}
	r := newEffectReader(m, s, out)
	r.effect = line.Effects.Statements
	// The statements are read in place, on a copy of the effect: what a
	// statement reads is written as what it is where the statement
	// stands, and the line keeps its own text.
	copied, _ := cloneSyntax(reflect.ValueOf(line.Effects.Statements)).Interface().([]ast.Statement)
	r.statements(copied)
	return out
}

// newEffectReader is a reader at the top of an effect, before its first
// statement.
func newEffectReader(m *protocolMachine, s *synth, out *effectReading) *effectReader {
	r := &effectReader{m: m, s: s, out: out, locals: map[string]ast.Expression{}, localTypes: map[string]ast.Expression{}, unsaid: map[string]string{}, declaredIn: map[string]*effectReaderScope{}, seen: map[string]bool{}, kept: noDepth, lowOwn: noDepth, whenCalled: map[string]bool{}, assigned: map[string]bool{}, named: map[string]bool{}}
	r.scopes = []*effectReaderScope{{depth: 1}}
	return r
}

// notSayable records the first statement at the top of the effect that is
// neither a store nor a local: one the model-checker module does not
// translate.
func (r *effectReader) notSayable(stmt ast.Statement) {
	if r.out.other == nil && r.branch == 0 {
		r.out.other = stmt
	}
}

// statements reads statements in the order the effect runs them.
func (r *effectReader) statements(list []ast.Statement) {
	for _, stmt := range list {
		r.statement(stmt)
	}
}

// statement reads one statement where it stands: at the top of the
// effect, in a branch (a block, an arm, a body), or in a block that an
// expression holds. It is read in place: the statement is a copy.
func (r *effectReader) statement(stmt ast.Statement) {
	if stmt == nil {
		return
	}
	how := effectStatements[reflect.TypeOf(stmt)].how
	if how == effectUnreadKind {
		r.notSayable(stmt)
		r.unread(stmt, "a statement")
		return
	}
	switch n := stmt.(type) {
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
		if n.Name != nil && !r.everOf().named[n.Name.Value] {
			// No expression of the effect names the function: it is not
			// called. Its body is read for its indexes, and what it would
			// store and assign is neither stored nor assigned.
			body := func() {
				r.inBranch(func() {
					for _, name := range parameterNames(n) {
						r.bind(name, effectParameter)
					}
					n.Body = r.visit(n.Body)
				})
			}
			if r.aheadOnly {
				body()
			} else {
				r.never(body)
			}
			return
		}
		r.function(parameterNames(n), func() { n.Body = r.visit(n.Body) })
	case *ast.ExpressionStatement:
		// A conditional or a match whose arms hold statements, a block, a
		// call: an expression, read as one.
		r.notSayable(stmt)
		n.Expression = r.visit(n.Expression)
	case *ast.BlockStatement:
		r.notSayable(stmt)
		r.inBranch(func() { r.statements(n.Statements) })
	case *ast.UnsafeBlock:
		r.notSayable(stmt)
		if n.Body != nil {
			r.inBranch(func() { r.statements(n.Body.Statements) })
		}
	case *ast.IfStatement:
		// The branch statement that lowering makes of a conditional; the
		// projection reads an effect before it. Its two sides are
		// alternatives, as the arms of the conditional are.
		r.notSayable(stmt)
		n.Condition = r.visit(n.Condition)
		r.alternatives(2, func(side int) {
			switch {
			case side == 0 && n.Consequence != nil:
				r.inBranch(func() { r.statements(n.Consequence.Statements) })
			case side == 1 && n.Alternative != nil:
				r.inBranch(func() { r.statement(n.Alternative) })
			}
		})
	case *ast.WhileStatement:
		// A loop runs its body again: what the body stores and assigns
		// is stored and assigned before the body's own reads, and before
		// the condition's. So it is read twice, the first time for that.
		r.notSayable(stmt)
		r.twice(func() {
			copied, _ := cloneSyntax(reflect.ValueOf(n)).Interface().(*ast.WhileStatement)
			r.loop(copied)
		}, func() { r.loop(n) })
	case *ast.BreakStatement:
		// A break leaves a loop and stores nothing. What the statements
		// of the loop store and assign, those after the break among them,
		// is marked before the loop is read as it runs (twice).
		r.notSayable(stmt)
	case *ast.ReturnStatement:
		// In a function the effect declares: its value is read, and it
		// stores nothing.
		r.notSayable(stmt)
		n.Value = r.visit(n.Value)
	default:
		// A kind with no case of its own: a declaration, by the list.
		r.notSayable(stmt)
		switch how {
		case effectDeclaringKind:
			for _, name := range effectDeclares(stmt) {
				r.bind(name, effectFunction)
			}
			r.fields(reflect.ValueOf(stmt))
		case effectClosedKind:
			for _, name := range effectDeclares(stmt) {
				r.bind(name, effectFunction)
			}
		default:
			// The list says the kind is read, and no case reads it.
			r.unread(stmt, "a statement")
		}
	}
}

// effectDeclares are the names a declaration that is no local and no
// function gives the body it stands in.
func effectDeclares(stmt ast.Statement) []string {
	var names []string
	add := func(id *ast.Identifier) {
		if id != nil && id.Value != "" {
			names = append(names, id.Value)
		}
	}
	switch n := stmt.(type) {
	case *ast.ADTType:
		add(n.Name)
	case *ast.InterfaceType:
		add(n.Name)
	case *ast.TagDeclaration:
		add(n.Name)
	case *ast.LiteralsDeclaration:
		add(n.Name)
	case *ast.ModuleDeclaration:
		add(n.Name)
	case *ast.ProtocolDeclaration:
		add(n.Name)
	case *ast.ConcurrentDeclaration:
		add(n.Name)
	case *ast.ImportStatement:
		if n.Alias != nil {
			add(n.Alias)
		} else {
			add(n.Path)
		}
		for _, name := range n.Names {
			add(name)
		}
	}
	return names
}

// unread reads a statement or an expression of a kind the reader has no
// rule for: one that is not on its list, or that the list says is not
// read. It may store, assign and bind anything. So what holds it is not
// said; from it on no path of the record and no local is said; and an
// index in it is refused. Each says the kind, and that the projection
// does not read it.
func (r *effectReader) unread(node ast.Node, what string) {
	kind := fmt.Sprintf("of a kind the projection does not read (%T)", node)
	if r.kept != noDepth {
		r.cannotSay("holds %s %s", what, kind)
	}
	r.unfollow(fmt.Sprintf("%s before it may store into: it is %s", what, kind))
	for name := range r.locals {
		delete(r.locals, name)
		r.unsaid[name] = fmt.Sprintf("%s before it may assign: it is %s", what, kind)
	}
	blind := r.blind
	r.blind = fmt.Sprintf("stands in %s %s", what, kind)
	r.fields(reflect.ValueOf(node))
	r.blind = blind
}

// store reads a store through a path: the indexes of the path from left
// to right, then the value, which is the order the store evaluates them
// in (docs/spec/10-syntax.md section 3d), and then what it stores into.
func (r *effectReader) store(n *ast.IndexAssignmentStatement) {
	if n.Target == nil {
		r.notSayable(n)
		return
	}
	shape, isPath := r.shape(n.Target)
	if !isPath {
		// A store through something else than a path of the record: into
		// a local of the effect, or through a name the reader has no
		// reading of. Its indexes and its value are read, and what it
		// stores into is not said from here on.
		r.notSayable(n)
		root := rootName(n.Target)
		r.visit(n.Target)
		n.Value, _ = r.value(n.Value)
		if root == "data" {
			r.touch(0)
			r.unfollow(effectThrough)
		} else if root != "" {
			r.lose(root, effectStoredIn)
		}
		return
	}
	indexes := r.pathIndexes(n.Target)
	value, unsayable := r.value(n.Value)
	n.Value = value
	if r.branch == 0 {
		r.out.stores = append(r.out.stores, effectStore{target: n.Target, value: value})
	}
	r.touch(0)
	part := effectPart{shape: shape, indexes: indexes, value: value}
	switch {
	case r.called > 0:
		part.unsaid, part.why, part.called = true, effectStoredWhenCalled, true
	case r.branch > 0:
		part.unsaid, part.why = true, effectMayStore
	case unsayable != "":
		part.unsaid, part.why = true, fmt.Sprintf(effectGiven, unsayable)
	}
	r.parts = append(r.parts, part)
}

// value reads the value a statement gives a place, and returns with it
// what makes it one the reader cannot say, or nothing. Outside a kept
// text the value is one: what it binds itself is its own. In a kept text
// it is a part of that text, and it cannot be said where it names a name
// that the text binds outside the value: a local that is given it is the
// text's to name, and no statement outside the text can read it.
func (r *effectReader) value(e ast.Expression) (ast.Expression, string) {
	cannot, low, lowSaid, kept, start, reason := r.cannot, r.lowOwn, r.lowOwnSaid, r.kept, len(r.scopes), r.reason
	r.lowOwn, r.lowOwnSaid, r.reason = noDepth, "", ""
	if kept == noDepth {
		r.kept = start
	}
	e = r.visit(e)
	unsayable := ""
	switch {
	case r.cannot > cannot:
		unsayable = r.reason
	case r.lowOwn <= start:
		unsayable = r.lowOwnSaid
	}
	if low < r.lowOwn {
		r.lowOwn, r.lowOwnSaid = low, lowSaid
	}
	if reason == "" {
		reason = r.reason
	}
	r.reason, r.kept = reason, kept
	return e, unsayable
}

// owns reports a name that the kept text binds itself, and notes it.
func (r *effectReader) owns(name string) bool {
	scope, declared := r.declaredIn[name]
	if !declared || scope.depth <= r.kept {
		return false
	}
	if scope.depth < r.lowOwn {
		r.lowOwn, r.lowOwnSaid = scope.depth, fmt.Sprintf("names %s, which %s", name, r.unsaid[name])
	}
	return true
}

// depthOf is the depth of the scope that declares a name, 0 for a name
// the effect does not declare.
func (r *effectReader) depthOf(name string) int {
	if scope, declared := r.declaredIn[name]; declared {
		return scope.depth
	}
	return 0
}

// declaration reads a local of the effect.
func (r *effectReader) declaration(n *ast.VariableDeclaration) {
	if n.Value == nil {
		r.notSayable(n)
	}
	lent := r.lent
	value, unsayable := r.value(n.Value)
	n.Value = value
	name := nameOf(n.Name)
	if value != nil && unsayable == "" && r.lent > lent && !plainValue(n.Type) {
		unsayable = effectHeldView
	}
	switch {
	case name == "":
	case value == nil:
		r.bind(name, effectNoValue)
		r.localTypes[name] = n.Type
	case unsayable != "":
		r.bind(name, fmt.Sprintf(effectNoSaying, unsayable))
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
	lent := r.lent
	value, unsayable := r.value(n.Value)
	n.Value = value
	name := nameOf(n.Name)
	if unsayable == "" && r.lent > lent && !plainValue(r.localTypes[name]) {
		unsayable = effectHeldView
	}
	scope, declared := r.declaredIn[name]
	switch {
	case name == "":
	case name == "data":
		r.notSayable(n)
		r.touch(0)
		r.unfollow(effectWhole)
	case declared && r.whenCalled[name]:
		r.notSayable(n)
		r.lose(name, effectAssignedWhenCalled)
	case declared && scope == r.scopes[len(r.scopes)-1] && unsayable == "":
		if r.branch > 0 {
			r.notSayable(n)
		}
		delete(r.unsaid, name)
		r.locals[name] = value
		r.assigned[name] = true
	case declared && scope == r.scopes[len(r.scopes)-1]:
		r.notSayable(n)
		r.lose(name, fmt.Sprintf(effectNoSaying, unsayable))
	case declared:
		r.notSayable(n)
		r.lose(name, effectBranch)
	default:
		r.notSayable(n)
		r.lose(name, effectNoLocal)
	}
}

// function reads the body of a function the effect declares, as a
// statement or in an expression. The body runs when the function is
// called, which the reader does not follow: after any statement that
// follows the declaration, and any number of times. So:
//
//   - in the body, the record and the locals of the effect are what they
//     are at the call, and not what the statements before the declaration
//     left. A path that some statement of the effect stores, and a local
//     that some statement assigns, is not said there, and an index of the
//     body that reads one is refused. A path that no statement stores is
//     the record before the effect at every call, and a local that none
//     assigns is its value; an index over them, or over the payload, has
//     its bound. The parameters are the function's own;
//   - what the body stores into, or assigns, outside itself is stored or
//     assigned at a call: it is unsaid from the declaration on, and no
//     later statement says it again.
//
// A function that no expression of the effect names is not called: its
// body is read for its indexes, and stores and assigns nothing
// (statement, never).
//
// The compiled lanes refuse a function that captures the record or a
// local (OAK-T0401); the checker does not, and the interpreter runs one.
func (r *effectReader) function(parameters []string, body func()) {
	r.inBranch(func() {
		called, depth := r.called, r.calledDepth
		r.called, r.calledDepth = r.called+1, len(r.scopes)
		for _, name := range parameters {
			r.bind(name, effectParameter)
		}
		body()
		r.called, r.calledDepth = called, depth
	})
}

// everOf is what the statements of the whole effect store and assign,
// read once, when the first body of a function is: by a reader of its
// own, on a copy, for what it marks.
func (r *effectReader) everOf() *effectEver {
	if r.ever == nil {
		ahead := newEffectReader(r.m, newSynth(r.s.context+" ahead", r.s.generated), &effectReading{written: map[string]bool{}})
		// In the reading ahead a body of a function is read for what it
		// stores, and what it reads is no one's question.
		ahead.ever, ahead.aheadOnly = &effectEver{assigned: map[string]bool{}, named: map[string]bool{}}, true
		copied, _ := cloneSyntax(reflect.ValueOf(r.effect)).Interface().([]ast.Statement)
		ahead.statements(copied)
		r.ever = &effectEver{parts: ahead.parts, assigned: ahead.assigned, named: ahead.named}
	}
	return r.ever
}

// everStores reports a path that some statement of the effect stores,
// or stores a part of or the whole of, or may store.
func (r *effectReader) everStores(shape string) bool {
	for _, part := range r.everOf().parts {
		if part.shape == shape || part.shape == "data" || under(shape, part.shape) || under(part.shape, shape) {
			return true
		}
	}
	return false
}

// loop reads the condition and the body of a loop.
func (r *effectReader) loop(n *ast.WhileStatement) {
	if n == nil {
		return
	}
	n.Condition = r.visit(n.Condition)
	if n.Body != nil {
		r.inBranch(func() { r.statements(n.Body.Statements) })
	}
}

// twice reads what runs more than once. What it stores and assigns in
// one turn is stored and assigned before the reads of the next, so it is
// read two times: first, on a copy, for what it stores and assigns, which
// stays (a store there is one the effect may not make, and a name
// assigned there is one the reader cannot say); and then as it stands,
// with those marks before it. What else the first reading leaves, the
// indexes it met and what it refused, is the second's to say. What runs
// more than once inside a first reading is read once: its marks are the
// same.
func (r *effectReader) twice(first, second func()) {
	if !r.ahead {
		out, seen := r.out, r.seen
		reads, cannot, placed, placedAs, told := r.reads, r.cannot, r.placed, r.placedAs, r.told
		r.out, r.seen, r.ahead = &effectReading{written: map[string]bool{}}, map[string]bool{}, true
		first()
		r.out, r.seen, r.ahead = out, seen, false
		r.reads, r.cannot, r.placed, r.placedAs, r.told = reads, cannot, placed, placedAs, told
	}
	second()
}

// never reads what the effect does not run: what it stores and assigns
// is dropped when it has been read.
func (r *effectReader) never(read func()) {
	at := len(r.parts)
	locals := make(map[string]ast.Expression, len(r.locals))
	for name, value := range r.locals {
		locals[name] = value
	}
	unsaid := make(map[string]string, len(r.unsaid))
	for name, why := range r.unsaid {
		unsaid[name] = why
	}
	read()
	r.parts, r.locals, r.unsaid = r.parts[:at], locals, unsaid
}

// alternatives reads each of n alternatives from where the reader
// stands: the arms of a conditional or a match, of which the effect runs
// one. What one of them stores or assigns is not stored or assigned for
// the others. After them, what any of them stored or assigned is.
func (r *effectReader) alternatives(n int, read func(i int)) {
	at := len(r.parts)
	locals := make(map[string]ast.Expression, len(r.locals))
	for name, value := range r.locals {
		locals[name] = value
	}
	unsaid := make(map[string]string, len(r.unsaid))
	for name, why := range r.unsaid {
		unsaid[name] = why
	}
	var stored []effectPart
	lost := map[string]string{}
	for i := 0; i < n; i++ {
		read(i)
		// The stores of an arm are stores of a branch: none of them is a
		// value the reader says.
		stored = append(stored, r.parts[at:]...)
		r.parts = r.parts[:at]
		for name, why := range r.unsaid {
			if before, was := unsaid[name]; !was || before != why {
				lost[name] = why
			}
		}
		r.locals = make(map[string]ast.Expression, len(locals))
		for name, value := range locals {
			r.locals[name] = value
		}
		r.unsaid = make(map[string]string, len(unsaid))
		for name, why := range unsaid {
			r.unsaid[name] = why
		}
	}
	r.parts = append(r.parts, stored...)
	for name, why := range lost {
		delete(r.locals, name)
		r.unsaid[name] = why
	}
}

// block reads a block that an expression holds: an arm that is a block,
// a block that is a value, the body of a function written in an
// expression. Its statements are read as a branch, in the order they
// stand in. One that stores or assigns is done when the expression is
// evaluated (touch).
func (r *effectReader) block(n *ast.BlockStatement) {
	r.inBranch(func() { r.statements(n.Statements) })
}

// touch says that the statement the reader stands in stores into
// something, or assigns it: the record (depth 0), a name the effect does
// not declare (0), or a name the effect declares, by the depth of its
// scope. A kept text that holds such a statement is one the guard cannot
// evaluate, unless what the statement touches is the text's own: an
// index that holds it is refused, and outside an index what holds it is
// not said.
//
// The guard of a line is evaluated by name_legal on a copy of the
// record, and by name_next on the record the effect then runs on. A bound
// that held a store would make it there, before the effect makes it
// again: `data.cells[c ? { data.n = data.n + 1; u32(2) } | { to }] = v`
// added two to n, and an index whose block stored what its own condition
// reads took the other arm in the effect and trapped.
func (r *effectReader) touch(depth int) {
	if r.kept != noDepth && depth <= r.kept {
		r.cannotSay("holds a statement that stores or assigns, which the line's guard cannot follow")
	}
}

// refer says that the expression the reader stands in takes a reference
// to something: the record (depth 0), a name the effect does not declare
// (0), or a name the effect declares, by the depth of its scope. What a
// call does through a reference the reader does not follow, and a kept
// text is evaluated by the line's guard too: `data.other = swap(span(
// &data.cells), to); data.more[data.other] = 1` made the call in its
// bound, on the record the effect then runs on, and the effect's own call
// read what the first had stored. So a kept text that takes a reference
// to what is not its own is refused in an index, and not said outside
// one.
func (r *effectReader) refer(depth int, what string) {
	if r.kept != noDepth && depth <= r.kept {
		r.cannotSay("takes a reference to %s, and what is done through a reference the line's guard cannot follow", what)
	}
}

// lends is the `&place` that a call hands the builtin `view`, or nil:
// `view(&place)` lends the place for reading. Nothing is stored through a
// view (docs/spec/50-borrowing.md section 7: the checker refuses a store
// through one), so what a call does through it is read the place: the
// place stays said after it, and a text that is written again may hold
// it, as it may hold a read. `span(&place)`, and `&place` under anything
// else, is a reference that can be stored through.
//
// The call is the builtin's by its binding, not by its spelling. A
// function of the root, or of a package, that is spelled `view` has an
// internal name before the projection reads the tree, at its declaration
// and at every use (compiler/builtin_shadow.go, docs/spec/83-modules.md
// section 3.4), so a callee spelled `view` is none of them. What the
// effect declares the reader knows itself: where a declaration of the
// effect is in scope under the name, the call is the builtin's only if
// that declaration is a local of a type whose values are no function (a
// binding that holds no function is never called, and the builtin keeps
// its calls); under a function of the effect, a parameter, a binder or a
// local of any other type it stays a reference.
func (r *effectReader) lends(n *ast.InvocationExpression) *ast.PrefixExpression {
	lent := viewOperand(n)
	if lent == nil {
		return nil
	}
	if _, declared := r.declaredIn[viewBuiltin]; declared && !plainValue(r.localTypes[viewBuiltin]) {
		return nil
	}
	return lent
}

// viewBuiltin is the builtin that lends a place for reading.
const viewBuiltin = "view"

// viewOperand is the `&place` that a call spelled `view` is handed as its
// one argument, or nil.
func viewOperand(n *ast.InvocationExpression) *ast.PrefixExpression {
	callee, named := n.Function.(*ast.Identifier)
	if !named || callee.Value != viewBuiltin || len(n.Arguments) != 1 {
		return nil
	}
	lent, isPrefix := n.Arguments[0].(*ast.PrefixExpression)
	if !isPrefix || lent.Operator != "&" {
		return nil
	}
	return lent
}

// plainValue reports a type whose values hold no place and are no
// function: a number or a Bool, the builtin's whatever the program
// declares under the name (docs/spec/20-types.md section 11.0c). A view
// is its place where it is read, and so is what holds one: a name of any
// other type that is given a value which takes a view is not said.
func plainValue(typ ast.Expression) bool {
	name, named := typ.(*ast.Identifier)
	if !named {
		return false
	}
	switch name.Value {
	case "string", "ptr", "uptr":
		return false
	}
	return name.Value == "Bool" || typechecker.ConstructorTypeName(name.Value)
}

// inBranch reads what f reads as a branch of the effect, in a scope of
// its own.
func (r *effectReader) inBranch(f func()) {
	r.branch++
	scope := &effectReaderScope{depth: len(r.scopes) + 1}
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
	delete(r.localTypes, name)
	delete(r.unsaid, name)
	r.declaredIn[name] = scope
	if why != "" {
		r.unsaid[name] = why
	}
}

// lose says that the reader cannot say a name from here on: a statement
// assigns it, or stores into it.
func (r *effectReader) lose(name, why string) {
	r.touch(r.depthOf(name))
	r.assigned[name] = true
	if r.called > 0 && r.depthOf(name) < r.calledDepth {
		// In the body of a function, a name from outside it: assigned
		// when the function is called.
		r.whenCalled[name], why = true, effectAssignedWhenCalled
	}
	delete(r.locals, name)
	r.unsaid[name] = why
}

// unfollow says that the reader cannot say any path of the record from
// here on, with why: what is said of a read after it.
func (r *effectReader) unfollow(why string) {
	r.parts = append(r.parts, effectPart{shape: "data", unsaid: true, why: why, called: r.called > 0})
}

// whole is what the reader says of a read of the record as a whole after
// the statements so far: a store into it, or what leaves it unfollowed.
func (r *effectReader) whole() string {
	why := "a statement before it stores into"
	for _, part := range r.parts {
		if part.shape != "data" {
			return "a statement before it stores into"
		}
		why = part.why
	}
	return why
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
	if r.reason == "" {
		r.reason = fmt.Sprintf(format, args...)
	}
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

// patternKind is the first pattern in a pattern, itself or one it holds,
// whose kind is not on the list (effectPatterns), nil where every kind
// is: patternNames knows what those bind.
func patternKind(pattern ast.Pattern) ast.Pattern {
	if pattern == nil {
		return nil
	}
	if _, listed := effectPatterns[reflect.TypeOf(pattern)]; !listed {
		return pattern
	}
	if variant, isVariant := pattern.(*ast.VariantPattern); isVariant && variant.Payload != nil {
		return patternKind(variant.Payload)
	}
	return nil
}

// visit reads an expression where it stands, in place (the expression is
// of the reader's copy of the effect), and returns what stands for it: an
// expression over the record before the effect and the payload. Its
// operands are read from left to right, which is the order they are
// evaluated in (docs/spec/10-syntax.md section 3d).
func (r *effectReader) visit(e ast.Expression) ast.Expression {
	if e == nil {
		return nil
	}
	if _, listed := effectExpressions[reflect.TypeOf(e)]; !listed {
		r.unread(e, "an expression")
		return e
	}
	switch n := e.(type) {
	case *ast.Identifier:
		r.named[n.Value] = true
		if value, isLocal := r.locals[n.Value]; isLocal {
			if r.called > 0 && r.depthOf(n.Value) < r.calledDepth && r.everOf().assigned[n.Value] {
				// In the body of a function: the local is what it is
				// when the function is called.
				r.cannotSay("names %s, which %s", n.Value, effectAssignedAndCalled)
				return n
			}
			// A local of the effect is its value.
			r.reads++
			return r.typed(cloneExpression(value), r.localTypes[n.Value], n.Value)
		}
		if why, isUnsaid := r.unsaid[n.Value]; isUnsaid {
			// A name the effect binds, or one whose value the reader
			// cannot say, is no name of the guard, unless the kept text
			// binds it itself.
			if !r.owns(n.Value) {
				r.cannotSay("names %s, which %s", n.Value, why)
			}
			return n
		}
		if _, hidden := r.declaredIn["data"]; n.Value == "data" && !hidden {
			switch {
			case r.called > 0 && len(r.everOf().parts) > 0:
				r.cannotSay("reads the record whole, which %s", effectStoredAndCalled)
			case len(r.parts) > 0:
				// The record as a whole, after a store into it: the guard
				// has the record before the effect.
				r.cannotSay("reads the record whole, which %s", r.whole())
			}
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
		if form, field, _, binder, predicate, isForm := quantifierCallFull(n); isForm && field != "" {
			return r.form(n, form, binder, predicate)
		}
		if callee, named := n.Function.(*ast.Identifier); named {
			r.named[callee.Value] = true
			// A name the effect declares is no name of the guard: a
			// function of the effect, a local that holds one, an arm's
			// binder. One that the kept text binds itself is the text's.
			if why, isUnsaid := r.unsaid[callee.Value]; isUnsaid {
				if !r.owns(callee.Value) {
					r.cannotSay("calls %s, which %s", callee.Value, why)
				}
			} else if _, declared := r.declaredIn[callee.Value]; declared && !r.owns(callee.Value) {
				r.cannotSay("calls %s, which is a local of the effect", callee.Value)
			}
		} else {
			n.Function = r.visit(n.Function)
		}
		// A call of a function of the program stores nothing of the
		// effect's: the record and the locals are values, and a reference
		// to one is seen where it is taken. The builtin `view` is handed
		// one that nothing is stored through (lends).
		r.viewed = r.lends(n)
		for i := range n.Arguments {
			n.Arguments[i] = r.visit(n.Arguments[i])
		}
		return n
	case *ast.PrefixExpression:
		if n.Operator != "&" {
			n.Right = r.visit(n.Right)
			return n
		}
		// A reference to a place. What is done through it the reader does
		// not follow: the place is not said from here on, and a text the
		// reader keeps cannot take one to what is not its own (refer). The
		// reference itself stores nothing, and it is one to the place of
		// the record before the effect only where no statement before it
		// gave the place its value. Under the builtin `view` nothing is
		// done through it but reads (lends): the place stays said, and
		// the text may be kept.
		readOnly := r.viewed == n
		r.viewed = nil
		root := rootName(n.Right)
		_, hidden := r.declaredIn["data"]
		ofRecord := root == "data" && !hidden
		if !ofRecord && root != "" && r.kept != noDepth && r.depthOf(root) > r.kept {
			// A name the kept text declares itself: the reference is to
			// its storage, so the name stays as written, here and from
			// here on, and is not the value it was given.
			delete(r.locals, root)
			r.unsaid[root] = effectReferred
			r.assigned[root] = true
			n.Right = r.visit(n.Right)
			return n
		}
		reads, cannot, refused := r.reads, r.cannot, len(r.out.refusals)
		n.Right = r.visit(n.Right)
		switch {
		case r.cannot > cannot || len(r.out.refusals) > refused:
			// The place is one the reader could not say already.
		case r.reads > reads:
			r.cannotSay("takes a reference to a place that the statements before it give its value")
		case readOnly:
			// A view of a place that is what the guard has of it.
			r.lent++
		case ofRecord:
			r.refer(0, "the record")
		case root != "":
			r.refer(r.depthOf(root), root)
		}
		switch {
		case readOnly:
		case ofRecord:
			r.unfollow(effectReference)
		case root != "":
			delete(r.locals, root)
			r.unsaid[root] = effectReferred
			r.assigned[root] = true
		}
		return n
	case *ast.FunctionLiteral:
		// A function written in an expression: its parameters are its
		// own, and its body runs when it is called (function).
		var parameters []string
		for _, argument := range n.Arguments {
			if argument != nil {
				parameters = append(parameters, argument.Value)
			}
		}
		r.function(parameters, func() {
			if n.Body != nil {
				r.block(n.Body)
			}
		})
		return n
	case *ast.QuantifierExpression:
		// `forall (binders) { body }` and `exists`: the binders are the
		// quantifier's, and may be spelled as an outer name is. The body
		// is evaluated once for each assignment of them, so it is read as
		// a loop's is (twice).
		r.inBranch(func() {
			for _, binder := range n.Binders {
				if binder != nil && binder.Name != nil {
					r.bind(binder.Name.Value, effectBinder)
				}
			}
			if n.Body == nil {
				return
			}
			r.twice(func() {
				copied, _ := cloneExpression(n.Body).(*ast.BlockExpression)
				r.fields(reflect.ValueOf(copied))
			}, func() { r.fields(reflect.ValueOf(n.Body)) })
		})
		return n
	case *ast.RecordLiteral:
		// A record literal holds the value of a field twice, in the order
		// of its fields and in a map by name, and a copy of one holds two
		// nodes: the value is read once, and both hold what stands for it.
		for i := range n.FieldOrder {
			field := &n.FieldOrder[i]
			field.Value = r.visit(field.Value)
			field.Manifest = r.visit(field.Manifest)
			if _, held := n.Fields[field.Name]; held {
				n.Fields[field.Name] = field.Value
			}
		}
		if len(n.FieldOrder) == 0 {
			for _, name := range n.FieldNames() {
				n.Fields[name] = r.visit(n.Fields[name])
			}
		}
		return n
	case *ast.MatchExpression:
		// A conditional or a match: the scrutinee, then its arms, of
		// which the effect runs one (alternatives), each a branch in
		// which the names of its pattern are the arm's.
		n.Scrutinee = r.visit(n.Scrutinee)
		r.alternatives(len(n.Arms), func(i int) {
			arm := n.Arms[i]
			if arm == nil {
				return
			}
			r.inBranch(func() {
				for _, name := range patternNames(arm.Pattern) {
					r.bind(name, effectArm)
				}
				blind := r.blind
				if kind := patternKind(arm.Pattern); kind != nil {
					// A pattern of a kind that is not on the list may
					// bind any name of its arm.
					said := fmt.Sprintf("a pattern of a kind the projection does not read (%T)", kind)
					r.cannotSay("holds %s", said)
					r.blind = "stands under " + said
				}
				arm.Body = r.visit(arm.Body)
				r.blind = blind
			})
		})
		return n
	}
	// Any other kind on the list holds operands, and nothing else.
	r.fields(reflect.ValueOf(e))
	return e
}

// fields reads what a node holds, for the nodes visit has no case of:
// its expressions from left to right, and a block as a branch (block). A
// statement outside a block is read as one in a branch of its own.
func (r *effectReader) fields(v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if v.CanInterface() {
			switch n := v.Interface().(type) {
			case *ast.IndexExpression:
				// A path of the record that stands where no other
				// expression can be put, as the target of a store does:
				// it is read for its indexes, which have their bounds.
				if _, isPath := r.shape(n); isPath {
					r.pathIndexes(n)
					return
				}
			case *ast.BlockStatement:
				r.block(n)
				return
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
			if stmt, isStatement := v.Interface().(ast.Statement); isStatement {
				r.inBranch(func() { r.statement(stmt) })
				return
			}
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
		outer, outerText, kept := r.index, r.indexText, r.kept
		// The bound of the index stands in the line's guard: what the
		// index binds itself is its own, and nothing else the effect
		// binds is a name there.
		r.index, r.indexText, r.kept = n.Index, n.Index.String(), len(r.scopes)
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
		if r.blind != "" {
			r.refuse("%s", r.blind)
		}
		use := dataIndex{index: n.Index, inOrder: r.reads > reads, written: r.index, writtenAs: r.indexText}
		r.index, r.indexText, r.kept = outer, outerText, kept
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
// or under it, and a statement after which no path is said (unfollow)
// leave the path unsaid, each with what is said of the read; a later
// store of the path itself, with a value the reader can say, is its
// value again.
func (r *effectReader) read(path *ast.IndexExpression, shape string, indexes []ast.Expression) ast.Expression {
	if r.called > 0 && r.everStores(shape) {
		// In the body of a function: the path is what it is when the
		// function is called.
		r.cannotRead(shape, effectStoredAndCalled)
		return path
	}
	var result ast.Expression = path
	unsaid, whenCalled := "", ""
	for _, part := range r.parts {
		switch {
		case part.called && (part.shape == shape || part.shape == "data" || under(shape, part.shape) || under(part.shape, shape)):
			// A store that a function makes when it is called: nothing
			// after it says the path again.
			whenCalled = part.why
		case part.shape == shape:
			if part.unsaid {
				unsaid = part.why
				continue
			}
			conditions, never := r.sameIndexes(indexes, part.indexes)
			switch {
			case never:
				// Another element, by two constants.
			case len(conditions) == 0:
				// The path itself: its value from here on.
				r.reads++
				result, unsaid = r.typed(cloneExpression(part.value), r.m.dataPathType(path), shape), ""
			default:
				r.reads++
				result = r.s.cond(r.s.and(conditions...), r.typed(cloneExpression(part.value), r.m.dataPathType(path), shape), result)
			}
		case part.shape == "data":
			// A statement after which no path is said.
			unsaid = part.why
		case under(shape, part.shape):
			// A store of the whole that the path reads a part of.
			unsaid = effectPartOf
		case under(part.shape, shape):
			// A store into what the path reads whole.
			unsaid = effectHasPart
		}
	}
	if whenCalled != "" {
		unsaid = whenCalled
	}
	if unsaid != "" {
		r.cannotRead(shape, unsaid)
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

// cannotRead says that the reader cannot say a path where it stands,
// with why: one a statement in a branch or a loop may have stored, one
// stored as a whole and read in part, or any after a statement the reader
// does not follow.
func (r *effectReader) cannotRead(shape, why string) {
	if r.index == nil && r.out.unreadable == "" {
		r.out.unreadable, r.out.unreadableWhy = shape, why
	}
	r.cannotSay("reads %s, which %s", shape, why)
}

// form reads a quantifier form of the projection, `count`, `all`, `any`
// or `none` over a field of the record, with its binder and its predicate
// where it has them (docs/spec/112-protocols.md section 1). The projection
// writes the form as a call of a helper that it finds by the form's text
// and that takes the record whole, so the form stays as written. It reads
// the field it folds and what its predicate reads: it is evaluated over
// the record before the effect only where no statement before it stored
// any of that. The binder is the form's own. The form is read on a copy,
// which finds the indexes of the predicate and what the reads would be.
func (r *effectReader) form(n *ast.InvocationExpression, form, binder string, predicate ast.Expression) ast.Expression {
	copied, _ := cloneExpression(n).(*ast.InvocationExpression)
	reads := r.reads
	r.visit(copied.Arguments[0])
	if predicate != nil && binder != "" && len(copied.Arguments) == 3 {
		r.inBranch(func() {
			r.bind(binder, effectBinder)
			r.visit(copied.Arguments[2])
		})
	}
	if r.reads > reads {
		r.cannotSay("reads through %s what a statement before it stored, and %s is evaluated over the record whole", form, form)
	}
	return n
}

// guardStores is what guardBounds tells of an index of a guard whose text
// holds a statement that stores or assigns (holdsAStore), where it tells
// the name of a quantifier's binder of another.
const guardStores = "a statement that stores or assigns"

// holdsAStore reports an expression that holds a statement which stores
// into something, or assigns a name, that the expression does not declare
// itself. The bound of an index is the index's text written again, and
// the guard of a line is evaluated on the record its effect runs on: a
// bound that held such a statement would make the store before the index
// makes it again.
func holdsAStore(e ast.Expression) bool {
	own := map[string]bool{}
	var touched []string
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if v.IsNil() {
				return
			}
			if v.Kind() == reflect.Pointer {
				switch n := v.Interface().(type) {
				case *ast.VariableDeclaration:
					own[nameOf(n.Name)] = true
				case *ast.AssignmentStatement:
					touched = append(touched, nameOf(n.Name))
				case *ast.IndexAssignmentStatement:
					root := ""
					if n.Target != nil {
						root = rootName(n.Target)
					}
					touched = append(touched, root)
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(e))
	for _, name := range touched {
		if !own[name] {
			return true
		}
	}
	return false
}

// guardRefers is what guardBounds tells of an index of a guard whose text
// takes a reference to what it does not declare itself (takesAReference).
const guardRefers = "a reference"

// takesAReference reports an expression that takes a reference, `&place`,
// to something it does not declare itself: the record, a name of the
// program, a name the guard binds around it. What a call does through a
// reference is done where the reference is taken, and the bound of an
// index is the index's text written again: `when data.more[swap(span(
// &data.cells), to)] == 0` made the call in the bound and again in the
// guard, on the same record, and the second call read what the first had
// stored. The place that the builtin `view` is handed is read twice and
// nothing else (lends), unless the expression declares a `view` of its
// own that a call may reach.
func takesAReference(e ast.Expression) bool {
	own := map[string]bool{}
	var referred, viewed []string
	lent := map[*ast.PrefixExpression]bool{}
	declaresView := false
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if v.IsNil() {
				return
			}
			if v.Kind() == reflect.Pointer {
				switch n := v.Interface().(type) {
				case *ast.VariableDeclaration:
					own[nameOf(n.Name)] = true
					if nameOf(n.Name) == viewBuiltin && !plainValue(n.Type) {
						declaresView = true
					}
				case *ast.FunctionStatement:
					if nameOf(n.Name) == viewBuiltin {
						declaresView = true
					}
				case *ast.InvocationExpression:
					if operand := viewOperand(n); operand != nil {
						lent[operand] = true
					}
				case *ast.PrefixExpression:
					if root := rootName(n.Right); n.Operator == "&" && root != "" {
						if lent[n] {
							viewed = append(viewed, root)
						} else {
							referred = append(referred, root)
						}
					}
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(e))
	if declaresView {
		referred = append(referred, viewed...)
	}
	for _, name := range referred {
		if !own[name] {
			return true
		}
	}
	return false
}

// syncRecordFields makes the two places a record literal holds a field's
// value in hold one node again, in every record literal of an expression:
// the map by name is given what the order of the fields holds. A copy of
// an expression copies each of the two, so a rewrite of one is not one of
// the other; and the checker and the backends read the map.
func syncRecordFields(e ast.Expression) {
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer, reflect.Interface:
			if v.IsNil() {
				return
			}
			if literal, isRecord := v.Interface().(*ast.RecordLiteral); isRecord && v.Kind() == reflect.Pointer {
				for i := range literal.FieldOrder {
					field := &literal.FieldOrder[i]
					if _, held := literal.Fields[field.Name]; held {
						literal.Fields[field.Name] = field.Value
					}
				}
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(e))
}

// under reports that shape is a path below prefix.
func under(shape, prefix string) bool {
	return len(shape) > len(prefix) && strings.HasPrefix(shape, prefix) && (shape[len(prefix)] == '.' || shape[len(prefix)] == '[')
}

// adopt gives an expression that another builder wrote the tokens of this
// one: every token the other minted is minted anew here, in the order the
// expression is walked. The other builder is one whose text is not all
// used, and what is left out mints nothing here. A copy of a node the
// other wrote that stands twice in the text takes tokens of its own each
// time, so no two nodes of a function share one (synth).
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
					v.Set(reflect.ValueOf(s.tok(tok.TokenKind, tok.Literal)))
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
	// The walk reaches the value of a record literal's field through the
	// order of the fields; the map by name is given the same node.
	syncRecordFields(e)
	return e
}
