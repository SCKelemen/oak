package compiler

// static_assert (docs/spec/40-records.md section 6b): a compile-time claim,
// decided here, in the Check stage, by Oak itself. Handing the claim to the
// C compiler as a C constant expression, which was the whole implementation,
// left it unchecked by `oak vet` and by every lane that emits no C, and let
// C's integer promotion decide it: `u8(200) + u8(100) > u8(250)` held (the
// sum is 44 in Oak) and `u8(255) + u8(1) == u8(0)` did not.
//
// The claim is evaluated by the interpreter under the checker's recorded
// widths, the evaluator that folds a constant initializer on every lane
// (constantGlobals), so its arithmetic is the program's
// (docs/spec/20-types.md section 11.1). The layout numbers it reads are the
// layout model's (compiler/layout_queries.go). A false claim, and a claim
// that cannot be evaluated, is one OAK-R0302 at the claim, before any
// backend runs: `oak vet`, every build lane, the tests and the prover report
// the same diagnostic.
//
// One arithmetic decides a claim, or none does. An operator over untyped
// literals takes its type from where it stands
// (docs/spec/25-type-inference.md section 3a), and not every reading of it
// gives that value: `2147483647 + 1` is 2147483648 beside an i64 and wraps
// at `int`, the type an untyped literal has by default and the type the C
// backend still computes such an operator in. A claim that rests on an
// operator with more than one reading is refused (untypedReadings); the
// author gives a literal its type.
//
// A claim that holds leaves nothing behind. Its statement is removed, so
// no lane has to know the form: the native lanes lower a function that
// states one, the WebAssembly profile admits a module that states one, and
// the interpreter loads it. Where removing the statement could change what
// its block yields (the claim ends a block whose value would then be the
// statement before it, or sits in an expression position) the claim stays,
// decided: its argument becomes the literal `true`.

import (
	"fmt"
	"reflect"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeStaticAssert reports a static_assert whose claim is false under Oak's
// arithmetic and layout model, or that cannot be evaluated at compile time:
// an operation in it traps, or it reads the layout of a type the layout
// model cannot place.
const CodeStaticAssert = "OAK-R0302"

// decideStaticAsserts answers the checker's recorded layout queries from
// the layout model, then decides every static_assert of a checked program.
// It returns one diagnostic for each claim that does not hold, and removes
// the claims that do (see the file comment).
func decideStaticAsserts(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil || tc == nil {
		return nil
	}
	decider := &staticAsserts{tc: tc, root: root, reported: map[string]bool{}, bodies: map[*ast.BlockStatement]bool{}}
	// Every recorded query takes its number here, the ones outside a claim
	// too: the interpreter reads them (object.Environment.LayoutValue) and
	// the C backend asserts them against the C compiler. The model is built
	// only when the program asks a layout question.
	tc.AnswerLayoutQueries(func(query typechecker.LayoutQuery) (uint32, bool) {
		value, err := decider.layout().answer(query)
		return value, err == nil
	})
	var kept []ast.Statement
	for i, statement := range root.Statements {
		holds := false
		function, isFunction := statement.(*ast.FunctionStatement)
		switch call, isClaim := claimStatement(statement); {
		case isFunction && len(function.TypeParams) > 0:
			// A template is not a program: its specializations are
			// separate statements, each checked with concrete types and
			// each with layout answers of its own, since the checker
			// records a query under the specialization's token context.
		case isClaim:
			holds = decider.decide(call)
		default:
			decider.function = function
			decider.walk(reflect.ValueOf(statement))
			decider.function = nil
		}
		if holds {
			// A top-level claim that holds is no part of the program.
			if kept == nil {
				kept = append(make([]ast.Statement, 0, len(root.Statements)-1), root.Statements[:i]...)
			}
			continue
		}
		if kept != nil {
			kept = append(kept, statement)
		}
	}
	if kept != nil {
		root.Statements = kept
	}
	return decider.diagnostics
}

// staticAsserts is the state of one pass over a program's claims.
type staticAsserts struct {
	tc          *typechecker.TypeChecker
	root        *ast.Program
	model       *layoutModel
	env         *object.Environment
	exact       *object.Environment // no widths: the interpreter's untyped 64-bit integers
	atInt       *object.Environment // every operator at the default literal type
	diagnostics []*diagnostic.Diagnostic
	// reported holds the diagnostics already made, by place and text: a
	// helper inlined into its callers states its claim once per copy.
	reported map[string]bool
	// bodies are the blocks that are a function's whole body.
	bodies map[*ast.BlockStatement]bool
	// function is the top-level function whose body is being walked. A
	// specialization of a template shares the template's source positions
	// with every other one, so a diagnostic in it names the instantiation.
	function *ast.FunctionStatement
}

func (d *staticAsserts) layout() *layoutModel {
	if d.model == nil {
		d.model = newLayoutModel(d.root, d.tc)
	}
	return d.model
}

// environment is the evaluator's scope for a claim: nothing is bound, since
// a claim names no binding (typechecker.checkStaticAssert), and the
// checker's widths and the layout answers are installed.
func (d *staticAsserts) environment() *object.Environment {
	if d.env == nil {
		d.env = object.NewEnvironment()
		d.env.SetCheckedTypes(d.tc)
	}
	return d.env
}

// claimOf recognizes a call `static_assert(claim)`.
func claimOf(expr ast.Expression) (*ast.InvocationExpression, bool) {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall || call == nil || len(call.Arguments) != 1 || call.Arguments[0] == nil {
		return nil, false
	}
	callee, isName := call.Function.(*ast.Identifier)
	if !isName || callee.Value != "static_assert" {
		return nil, false
	}
	return call, true
}

// claimStatement recognizes a statement that is nothing but a claim.
func claimStatement(statement ast.Statement) (*ast.InvocationExpression, bool) {
	expression, isExpression := statement.(*ast.ExpressionStatement)
	if !isExpression || expression == nil {
		return nil, false
	}
	return claimOf(expression.Expression)
}

// walk finds every claim under v. A claim that is a statement of a block is
// handled by block; any other is in an expression position.
func (d *staticAsserts) walk(v reflect.Value) {
	switch v.Kind() {
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		if expr, isExpr := v.Interface().(ast.Expression); isExpr {
			if call, isClaim := claimOf(expr); isClaim {
				d.decide(call)
				return
			}
		}
		d.walk(v.Elem())
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if function, isFunction := v.Interface().(*ast.FunctionStatement); isFunction {
			if body, isBody := function.Body.(*ast.BlockExpression); isBody && body != nil && body.Block != nil {
				d.bodies[body.Block] = true
			}
		}
		if block, isBlock := v.Interface().(*ast.BlockStatement); isBlock {
			d.block(block)
			return
		}
		d.walk(v.Elem())
	case reflect.Struct:
		if v.Type() == tokenType {
			return
		}
		for i := 0; i < v.NumField(); i++ {
			if v.Type().Field(i).IsExported() {
				d.walk(v.Field(i))
			}
		}
	case reflect.Slice:
		for i := 0; i < v.Len(); i++ {
			d.walk(v.Index(i))
		}
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			d.walk(iter.Value())
		}
	}
}

// block decides the claims among a block's statements and removes each one
// that holds. A claim that ends the block yields the block's value, the
// unit value, so it is removed only where the block still yields unit
// without it (endsInUnit); otherwise the statement before it would become
// the block's value.
func (d *staticAsserts) block(block *ast.BlockStatement) {
	var kept []ast.Statement
	for i, statement := range block.Statements {
		call, isClaim := claimStatement(statement)
		if !isClaim {
			d.walk(reflect.ValueOf(statement))
		} else if d.decide(call) {
			before := kept
			if before == nil {
				before = block.Statements[:i]
			}
			if i != len(block.Statements)-1 || endsInUnit(before, d.bodies[block]) {
				if kept == nil {
					kept = append(make([]ast.Statement, 0, len(block.Statements)-1), block.Statements[:i]...)
				}
				continue
			}
		}
		if kept != nil {
			kept = append(kept, statement)
		}
	}
	if kept != nil {
		block.Statements = kept
	}
}

// endsInUnit reports whether a block made of these statements plainly
// yields the unit value: it ends in an assignment or a loop, or it is a
// function's body and empty. Every lane takes those forms as written
// (`f: (): () { }`); any other ending, an expression statement above all,
// may carry a value, and the claim after it stays.
func endsInUnit(statements []ast.Statement, functionBody bool) bool {
	if len(statements) == 0 {
		return functionBody
	}
	switch statements[len(statements)-1].(type) {
	case *ast.AssignmentStatement, *ast.IndexAssignmentStatement, *ast.WhileStatement:
		return true
	}
	return false
}

// decide evaluates one claim and reports whether it holds. A claim that
// holds is rewritten to `static_assert(true)`, so whatever still reaches a
// backend states a decided fact rather than an expression for that backend
// to evaluate in its own arithmetic.
func (d *staticAsserts) decide(call *ast.InvocationExpression) bool {
	claim := call.Arguments[0]
	if literal, isLiteral := claim.(*ast.Boolean); isLiteral && literal.Value {
		return true
	}
	// Every layout number the claim reads must have an answer: a claim over
	// a type the model cannot place is not a claim Oak can decide, and it
	// is never left for the C compiler to decide instead.
	var facts []string
	var unplaced error
	d.layoutQueries(claim, func(query typechecker.LayoutQuery) {
		if !query.Answered {
			if _, err := d.layout().answer(query); err != nil && unplaced == nil {
				unplaced = fmt.Errorf("%s has no value in Oak's layout model: %w", renderLayoutQuery(query), err)
			}
			return
		}
		fact := fmt.Sprintf("%s is %d", renderLayoutQuery(query), query.Value)
		for _, earlier := range facts {
			if earlier == fact {
				return
			}
		}
		facts = append(facts, fact)
	})
	if unplaced != nil {
		d.undecided(claim, unplaced.Error(), nil)
		return false
	}
	if readings := d.untypedReadings(claim); readings != "" {
		d.undecided(claim, readings, facts)
		return false
	}
	switch result := evaluator.Eval(claim, d.environment()).(type) {
	case *object.Boolean:
		if !result.Value {
			detail := d.render(claim) + " is false"
			if why := d.explain(claim); why != "" {
				detail += ": " + why
			}
			d.report(claim, "failed", detail, facts)
			return false
		}
	case *object.Error:
		d.undecided(claim, fmt.Sprintf("evaluating %s stops with: %s", d.render(claim), result.Message), facts)
		return false
	default:
		kind := "nothing"
		if result != nil {
			kind = string(result.Type())
		}
		d.undecided(claim, fmt.Sprintf("%s evaluates to %s, not to a Bool", d.render(claim), kind), facts)
		return false
	}
	decided := &ast.Boolean{Token: decidedToken(claim), Value: true}
	// The checker types the literal, so a lane that asks for the type of
	// every expression by position finds it (TypeChecker.ExpressionTypeAt).
	d.tc.CheckExpression(decided)
	call.Arguments[0] = decided
	return true
}

// decidedToken is the token of the literal `true` that stands for a decided
// claim, at the claim's own position.
func decidedToken(claim ast.Expression) token.Token {
	tok, _ := ast.ExpressionToken(claim)
	tok.TokenKind = token.TRUE
	tok.Literal = "true"
	tok.Synthetic = true
	return tok
}

// untypedReadings finds an operator over untyped literals in the claim that
// does not have one value, and says what its values are; "" when every
// such operator has one.
//
// A literal-only expression takes its type from its context, and the
// interpreter evaluates it at the width the checker recorded there. That
// is the claim's value only if nothing else could be: the same expression
// computed exactly, and computed at `int` when every literal in it fits
// `int` (the reading it has with no context, and the one the C backend
// emits for a literal-only operator, docs/notes/v1-review-2026-11/
// redteam-arith-types.md finding 3). Where the readings differ, a claim
// decided with one of them would be contradicted by a program computing
// another, so the claim is not decided. A bare literal has one reading:
// the checker holds it to its type's range.
func (d *staticAsserts) untypedReadings(expr ast.Expression) string {
	if typechecker.IsLiteralOnlyExpression(expr) {
		if _, bare := expr.(*ast.IntegerLiteral); bare {
			return ""
		}
		return d.literalReadings(expr)
	}
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		return d.untypedReadings(e.Right)
	case *ast.InfixExpression:
		if readings := d.untypedReadings(e.Left); readings != "" {
			return readings
		}
		return d.untypedReadings(e.Right)
	case *ast.InvocationExpression:
		if _, isQuery := d.layoutQuery(e); isQuery {
			return ""
		}
		for _, argument := range e.Arguments {
			if readings := d.untypedReadings(argument); readings != "" {
				return readings
			}
		}
	}
	return ""
}

// literalReadings evaluates one literal-only expression three ways, each
// with the interpreter: at the widths the checker recorded for it, with no
// widths at all (exactly, in 64 bits), and at `int`.
func (d *staticAsserts) literalReadings(expr ast.Expression) string {
	here, isInteger := evaluator.Eval(expr, d.environment()).(*object.Integer)
	if !isInteger {
		// A trap is reported when the claim itself is evaluated.
		return ""
	}
	if d.exact == nil {
		d.exact = object.NewEnvironment()
		d.atInt = object.NewEnvironment()
		defaultType := d.tc.FixedWidthName("int")
		d.atInt.SetArithmeticWidths(func(token.Token) (string, bool) { return defaultType, true })
	}
	typed := "where it stands"
	if tok, positioned := ast.ExpressionToken(expr); positioned {
		if name, recorded := d.tc.ArithmeticType(tok); recorded {
			typed = "at " + name
		}
	}
	differs := func(reading object.Object, name string) string {
		value := "no value"
		switch r := reading.(type) {
		case *object.Integer:
			if r.Value == here.Value {
				return ""
			}
			value = r.Inspect()
		case *object.Error:
			value = "a trap (" + r.Message + ")"
		}
		return fmt.Sprintf("%s is arithmetic over untyped literals and has more than one value: %s %s, %s %s; give one of its literals a type (docs/spec/25-type-inference.md section 3a)",
			d.render(expr), here.Inspect(), typed, value, name)
	}
	if readings := differs(evaluator.Eval(expr, d.exact), "exactly"); readings != "" {
		return readings
	}
	if d.literalsFitInt(expr) {
		return differs(evaluator.Eval(expr, d.atInt), "at int, the type of an untyped literal")
	}
	return ""
}

// literalsFitInt reports whether every literal of a literal-only expression
// is in the range of `int`, so the expression can be computed at `int`.
func (d *staticAsserts) literalsFitInt(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		bits, err := strconv.Atoi(strings.TrimPrefix(d.tc.FixedWidthName("int"), "i"))
		return err == nil && !e.Wide && e.Value >= 0 && (bits >= 64 || e.Value < int64(1)<<(bits-1))
	case *ast.PrefixExpression:
		return d.literalsFitInt(e.Right)
	case *ast.InfixExpression:
		return d.literalsFitInt(e.Left) && d.literalsFitInt(e.Right)
	}
	return false
}

// undecided reports a claim Oak cannot evaluate, with the reason.
func (d *staticAsserts) undecided(claim ast.Expression, reason string, facts []string) {
	d.report(claim, "cannot be decided at compile time", reason, facts)
}

// report records one diagnostic at the claim, once per place and text:
// `static_assert failed: ...`, or `static_assert in f[u64] failed: ...`
// for a claim in a specialization of the template f, which is written once
// and decided once for each instantiation.
func (d *staticAsserts) report(claim ast.Expression, verdict, detail string, facts []string) {
	subject := "static_assert"
	if d.function != nil && d.function.Name != nil {
		if instantiation, specialized := d.tc.FunctionInstantiation(d.function.Name.Value); specialized {
			subject += " in " + instantiation.ADT + "[" + strings.Join(instantiation.Args, ", ") + "]"
		}
	}
	title := subject + " " + verdict + ": " + detail
	diag := diagnostic.NewDiagnosticFromNodeWithCode(claim, "compiler", CodeStaticAssert, title)
	if diag.Package == "" && strings.HasPrefix(diag.File, "inline:") {
		// A copy of the claim in an inlined helper carries a context of its
		// own, so the checker's position-keyed facts stay apart
		// (compiler/inline.go). In a single-source build that context is
		// all the token has, and it is not a file: the claim was written
		// where its line and column say.
		diag.File = ""
	}
	if len(facts) != 0 {
		diag.AddNote("Oak's layout model (docs/spec/40-records.md section 6b): " + strings.Join(facts, ", "))
	}
	key := fmt.Sprintf("%s\x00%s\x00%d:%d\x00%s", diag.Package, diag.File, diag.Range.Start.Line, diag.Range.Start.Character, title)
	if d.reported[key] {
		return
	}
	d.reported[key] = true
	d.diagnostics = append(d.diagnostics, diag)
}

// layoutQueries visits the recorded query of every layout builtin a claim
// reads. A claim is built from literals, primitive constructors, operators
// and the layout builtins only (typechecker.checkStaticAssert).
func (d *staticAsserts) layoutQueries(expr ast.Expression, visit func(typechecker.LayoutQuery)) {
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		d.layoutQueries(e.Right, visit)
	case *ast.InfixExpression:
		d.layoutQueries(e.Left, visit)
		d.layoutQueries(e.Right, visit)
	case *ast.InvocationExpression:
		if query, isQuery := d.layoutQuery(e); isQuery {
			visit(query)
			return
		}
		for _, argument := range e.Arguments {
			d.layoutQueries(argument, visit)
		}
	}
}

// layoutQuery reads the query the checker recorded for a rewritten layout
// builtin call.
func (d *staticAsserts) layoutQuery(call *ast.InvocationExpression) (typechecker.LayoutQuery, bool) {
	callee, isName := call.Function.(*ast.Identifier)
	if !isName {
		return typechecker.LayoutQuery{}, false
	}
	switch callee.Value {
	case "size_of", "align_of", "offset_of":
		return d.tc.LayoutQueryAt(callee.Token)
	}
	return typechecker.LayoutQuery{}, false
}

// renderLayoutQuery spells a recorded query as the source does.
func renderLayoutQuery(query typechecker.LayoutQuery) string {
	return fmt.Sprintf("%s[%s](%s)", query.Kind, query.TypeName, query.Field)
}

// render spells a claim for a diagnostic: the source's own form, with a
// nested operator in parentheses. The checker rewrote `size_of[T]()` to a
// plain call, so a layout builtin is spelled from its recorded query.
func (d *staticAsserts) render(expr ast.Expression) string {
	operand := func(e ast.Expression) string {
		if _, isInfix := e.(*ast.InfixExpression); isInfix {
			return "(" + d.render(e) + ")"
		}
		return d.render(e)
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		if e.Token.Literal != "" {
			return e.Token.Literal
		}
		return strconv.FormatInt(e.Value, 10)
	case *ast.Boolean:
		return strconv.FormatBool(e.Value)
	case *ast.PrefixExpression:
		if _, nested := e.Right.(*ast.PrefixExpression); nested {
			return e.Operator + "(" + d.render(e.Right) + ")"
		}
		return e.Operator + operand(e.Right)
	case *ast.InfixExpression:
		return operand(e.Left) + " " + e.Operator + " " + operand(e.Right)
	case *ast.InvocationExpression:
		if query, isQuery := d.layoutQuery(e); isQuery {
			return renderLayoutQuery(query)
		}
		arguments := make([]string, 0, len(e.Arguments))
		for _, argument := range e.Arguments {
			arguments = append(arguments, d.render(argument))
		}
		return e.Function.String() + "(" + strings.Join(arguments, ", ") + ")"
	}
	return expr.String()
}

// explain says why a false claim is false, as far as its shape tells: the
// two sides of a comparison, or the conjunct that fails.
func (d *staticAsserts) explain(claim ast.Expression) string {
	infix, isInfix := claim.(*ast.InfixExpression)
	if !isInfix {
		return ""
	}
	switch infix.Operator {
	case "==", "!=", "<", "<=", ">", ">=":
		left, right := d.value(infix.Left, infix), d.value(infix.Right, infix)
		if left == "" || right == "" {
			return ""
		}
		return fmt.Sprintf("the left side is %s and the right side is %s", left, right)
	case "&&":
		for _, conjunct := range []ast.Expression{infix.Left, infix.Right} {
			result, isBool := evaluator.Eval(conjunct, d.environment()).(*object.Boolean)
			if !isBool {
				return ""
			}
			if !result.Value {
				why := fmt.Sprintf("%s is false", d.render(conjunct))
				if deeper := d.explain(conjunct); deeper != "" {
					why += ": " + deeper
				}
				return why
			}
		}
	}
	return ""
}

// value evaluates one side of a comparison and prints what the evaluator
// computed. The interpreter carries an integer in 64 signed bits, so a u64
// above 2^63 is printed as the unsigned number it is; every narrower value
// is printed as it stands.
func (d *staticAsserts) value(side ast.Expression, comparison *ast.InfixExpression) string {
	switch result := evaluator.Eval(side, d.environment()).(type) {
	case *object.Integer:
		typeName, _ := d.tc.ArithmeticType(comparison.Token)
		if typeName == "" {
			if tok, positioned := ast.ExpressionToken(side); positioned {
				if typ, known := d.tc.ExpressionTypeAt(tok); known && typ != nil {
					typeName = d.tc.FixedWidthName(typ.String())
				}
			}
		}
		if typeName == "u64" {
			return strconv.FormatUint(uint64(result.Value), 10)
		}
		return result.Inspect()
	case *object.Error:
		return ""
	case nil:
		return ""
	default:
		return result.Inspect()
	}
}
