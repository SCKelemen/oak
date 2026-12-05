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
// One arithmetic decides a claim, or none does. Untyped literals take
// their type from where they stand (docs/spec/25-type-inference.md section
// 3a), and the interpreter wraps an operator over them at that type, as
// every lane computes it. A few operations on literals alone were the
// exception when this stage was written: the C backend emitted them as
// written and the C compiler computed another value, so that `-(-128)`
// beside an i8 was -128 in Oak and 128 in the emitted C. A claim that
// rests on one is refused (untypedReadings lists them, and says which of
// them the backend computes as the interpreter does since); the author
// gives a literal its type.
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
	"math"
	"math/big"
	"reflect"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/stats"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeStaticAssert reports a static_assert whose claim is false under Oak's
// arithmetic and layout model, or that cannot be evaluated at compile time:
// an operation in it traps, or it reads the layout of a type the layout
// model cannot place.
const CodeStaticAssert = "OAK-R0302"

// CodeLayoutQuery reports a layout builtin, outside a claim, that asks
// about a type Oak's layout model cannot place (docs/spec/40-records.md
// section 6b): `size_of[string]()`, or the size of a record that holds a
// string. The builtin has no number there, on any lane, so it is refused
// instead of being left to the C compiler's `sizeof`.
const CodeLayoutQuery = "OAK-R0303"

// decideStaticAsserts answers the checker's recorded layout queries from
// the layout model, then decides every static_assert of a checked program.
// It returns one diagnostic for each claim that does not hold and for each
// layout builtin the model has no answer for, and removes the claims that
// hold (see the file comment).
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
	// literalOnly answers which operators of a claim are over literals
	// alone, as the backend folds them (typechecker.LiteralOnly), and
	// untyped keeps the answers of isUntyped. The pass reads the claims
	// and rewrites none.
	literalOnly typechecker.LiteralOnly
	untyped     typechecker.OperatorAnswers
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
			if call, isCall := expr.(*ast.InvocationExpression); isCall {
				d.unplaced(call)
			}
		}
		d.walk(v.Elem())
	case reflect.Pointer:
		if v.IsNil() {
			return
		}
		if function, isFunction := v.Interface().(*ast.FunctionStatement); isFunction {
			// A template declared in a body is not a program either: its
			// claims are decided in its specializations, where
			// `size_of[T]()` has a value (templateOfBody).
			if templateOfBody(function) {
				return
			}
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
		d.undecided(claim, unplaced.Error(), nil, builtinTypeNote(unplaced))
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

// untypedArithmetic is what one pass over a claim finds of the arithmetic
// it does on untyped literals alone, as the C backend would emit it.
type untypedArithmetic struct {
	// readings says what the first operation that has two values computes.
	readings string
	// complement is a complement of untyped literals at u32 that the
	// backend emits as a bare `~`, and that nothing converts back.
	complement *ast.PrefixExpression
	// long is a literal past C's int that the backend emits as written,
	// and that nothing converts: the C arithmetic it takes part in is done
	// in a long.
	long *ast.IntegerLiteral
}

func (found *untypedArithmetic) add(readings string) {
	if found.readings == "" {
		found.readings = readings
	}
}

// untypedReadings finds arithmetic on untyped literals in the claim that
// does not have one value, and says what its values are; "" when there is
// none.
//
// An expression of literals alone takes its type from its context
// (docs/spec/25-type-inference.md section 3a), and the interpreter
// evaluates it at the widths the checker recorded there. For an operator
// between literals that is the value a compiled program has, too: the C
// backend folds the operator with this interpreter
// (codegen.foldLiteralOnly). A claim decided with one of two values could
// be contradicted by a program that computes the other, so it is not
// decided. Three operations had two when this stage was written, because
// the backend emitted them as written and the C compiler computed them in
// C's own types:
//
//   - A negation whose value at its type is not the exact negation of its
//     operand. It wraps in Oak, and C negates in int or wider and keeps the
//     result: `n > -(-128)` with n: i8 compares with -128 in Oak and
//     compared with 128 in the emitted C. A negated literal with no
//     context, `-4294967295`, wrapped at `int`, 32 bits in a build, and
//     was refused here; the checker refuses it now, as a literal that
//     does not fit int (typechecker/int_default.go).
//   - A complement at u32 in a claim that writes a literal past C's int.
//     The backend narrowed `~` back at u8 and u16 and emitted it bare
//     above them. C complements an int to a negative number, which
//     converts to the same bits wherever it meets a u32 or a u64, but not
//     where a literal has made the arithmetic a long: `u32(0) ==
//     ^4294967295` is 0 == 0 in Oak and was 0 == -4294967296 in the
//     emitted C.
//   - Any operation on literals alone at u128, where the backend folds
//     nothing and the interpreter has the 64 bits of a literal to work in.
//
// The backend writes the first two as the interpreter evaluates them now:
// a minus over literals is folded (codegen.emitMinusOverLiterals) and a
// complement of literals is narrowed back at u32 and u64 as well, so a
// function has one value for them on every lane
// (docs/notes/library-language-requests-2026-11.md, D53). The claims are
// refused as before: whether a claim over them is decided is not settled,
// and refusing is the side that decides nothing wrongly.
func (d *staticAsserts) untypedReadings(claim ast.Expression) string {
	var found untypedArithmetic
	d.typedPart(claim, &found, false)
	if found.readings == "" && found.complement != nil && found.long != nil {
		return fmt.Sprintf("%s complements untyped literals at u32, and the literal %s makes the emitted C compute in a long, where that complement is a negative number; give a literal its type (docs/spec/25-type-inference.md section 3a)",
			d.render(found.complement), found.long.Token.Literal)
	}
	return found.readings
}

// untypedVisits counts the nodes isUntyped has visited, with the nodes the
// literal-only question visits: the two are one question in two forms, and
// one of the process's counters (internal/stats).
var untypedVisits = &stats.LiteralOnlyVisits

// isUntyped reports whether an expression is built from integer literals
// alone, with signs, complements and operators: no operand brings a type.
// typedPart asks it of every operand it descends into, so the answers of a
// long operand are kept (typechecker.OperatorAnswers) and the operand is
// walked once.
func (d *staticAsserts) isUntyped(expr ast.Expression) bool {
	visited := 0
	answer := d.untypedWalk(expr, &visited)
	untypedVisits.Add(uint64(visited))
	return answer
}

func (d *staticAsserts) untypedWalk(expr ast.Expression, visited *int) bool {
	*visited++
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return true
	case *ast.PrefixExpression:
		if answer, kept := d.untyped.Kept(e); kept {
			return answer
		}
		answer := (e.Operator == "-" || e.Operator == "^") && d.untypedWalk(e.Right, visited)
		d.untyped.Keep(e, answer, *visited)
		return answer
	case *ast.InfixExpression:
		if answer, kept := d.untyped.Kept(e); kept {
			return answer
		}
		answer := false
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			answer = d.untypedWalk(e.Left, visited) && d.untypedWalk(e.Right, visited)
		}
		d.untyped.Keep(e, answer, *visited)
		return answer
	}
	return false
}

// convertsOperands reports whether the emitted C hands an operator's
// operands to a total helper (oak_add_u32 and the like), whose parameters
// convert each to the operator's type. The bitwise operators and the
// comparisons are C's own, computed in the common type of their operands.
func convertsOperands(operator string) bool {
	switch operator {
	case "+", "-", "*", "/", "%", "<<", ">>":
		return true
	}
	return false
}

// typedPart walks a claim down to its untyped operands. converted says
// that what reads the expression converts it to its type, as a constructor
// does its argument and a helper its operands, so the C type it was
// computed in reaches no further.
func (d *staticAsserts) typedPart(expr ast.Expression, found *untypedArithmetic, converted bool) {
	if d.isUntyped(expr) {
		d.writtenPart(expr, found, converted)
		return
	}
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		d.typedPart(e.Right, found, converted || e.Operator == "-")
	case *ast.InfixExpression:
		converted = converted || convertsOperands(e.Operator)
		d.typedPart(e.Left, found, converted)
		d.typedPart(e.Right, found, converted)
	case *ast.InvocationExpression:
		if _, isQuery := d.layoutQuery(e); isQuery {
			return
		}
		for _, argument := range e.Arguments {
			d.typedPart(argument, found, true)
		}
	}
}

// folds reports whether the C backend computes a literal-only operator as
// the interpreter does, everything under it included: it folds arithmetic
// with the interpreter (codegen.foldLiteralOnly) and hands a shift to its
// total helper, where the checker recorded a fixed-width type of at most
// 64 bits.
func (d *staticAsserts) folds(operator *ast.InfixExpression) bool {
	if !d.literalOnly.Is(operator) || !convertsOperands(operator.Operator) {
		return false
	}
	switch name, _ := d.tc.ArithmeticType(operator.Token); name {
	case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
		return true
	}
	return false
}

// writtenPart follows an untyped expression as the C backend emitted it
// when the stage was written (untypedReadings), down to the literals and
// the operators that fold.
func (d *staticAsserts) writtenPart(expr ast.Expression, found *untypedArithmetic, converted bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		if !converted && found.long == nil && (e.Wide || e.Value > math.MaxInt32) {
			found.long = e
		}
	case *ast.PrefixExpression:
		typeName, _ := d.tc.ArithmeticType(e.Token)
		// A negation of anything but literals, their signs and their
		// operators goes through the total helper. One of literals was C's
		// own minus, and is still read as one here.
		helper := e.Operator == "-" && !d.literalOnly.Is(e.Right)
		switch {
		case typeName == "u128":
			found.add(d.unfoldedReadings(e, typeName))
		case e.Operator == "^":
			if typeName == "u32" && !converted && found.complement == nil {
				found.complement = e
			}
		case !helper:
			found.add(d.negationReadings(e))
		}
		d.writtenPart(e.Right, found, converted || helper)
	case *ast.InfixExpression:
		if d.folds(e) {
			return
		}
		// A bitwise operator is emitted as it is written, and has one
		// value while its operands do: they are unsigned and in range.
		// Arithmetic is a total helper; between literals alone at a type
		// the backend does not fold at (u128) it was C's own operator,
		// and is still read as one here.
		helper := convertsOperands(e.Operator)
		if helper && d.literalOnly.Is(e) {
			typeName, _ := d.tc.ArithmeticType(e.Token)
			found.add(d.unfoldedReadings(e, typeName))
		}
		d.writtenPart(e.Left, found, converted || helper)
		d.writtenPart(e.Right, found, converted || helper)
	}
}

// negationReadings reports a negation of literals whose value, at the
// width the checker recorded for it, is not the exact negation of its
// operand's: the one that wraps.
func (d *staticAsserts) negationReadings(negation *ast.PrefixExpression) string {
	here, isInteger := evaluator.Eval(negation, d.environment()).(*object.Integer)
	operand, operandIsInteger := evaluator.Eval(negation.Right, d.environment()).(*object.Integer)
	if !isInteger || !operandIsInteger {
		// A trap is reported when the claim itself is evaluated.
		return ""
	}
	typeName, typed := "its type", "where it stands"
	if name, recorded := d.tc.ArithmeticType(negation.Token); recorded {
		typeName, typed = name, "at "+name
	}
	exact := new(big.Int).Neg(integerAt(operand.Value, typeName))
	value := integerAt(here.Value, typeName)
	if exact.Cmp(value) == 0 {
		return ""
	}
	return fmt.Sprintf("%s negates untyped literals past the range of %s and has two values: %s %s, %s exactly; give a literal its type (docs/spec/25-type-inference.md section 3a)",
		d.render(negation), typeName, value, typed, exact)
}

// unfoldedReadings says that an operation on literals alone, at a type
// wider than the interpreter's integers (u128), is one the interpreter
// cannot compute at that type.
func (d *staticAsserts) unfoldedReadings(expr ast.Expression, typeName string) string {
	if typeName == "" {
		typeName = "a type the checker did not record"
	}
	return fmt.Sprintf("%s computes with untyped literals alone at %s, which the interpreter does in 64 bits; give a literal its type (docs/spec/25-type-inference.md section 3a)",
		d.render(expr), typeName)
}

// integerAt is an interpreter integer as the number it stands for at the
// named type: a u64 is held as its 64 bits.
func integerAt(value int64, typeName string) *big.Int {
	if typeName == "u64" {
		return new(big.Int).SetUint64(uint64(value))
	}
	return big.NewInt(value)
}

// undecided reports a claim Oak cannot evaluate, with the reason.
func (d *staticAsserts) undecided(claim ast.Expression, reason string, facts []string, notes ...string) {
	d.report(claim, "cannot be decided at compile time", reason, facts, notes...)
}

// unplaced reports a layout builtin, outside a claim, whose type the
// layout model cannot place: the query the checker recorded for the call
// has no answer. A claim that reads such a builtin is reported by decide,
// as a claim that cannot be decided, with the same reason.
func (d *staticAsserts) unplaced(call *ast.InvocationExpression) {
	query, isQuery := d.layoutQuery(call)
	if !isQuery || query.Answered {
		return
	}
	if _, err := d.layout().answer(query); err != nil {
		d.diagnose(call, CodeLayoutQuery, fmt.Sprintf("%s%s has no value in Oak's layout model: %v", renderLayoutQuery(query), d.instance(), err), nil, builtinTypeNote(err))
	}
}

// report records one diagnostic at the claim: `static_assert failed: ...`,
// or `static_assert in f[u64] failed: ...` for a claim in a specialization
// of the template f, which is written once and decided once for each
// instantiation.
func (d *staticAsserts) report(claim ast.Expression, verdict, detail string, facts []string, notes ...string) {
	d.diagnose(claim, CodeStaticAssert, "static_assert"+d.instance()+" "+verdict+": "+detail, facts, notes...)
}

// instance names the specialization being walked, " in f[u64]", and is
// empty outside one. A template is written once and its body is reported
// once for each instantiation, at the same line and column, so the report
// says which one it is about, spelled as the source applies the template
// (docs/spec/15-diagnostics.md section 4).
func (d *staticAsserts) instance() string {
	if d.function == nil || d.function.Name == nil {
		return ""
	}
	if _, specialized := d.tc.FunctionInstantiation(d.function.Name.Value); !specialized {
		return ""
	}
	return " in " + d.tc.SourceSpellingOfName(d.function.Name.Value)
}

// diagnose records one diagnostic at a node, once per place and text.
func (d *staticAsserts) diagnose(node ast.Node, code, title string, facts []string, notes ...string) {
	// A copy of the claim in an inlined helper is placed where the helper
	// wrote it (compiler/inline.go, inlineContext).
	diag := diagnostic.NewDiagnosticFromNodeWithCode(node, "compiler", code, title)
	if len(facts) != 0 {
		diag.AddNote("Oak's layout model (docs/spec/40-records.md section 6b): " + strings.Join(facts, ", "))
	}
	for _, note := range notes {
		if note != "" {
			diag.AddNote(note)
		}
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

// renderLayoutQuery spells a recorded query as the source does: the type
// by its source spelling, `size_of[Option[u8]]()`, not by the symbol the
// query is known by.
func renderLayoutQuery(query typechecker.LayoutQuery) string {
	return fmt.Sprintf("%s[%s](%s)", query.Kind, queriedTypeSpelling(query), query.Field)
}

// queriedTypeSpelling is the type a query asks about as a diagnostic
// prints it. A query made by hand, without the checker, has its name only.
func queriedTypeSpelling(query typechecker.LayoutQuery) string {
	if query.Spelling != "" {
		return query.Spelling
	}
	return query.TypeName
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
