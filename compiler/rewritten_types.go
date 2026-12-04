package compiler

// What a rewrite of the checked program leaves (docs/spec/90-backend.md
// section 16a).
//
// The rewrites that run after the checker put a part of an expression in
// the place of the whole: `x + 0` becomes `x`, `b && true` becomes `b`.
// The checker types an expression against the position it stands in as
// well as by what it is (docs/spec/25-type-inference.md section 3a,
// docs/spec/20-types.md section 3.1): a literal beside `u64(0)` is a u64
// because `u64(0)` is, a conditional beside it is a u64 because each arm
// is held to one, and a refined operand under an operator is read at its
// base. The part therefore had its type inside the whole, and the whole
// had another position. A rewrite that keeps a part whose type the whole
// gave it leaves a program that is not the one the checker read.
//
// Three such rewrites were found by the programs of three other changes,
// each as a build that refused, under `optimizer failed`, a program `oak
// vet` accepts (docs/notes/library-language-requests-2026-11.md, D54, D53
// and D57). They are one defect, so there is one rule, asked in one place
// (keepsItsType) by every rewrite that runs after the check:
//
//	a rewrite leaves a part in the place of the whole only where the
//	checker gave both one type, and the part has that type whatever
//	stands around it.
//
// The rule declines; it writes nothing. A conversion written around the
// part (`u64(5)` for the 5 of `u64(0) + 5`) would be a node the first
// checker never read, and that checker stays the authority for every fact
// a backend reads by position (section 16).
//
// The other half of the rule is about what a rewrite removes: it does
// nothing. The passes of identities remove a literal, or the builtin
// conversion of one where the checker resolved the call to it
// (integerConstant), and never a call that is only spelled like one: the
// construction of a refinement that the program names like a builtin type
// traps outside its predicate.
//
// The check a build makes of the rewritten program stays, and holds the
// rule from outside (rewrittenProgram.hold): the rewritten program is
// accepted, and every expression of a function that was rewritten has the
// type the first check gave it. Either failing is the compiler's own
// fault and is reported as one (docs/spec/15-diagnostics.md section 13.2).

import (
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// keepsItsType is the rule. It reports whether a rewrite may leave part
// where whole stood: the first checker gave the two one type, and part has
// that type by itself.
//
// One type is the checker's own identity of types, not a width: an `int`
// beside `i32(0)` and a refined operand beside a zero are operands of an
// operator whose result is an i32 and a base value, and the rewrite that
// kept them made `q := i32(0) + n` an int and `q := s + 0` a refined
// value, which the next line of the program then did not fit.
func keepsItsType(tc *typechecker.TypeChecker, whole, part ast.Expression) bool {
	wholeType, known := checkedType(tc, whole)
	if !known {
		return false
	}
	partType, known := checkedType(tc, part)
	if !known || !typechecker.SameValueType(wholeType, partType) {
		return false
	}
	_, alone := typedAlone(tc, part, partType)
	return alone
}

// checkedType is the type the checker recorded for an expression.
func checkedType(tc *typechecker.TypeChecker, expression ast.Expression) (typechecker.Type, bool) {
	tok, positioned := ast.ExpressionToken(expression)
	if !positioned {
		return nil, false
	}
	typ, checked := tc.ExpressionTypeAt(tok)
	return typ, checked && typ != nil
}

// hasType reports an expression the checker recorded with exactly typ.
func hasType(tc *typechecker.TypeChecker, expression ast.Expression, typ typechecker.Type) bool {
	recorded, known := checkedType(tc, expression)
	return known && typechecker.SameValueType(recorded, typ)
}

// typedAlone answers two questions of an expression in one walk: whether
// it is built from literals alone, as the checker asks it of an operand
// (typechecker.IsLiteralOnlyExpression), and whether it has the type typ
// whatever its position expects of it, with every part of it typed inside
// it.
//
// What has a type of its own: a name, a call (a constructor and a
// conversion are calls), an element and a field; a comparison and a
// Boolean operator, whose operands the position never types; and an
// arithmetic or bitwise operator whose operand the checker reads first has
// one, since that operand types the other.
//
// What has none (docs/spec/25-type-inference.md section 3a): a literal, a
// sign or a complement over one, an operator between literals. And a
// conditional or a match of integers: it has the type its position
// expects, with each arm held to it, and only without a position the type
// its arms share (docs/spec/20-types.md section 3.1). `u32(0) + (c ? a |
// b)` over two u8 names is a u32 sum of a u32 conditional; standing alone
// the conditional is a u8, and over a u8 and a u32 it is no value at all.
// A position that accepts an integer may expect any wider one of its
// signedness, so no conditional of integers is sure of its type. A Bool
// flows to no other type: a position that accepts one expects a Bool or
// nothing, and a conditional whose arms are Bools of their own is a Bool
// wherever it stands.
//
// The order of the two operands is the checker's (checkInfixExpression):
// the left one first, and the right one first where the left is built from
// literals alone and the right is not. A test holds this function to the
// checker by experiment, so a change of that order fails it
// (TestWhatIsTypedAloneKeepsItsTypeInEveryPosition).
func typedAlone(tc *typechecker.TypeChecker, expression ast.Expression, typ typechecker.Type) (literalOnly, alone bool) {
	switch e := expression.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral:
		return true, false
	case *ast.Identifier, *ast.InvocationExpression, *ast.IndexExpression, *ast.Boolean, *ast.QuantifierExpression:
		return false, hasType(tc, e, typ)
	case *ast.PrefixExpression:
		switch e.Operator {
		case "!":
			return false, hasType(tc, e, typ)
		case "-", "+", "^":
			literalOnly, alone = typedAlone(tc, e.Right, typ)
			return literalOnly && e.Operator != "^", alone && hasType(tc, e, typ)
		}
	case *ast.InfixExpression:
		if _, custom := tc.OperatorCallee(e.Token); custom {
			// An operator a declaration binds is the call it denotes.
			return false, hasType(tc, e, typ)
		}
		switch e.Operator {
		case "==", "!=", "<", ">", "<=", ">=", "&&", "||":
			return false, hasType(tc, e, typ)
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			leftType, leftKnown := checkedType(tc, e.Left)
			rightType, rightKnown := checkedType(tc, e.Right)
			if !leftKnown || !rightKnown {
				return false, false
			}
			leftLiteral, leftAlone := typedAlone(tc, e.Left, leftType)
			rightLiteral, rightAlone := typedAlone(tc, e.Right, rightType)
			if leftLiteral && rightLiteral {
				return true, false
			}
			first := leftAlone
			if leftLiteral && !rightLiteral {
				first = rightAlone
			}
			return false, first && hasType(tc, e, typ)
		}
	case *ast.MatchExpression:
		if _, isBool := typ.(*typechecker.BoolType); !isBool || len(e.Arms) == 0 {
			return false, false
		}
		for _, arm := range e.Arms {
			if arm == nil || arm.Body == nil {
				return false, false
			}
			if _, armAlone := typedAlone(tc, arm.Body, typ); !armAlone {
				return false, false
			}
		}
		return false, hasType(tc, e, typ)
	case *ast.BlockExpression:
		_, alone = typedAlone(tc, e.Result(), typ)
		return false, alone && hasType(tc, e, typ)
	}
	return false, false
}

// rewrittenStatement is one top-level declaration a rewrite changed, with
// what was done to it.
type rewrittenStatement struct {
	statement ast.Statement
	// function is the declaration's name as a remark spells it.
	function string
	// rules counts the rewrites by transform and rule: "add-zero" under
	// source.canonical.integer.v1.
	rules map[OptimizationRule]map[string]int
}

// rewrittenProgram is what the rewrites after the check changed.
type rewrittenProgram struct {
	statements []*rewrittenStatement
	byNode     map[ast.Statement]*rewrittenStatement
	// unheld says that the rewrites were made without the rule
	// (keepsItsType): a test's, to show what the check then finds.
	unheld bool
}

// note records one rewrite of statement.
func (r *rewrittenProgram) note(statement ast.Statement, function string, transform OptimizationRule, rule string) {
	entry := r.byNode[statement]
	if entry == nil {
		entry = &rewrittenStatement{statement: statement, function: function, rules: map[OptimizationRule]map[string]int{}}
		if r.byNode == nil {
			r.byNode = map[ast.Statement]*rewrittenStatement{}
		}
		r.byNode[statement] = entry
		r.statements = append(r.statements, entry)
	}
	if entry.rules[transform] == nil {
		entry.rules[transform] = map[string]int{}
	}
	entry.rules[transform][rule]++
}

// describe names the rewrites of a statement: "source.canonical.integer.v1
// (add-zero, mul-one) in f".
func (s *rewrittenStatement) describe() string {
	transforms := make([]string, 0, len(s.rules))
	for transform := range s.rules {
		transforms = append(transforms, transform)
	}
	sort.Strings(transforms)
	parts := make([]string, 0, len(transforms))
	for _, transform := range transforms {
		rules := make([]string, 0, len(s.rules[transform]))
		for rule := range s.rules[transform] {
			rules = append(rules, rule)
		}
		sort.Strings(rules)
		parts = append(parts, transform+" ("+strings.Join(rules, ", ")+")")
	}
	return strings.Join(parts, " and ") + " in " + spellInlinedNames(ast.SourceSpelling(s.function))
}

// movedType is an expression of a rewritten declaration that the check of
// the rewritten program types otherwise than the first check did.
type movedType struct {
	in            *rewrittenStatement
	expression    ast.Expression
	before, after typechecker.Type
}

// movedTypes compares, for every expression of the declarations a rewrite
// changed, the type the check of the rewritten program gave it with the
// type the first check gave it. first is the checker of the program before
// the rewrites and second the one that read the rewritten copy; the copy
// has the tokens of the tree, and both record a type by the token that
// positions an expression.
//
// Only a scalar is compared: an integer, a float or a Bool, which is what
// a position types (docs/spec/25-type-inference.md section 3a). The two
// checkers are two instances, and a type that holds a type variable of one
// is not the type the other made.
func (r *rewrittenProgram) movedTypes(first, second *typechecker.TypeChecker) []movedType {
	var moved []movedType
	for _, entry := range r.statements {
		seen := map[token.Token]bool{}
		walkLoweredNodes(entry.statement, func(node ast.Node) {
			expression, isExpression := node.(ast.Expression)
			if !isExpression {
				return
			}
			tok, positioned := ast.ExpressionToken(expression)
			if !positioned || seen[tok] {
				return
			}
			before, checked := first.ExpressionTypeAt(tok)
			if !checked || !scalarType(before) {
				return
			}
			after, checked := second.ExpressionTypeAt(tok)
			if !checked || after == nil || typechecker.SameValueType(before, after) {
				return
			}
			seen[tok] = true
			moved = append(moved, movedType{in: entry, expression: expression, before: before, after: after})
		})
	}
	return moved
}

// scalarType reports a type a position can give an expression: a machine
// integer, a float or Bool.
func scalarType(typ typechecker.Type) bool {
	switch typ.(type) {
	case *typechecker.PrimitiveType, *typechecker.BoolType:
		return true
	}
	return false
}

// hold stops the compilation when the check of the rewritten program does
// not agree with the first check: it refuses the program, or it gives an
// expression of a rewritten declaration another type.
//
// The program as written was accepted before the first rewrite, so
// neither is an error of the program. A refusal was printed as one
// (`optimizer failed`, with a type error about text the program did not
// write: `literal -1 does not fit in type u8` for `-(0 + 1)`), which tells
// the author to rewrite valid source; and a type that moved was not seen
// at all, since the checker of the rewritten program is asked only whether
// it accepts. Both are the compiler's, so both are an internal error of
// the optimization phase (docs/spec/15-diagnostics.md section 13.2). The
// report names the rewrites and the place, as the program reads it, and
// the code of what the checker refused; it does not print the checker's
// words, which are about the rewritten text.
func (r *rewrittenProgram) hold(first, second *typechecker.TypeChecker, names *diagnosticNames) {
	errors := diagnosticErrors(second.Diagnostics())
	if len(errors) != 0 {
		in := r.declarationAt(errors[0])
		names.finish(errors)
		said := "refused at " + diagnosticPlace(errors[0]) + " with " + errors[0].Code
		if more := len(errors) - 1; more > 0 {
			said += fmt.Sprintf(" (and %d more)", more)
		}
		ice.Enter(ice.Optimize)
		panic("the optimizer rewrote the program into one that the type checker refuses, and the program as written is accepted: " + r.describe(in) + ", " + said)
	}
	moved := r.movedTypes(first, second)
	if len(moved) == 0 {
		return
	}
	// A block has the type of its value, so the first expression that is
	// no block is nearer to what the rewrite left.
	at := moved[0]
	for _, candidate := range moved {
		if _, isBlock := candidate.expression.(*ast.BlockExpression); !isBlock {
			at = candidate
			break
		}
	}
	said := fmt.Sprintf("the expression at %s was checked as %s and is %s in the rewritten program", names.placeOfExpression(at.expression), spelledType(at.before), spelledType(at.after))
	if more := len(moved) - 1; more > 0 {
		said += fmt.Sprintf(" (and %d more)", more)
	}
	ice.Enter(ice.Optimize)
	panic("the optimizer rewrote the program into one that the type checker types otherwise, and the program as written is accepted: " + r.describe(at.in) + ", " + said)
}

// declarationAt returns the rewritten declaration that holds the place of
// a diagnostic, and nil when none does. It is asked of a diagnostic as the
// checker made it, before its place is put where the program reads it.
func (r *rewrittenProgram) declarationAt(d *diagnostic.Diagnostic) *rewrittenStatement {
	for _, entry := range r.statements {
		found := false
		walkLoweredNodes(entry.statement, func(node ast.Node) {
			if found || diagnostic.NodeToRange(node).Start != d.Range.Start {
				return
			}
			pkg, file := diagnostic.NodeOrigin(node)
			found = pkg == d.Package && file == d.File
		})
		if found {
			return entry
		}
	}
	return nil
}

// describe names the rewrites of one declaration, or of every declaration
// when the failure is in none that is known: the first three, and how many
// more.
func (r *rewrittenProgram) describe(in *rewrittenStatement) string {
	if in != nil {
		return in.describe()
	}
	const shown = 3
	parts := make([]string, 0, shown)
	for i, entry := range r.statements {
		if i == shown {
			break
		}
		parts = append(parts, entry.describe())
	}
	text := strings.Join(parts, "; ")
	if more := len(r.statements) - shown; more > 0 {
		text += fmt.Sprintf("; and %d more", more)
	}
	return text
}

// diagnosticPlace is where a diagnostic is, as a diagnostic prints it:
// file, line and column, or line and column for a source without a file.
func diagnosticPlace(d *diagnostic.Diagnostic) string {
	line, column := d.Range.Start.Line+1, d.Range.Start.Character+1
	if d.File != "" {
		return fmt.Sprintf("%s:%d:%d", d.File, line, column)
	}
	return fmt.Sprintf("%d:%d", line, column)
}

// placeOfExpression is where an expression is, as a diagnostic about it
// would say. It makes no diagnostic: the place alone is read, through the
// record that puts a cause inside the spliced library in its file.
func (n *diagnosticNames) placeOfExpression(expression ast.Expression) string {
	at := &diagnostic.Diagnostic{Range: diagnostic.NodeToRange(expression)}
	at.Package, at.File = diagnostic.NodeOrigin(expression)
	if n != nil {
		n.place(at)
	}
	return diagnosticPlace(at)
}

// spelledType is a checked type as a message spells it.
func spelledType(typ typechecker.Type) string {
	return modules.DemangleText(typ.String())
}
