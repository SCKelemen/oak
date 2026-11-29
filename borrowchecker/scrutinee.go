package borrowchecker

// Borrows carried by the value a match inspects (docs/spec/50-borrowing.md
// section 8c, increment 7).
//
// A match evaluates its scrutinee once and keeps that value until its last
// arm ends. An arm's binder is a copy of the whole value or of one variant's
// payload, and a view or span inside the copy still addresses the owner the
// scrutinee borrowed. When the scrutinee is a binding, or a field of one,
// the binding holds those loans for its own block. When it is a temporary,
// nothing else does, so the match holds them itself: the value is bound
// under a private name exactly as a declaration would bind it, one block
// depth below the match, and released when the match ends. `try` lowers to
// such a match around the rest of its block (docs/spec/10-syntax.md section
// 2d), so the operand's borrows live as long as the binding `try` makes.
//
// A temporary whose borrows cannot be established is rejected with
// OAK-B0109, as the declaration of the same value is.

import (
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// scrutineePrefix starts the private name of the temporary a match holds.
// No Oak identifier contains `$`, and the serial number keeps the
// temporaries of nested and sibling matches apart.
const scrutineePrefix = "$scrutinee:"

// holdScrutinee checks a match's scrutinee and names what carries its
// borrows while the arms run: the field path of a binding, or the private
// name of a temporary this call bound (temporary is then true, and the
// caller ends the hold with releaseScrutinee). The name is empty when the
// scrutinee is a temporary that carries no borrow.
func (bc *BorrowChecker) holdScrutinee(match *ast.MatchExpression, env *typechecker.TypeEnvironment) (name string, temporary bool) {
	if path, named := fieldPath(match.Scrutinee); named {
		bc.checkExpression(match.Scrutinee, env)
		return path, false
	}
	typ := temporaryType(match.Scrutinee, env)
	if !temporaryCarriesLoans(typ, env) {
		bc.checkExpression(match.Scrutinee, env)
		return "", false
	}
	bc.nextBorrowScope++
	name = scrutineePrefix + strconv.FormatUint(bc.nextBorrowScope, 10)
	// The temporary's loans end with the match, not with the enclosing
	// block: they are taken one depth below it.
	bc.currentBlockDepth++
	bc.bindInitializer(name, typ, match.Scrutinee, match.Scrutinee, env, func() {
		if !aggregateCarriesBorrows(typ, env, false) {
			return
		}
		d := bc.reportBorrow(match.Scrutinee, CodeBorrowEscape, "cannot establish the backing owners of the value this match inspects")
		d.AddNote("a match keeps the value it inspects until its last arm ends, so every view and span in that value must be traced to its owner")
		d.AddHelp("match a region-indexed call or a binding made from one; a conditional, a block, or a literal that builds the value is not traced")
	})
	return name, true
}

// releaseScrutinee ends the hold holdScrutinee took for a temporary.
func (bc *BorrowChecker) releaseScrutinee() {
	bc.dropBorrowsInCurrentBlock()
	bc.currentBlockDepth--
}

// temporaryType is the checked type of a scrutinee that is not a binding.
// A call the compiler wrote after type checking (an operator definition's,
// compiler/operators.go) has no recorded type; its callee's declared result
// stands in.
func temporaryType(expr ast.Expression, env *typechecker.TypeEnvironment) typechecker.Type {
	if typ := env.CheckedExpressionType(expr); typ != nil {
		return typ
	}
	if call, isCall := expr.(*ast.InvocationExpression); isCall {
		if callee, named := call.Function.(*ast.Identifier); named {
			if fn := functionType(callee.Value, env); fn != nil {
				return fn.ReturnType
			}
		}
	}
	return nil
}

// temporaryCarriesLoans reports whether a temporary of the type must be
// held. A string is not held here: the conversions that give a string an
// owner bind a name (borrowchecker/string_views.go refuses them anywhere
// else), and that binding holds the loan.
func temporaryCarriesLoans(typ typechecker.Type, env *typechecker.TypeEnvironment) bool {
	switch typ.(type) {
	case nil, *typechecker.StringType:
		return false
	case *typechecker.BoolType, *typechecker.PrimitiveType:
		// The scrutinee of an ordinary conditional.
		return false
	}
	return env.ContainsBorrowStorage(typ)
}

// boundPart follows a pattern to the binder it introduces and names the
// part of the matched value that binder holds, as a borrow path: empty for
// the whole value (a catch-all), `$Variant` for a payload, `$Outer.$Inner`
// below nested variants. A pattern has at most one binder, since a variant
// has one payload.
func boundPart(pattern ast.Pattern) (path string, binder *ast.BindingPattern) {
	for {
		switch p := pattern.(type) {
		case *ast.BindingPattern:
			if p.Name == nil {
				return "", nil
			}
			return path, p
		case *ast.VariantPattern:
			if p.Variant == nil {
				return "", nil
			}
			path = withPrefix(path, "$"+p.Variant.Value)
			pattern = p.Payload
		default:
			return "", nil
		}
	}
}

// isScrutineeTemporary reports whether a borrow name belongs to a
// temporary a match holds.
func isScrutineeTemporary(name string) bool {
	return strings.HasPrefix(name, scrutineePrefix)
}
