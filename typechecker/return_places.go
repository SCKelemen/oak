package typechecker

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
)

// A stable owned lvalue designates storage. Copying its value into an
// ordinary temporary would move subsequent field/element stores to a copy.
// The parser captures all nonconstant indices separately, so expanding the
// path cannot repeat a user call or re-read a mutable index.
func ownedReturnPlace(expr ast.Expression, typ Type) bool {
	switch t := typ.(type) {
	case *ArrayType:
		if t.IsSlice || t.IsSpan || t.Length < 0 {
			return false
		}
	case *RecordType:
	default:
		return false
	}
	for {
		switch x := expr.(type) {
		case *ast.Identifier:
			return true
		case *ast.IndexExpression:
			switch x.Index.(type) {
			case *ast.Identifier, *ast.IntegerLiteral:
			default:
				return false
			}
			expr = x.Left
		default:
			return false
		}
	}
}

func (tc *TypeChecker) resolveReturnPlace(expr ast.Expression) ast.Expression {
	if tc.returnPlaces != nil {
		if id, ok := expr.(*ast.Identifier); ok {
			if scheme, found := tc.env.Get(id.Value); found {
				if original := tc.returnPlaces[scheme]; original != nil {
					return original
				}
			}
		}
	}
	return expr
}

func returnPlaceEvaluation(tok token.Token, place ast.Expression) ast.Expression {
	tok.TokenKind, tok.Literal = token.INT, "0"
	zero := &ast.IntegerLiteral{Token: tok, Value: 0}
	// An intermediate checked subscript executes before the following
	// operands, even on a path where one of those operands returns.
	for {
		x, ok := place.(*ast.IndexExpression)
		if !ok {
			return zero
		}
		if !x.Dot {
			return &ast.BlockExpression{Token: tok, Block: &ast.BlockStatement{Token: tok, Statements: []ast.Statement{
				&ast.ExpressionStatement{Token: tok, Expression: x, Discard: true}, &ast.ExpressionStatement{Token: tok, Expression: zero},
			}}}
		}
		place = x.Left
	}
}
