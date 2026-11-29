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

// Use the same nominal or contextual record field type that would have
// reached the initializer before return lowering moved it into a binding.
func (tc *TypeChecker) checkReturnOperandInitializer(stmt *ast.VariableDeclaration) Type {
	if field := stmt.ReturnField; field != nil {
		var record *RecordType
		if field.Constructor != nil {
			typ, _ := tc.env.GetType(field.Constructor.Value)
			record, _ = typ.(*RecordType)
		}
		if record == nil {
			var expected Type
			if field.Annotation != nil {
				expected = tc.parseTypeExpression(field.Annotation)
			} else if field.Assignment != nil {
				if scheme, ok := tc.env.Get(field.Assignment.Value); ok {
					expected = scheme.Type
				}
			}
			if field.Constructor == nil {
				record, _ = expected.(*RecordType)
			} else {
				record = tc.templateLiteralInstance(field.Constructor.Value, expected)
			}
		}
		if record != nil && record.Fields[field.Name] != nil {
			return tc.checkExpression(stmt.Value, record.Fields[field.Name])
		}
	}
	return tc.checkExpression(stmt.Value)
}
