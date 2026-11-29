package parser

import (
	"slices"

	"github.com/SCKelemen/oak/ast"
)

// Preserve the type of a captured field at the site that supplies it.
// A named record literal has its own constructor. An anonymous literal or
// a generic constructor can use the surrounding annotation or assignment.
func (lr *returnLowering) prepareReturnInitializer(value, annotation ast.Expression, assignment *ast.Identifier) ast.Expression {
	switch x := value.(type) {
	case *ast.RecordLiteral:
		return lr.prepareReturnRecord(x, ast.ReturnFieldContext{Annotation: annotation, Binding: assignment})
	case *ast.ArrayLiteral:
		return lr.prepareReturnArray(x, annotation)
	case *ast.BlockExpression:
		lr.prepareReturnBlockTail(x.Block, annotation)
		return x
	case *ast.MatchExpression:
		return lr.prepareReturnMatch(x, annotation, assignment)
	}
	return lr.prepareReturnValue(value)
}

func (lr *returnLowering) prepareReturnCallArgument(value, function ast.Expression, index int) ast.Expression {
	if record, ok := value.(*ast.RecordLiteral); ok {
		if name, ok := function.(*ast.Identifier); ok {
			return lr.prepareReturnRecord(record, ast.ReturnFieldContext{Binding: name, Parameter: index + 1})
		}
	}
	return lr.prepareReturnValue(value)
}

func (lr *returnLowering) prepareReturnRecord(e *ast.RecordLiteral, context ast.ReturnFieldContext) ast.Expression {
	// Parsing supplies authoritative FieldOrder. Preserve both views
	// of the literal and all field metadata when rebuilding a path.
	fields := e.OrderedFields()
	found := false
	for i, field := range fields {
		value := lr.prepareReturnValue(e.Fields[field.Name])
		e.Fields[field.Name] = value
		fields[i].Value = value
		found = found || expressionReturns(value, true)
	}
	if found {
		values := make([]ast.Expression, len(fields))
		for i, field := range fields {
			values[i] = field.Value
		}
		var hint returnOperandHint
		context.Constructor = e.TypeName
		if context.Constructor != nil || context.Annotation != nil || context.Binding != nil {
			hint = func(i int, decl *ast.VariableDeclaration) {
				field := context
				field.Name = fields[i].Name
				decl.ReturnField = &field
			}
		}
		return lr.sequenceReturnGroup(values, e.Token, false, hint, func(values []ast.Expression) ast.Statement {
			result := *e
			result.FieldOrder = slices.Clone(fields)
			result.Fields = make(map[string]ast.Expression, len(fields))
			for i, field := range fields {
				result.Fields[field.Name] = values[i]
				result.FieldOrder[i].Value = values[i]
			}
			return returnExprStmt(&result)
		})
	}
	return e
}
