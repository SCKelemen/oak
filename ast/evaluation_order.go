package ast

// LastPotentialArgumentWrite returns the index of the last argument that
// might change an earlier argument's value, or -1. The first argument has
// no predecessor. readOnlyCall classifies the operation itself; its operands
// are checked separately. Before operator resolution, overloaded names the
// symbols that might invoke user code. A successful bounds check leaves
// storage untouched.
func LastPotentialArgumentWrite(arguments []Expression, readOnlyCall func(*InvocationExpression) bool, overloaded map[string]bool) int {
	ops := argumentOperations{readOnlyCall, overloaded}
	for i := len(arguments) - 1; i > 0; i-- {
		if !ops.onlyReads(arguments[i]) {
			return i
		}
	}
	return -1
}

// ExpressionMayWrite reports whether evaluating an expression can change
// storage observed by another expression. A possible trap ends evaluation
// without changing an already captured value on a returning execution.
func ExpressionMayWrite(expr Expression, readOnlyCall func(*InvocationExpression) bool, overloaded map[string]bool) bool {
	return !(argumentOperations{readOnlyCall, overloaded}).onlyReads(expr)
}

// AggregateStoreNeedsOrderedCheck reports whether evaluating an aggregate
// RHS after the final check could change observable behavior. A literal
// within a fixed extent is already in bounds. A negative extent denotes a
// dynamic bound, as on a span parameter.
func AggregateStoreNeedsOrderedCheck(value, index Expression, length int64) bool {
	if literal, ok := index.(*IntegerLiteral); ok && !literal.Wide && literal.Value >= 0 && literal.Value < length {
		return false
	}
	return !totalAggregateStoreValue(value)
}

func totalAggregateStoreValue(expr Expression) bool {
	switch e := expr.(type) {
	case *Identifier, *IntegerLiteral, *FloatLiteral, *StringLiteral, *Boolean:
		return true
	case *IndexExpression:
		return e.Dot && totalAggregateStoreValue(e.Left)
	case *RecordLiteral:
		for _, field := range e.Fields {
			if !totalAggregateStoreValue(field) {
				return false
			}
		}
		return true
	case *ArrayLiteral:
		for _, element := range e.Elements {
			if !totalAggregateStoreValue(element) {
				return false
			}
		}
		return true
	case *VariantExpression:
		return e.Payload == nil || totalAggregateStoreValue(e.Payload)
	}
	return false
}

type argumentOperations struct {
	readOnlyCall func(*InvocationExpression) bool
	overloaded   map[string]bool
}

func (ops argumentOperations) onlyReads(expr Expression) bool {
	switch e := expr.(type) {
	case *Identifier, *IntegerLiteral, *FloatLiteral, *StringLiteral, *Boolean:
		return true
	case *PrefixExpression:
		switch e.Operator {
		case "&", "-", "+", "!", "^":
			return ops.onlyReads(e.Right)
		}
	case *InfixExpression:
		if ops.overloaded[e.Operator] {
			return false
		}
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return ops.onlyReads(e.Left) && ops.onlyReads(e.Right)
		}
	case *IndexExpression:
		return ops.onlyReads(e.Left) && (e.Dot || ops.onlyReads(e.Index))
	case *ArrayLiteral:
		for _, elem := range e.Elements {
			if !ops.onlyReads(elem) {
				return false
			}
		}
		return true
	case *RecordLiteral:
		if len(e.FieldOrder) != len(e.Fields) {
			return false
		}
		for _, field := range e.FieldOrder {
			if e.Fields[field.Name] != field.Value || !ops.onlyReads(field.Value) {
				return false
			}
		}
		return true
	case *InvocationExpression:
		if !ops.readOnlyCall(e) {
			return false
		}
		for _, arg := range e.Arguments {
			if !ops.onlyReads(arg) {
				return false
			}
		}
		return true
	}
	return false
}
