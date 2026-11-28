package ast

// LastPotentialArgumentWrite returns the index of the last argument that
// might change an earlier argument's value, or -1. The first argument has
// no predecessor. readOnlyCall classifies the operation itself; its operands
// are checked separately. A successful bounds check leaves storage untouched.
func LastPotentialArgumentWrite(arguments []Expression, readOnlyCall func(*InvocationExpression) bool) int {
	for i := len(arguments) - 1; i > 0; i-- {
		if !argumentOnlyReads(arguments[i], readOnlyCall) {
			return i
		}
	}
	return -1
}

func argumentOnlyReads(expr Expression, readOnlyCall func(*InvocationExpression) bool) bool {
	switch e := expr.(type) {
	case *Identifier, *IntegerLiteral, *FloatLiteral, *StringLiteral, *Boolean:
		return true
	case *PrefixExpression:
		switch e.Operator {
		case "&", "-", "+", "!", "^":
			return argumentOnlyReads(e.Right, readOnlyCall)
		}
	case *InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return argumentOnlyReads(e.Left, readOnlyCall) && argumentOnlyReads(e.Right, readOnlyCall)
		}
	case *IndexExpression:
		return argumentOnlyReads(e.Left, readOnlyCall) && (e.Dot || argumentOnlyReads(e.Index, readOnlyCall))
	case *ArrayLiteral:
		for _, elem := range e.Elements {
			if !argumentOnlyReads(elem, readOnlyCall) {
				return false
			}
		}
		return true
	case *RecordLiteral:
		if len(e.FieldOrder) != len(e.Fields) {
			return false
		}
		for _, field := range e.FieldOrder {
			if e.Fields[field.Name] != field.Value || !argumentOnlyReads(field.Value, readOnlyCall) {
				return false
			}
		}
		return true
	case *InvocationExpression:
		if !readOnlyCall(e) {
			return false
		}
		for _, arg := range e.Arguments {
			if !argumentOnlyReads(arg, readOnlyCall) {
				return false
			}
		}
		return true
	}
	return false
}
