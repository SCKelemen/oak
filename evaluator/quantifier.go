package evaluator

import (
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

// evalQuantifierExpression decides a bounded quantifier by enumeration
// (docs/spec/10-syntax.md section 3e): the binders range over their finite
// domains in declaration order, the body is evaluated in a scope of its
// own for each assignment, and the enumeration stops at the first
// assignment that decides the result — a false body under `forall`, a
// true one under `exists`. An error in the body is the quantifier's error.
func evalQuantifierExpression(node *ast.QuantifierExpression, env *object.Environment) object.Object {
	domains := make([]binderDomain, len(node.Binders))
	for i, binder := range node.Binders {
		values, err := quantifierDomain(binder.Type, env)
		if err != nil {
			return err
		}
		domains[i] = values
	}
	if node.Body == nil || node.Body.Block == nil {
		return newError("quantifier without a body")
	}
	scope := object.NewEnclosedEnvironment(env)
	defer object.ReleaseEnvironment(scope)
	var walk func(i int) object.Object
	walk = func(i int) object.Object {
		if i == len(node.Binders) {
			result := evalBlockStatement(node.Body.Block, scope)
			if isAbrupt(result) {
				return result
			}
			truth, isBool := result.(*object.Boolean)
			if !isBool {
				return newError("quantifier body is %s, not Bool", result.Type())
			}
			if truth.Value != node.Universal {
				return truth // the deciding assignment: false under forall, true under exists
			}
			return nil
		}
		name := node.Binders[i].Name.Value
		for rank := range domains[i].size {
			scope.Set(name, domains[i].value(rank))
			if decided := walk(i + 1); decided != nil {
				return decided
			}
		}
		return nil
	}
	if decided := walk(0); decided != nil {
		return decided
	}
	return nativeBoolToBooleanObject(node.Universal)
}

// Numeric domain values are immutable and may escape a body through an
// assignment to an enclosing binding. Pages give each value a stable
// address and permit an inner binder to reuse it on subsequent traversals.
const domainPageSize = 64

type binderDomain struct {
	size     int
	first    int64
	bools    bool
	variants []object.Object
	pages    []*[domainPageSize]object.Integer
}

func (d *binderDomain) value(rank int) object.Object {
	if d.bools {
		return nativeBoolToBooleanObject(rank != 0)
	}
	if d.variants != nil {
		return d.variants[rank]
	}
	page := rank / domainPageSize
	if page == len(d.pages) {
		values := new([domainPageSize]object.Integer)
		first := d.first + int64(page*domainPageSize)
		for i := range values {
			values[i].Value = first + int64(i)
		}
		d.pages = append(d.pages, values)
	}
	return &d.pages[page][rank%domainPageSize]
}

// Domain declarations are validated before any assignment is visited.
// Scalar values are materialized only as far as the enumeration reaches.
func quantifierDomain(typeExpr ast.Expression, env *object.Environment) (binderDomain, *object.Error) {
	ident, isIdent := typeExpr.(*ast.Identifier)
	if !isIdent {
		return binderDomain{}, newError("quantifier over %s: not a finite domain", typeExpr.String())
	}
	switch ident.Value {
	case "Bool":
		return binderDomain{size: 2, bools: true}, nil
	case "u8", "byte":
		return binderDomain{size: 256}, nil
	case "i8":
		return binderDomain{first: -128, size: 256}, nil
	case "u16":
		return binderDomain{size: 65536}, nil
	case "i16":
		return binderDomain{first: -32768, size: 65536}, nil
	}
	adt, ok := env.GetADTType(ident.Value)
	if !ok {
		return binderDomain{}, newError("quantifier over %s: not a finite domain", ident.Value)
	}
	values := make([]object.Object, 0, len(adt.Variants))
	for _, variant := range adt.Variants {
		if variant.Payload != "" {
			return binderDomain{}, newError("quantifier over %s: variant %s carries a payload", ident.Value, variant.Name)
		}
		values = append(values, &object.ADTValue{TypeName: ident.Value, Variant: variant.Name})
	}
	return binderDomain{size: len(values), variants: values}, nil
}
