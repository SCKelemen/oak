package codegen

// Function types as elements (docs/spec/90-backend.md section 9).
//
// A function value is a plain function pointer. Where its type stands with
// a name of its own, a parameter, a local, a record field, a sum payload,
// the backend writes C's declarator around that name (cFunctionPointer):
// `u8 (*step)(u8)`. As an element the type stands without one. An owned
// array stores it in `T v[ N ]`, a view and a span point at it with
// `const T*` and `T*`, and their helpers return it and take it as `T`, so
// an element needs a spelling that is one word. A function type had none:
// the mapping of type syntax answered `void`, and
// `fs: [2](i32) -> i32 = [inc, dec]` reached the C compiler as
// `typedef struct oak_arr_void_2 { void v[ 2 ]; }`.
//
// The word is a typedef of the pointer, written once at file scope the
// first time the element is asked for:
//
//	typedef u8 (*oak_0fnptr_u8_to_u8)(u8);
//
// It is the same C type as the declarator's, so a value passes between the
// two spellings unconverted: an element read into a local, a named function
// stored as an element. The name follows `oak_0`, a digit where an Oak name
// would start, like a lifted literal's (oak_0lit_<n>): no function or type
// of a program can be spelled that way, so nothing is reserved for it
// (codegen/identifiers.go).
//
// Only an element is named. A function type that has a declarator keeps
// it, and the C of a program with no function-typed element is unchanged.

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// elementCType is the C spelling of the element of an owned array, a view
// or a span, and of what a variadic parameter collects: the type's own
// spelling (parseTypeExpression), and for a function type the name of its
// pointer type.
func (cg *CodeGenerator) elementCType(element ast.Expression) string {
	if fn, isFunction := element.(*ast.FunctionTypeExpression); isFunction && fn.Return != nil {
		return cg.functionPointerName(fn)
	}
	return cg.parseTypeExpression(element)
}

// functionPointerName names the pointer type of an Oak function type,
// defining it the first time it is asked for. Two function types have one
// name exactly when their parameters and results have the same C types,
// which is when C holds them to be one type: the name is the fragment the
// signature has among the unit's element types (elementIdent), read from
// the C spellings of the operands. An operand that is a function type is
// named in turn.
//
// Type positions are walked before the bodies (preEmitContainerTypes), and
// a record and a sum resolve their members before they open, so the first
// request lands at file scope. One that would land inside a function body
// fails closed with a marker, as an array's does (arrayTypeName), instead
// of a typedef where C forbids one.
func (cg *CodeGenerator) functionPointerName(fn *ast.FunctionTypeExpression) string {
	parameters := make([]string, 0, len(fn.Parameters))
	for _, parameter := range fn.Parameters {
		parameters = append(parameters, cg.elementCType(parameter))
	}
	result := cg.elementCType(fn.Return)
	name := "oak_0" + cg.elementIdent("fnptr("+strings.Join(parameters, ", ")+") to "+result)
	if cg.types[name] {
		return name
	}
	if cg.emittingBodies {
		return fmt.Sprintf("OAK_UNSUPPORTED_FUNCTION_TYPE_POSITION(%s)", name)
	}
	cg.types[name] = true
	// A record or a sum among the operands that is defined further down is
	// named ahead of its definition: a declarator may name an incomplete
	// type, and every call is written after every definition
	// (codegen/forward.go).
	for _, operand := range parameters {
		cg.forwardDeclare(operand)
	}
	cg.forwardDeclare(result)
	defer cg.headerItem()()
	if len(parameters) == 0 {
		parameters = append(parameters, "void")
	}
	cg.write(fmt.Sprintf("typedef %s (*%s)(%s);\n\n", result, name, strings.Join(parameters, ", ")))
	return name
}
