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
// The result of a function is the other position without a declarator of
// its own: the type is written as a word ahead of the function's name,
// `u32 oak_f( ... )`, and a declarator for a function type would have to
// hold the whole function (`u32 (*oak_pick( void ))( u32 )`). So a result
// takes the same word (resultCType). It was spelled `void` too:
// `pick: (): (u32) -> u32` was `void oak_pick( void )`, and a call the
// inliner did not remove stopped in the C compiler.
//
// Only an element and a result are named. A function type that has a
// declarator keeps it, and the C of a program with neither is unchanged.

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

// resultCType is the C spelling of a function's result where a prototype,
// a definition or a wrapper writes it ahead of the function's name: the
// type's own spelling, and for a function type the name of its pointer
// type. Results are walked with the other type positions before the bodies
// (preEmitContainerTypes), so the name is defined at file scope.
func (cg *CodeGenerator) resultCType(result ast.Expression) string {
	return cg.elementCType(result)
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
