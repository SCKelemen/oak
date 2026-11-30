package codegen

// Records and sums named before they are defined
// (docs/spec/90-backend.md section 6c).
//
// C needs the members of a struct only where a value of it is stored or
// read. A view, a span and a Buffer hold a pointer to their element, and a
// function type names its parameters and its result without storing one:
// for those the tag is enough. The type emission defines each record once
// the fields it stores are defined, and each sum after the records and the
// sums it stores (codegen/mono.go emitTypesInDependencyOrder). A type that
// only points at another is not held back, so it may be reached first:
//
//	R: type = struct { rows: []In, n: u32 }   // above In
//	R: type = struct { children: []R }        // itself
//	R: type = struct { slots: []Slot }        // a sum: every record is first
//
// The view was emitted where the record needed it, struct and accessors
// together, ahead of its element, and the C compiler stopped on an unknown
// type name.
//
// The order is now, for an element the emission has yet to define:
//
//  1. `typedef struct oak_In oak_In;`, once, where a pointer to it or a
//     function type naming it is first needed;
//  2. the container's own struct, which holds the pointer;
//  3. the element's definition, where the emission reaches it, opened as
//     `struct oak_In {` because the typedef name is already declared (C99
//     has no second typedef of one name);
//  4. the container's accessors, which copy an element out or step a
//     pointer by its size, directly after that definition.
//
// A program in which no type is reached before its definition gets none of
// this, and its C is what it was.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
)

// forwardTypes is what the type emission keeps about the records and sums
// it has yet to define.
type forwardTypes struct {
	// awaiting are the C names of the records and sums the emission will
	// define and has not defined.
	awaiting map[string]bool
	// declared are those of them named ahead of their definition.
	declared map[string]bool
	// deferred holds, by element, the accessors of its containers that
	// wait for its definition, in the order they were asked for.
	deferred map[string][]func()
}

// awaitDefinitions notes the records and sums the type emission is about
// to define.
func (cg *CodeGenerator) awaitDefinitions(units []typeEmissionUnit) {
	if cg.forward.awaiting == nil {
		cg.forward.awaiting = make(map[string]bool)
	}
	for _, unit := range units {
		cg.forward.awaiting[cg.cTypeName(unit.name)] = true
	}
}

// forwardDeclare reports whether cType is a record or a sum whose
// definition is still to come, and names it ahead of that definition the
// first time it is asked.
func (cg *CodeGenerator) forwardDeclare(cType string) bool {
	if !cg.forward.awaiting[cType] {
		return false
	}
	if cg.forward.declared[cType] {
		return true
	}
	if cg.forward.declared == nil {
		cg.forward.declared = make(map[string]bool)
	}
	cg.forward.declared[cType] = true
	defer cg.headerItem()()
	cg.write(fmt.Sprintf("typedef struct %s %s;\n\n", cType, cType))
	return true
}

// afterDefinition runs emit once element is defined: now, or directly
// after the definition the emission has yet to write.
func (cg *CodeGenerator) afterDefinition(element string, emit func()) {
	if !cg.forward.awaiting[element] {
		emit()
		return
	}
	if cg.forward.deferred == nil {
		cg.forward.deferred = make(map[string][]func())
	}
	cg.forward.deferred[element] = append(cg.forward.deferred[element], emit)
}

// structOpening opens the definition of a record or a sum: under its
// typedef, or as the struct whose typedef name was declared ahead of it.
func (cg *CodeGenerator) structOpening(cName string) string {
	if cg.forward.declared[cName] {
		return fmt.Sprintf("struct %s {\n", cName)
	}
	return fmt.Sprintf("typedef struct %s {\n", cName)
}

// structClosing closes what structOpening opened; attributes are the GNU
// layout attributes of the struct, which sit after its member list.
func (cg *CodeGenerator) structClosing(cName, attributes string) string {
	if cg.forward.declared[cName] {
		return fmt.Sprintf("}%s;\n", attributes)
	}
	return fmt.Sprintf("}%s %s;\n", attributes, cName)
}

// defined records that the definition of cName is written, and writes the
// accessors that waited for it.
func (cg *CodeGenerator) defined(cName string) {
	delete(cg.forward.awaiting, cName)
	waiting := cg.forward.deferred[cName]
	delete(cg.forward.deferred, cName)
	for _, emit := range waiting {
		emit()
	}
}

// declareFunctionOperands makes the types a function type names usable in
// its declarator: a container is emitted, and a record or a sum that is
// defined further down is named ahead of its definition. A declarator may
// name an incomplete type; a call needs it complete, and every call is
// written after every definition.
func (cg *CodeGenerator) declareFunctionOperands(fn *ast.FunctionTypeExpression) {
	operands := append(append([]ast.Expression(nil), fn.Parameters...), fn.Return)
	for _, operand := range operands {
		switch t := operand.(type) {
		case nil:
		case *ast.FunctionTypeExpression:
			cg.declareFunctionOperands(t)
		default:
			cg.forwardDeclare(cg.parseTypeExpression(operand))
		}
	}
}
