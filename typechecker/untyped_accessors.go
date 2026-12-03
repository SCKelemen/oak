package typechecker

// A field accessor that no position types (docs/spec/10-syntax.md section
// 12, docs/spec/90-backend.md section 5b, OAK-T1005).
//
// `.name` is a function of whatever record its position names: a call
// gives it its argument, and a position of a unary function type gives it
// the record of that type. Where neither stands the checker types the
// accessor as itself, a function of no record in particular. A binding
// inferred from one alone is refused for every command, since the section
// says so. The other places an untyped value ends were accepted: an
// expression evaluated for nothing, the value a match inspects, and a
// binding inferred from an aggregate that holds one (`fs := [.n, .n]`).
// The interpreter has a value for the accessor, so a session and `oak
// prove` ran those; the C backend lowers an accessor to a function of one
// record and had none to write, so a build stopped in the C compiler on
// the emitter's marker.
//
// The restriction is the compiled lanes', like the one beside it for a
// constructor of a generic sum type (inferred_arguments.go), and is held
// at the same three positions. What the language says of an accessor that
// nothing types, beyond the binding the section names, is not settled.

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
)

// untypedAccessor returns the first field accessor that typ holds without
// a function type, and nil when it holds none.
func untypedAccessor(typ Type) *FieldAccessorType {
	switch t := typ.(type) {
	case *FieldAccessorType:
		return t
	case *ArrayType:
		if t != nil {
			return untypedAccessor(t.ElementType)
		}
	case *FunctionType:
		if t == nil {
			return nil
		}
		for _, parameter := range t.Parameters {
			if found := untypedAccessor(parameter); found != nil {
				return found
			}
		}
		return untypedAccessor(t.ReturnType)
	case *GenericType:
		if t == nil {
			return nil
		}
		for _, argument := range t.TypeArgs {
			if found := untypedAccessor(argument); found != nil {
				return found
			}
		}
	case *RecordType:
		// A declared record's fields were written with their types. A
		// shape that a literal made takes each field's type from its
		// value.
		if t == nil || t.Name != "" {
			return nil
		}
		for _, name := range t.orderedFieldNames() {
			if found := untypedAccessor(t.Fields[name]); found != nil {
				return found
			}
		}
	}
	return nil
}

// requireTypedAccessor reports the type the checker inferred for the value
// at node when it holds a field accessor that no position gave a function
// type, on a compilation held to the code generator. subject names the
// position as the checker's other messages do ("variable fs"). The value
// keeps the type the language gives it, so the restriction is the only
// error it causes.
func (tc *TypeChecker) requireTypedAccessor(node ast.Node, subject string, typ Type) {
	if node == nil || typ == nil || !tc.CompiledLaneChecks() {
		return
	}
	accessor := untypedAccessor(typ)
	if accessor == nil {
		return
	}
	if node = tc.placeOf(node); node == nil {
		return
	}
	inferred := ""
	if written := typ.String(); written != accessor.String() {
		inferred = " (the inferred type is " + written + ")"
	}
	title := fmt.Sprintf("%s: the field accessor .%s is given no function type%s: no position says which record it reads, and a compiled lane lowers an accessor to a function of one record (docs/spec/10-syntax.md section 12, docs/spec/90-backend.md section 5b)",
		subject, accessor.Field, inferred)
	d := diagnostic.NewDiagnosticFromNodeWithCode(node, "typechecker", CodeUndeterminedTypeParameter, title)
	// One position is reported once: the checker reads a function's body
	// again for each specialization of a template.
	for _, earlier := range tc.Diagnostics() {
		if earlier.Code == d.Code && earlier.Range == d.Range && earlier.Title == d.Title &&
			earlier.Package == d.Package && earlier.File == d.File {
			return
		}
	}
	d.AddHelp(fmt.Sprintf("call the accessor, `.%s(record)`, or give it a position that has a function type: `get: (Record) -> T = .%s`, with Record the declared struct it reads and T the type of the field", accessor.Field, accessor.Field))
	tc.noteCompiledLaneRefusal(d)
	tc.diagnostics.AddDiagnostic(d)
}
