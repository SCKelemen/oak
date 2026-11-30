package compiler

// Records without a layout (docs/spec/40-records.md section 6). A backend
// places every concrete record of the program, used or not: the C backend
// emits a struct for each and asserts its size and offsets
// (codegen/records.go), and the native lane addresses that struct. A record
// with a field the layout model cannot place has no struct to emit. The C
// backend said so with a marker in the emitted C that stopped the C
// compiler (`oak_record_oak_R_has_no_supported_C_layout`), so `oak vet`
// accepted a program `oak build` could not build, and the user read a C
// compiler's error about a file they did not write (review:
// compiler-pipeline F5, diagnostics finding 4; library request D11).
//
// checkRecordLayouts asks the layout model (compiler/layout_queries.go)
// about each record before any backend runs, and reports the record, the
// field and the reason. The model restates the C emitter's placement rule,
// and TestRecordLayoutVerdictIsTheEmittersMarker holds the two to one
// verdict. The marker stays in the emitter as the backstop.
//
// The check belongs to code generation (Compilation.codegenChecks: Lower,
// and `oak vet`). The interpreter and `oak prove` hold a record as its
// fields, need no layout, and keep running a program that declares such a
// record.

import (
	"errors"
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeRecordLayout reports a record the code generators cannot lay out: a
// declared record, or an instantiation of a record template, with a field
// that has no established placement (docs/spec/40-records.md section 6).
const CodeRecordLayout = "OAK-R0305"

// checkRecordLayouts returns one diagnostic for each record of the program
// that has a field without a placement. A record that only holds such a
// record by value, in a field or in the payload of a tagged union field, is
// not reported beside it: the cause is the inner record, and placing that
// one places both.
func checkRecordLayouts(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil || tc == nil {
		return nil
	}
	model := newLayoutModel(root, tc)
	if len(model.recordOrder) == 0 {
		return nil
	}
	var diagnostics []*diagnostic.Diagnostic
	for _, name := range model.recordOrder {
		_, err := model.named(name)
		if err == nil {
			continue
		}
		// A record over the size limit of the compiled lanes, by the type
		// of a field or as a whole, has that as its reason and not a
		// missing placement: the size check reports it
		// (compiler/type_sizes.go, OAK-R0306).
		var tooLarge *typeSizeError
		if errors.As(err, &tooLarge) || model.overLimit("", model.extentOf(name)) != nil {
			continue
		}
		record := model.records[name]
		var own *recordLayoutError
		if !errors.As(err, &own) || own.record != name {
			// Not a reason placeRecord gives; the checker refuses a record
			// that holds itself by value before this runs.
			diagnostics = append(diagnostics, recordLayoutDiagnostic(record, nil, fmt.Sprintf("record %s has no layout: %v", model.spelling(name), err), false))
			continue
		}
		if own.empty {
			// A record with no fields is not a struct: a backend emits
			// nothing for its declaration, and it is a phantom type
			// argument on every lane (docs/spec/40-records.md section 11).
			// A field of that type is the checker's to refuse
			// (docs/spec/90-backend.md section 5b); one that reached here
			// would leave its record without a layout, reported below.
			continue
		}
		var inner *recordLayoutError
		if own.cause != nil && errors.As(own.cause, &inner) && !inner.empty {
			continue
		}
		var field *ast.RecordField
		for i := range record.FieldOrder {
			if record.FieldOrder[i].Name == own.field {
				field = &record.FieldOrder[i]
				break
			}
		}
		// An instantiation is reported as the source applies its template,
		// `Ring[u8, 0]`, at the template's field.
		diagnostics = append(diagnostics, recordLayoutDiagnostic(record, field, own.Error(), field != nil && own.cause != nil))
	}
	return diagnostics
}

// recordLayoutDiagnostic reports one record at the field its reason is
// about, or at the record when the reason is about the whole of it.
// unplacedType says the reason is the field's type, which the help answers.
func recordLayoutDiagnostic(record *ast.RecordLiteral, field *ast.RecordField, title string, unplacedType bool) *diagnostic.Diagnostic {
	var at token.Token
	switch {
	case field != nil && field.Token.Line > 0:
		at = field.Token
	case record != nil:
		at = record.Token
	}
	diag := diagnostic.NewDiagnosticFromTokenWithCode(&at, "compiler", CodeRecordLayout, title)
	diag.Package, diag.File = diagnostic.TokenOrigin(&at)
	diag.AddNote("code is generated for every record of a program, used or not, and a record is a struct there: without a layout there is no struct to generate (docs/spec/40-records.md section 6)")
	if unplacedType {
		diag.AddHelp("give the field a type the layout model places: a fixed-width scalar or vector, an atomic cell, an owned array `[N]T` of at least one element, a view, a span, a `Buffer`, a function type, or a record or tagged union made of those")
	}
	return diag
}
