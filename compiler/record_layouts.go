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
	"math"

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
// one places both. It also enforces the u32 fixed-array length bound and
// refuses uninstantiable generic sum types so `oak vet` and `oak build`
// agree before any backend runs.
func checkRecordLayouts(root *ast.Program, tc *typechecker.TypeChecker) []*diagnostic.Diagnostic {
	if root == nil || tc == nil {
		return nil
	}
	model := newLayoutModel(root, tc)
	diagnostics := checkFixedArrayLengths(root, tc, model)
	reportedRecordFields := map[string]map[string]bool{}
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
		if field != nil && hasOversizeArrayLength(field.Value, model) {
			// Reported under OAK-R0306 by checkFixedArrayLengths.
			continue
		}
		if field != nil {
			if reportedRecordFields[name] == nil {
				reportedRecordFields[name] = map[string]bool{}
			}
			reportedRecordFields[name][field.Name] = true
		}
		// An instantiation is reported as the source applies its template,
		// `Ring[u8, 0]`, at the template's field.
		diagnostics = append(diagnostics, recordLayoutDiagnostic(record, field, own.Error(), field != nil && own.cause != nil))
	}
	diagnostics = append(diagnostics, checkGenericSumInstantiations(root, tc, model, reportedRecordFields)...)
	return diagnostics
}

// hasOversizeArrayLength reports whether typeExpr contains a fixed-array
// dimension whose length literal exceeds math.MaxUint32 (and is not already
// covered by the target byte-size limit in checkTypeSizes).
func hasOversizeArrayLength(typeExpr ast.Expression, model *layoutModel) bool {
	if typeExpr == nil || model.oversize(typeExpr) != nil {
		return false
	}
	switch written := typeExpr.(type) {
	case *ast.FunctionTypeExpression:
		for _, parameter := range written.Parameters {
			if hasOversizeArrayLength(parameter, model) {
				return true
			}
		}
		return hasOversizeArrayLength(written.Return, model)
	case *ast.IndexExpression:
		if written.Dot {
			return false
		}
		if element, isBuffer := bufferElement(written); isBuffer {
			return hasOversizeArrayLength(element, model)
		}
		if model.tc != nil {
			if _, isApplication := model.tc.ADTApplicationName(written); isApplication {
				return false
			}
		}
		if length, isFixed := written.Index.(*ast.IntegerLiteral); isFixed && arrayLength(length) > math.MaxUint32 {
			return true
		}
		return hasOversizeArrayLength(written.Left, model)
	}
	return false
}

// checkFixedArrayLengths rejects fixed-array types `[N]T` whose element count
// literal exceeds math.MaxUint32 (2^32 - 1), matching the u32 length of views,
// spans, and const-folded extents so `[4294967296]u8` is refused by `oak vet`
// and `oak build` alike before reaching the C compiler. Types that already
// exceed the target byte-size limit (OAK-R0306 in checkTypeSizes) are skipped
// so each declaration receives a single diagnostic.
func checkFixedArrayLengths(root *ast.Program, tc *typechecker.TypeChecker, model *layoutModel) []*diagnostic.Diagnostic {
	reported := map[typeSizeSite]bool{}
	var diagnostics []*diagnostic.Diagnostic
	instance := ""
	within := func(name string) {
		instance = ""
		if spelled := model.spelling(name); spelled != name {
			instance = " in " + spelled
		}
	}
	report := func(at token.Token, written *ast.IndexExpression, count uint64) {
		title := fmt.Sprintf("the array type %s%s has length %d, which exceeds the maximum fixed-array length %d (2^32 - 1)",
			model.typeSpelling(written), instance, count, uint64(math.MaxUint32))
		diag := diagnostic.NewDiagnosticFromTokenWithCode(&at, "compiler", CodeTypeSize, title)
		diag.Package, diag.File = at.Origin()
		site := typeSizeSite{pkg: diag.Package, file: diag.File, at: diag.Range, title: diag.Title}
		if reported[site] {
			return
		}
		reported[site] = true
		diag.AddNote("fixed-array lengths must fit in u32 (at most 2^32 - 1 elements): views, spans, and C aggregate initializers count array lengths in 32 bits")
		diagnostics = append(diagnostics, diag)
	}
	var checkType func(typeExpr ast.Expression, declared token.Token)
	checkType = func(typeExpr ast.Expression, declared token.Token) {
		if typeExpr == nil || model.oversize(typeExpr) != nil {
			return
		}
		switch written := typeExpr.(type) {
		case *ast.FunctionTypeExpression:
			for _, parameter := range written.Parameters {
				checkType(parameter, declared)
			}
			checkType(written.Return, declared)
		case *ast.IndexExpression:
			if written.Dot {
				return
			}
			if element, isBuffer := bufferElement(written); isBuffer {
				checkType(element, declared)
				return
			}
			if tc != nil {
				if _, isApplication := tc.ADTApplicationName(written); isApplication {
					return
				}
			}
			if length, isFixed := written.Index.(*ast.IntegerLiteral); isFixed {
				if count := arrayLength(length); count > math.MaxUint32 {
					at := declared
					if own, positioned := ast.ExpressionToken(typeExpr); at.Line <= 0 && positioned {
						at = own
					}
					report(at, written, count)
					return
				}
			}
			checkType(written.Left, declared)
		}
	}
	for _, name := range model.recordOrder {
		record := model.records[name]
		within(name)
		for i := range record.FieldOrder {
			field := &record.FieldOrder[i]
			checkType(field.Value, field.Token)
		}
	}
	for _, name := range model.unionOrder {
		union := model.unions[name]
		within(name)
		for _, variant := range union.Variants {
			if variant == nil || variant.Payload == nil || unitPayload(variant.Payload) {
				continue
			}
			at := union.Token
			if variant.Name != nil {
				at = variant.Name.Token
			}
			checkType(variant.Payload, at)
		}
	}
	for _, statement := range root.Statements {
		switch declaration := statement.(type) {
		case *ast.ADTType:
			continue
		case *ast.FunctionStatement:
			if len(declaration.TypeParams) != 0 {
				continue
			}
		}
		instance = ""
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name != nil {
			if _, specialized := tc.FunctionInstantiation(function.Name.Value); specialized {
				instance = " in " + model.spelling(function.Name.Value)
			}
		}
		walkNodes(statement, func(node ast.Node) {
			switch declaration := node.(type) {
			case *ast.VariableDeclaration:
				at := declaration.Token
				if declaration.Name != nil {
					at = declaration.Name.Token
				}
				if declaration.Type != nil {
					checkType(declaration.Type, at)
					return
				}
				if env := tc.Env(); env != nil {
					if inferred, ok := checkedTypeSyntax(env.CheckedDeclarationType(declaration)); ok {
						checkType(inferred, at)
					}
				}
			case *ast.FunctionStatement:
				if declaration.Receiver != nil {
					checkType(declaration.Receiver.Type, declaration.Receiver.Token)
				}
				for _, parameter := range declaration.Parameters {
					if parameter != nil {
						checkType(parameter.Type, parameter.Token)
					}
				}
				checkType(declaration.ReturnType, declaration.Token)
			case *ast.FunctionLiteral:
				for _, parameter := range declaration.Parameters {
					if parameter != nil {
						checkType(parameter.Type, parameter.Token)
					}
				}
				checkType(declaration.ReturnType, declaration.Token)
			}
		})
	}
	return diagnostics
}

// checkGenericSumInstantiations rejects concrete applications of generic sum
// templates that have no monomorphized instantiation on the compiled lanes
// (such as `Opt[[4]u8]`, `Option[[]u8]`, or `Option[(i32) -> i32]`). The
// interpreter and `oak prove` evaluate such sums without monomorphizing them;
// compiled lanes (`oak vet`, `oak build`) require a named, mangleable concrete
// type argument so code generation never falls through to `void` /
// `OAK_UNRESOLVED_VARIANT`.
func checkGenericSumInstantiations(root *ast.Program, tc *typechecker.TypeChecker, model *layoutModel, reportedRecordFields map[string]map[string]bool) []*diagnostic.Diagnostic {
	sumTemplates := map[string]*ast.ADTType{}
	for _, stmt := range root.Statements {
		adt, isADT := stmt.(*ast.ADTType)
		if !isADT || adt.Name == nil || len(adt.TypeParams) == 0 || adt.Refinement != nil {
			continue
		}
		if _, isRecord := recordShape(adt); isRecord {
			continue
		}
		sumTemplates[adt.Name.Value] = adt
	}
	if len(sumTemplates) == 0 {
		return nil
	}

	reported := map[typeSizeSite]bool{}
	var diagnostics []*diagnostic.Diagnostic
	instance := ""
	within := func(name string) {
		instance = ""
		if spelled := model.spelling(name); spelled != name {
			instance = " in " + spelled
		}
	}
	report := func(at token.Token, spelled string) {
		title := fmt.Sprintf("generic sum %s%s cannot be instantiated for code generation: type arguments must be named concrete types", spelled, instance)
		diag := diagnostic.NewDiagnosticFromTokenWithCode(&at, "compiler", CodeRecordLayout, title)
		diag.Package, diag.File = at.Origin()
		site := typeSizeSite{pkg: diag.Package, file: diag.File, at: diag.Range, title: diag.Title}
		if reported[site] {
			return
		}
		reported[site] = true
		diag.AddNote("compiled lanes monomorphize each concrete instantiation of a generic sum type and cannot yet mangle array, view, span, or function type arguments")
		diag.AddHelp("wrap the array, view, span, or function type in a declared struct and pass that struct as the type argument")
		diagnostics = append(diagnostics, diag)
	}

	var checkType func(typeExpr ast.Expression, declared token.Token)
	checkType = func(typeExpr ast.Expression, declared token.Token) {
		if typeExpr == nil {
			return
		}
		switch written := typeExpr.(type) {
		case *ast.FunctionTypeExpression:
			for _, parameter := range written.Parameters {
				checkType(parameter, declared)
			}
			checkType(written.Return, declared)
		case *ast.IndexExpression:
			if written.Dot {
				return
			}
			if element, isBuffer := bufferElement(written); isBuffer {
				checkType(element, declared)
				return
			}
			if written.TypeForm == ast.IndexArrayType {
				checkType(written.Left, declared)
				return
			}
			if marker, isIdent := written.Index.(*ast.Identifier); isIdent && (marker.Value == "" || marker.Value == "*") {
				checkType(written.Left, declared)
				return
			}
			if _, isFixed := written.Index.(*ast.IntegerLiteral); isFixed {
				if name, args, ok := flattenGenericApplication(written); !ok || sumTemplates[name] == nil || len(args) != len(sumTemplates[name].TypeParams) {
					checkType(written.Left, declared)
					return
				}
			}
			if name, args, ok := flattenGenericApplication(written); ok && len(args) > 0 {
				if template := sumTemplates[name]; template != nil && len(args) == len(template.TypeParams) {
					if _, instantiated := tc.ADTApplicationName(written); !instantiated {
						at := declared
						if own, positioned := ast.ExpressionToken(typeExpr); at.Line <= 0 && positioned {
							at = own
						}
						report(at, model.typeSpelling(written))
						return
					}
				}
				for _, arg := range args {
					checkType(arg, declared)
				}
			}
		}
	}

	var checkCheckedType func(typ typechecker.Type, declared token.Token)
	checkCheckedType = func(typ typechecker.Type, declared token.Token) {
		switch t := typ.(type) {
		case *typechecker.GenericType:
			if template := sumTemplates[t.Name]; template != nil && len(t.TypeArgs) == len(template.TypeParams) {
				if _, instantiated := tc.ADTInstantiationName(t.Name, t.TypeArgs); !instantiated {
					report(declared, tc.SourceSpelling(t))
					return
				}
			}
			for _, arg := range t.TypeArgs {
				checkCheckedType(arg, declared)
			}
		case *typechecker.ArrayType:
			checkCheckedType(t.ElementType, declared)
		case *typechecker.FunctionType:
			for _, parameter := range t.Parameters {
				checkCheckedType(parameter, declared)
			}
			checkCheckedType(t.ReturnType, declared)
		case *typechecker.BufferType:
			checkCheckedType(t.Element, declared)
		}
	}

	for _, name := range model.recordOrder {
		record := model.records[name]
		within(name)
		for i := range record.FieldOrder {
			field := &record.FieldOrder[i]
			if reportedRecordFields[name][field.Name] {
				continue
			}
			checkType(field.Value, field.Token)
		}
	}
	for _, name := range model.unionOrder {
		union := model.unions[name]
		within(name)
		for _, variant := range union.Variants {
			if variant == nil || variant.Payload == nil || unitPayload(variant.Payload) {
				continue
			}
			at := union.Token
			if variant.Name != nil {
				at = variant.Name.Token
			}
			checkType(variant.Payload, at)
		}
	}
	for _, statement := range root.Statements {
		switch declaration := statement.(type) {
		case *ast.ADTType:
			continue
		case *ast.FunctionStatement:
			if len(declaration.TypeParams) != 0 {
				continue
			}
		}
		instance = ""
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name != nil {
			if _, specialized := tc.FunctionInstantiation(function.Name.Value); specialized {
				instance = " in " + model.spelling(function.Name.Value)
			}
		}
		walkNodes(statement, func(node ast.Node) {
			switch declaration := node.(type) {
			case *ast.VariableDeclaration:
				at := declaration.Token
				if declaration.Name != nil {
					at = declaration.Name.Token
				}
				if declaration.Type != nil {
					checkType(declaration.Type, at)
					return
				}
				if env := tc.Env(); env != nil {
					checkCheckedType(env.CheckedDeclarationType(declaration), at)
				}
			case *ast.FunctionStatement:
				if declaration.Receiver != nil {
					checkType(declaration.Receiver.Type, declaration.Receiver.Token)
				}
				for _, parameter := range declaration.Parameters {
					if parameter != nil {
						checkType(parameter.Type, parameter.Token)
					}
				}
				checkType(declaration.ReturnType, declaration.Token)
			case *ast.FunctionLiteral:
				for _, parameter := range declaration.Parameters {
					if parameter != nil {
						checkType(parameter.Type, parameter.Token)
					}
				}
				checkType(declaration.ReturnType, declaration.Token)
			}
		})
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
