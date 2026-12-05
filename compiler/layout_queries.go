package compiler

// Oak's layout model for the layout builtins (docs/spec/40-records.md
// sections 6, 6a and 6b): `size_of[T]()`, `align_of[T]()` and
// `offset_of[T](field)` are numbers Oak computes, for every type the model
// places; a builtin that asks about any other type is refused
// (compiler/static_assert.go, OAK-R0303). A static_assert is decided
// with them on every lane (compiler/static_assert.go) and the interpreter
// evaluates the builtins to them. The checker records each query by
// position (typechecker/layout_builtins.go); this file answers them from
// the placement policies both backends already read: the primitive table
// semir.FieldRepresentations and semir.RecordLayoutWithSpec (the
// transliterations of Oak.RecordLayout and Oak.LayoutSpec), and
// semir.TaggedUnionLayout for a tagged union.
//
// The C compiler is no longer the authority on the numbers. It is a second
// opinion: wherever C is emitted, the backend asserts that `sizeof`,
// `_Alignof` and `offsetof` over the emitted type equal each answer given
// here (codegen/layout_agreement.go), so a disagreement between the two
// models stops the C build instead of becoming two programs.
//
// What a field may be is the C emitter's rule (codegen/records.go,
// naturalFieldRepresentation), restated over the same table so the answers
// are the numbers the emitted assertions ratify: a type the table cannot
// place leaves its record without a layout, and a query over it without an
// answer.

import (
	"errors"
	"fmt"
	"math/bits"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/typechecker"
)

// layoutPointerBytes is the size and alignment of a pointer on the recorded
// LP64 target model (docs/spec/92-ffi.md section 2.4): a function-typed
// field (docs/spec/90-backend.md section 9) and the base of a view or span.
const layoutPointerBytes = 8

// layoutModel places the program's concrete types on demand.
type layoutModel struct {
	tc *typechecker.TypeChecker
	// records, unions and refinements are the concrete type declarations:
	// the declared ones and every instantiation of a template the checker
	// recorded, the set the native lane places (lowerNativeBodies) and the
	// C backend emits. A refinement maps to its base type.
	records     map[string]*ast.RecordLiteral
	unions      map[string]*ast.ADTType
	refinements map[string]ast.Expression
	// declared is the name of every type the program declares, by its
	// spelling, for the note of a name that is also a builtin type's
	// (unplacedBuiltinError).
	declared map[string]*ast.Identifier
	placed   map[string]layoutPlacement
	placing  map[string]bool
	// recordOrder lists the records in the order the model read them: the
	// declared ones in source order, then the instantiations as the checker
	// recorded them (compiler/record_layouts.go reports in this order).
	// unionOrder is the same for the tagged unions.
	recordOrder []string
	unionOrder  []string
	// extents caches the unbounded size of each named type, and measuring
	// marks the ones being counted (compiler/type_sizes.go).
	extents   map[string]typeExtent
	measuring map[string]bool
}

// layoutPlacement is one type's placement, or why it has none.
type layoutPlacement struct {
	layout semir.Representation
	err    error
}

// newLayoutModel reads the type declarations of a checked program.
func newLayoutModel(root *ast.Program, tc *typechecker.TypeChecker) *layoutModel {
	model := &layoutModel{
		tc:          tc,
		records:     map[string]*ast.RecordLiteral{},
		unions:      map[string]*ast.ADTType{},
		refinements: map[string]ast.Expression{},
		declared:    map[string]*ast.Identifier{},
		placed:      map[string]layoutPlacement{},
		placing:     map[string]bool{},
		extents:     map[string]typeExtent{},
		measuring:   map[string]bool{},
	}
	if root == nil || tc == nil {
		return model
	}
	templates := map[string]*ast.ADTType{}
	declare := func(declaration *ast.ADTType) {
		name := declaration.Name.Value
		if declaration.Refinement != nil {
			// A refinement has its base's representation
			// (docs/spec/20-types.md section 12).
			if len(declaration.Variants) == 1 && declaration.Variants[0].Payload != nil {
				model.refinements[name] = declaration.Variants[0].Payload
			}
			return
		}
		if literal, isRecord := recordShape(declaration); isRecord {
			model.records[name] = literal
			model.recordOrder = append(model.recordOrder, name)
			return
		}
		model.unions[name] = declaration
		model.unionOrder = append(model.unionOrder, name)
	}
	for _, statement := range root.Statements {
		declaration, isADT := statement.(*ast.ADTType)
		if !isADT || declaration.Name == nil {
			continue
		}
		if _, known := model.declared[declaration.Name.Value]; !known {
			model.declared[declaration.Name.Value] = declaration.Name
		}
		if len(declaration.TypeParams) > 0 {
			templates[declaration.Name.Value] = declaration
			continue
		}
		declare(declaration)
	}
	for _, specialized := range specializedInstantiationDeclarations(tc, templates) {
		name := specialized.Name.Value
		_, isRecord := model.records[name]
		_, isUnion := model.unions[name]
		_, isRefinement := model.refinements[name]
		if isRecord || isUnion || isRefinement {
			// A declared type owns the name; the C backend refuses the
			// collision itself.
			continue
		}
		declare(specialized)
	}
	return model
}

// answer is the number of one recorded query, or why the model has none.
func (m *layoutModel) answer(query typechecker.LayoutQuery) (uint32, error) {
	if query.Type != nil {
		// A type with no name of its own (an array, a view, a span, an
		// atomic cell) is placed as a field of that type is.
		rep, err := m.member(query.Type)
		if err != nil {
			return 0, err
		}
		switch query.Kind {
		case "size_of":
			return rep.Size, nil
		case "align_of":
			return rep.Alignment, nil
		}
		return 0, fmt.Errorf("%s has no fields", queriedTypeSpelling(query))
	}
	if !query.Record {
		// A primitive the table does not hold, and a type the checker
		// could only spell (a function value, a Buffer, an anonymous
		// record shape), have no placement.
		rep, placed := m.primitive(query.TypeName)
		if !placed {
			return 0, fmt.Errorf("the type %s has no established placement", queriedTypeSpelling(query))
		}
		switch query.Kind {
		case "size_of":
			return rep.Size, nil
		case "align_of":
			return rep.Alignment, nil
		}
		return 0, fmt.Errorf("%s has no fields", queriedTypeSpelling(query))
	}
	layout, err := m.named(query.TypeName)
	if err != nil {
		return 0, err
	}
	switch query.Kind {
	case "size_of":
		return layout.Size, nil
	case "align_of":
		return layout.Alignment, nil
	case "offset_of":
		for _, field := range layout.Fields {
			if field.Name == query.Field {
				return field.Offset, nil
			}
		}
		if layout.Kind == semir.RepresentationTaggedUnion && query.Field == "payload" {
			return 0, fmt.Errorf("tagged union %s has no payload: none of its variants carries one", queriedTypeSpelling(query))
		}
		return 0, fmt.Errorf("%s has no field %s", queriedTypeSpelling(query), query.Field)
	}
	return 0, fmt.Errorf("%s is not a layout query", query.Kind)
}

// spelling is a name of the checked program as a diagnostic prints it: the
// model knows an instance of a generic record or sum by the symbol of its
// specialization, and a message spells it as the application the source
// writes (docs/spec/15-diagnostics.md section 4,
// typechecker.SourceSpellingOfName). Any other name is itself.
func (m *layoutModel) spelling(name string) string {
	if m.tc == nil {
		return name
	}
	return m.tc.SourceSpellingOfName(name)
}

// typeSpelling is a field, payload or queried type expression spelled the
// same way: in the declarations the model reads, the field of an instance
// is typed by the symbol of another.
func (m *layoutModel) typeSpelling(typeExpr ast.Expression) string {
	if m.tc == nil {
		return typeExpr.String()
	}
	return m.tc.SourceSpellingOfTypeExpression(typeExpr)
}

// primitive places a primitive type by name, and reports false for a name
// the table does not hold. The machine-sized names take the width the
// target's data model gives them (docs/spec/20-types.md section 11;
// typechecker.FixedWidthName) and then the table's placement.
func (m *layoutModel) primitive(name string) (semir.RecordFieldRepresentation, bool) {
	if rep, ok := semir.FieldRepresentations[name]; ok {
		return rep, true
	}
	if m.tc != nil {
		if fixed := m.tc.FixedWidthName(name); fixed != "" {
			if rep, ok := semir.FieldRepresentations[fixed]; ok {
				return rep, true
			}
		}
	}
	return semir.RecordFieldRepresentation{}, false
}

// named places a declared record or tagged union once.
func (m *layoutModel) named(name string) (semir.Representation, error) {
	if done, ok := m.placed[name]; ok {
		return done.layout, done.err
	}
	if m.placing[name] {
		return semir.Representation{}, fmt.Errorf("%s contains itself by value", m.spelling(name))
	}
	m.placing[name] = true
	var placement layoutPlacement
	if record, isRecord := m.records[name]; isRecord {
		placement.layout, placement.err = m.placeRecord(name, record)
	} else if union, isUnion := m.unions[name]; isUnion {
		placement.layout, placement.err = m.placeUnion(name, union)
	} else {
		placement.err = fmt.Errorf("%s is not a declared record or tagged union of this program", m.spelling(name))
	}
	delete(m.placing, name)
	m.placed[name] = placement
	return placement.layout, placement.err
}

// placeRecord is the placement of a declared record under its layout spec
// (docs/spec/40-records.md sections 6 and 6a), as the C backend emits and
// asserts it (codegen/records.go, emitRecordTypeDef).
func (m *layoutModel) placeRecord(name string, record *ast.RecordLiteral) (semir.Representation, error) {
	if len(record.FieldOrder) == 0 {
		empty := m.unplacedRecord(name, "", "has no fields, and so no layout", nil)
		empty.empty = true
		return semir.Representation{}, empty
	}
	spec := semir.RecordLayoutSpec{}
	if record.Layout != nil {
		spec.Packed = record.Layout.Packed
		spec.Align = record.Layout.Align
		spec.NoPadding = record.Layout.NoPadding
	}
	fields := make([]semir.RecordFieldRepresentation, 0, len(record.FieldOrder))
	for _, field := range record.FieldOrder {
		rep, err := m.member(field.Value)
		if err != nil {
			return semir.Representation{}, m.unplacedRecord(name, field.Name, fmt.Sprintf("has no layout: field %s: %v", field.Name, err), err)
		}
		if spec.Packed {
			// Dense placement can land an atomic cell unaligned, and a
			// raised member alignment contradicts it (section 6a).
			if _, isAtomic := atomicCarrierOf(field.Value); isAtomic {
				return semir.Representation{}, m.unplacedRecord(name, field.Name, fmt.Sprintf("has no layout: a packed record cannot hold the atomic field %s", field.Name), nil)
			}
			if field.Align != 0 {
				return semir.Representation{}, m.unplacedRecord(name, field.Name, fmt.Sprintf("has no layout: a packed record cannot raise the alignment of field %s", field.Name), nil)
			}
		}
		if field.Align != 0 {
			if field.Align < rep.Alignment {
				return semir.Representation{}, m.unplacedRecord(name, field.Name, fmt.Sprintf("has no layout: field %s declares alignment %d, below its natural alignment %d", field.Name, field.Align, rep.Alignment), nil)
			}
			rep.Alignment = field.Align
		}
		rep.Name = field.Name
		fields = append(fields, rep)
	}
	layout, err := semir.RecordLayoutWithSpec(fields, spec)
	if err != nil {
		return semir.Representation{}, m.unplacedRecord(name, "", fmt.Sprintf("has no layout: %v", err), err)
	}
	return layout, nil
}

// recordLayoutError is why a record has no layout: the record by the name
// the model knows it by and as the source spells it (an instance is its
// template applied, docs/spec/15-diagnostics.md section 4), the field the
// reason is about ("" when it is about the record as a whole), and what is
// wrong, worded to follow the record's name. cause is the placement error
// of the field's type, so a caller can tell the record that holds the cause
// from one that only holds such a record by value
// (compiler/record_layouts.go).
type recordLayoutError struct {
	record  string
	spelled string
	field   string
	what    string
	cause   error
	// empty marks a record with no fields. It has no layout to ask about
	// and none to give a field of its type, and it is not a struct a
	// backend emits (docs/spec/40-records.md section 11).
	empty bool
}

func (e *recordLayoutError) Error() string { return "record " + e.spelled + " " + e.what }

func (e *recordLayoutError) Unwrap() error { return e.cause }

// unplacedRecord is the error of a record without a layout.
func (m *layoutModel) unplacedRecord(name, field, what string, cause error) *recordLayoutError {
	return &recordLayoutError{record: name, spelled: m.spelling(name), field: field, what: what, cause: cause}
}

// placeUnion is the placement of a tagged union as the C backend emits it
// (docs/spec/92-ffi.md section 2.6): the u32 tag, then the union of every
// payload. Its fields are `tag` and, when a variant carries one, `payload`.
func (m *layoutModel) placeUnion(name string, union *ast.ADTType) (semir.Representation, error) {
	payloads := []semir.RecordFieldRepresentation{}
	for _, variant := range union.Variants {
		if variant == nil || variant.Name == nil || variant.Payload == nil || unitPayload(variant.Payload) {
			continue
		}
		rep, err := m.member(variant.Payload)
		if err != nil {
			return semir.Representation{}, fmt.Errorf("tagged union %s has no layout: variant %s: %w", m.spelling(name), variant.Name.Value, err)
		}
		rep.Name = variant.Name.Value
		payloads = append(payloads, rep)
	}
	layout, err := semir.TaggedUnionLayout(payloads)
	if err != nil {
		return semir.Representation{}, fmt.Errorf("tagged union %s has no layout: %w", m.spelling(name), err)
	}
	return layout, nil
}

// member is the size and natural alignment of one field or payload type.
func (m *layoutModel) member(typeExpr ast.Expression) (semir.RecordFieldRepresentation, error) {
	unplaced := func() (semir.RecordFieldRepresentation, error) {
		return semir.RecordFieldRepresentation{}, fmt.Errorf("the type %s has no established placement", m.typeSpelling(typeExpr))
	}
	of := func(layout semir.Representation, err error) (semir.RecordFieldRepresentation, error) {
		if err != nil {
			return semir.RecordFieldRepresentation{}, err
		}
		return semir.RecordFieldRepresentation{Size: layout.Size, Alignment: layout.Alignment}, nil
	}
	// An atomic cell is placed as its carrier (docs/spec/65-machine-memory.md
	// section 1).
	if carrier, isAtomic := atomicCarrierOf(typeExpr); isAtomic {
		if rep, ok := semir.FieldRepresentations[carrier]; ok {
			return rep, nil
		}
		return unplaced()
	}
	// An application of a record or union template (Idx[Thread],
	// Ring[u8, 4]) is the instantiation the checker recorded for it.
	if mangled, isApplication := m.tc.ADTApplicationName(typeExpr); isApplication {
		return of(m.named(mangled))
	}
	// A function-typed field is a plain function pointer.
	if _, isFunction := typeExpr.(*ast.FunctionTypeExpression); isFunction {
		return semir.RecordFieldRepresentation{Size: layoutPointerBytes, Alignment: layoutPointerBytes}, nil
	}
	if index, isIndex := typeExpr.(*ast.IndexExpression); isIndex {
		if index.Dot {
			return unplaced()
		}
		// A generic refinement applied to literals is its specialization
		// (docs/spec/20-types.md section 12.1).
		if name, isRefinement := m.tc.RefinementApplicationName(index); isRefinement {
			return m.member(&ast.Identifier{Token: index.Token, Value: name})
		}
		// A view, a span, and a Buffer (docs/spec/92-ffi.md sections 2.4
		// and 2.8.6) are the {base, len} struct: a pointer and a u32.
		marker, isMarker := index.Index.(*ast.Identifier)
		if isBufferType(index) || (isMarker && (marker.Value == "" || marker.Value == "*")) {
			return of(semir.NaturalRecordLayout([]semir.RecordFieldRepresentation{
				{Name: "base", Size: layoutPointerBytes, Alignment: layoutPointerBytes},
				{Name: "len", Size: 4, Alignment: 4},
			}))
		}
		// An owned array [N]T is N contiguous elements at the element's
		// alignment.
		if length, isFixed := index.Index.(*ast.IntegerLiteral); isFixed {
			count := arrayLength(length)
			if count == 0 {
				return semir.RecordFieldRepresentation{}, fmt.Errorf("the array %s has no elements, and so no placement", m.typeSpelling(typeExpr))
			}
			// The limit of the compiled lanes comes first, and is counted
			// without a bound (compiler/type_sizes.go): the product below
			// wrapped for a length such as 2^62 over a four-byte element,
			// and the array was placed with a size of 0.
			if tooLarge := m.oversize(typeExpr); tooLarge != nil {
				return semir.RecordFieldRepresentation{}, tooLarge
			}
			element, err := m.member(index.Left)
			if err != nil {
				return semir.RecordFieldRepresentation{}, err
			}
			// Under the limit the product fits a u64; it is checked all the
			// same, so that a wrap can only fail.
			high, total := bits.Mul64(uint64(element.Size), count)
			if high != 0 || total > uint64(^uint32(0)) {
				return semir.RecordFieldRepresentation{}, fmt.Errorf("the array %s is larger than a u32 can count", m.typeSpelling(typeExpr))
			}
			return semir.RecordFieldRepresentation{Size: uint32(total), Alignment: element.Alignment}, nil
		}
		return unplaced()
	}
	name, isName := typeExpr.(*ast.Identifier)
	if !isName {
		return unplaced()
	}
	// A name the checker reads as a builtin type is placed as that type,
	// whatever the program declares under it (docs/spec/20-types.md
	// section 11.0c): `int: type = i64` beside a field `held: int` leaves
	// the field the builtin's, for the checker and for the member the C
	// backend emits. Placed as the declaration, the record had the size of
	// one program and the members of another, and the C compiler stopped
	// on the layout agreement of a program `oak vet` accepts.
	if typechecker.BuiltinType(name.Value) {
		if rep, ok := semir.FieldRepresentations[name.Value]; ok {
			return rep, nil
		}
		// The declaration under the name is the root's, which holds it
		// under an internal spelling (ast.GivenUpName), or a source's
		// that was read without one.
		declared := m.declared[name.Value]
		if declared == nil {
			declared = m.declared[ast.GivenUpName(name.Value)]
		}
		if declared != nil {
			return semir.RecordFieldRepresentation{}, &unplacedBuiltinError{spelled: m.typeSpelling(typeExpr), declared: declared}
		}
		return unplaced()
	}
	if base, isRefinement := m.refinements[name.Value]; isRefinement {
		if m.placing[name.Value] {
			return semir.RecordFieldRepresentation{}, fmt.Errorf("the refinement %s is its own base", m.spelling(name.Value))
		}
		m.placing[name.Value] = true
		rep, err := m.member(base)
		delete(m.placing, name.Value)
		return rep, err
	}
	// A scalar, or a fixed vector under its library name (simd.F32x4).
	if rep, ok := semir.FieldRepresentations[name.Value]; ok {
		return rep, nil
	}
	_, isRecord := m.records[name.Value]
	_, isUnion := m.unions[name.Value]
	if isRecord || isUnion {
		return of(m.named(name.Value))
	}
	return unplaced()
}

// unplacedBuiltinError is the placement error of a name that is a builtin
// type without an established placement, written in a program that
// declares a type under the name. The name is the builtin either way
// (docs/spec/20-types.md section 11.0c), so the reason reads as it does
// without the declaration; the error carries the declaration, and the
// diagnostic says which of the two types of that spelling the position
// names (builtinTypeNote).
type unplacedBuiltinError struct {
	spelled  string
	declared *ast.Identifier
}

func (e *unplacedBuiltinError) Error() string {
	return fmt.Sprintf("the type %s has no established placement", e.spelled)
}

// builtinTypeNote is the note for a reason that is such a name, and ""
// for any other reason. It says what the checker does today, and settles
// nothing of whether a declaration may take the name.
func builtinTypeNote(reason error) string {
	var under *unplacedBuiltinError
	if !errors.As(reason, &under) || under.declared == nil {
		return ""
	}
	where := ""
	if at := under.declared.Token; at.Line > 0 {
		where = fmt.Sprintf(" at %d:%d", at.Line, at.Column)
		if _, file := diagnostic.TokenOrigin(&at); file != "" {
			where = fmt.Sprintf(" at %s:%d:%d", file, at.Line, at.Column)
		}
	}
	return fmt.Sprintf("two types are spelled %s in this program: the builtin type, and the type declared%s. Where a type is written the name is the builtin type (type 1 of the 2 spelled this way), whatever the program declares under it; the declared type is what its own constructors make (docs/spec/20-types.md section 11.0c)",
		under.spelled, where)
}

// atomicCarrierOf reads the carrier of an `Atomic[T]` cell type.
func atomicCarrierOf(typeExpr ast.Expression) (string, bool) {
	index, isIndex := typeExpr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return "", false
	}
	base, isBase := index.Left.(*ast.Identifier)
	carrier, isCarrier := index.Index.(*ast.Identifier)
	if !isBase || !isCarrier || base.Value != "Atomic" || !semir.AtomicCarrierAllowed(carrier.Value) {
		return "", false
	}
	return carrier.Value, true
}

// isBufferType recognizes the type syntax Buffer[T] and Buffer[T, S]
// (docs/spec/92-ffi.md section 2.8).
func isBufferType(index *ast.IndexExpression) bool {
	if base, isBase := index.Left.(*ast.Identifier); isBase && base.Value == "Buffer" {
		return true
	}
	if inner, isInner := index.Left.(*ast.IndexExpression); isInner {
		base, isBase := inner.Left.(*ast.Identifier)
		return isBase && base.Value == "Buffer"
	}
	return false
}

// unitPayload reports a variant's explicitly declared unit payload, which
// contributes no bytes to the union.
func unitPayload(payload ast.Expression) bool {
	name, isName := payload.(*ast.Identifier)
	return isName && name.Value == "()"
}
