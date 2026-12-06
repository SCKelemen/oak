package compiler

// The largest type a compiled lane lays out (docs/spec/90-backend.md
// section 6b).
//
// A compiled lane gives storage to every type a program names: a local, a
// global, a parameter, a result, a record field, the payload of a sum, the
// element of a view. The C backend spells each one in C, an owned array as
// a structure around a C array (codegen/arrays.go), and the C compiler has
// a largest object it will lay out. A type over it reached the user as the
// C compiler's own error: `a: [65536][65536][65536][65536]u8` passed `oak
// vet` and was clang's "array is too large (65536 elements)" (review:
// compiler-pipeline F5, the part #1084 left: that change refused the same
// type as a record field only).
//
// One function decides it for every position, layoutModel.oversize, over
// one size, layoutModel.extent, which counts in math/big: a size is a
// product of lengths, 2^64 for the type above, and a count in a machine
// word wraps. The record placement and the layout builtins of
// compiler/layout_queries.go ask it before they count in the u32 of the
// layout model, and checkTypeSizes asks it for every other type the program
// declares.
//
// The limit is a restriction of the compiled lanes and not a rule of the
// language, so the check belongs to code generation
// (Compilation.codegenChecks: Lower, and `oak vet`). `oak prove` and the
// REPL lay nothing out and keep a program that declares such a type.

import (
	"fmt"
	"math/big"
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/lsp"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// CodeTypeSize reports a type of the program that is larger than the
// largest type the compiled lanes lay out for the target
// (docs/spec/90-backend.md section 6b).
const CodeTypeSize = "OAK-R0306"

// typeSizeLimit is the largest size in bytes of a type the compiled lanes
// lay out for a target whose pointers are pointerBits wide. It is the C
// lane's bound: the native lanes build beside the C backend and leave to it
// what they do not lower.
//
//   - A 32-bit target: 2^32 - 1 bytes, the largest count its size_t holds.
//     `[4294967295]u8` compiles and `[65536][65536]u8` (2^32 bytes) is
//     "array is too large". clang refuses nothing else there: a structure
//     that is larger as a whole than its size_t counts compiles with a
//     size that wrapped (sizeof of two members of 2^31 bytes and one byte
//     is 1), so for a record or a sum this limit is the only check.
//   - A 64-bit target: 2^60 - 1 bytes. clang counts the size of a type in
//     bits, in 64 of them. It refuses an array type of 2^61 bytes or more
//     wherever one is written ("array is too large"), and a structure of
//     2^60 bytes or more wherever it lays the structure out ("structure ...
//     is too large, which exceeds maximum allowed size of
//     1152921504606846976 bytes"): the type of a local, a parameter, a
//     member, an object the program names, the operand of sizeof. An owned
//     array is emitted as a structure, so the structure's bound is the one
//     a program meets. `[1073741823][1073741825]u8` (2^60 - 1 bytes)
//     compiles as a local, a parameter, a global the program reads and
//     the operand of sizeof, and `[1073741824][1073741824]u8` (2^60) as
//     none of them.
//
// Between 2^60 and 2^61 the C compiler is silent about a structure it never
// lays out: the type of a global nothing names, of a parameter of a
// function it does not emit, of the element of a view nothing indexes. The
// limit holds for those as well. It is one number for a type, wherever the
// type is written, and the first use of such an object is the C compiler's
// error.
//
// Measured on 2026-11-30 (TestTypeSizeLimitIsTheCCompilers compiles the two
// sides of the 64-bit boundary with the C compiler on PATH): Apple clang
// 21.0.0 (clang-2100.1.1.101) for darwin/arm64, and clang 21.1.8, the one
// zig cc 0.16.0 runs, for linux/arm64, linux/riscv64, linux/amd64,
// freestanding/arm and wasip1/wasm32. The number belongs to the C driver.
// One with a lower bound has to lower it here; GCC documents PTRDIFF_MAX,
// which was not measured.
func typeSizeLimit(pointerBits int) uint64 {
	if pointerBits <= 32 {
		return 1<<32 - 1
	}
	return 1<<60 - 1
}

// typeExtent is the size and the alignment of a type in bytes. The size has
// no bound. atLeast marks a size that is a lower bound: the type holds a
// member the placement rule has no size for (a `string`, a `c` type),
// counted as the least a compiled lane gives one.
type typeExtent struct {
	size    *big.Int
	align   uint64
	known   bool
	atLeast bool
}

// typeSizeError is a type larger than the limit of the compiled lanes: what
// it is, as the source spells it, its size (or the least it can be), and
// the limit of the target's pointer width.
type typeSizeError struct {
	what        string
	size        *big.Int
	atLeast     bool
	limit       uint64
	pointerBits int
}

// counted spells the size: "N bytes", or "at least N bytes" for a bound.
func (e *typeSizeError) counted() string {
	if e.atLeast {
		return "at least " + e.size.String() + " bytes"
	}
	return e.size.String() + " bytes"
}

func (e *typeSizeError) Error() string {
	return fmt.Sprintf("%s is %s, and a type built for a %d-bit target is at most %d bytes", e.what, e.counted(), e.pointerBits, e.limit)
}

// title names the target the program is built for.
func (e *typeSizeError) title(built target.Target) string {
	return fmt.Sprintf("%s is %s, and a type built for %s is at most %d bytes", e.what, e.counted(), built.String(), e.limit)
}

// pointerBits is the width of a pointer in the data model the program was
// checked under (target.Target.DataModel), which the checker holds as the
// width of `uptr`.
func (m *layoutModel) pointerBits() int {
	if m.tc != nil && m.tc.FixedWidthName("uptr") == "u32" {
		return 32
	}
	return 64
}

// sizeLimit is the limit of the compiled lanes for this program's target.
func (m *layoutModel) sizeLimit() uint64 { return typeSizeLimit(m.pointerBits()) }

// oversize reports a type that is larger than the limit of the compiled
// lanes. It returns nil for a type within the limit, and for one the
// placement rule has no size for (a `string`, a `c` type, a shape): such a
// type is not an array, a record or a sum, and its size is not what keeps
// it from a lane. An array, a record or a sum that holds one is counted
// with the least that member can be, so a size reported here is never more
// than the type has.
func (m *layoutModel) oversize(typeExpr ast.Expression) *typeSizeError {
	return m.overLimit("the type "+m.typeSpelling(typeExpr), m.extent(typeExpr))
}

// overLimit compares one counted size with the limit.
func (m *layoutModel) overLimit(what string, extent typeExtent) *typeSizeError {
	if !extent.known {
		return nil
	}
	limit := m.sizeLimit()
	if extent.size.Cmp(new(big.Int).SetUint64(limit)) <= 0 {
		return nil
	}
	return &typeSizeError{what: what, size: extent.size, atLeast: extent.atLeast, limit: limit, pointerBits: m.pointerBits()}
}

// arrayLength is the length a type `[N]T` writes: a literal of the full
// u64 range (ast.IntegerLiteral.Wide).
func arrayLength(length *ast.IntegerLiteral) uint64 {
	if length.Wide {
		return length.Magnitude()
	}
	if length.Value < 0 {
		return 0
	}
	return uint64(length.Value)
}

// extent is the size and the alignment of a type in bytes, as the compiled
// lanes lay it out: the placement rule of member, placeRecord and
// placeUnion (which the C emitter's is restated from), with three
// differences that a limit needs. It counts in math/big, so that no sum or
// product wraps: `[65536][65536][65536][65536]u8` is 2^64 bytes, one more
// than a u64 holds. A pointer has the width of the target's data model,
// where the layout model records LP64 (docs/spec/92-ffi.md section 2.4):
// the limit of a 32-bit target is counted in that target's bytes. And an
// array, a record or a sum that holds a member the rule has no size for is
// counted without it, as a lower bound (typeExtent.atLeast). It reports
// unknown for a type that is such a member itself.
func (m *layoutModel) extent(typeExpr ast.Expression) typeExtent {
	unknown := typeExtent{}
	sized := func(size, align uint64) typeExtent {
		return typeExtent{size: new(big.Int).SetUint64(size), align: align, known: true}
	}
	if typeExpr == nil {
		return unknown
	}
	if carrier, isAtomic := atomicCarrierOf(typeExpr); isAtomic {
		if rep, ok := semir.FieldRepresentations[carrier]; ok {
			return sized(uint64(rep.Size), uint64(rep.Alignment))
		}
		return unknown
	}
	if m.tc != nil {
		if mangled, isApplication := m.tc.ADTApplicationName(typeExpr); isApplication {
			return m.extentOf(mangled)
		}
	}
	pointer := uint64(m.pointerBits() / 8)
	if _, isFunction := typeExpr.(*ast.FunctionTypeExpression); isFunction {
		return sized(pointer, pointer)
	}
	if index, isIndex := typeExpr.(*ast.IndexExpression); isIndex {
		if index.Dot {
			return unknown
		}
		if m.tc != nil {
			if name, isRefinement := m.tc.RefinementApplicationName(index); isRefinement {
				return m.extent(&ast.Identifier{Token: index.Token, Value: name})
			}
		}
		// A view, a span and a Buffer are a pointer and a u32, padded to
		// the pointer.
		marker, isMarker := index.Index.(*ast.Identifier)
		if isBufferType(index) || (isMarker && (marker.Value == "" || marker.Value == "*")) {
			return sized(2*pointer, pointer)
		}
		length, isFixed := index.Index.(*ast.IntegerLiteral)
		if !isFixed {
			return unknown
		}
		// An element the rule has no size for is at least one byte: a
		// compiled lane stores no value of no size
		// (docs/spec/90-backend.md section 5b).
		element := m.extent(index.Left)
		if !element.known {
			element = typeExtent{size: big.NewInt(1), align: 1, known: true, atLeast: true}
		}
		size := new(big.Int).SetUint64(arrayLength(length))
		return typeExtent{size: size.Mul(size, element.size), align: element.align, known: true, atLeast: element.atLeast}
	}
	name, isName := typeExpr.(*ast.Identifier)
	if !isName {
		return unknown
	}
	// A name the checker reads as a builtin type is counted as that type,
	// whatever the program declares under it (docs/spec/20-types.md
	// section 11.0c): an element annotated `u64` is eight bytes beside
	// `u64: type = u8 where value > 5`, as it is in the type every lane
	// builds. Counted as the refinement's base, an array of such elements
	// passed the limit at an eighth of its size and the C compiler
	// stopped on it, and an array of bytes beside a refinement named
	// `u8` over a `u64` was refused at an eighth of the limit.
	if typechecker.BuiltinType(name.Value) {
		if rep, ok := m.primitive(name.Value); ok {
			return sized(uint64(rep.Size), uint64(rep.Alignment))
		}
		return unknown
	}
	if base, isRefinement := m.refinements[name.Value]; isRefinement {
		if m.measuring[name.Value] {
			return unknown
		}
		m.measuring[name.Value] = true
		extent := m.extent(base)
		delete(m.measuring, name.Value)
		return extent
	}
	// A scalar, a machine-sized integer at the width the target's data
	// model gives it, or a fixed vector under its library name.
	if rep, ok := m.primitive(name.Value); ok {
		return sized(uint64(rep.Size), uint64(rep.Alignment))
	}
	return m.extentOf(name.Value)
}

// extentOf is the extent of a declared record or tagged union, counted
// once. A type that holds itself by value has none; the checker refuses it.
func (m *layoutModel) extentOf(name string) typeExtent {
	if done, ok := m.extents[name]; ok {
		return done
	}
	if m.measuring[name] {
		return typeExtent{}
	}
	m.measuring[name] = true
	var extent typeExtent
	if record, isRecord := m.records[name]; isRecord {
		extent = m.recordExtent(record)
	} else if union, isUnion := m.unions[name]; isUnion {
		extent = m.unionExtent(union)
	}
	delete(m.measuring, name)
	m.extents[name] = extent
	return extent
}

// recordExtent is the size of a record under its layout spec, as
// semir.RecordLayoutWithSpec places it (docs/spec/40-records.md sections 6
// and 6a): each field at its alignment and the size rounded up to the
// record's, or the fields back to back for a packed record. A field the
// rule has no size for is left out, which makes the count a lower bound:
// placing it can only move what follows it further.
func (m *layoutModel) recordExtent(record *ast.RecordLiteral) typeExtent {
	packed, raised := false, uint64(0)
	if record.Layout != nil {
		packed, raised = record.Layout.Packed, uint64(record.Layout.Align)
	}
	end := new(big.Int)
	alignment := uint64(1)
	atLeast := false
	for _, field := range record.FieldOrder {
		member := m.extent(field.Value)
		if !member.known {
			atLeast = true
			continue
		}
		atLeast = atLeast || member.atLeast
		if !packed {
			fieldAlignment := max(member.align, uint64(field.Align))
			alignUp(end, fieldAlignment)
			alignment = max(alignment, fieldAlignment)
		}
		end.Add(end, member.size)
	}
	if packed {
		alignment = max(1, raised)
	} else {
		alignment = max(alignment, raised)
	}
	alignUp(end, alignment)
	return typeExtent{size: end, align: alignment, known: true, atLeast: atLeast}
}

// unionExtent is the size of a tagged union as semir.TaggedUnionLayout
// places it (docs/spec/92-ffi.md section 2.6): the u32 tag, then the union
// of the payloads at the strictest of their alignments. A payload the rule
// has no size for is left out, as a field of a record is.
func (m *layoutModel) unionExtent(union *ast.ADTType) typeExtent {
	largest := new(big.Int)
	payloadAlignment := uint64(1)
	carries, atLeast := false, false
	for _, variant := range union.Variants {
		if variant == nil || variant.Payload == nil || unitPayload(variant.Payload) {
			continue
		}
		member := m.extent(variant.Payload)
		if !member.known {
			atLeast = true
			continue
		}
		atLeast = atLeast || member.atLeast
		carries = true
		if member.size.Cmp(largest) > 0 {
			largest.Set(member.size)
		}
		payloadAlignment = max(payloadAlignment, member.align)
	}
	end := new(big.Int).SetUint64(uint64(semir.TaggedUnionTagSize))
	alignment := uint64(semir.TaggedUnionTagSize)
	if carries {
		alignUp(largest, payloadAlignment)
		alignUp(end, payloadAlignment)
		end.Add(end, largest)
		alignment = max(alignment, payloadAlignment)
	}
	alignUp(end, alignment)
	return typeExtent{size: end, align: alignment, known: true, atLeast: atLeast}
}

// alignUp rounds value up to a multiple of alignment in place.
func alignUp(value *big.Int, alignment uint64) {
	if alignment <= 1 {
		return
	}
	step := new(big.Int).SetUint64(alignment)
	remainder := new(big.Int).Mod(value, step)
	if remainder.Sign() != 0 {
		value.Add(value, step.Sub(step, remainder))
	}
}

// typeSizeCheck collects the diagnostics of checkTypeSizes.
type typeSizeCheck struct {
	model *layoutModel
	built target.Target
	// instance names the instantiation being checked, " in Ring[Row, 4]"
	// or " in fill[u64]", and is empty outside one. A template is written
	// once and checked once for each instantiation, at the same line and
	// column, so a report says which one it is about, spelled as the
	// source applies the template (docs/spec/15-diagnostics.md section 4).
	instance    string
	reported    map[typeSizeSite]bool
	diagnostics []*diagnostic.Diagnostic
}

// typeSizeSite is where one type is written. A template is written once
// and checked through each of its instances, whose tokens are the
// template's.
type typeSizeSite struct {
	pkg, file string
	at        lsp.Range
	title     string
}

// checkTypeSizes returns one diagnostic for each type the program declares
// that is larger than the limit of the compiled lanes: the type of a
// global, a local, a parameter or a result, the field of a record and the
// payload of a tagged union, declared or an instantiation of a template,
// the element of a view, a span or a Buffer and the parameters and the
// result of a function type inside any of those, and a record or a tagged
// union whose members are within the limit and whose whole is not. A layout
// builtin over such a type is refused where the builtins are answered
// (compiler/static_assert.go), by the same function.
//
// A type that is over the limit because it holds a record or a tagged
// union that is over it is not reported beside that one: the cause is the
// declaration of the inner type.
func checkTypeSizes(root *ast.Program, tc *typechecker.TypeChecker, built target.Target) []*diagnostic.Diagnostic {
	if root == nil || tc == nil {
		return nil
	}
	check := &typeSizeCheck{model: newLayoutModel(root, tc), built: built, reported: map[typeSizeSite]bool{}}
	for _, name := range check.model.recordOrder {
		check.record(name)
	}
	for _, name := range check.model.unionOrder {
		check.union(name)
	}
	for _, statement := range root.Statements {
		switch declaration := statement.(type) {
		case *ast.ADTType:
			// Checked above, with the instantiations of the templates.
			continue
		case *ast.FunctionStatement:
			if len(declaration.TypeParams) != 0 {
				// A template is laid out through its instances.
				continue
			}
		}
		check.instance = ""
		if function, isFunction := statement.(*ast.FunctionStatement); isFunction && function.Name != nil {
			if _, specialized := tc.FunctionInstantiation(function.Name.Value); specialized {
				check.instance = " in " + check.model.spelling(function.Name.Value)
			}
		}
		// A template declared in a body is laid out through its instances
		// too (templateOfBody).
		walkLoweredNodes(statement, func(node ast.Node) {
			switch declaration := node.(type) {
			case *ast.VariableDeclaration:
				check.binding(declaration)
			case *ast.FunctionStatement:
				if declaration.Receiver != nil {
					check.written(declaration.Receiver.Type, declaration.Receiver.Token)
				}
				check.signature(declaration.Parameters, declaration.ReturnType, declaration.Token)
			case *ast.FunctionLiteral:
				check.signature(declaration.Parameters, declaration.ReturnType, declaration.Token)
			}
		})
	}
	return check.diagnostics
}

// within sets the instantiation a record or a tagged union is, if it is
// one: the model knows an instance by the symbol of its specialization and
// spells it as the application the source writes. A type the root holds
// under an internal spelling (ast.GivenUpName) is spelled as the program
// wrote it and is no instance.
func (c *typeSizeCheck) within(name string) {
	c.instance = ""
	if spelled := c.model.spelling(name); spelled != typechecker.WrittenTypeName(name) {
		c.instance = " in " + spelled
	}
}

// record checks the fields of one record and then the record as a whole.
func (c *typeSizeCheck) record(name string) {
	record := c.model.records[name]
	c.within(name)
	within := true
	for i := range record.FieldOrder {
		field := &record.FieldOrder[i]
		if c.model.oversize(field.Value) != nil {
			within = false
		}
		c.written(field.Value, field.Token)
	}
	if !within {
		return
	}
	if tooLarge := c.model.overLimit("record "+c.model.spelling(name), c.model.extentOf(name)); tooLarge != nil {
		c.report(record.Token, tooLarge, "")
	}
}

// union checks the payloads of one tagged union and then the union as a
// whole: its tag and its largest payload.
func (c *typeSizeCheck) union(name string) {
	union := c.model.unions[name]
	c.within(name)
	within := true
	for _, variant := range union.Variants {
		if variant == nil || variant.Payload == nil || unitPayload(variant.Payload) {
			continue
		}
		if c.model.oversize(variant.Payload) != nil {
			within = false
		}
		at := union.Token
		if variant.Name != nil {
			at = variant.Name.Token
		}
		c.written(variant.Payload, at)
	}
	if !within {
		return
	}
	if tooLarge := c.model.overLimit("tagged union "+c.model.spelling(name), c.model.extentOf(name)); tooLarge != nil {
		at := union.Token
		if union.Name != nil {
			at = union.Name.Token
		}
		c.report(at, tooLarge, "")
	}
}

// binding checks the type of a global or a local: the type it declares, or
// the one the checker inferred for it.
func (c *typeSizeCheck) binding(declaration *ast.VariableDeclaration) {
	at := declaration.Token
	if declaration.Name != nil {
		at = declaration.Name.Token
	}
	if declaration.Type != nil {
		c.written(declaration.Type, at)
		return
	}
	if env := c.model.tc.Env(); env != nil {
		if inferred, ok := checkedTypeSyntax(env.CheckedDeclarationType(declaration)); ok {
			c.written(inferred, at)
		}
	}
}

// signature checks the parameter and result types of a function.
func (c *typeSizeCheck) signature(parameters []*ast.FunctionParameter, result ast.Expression, at token.Token) {
	for _, parameter := range parameters {
		if parameter != nil {
			c.written(parameter.Type, parameter.Token)
		}
	}
	c.written(result, at)
}

// written checks the type written for one declaration, and then the types
// it reaches through a pointer: a lane lays those out too. The diagnostic
// is placed at the declaration, the name the type is given to: an array
// type carries the position of its element, the last thing it writes, and
// the argument of an instantiation carries none.
func (c *typeSizeCheck) written(typeExpr ast.Expression, declared token.Token) {
	if typeExpr == nil {
		return
	}
	if tooLarge := c.model.oversize(typeExpr); tooLarge != nil {
		if !c.model.holdsOversizeDeclaration(typeExpr) {
			at := declared
			if own, positioned := ast.ExpressionToken(typeExpr); at.Line <= 0 && positioned {
				at = own
			}
			c.report(at, tooLarge, c.instance)
		}
		return
	}
	switch written := typeExpr.(type) {
	case *ast.FunctionTypeExpression:
		for _, parameter := range written.Parameters {
			c.written(parameter, declared)
		}
		c.written(written.Return, declared)
	case *ast.IndexExpression:
		if written.Dot {
			return
		}
		if element, isBuffer := bufferElement(written); isBuffer {
			c.written(element, declared)
			return
		}
		if c.model.tc != nil {
			if _, isApplication := c.model.tc.ADTApplicationName(written); isApplication {
				// The arguments an instantiation stores are fields and
				// payloads of its declaration, checked there.
				return
			}
		}
		// The element of a view, a span or an owned array.
		c.written(written.Left, declared)
	}
}

// holdsOversizeDeclaration reports a type that is over the limit because
// the record or tagged union it names, or holds in an owned array, is.
func (m *layoutModel) holdsOversizeDeclaration(typeExpr ast.Expression) bool {
	for {
		if m.tc != nil {
			if mangled, isApplication := m.tc.ADTApplicationName(typeExpr); isApplication {
				return m.overLimit("", m.extentOf(mangled)) != nil
			}
		}
		index, isIndex := typeExpr.(*ast.IndexExpression)
		if !isIndex || index.Dot {
			break
		}
		if _, isFixed := index.Index.(*ast.IntegerLiteral); !isFixed {
			return false
		}
		typeExpr = index.Left
	}
	name, isName := typeExpr.(*ast.Identifier)
	if !isName {
		return false
	}
	_, isRecord := m.records[name.Value]
	_, isUnion := m.unions[name.Value]
	return (isRecord || isUnion) && m.overLimit("", m.extentOf(name.Value)) != nil
}

// bufferElement reads the element type of `Buffer[T]` and `Buffer[T, S]`
// (docs/spec/92-ffi.md section 2.8).
func bufferElement(index *ast.IndexExpression) (ast.Expression, bool) {
	if base, isBase := index.Left.(*ast.Identifier); isBase && base.Value == "Buffer" {
		return index.Index, true
	}
	if inner, isInner := index.Left.(*ast.IndexExpression); isInner {
		if base, isBase := inner.Left.(*ast.Identifier); isBase && base.Value == "Buffer" {
			return inner.Index, true
		}
	}
	return nil, false
}

// checkedTypeSyntax spells a type the checker inferred as the type syntax
// the model reads (the parser's forms, as
// typechecker/layout_builtins.go layoutTypeExpression writes them), for the
// types whose size the model counts: a scalar, an array, a view or a span
// of those, and a declared record or tagged union by its name.
func checkedTypeSyntax(checked typechecker.Type) (ast.Expression, bool) {
	switch t := checked.(type) {
	case *typechecker.PrimitiveType:
		return &ast.Identifier{Value: t.Name}, true
	case *typechecker.BoolType:
		return &ast.Identifier{Value: "Bool"}, true
	case *typechecker.RecordType:
		if t.Name != "" {
			return &ast.Identifier{Value: t.Name}, true
		}
	case *typechecker.ADTType:
		if t.Name != "" {
			return &ast.Identifier{Value: t.Name}, true
		}
	case *typechecker.GenericType:
		// An instance of a generic sum, as its application.
		return typechecker.ArgumentSpelling(t)
	case *typechecker.ArrayType:
		element, ok := checkedTypeSyntax(t.ElementType)
		if !ok {
			return nil, false
		}
		array := &ast.IndexExpression{TypeForm: ast.IndexArrayType, Left: element}
		switch {
		case t.IsSpan:
			array.Index = &ast.Identifier{Value: "*"}
		case t.IsSlice:
			array.Index = &ast.Identifier{Value: ""}
		case t.Length >= 0:
			digits := strconv.FormatInt(t.Length, 10)
			array.Index = &ast.IntegerLiteral{Token: token.Token{TokenKind: token.INT, Literal: digits}, Value: t.Length}
		default:
			return nil, false
		}
		return array, true
	}
	return nil, false
}

// report adds one diagnostic at a position, once. instance names the
// instantiation the type is written in (typeSizeCheck.instance).
func (c *typeSizeCheck) report(at token.Token, tooLarge *typeSizeError, instance string) {
	named := *tooLarge
	named.what += instance
	tooLarge = &named
	diag := diagnostic.NewDiagnosticFromTokenWithCode(&at, "compiler", CodeTypeSize, tooLarge.title(c.built))
	diag.Package, diag.File = diagnostic.TokenOrigin(&at)
	site := typeSizeSite{pkg: diag.Package, file: diag.File, at: diag.Range, title: diag.Title}
	if c.reported[site] {
		return
	}
	c.reported[site] = true
	if tooLarge.pointerBits <= 32 {
		diag.AddNote("the limit is the C lane's: an object of a 32-bit target has at most 2^32 - 1 bytes, the largest count its size_t holds (docs/spec/90-backend.md section 6b)")
	} else {
		diag.AddNote("the limit is the C lane's: the C compiler of a 64-bit target lays out a structure of at most 2^60 - 1 bytes, and an owned array is emitted as one (docs/spec/90-backend.md section 6b)")
	}
	c.diagnostics = append(c.diagnostics, diag)
}
