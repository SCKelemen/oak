// Package nativegen is the native backend for Oak bodies
// (docs/spec/94-assembler.md §9): it lowers a type-checked Oak function to
// an asm.Function — the same checked, verifiable, encodable object an
// `.oakasm` unit yields — so the compiler's own output is held to the seam
// checker's disciplines, proved against the Oak body by the verifier where
// the verifier reaches, and encoded by the Oak assembler into the companion
// object. The C backend stays the portable realization and the differential
// oracle. This file is the AArch64 lane (CompileFor with asm.ArchArm64, or
// Compile); rv64.go is the RV64 lane, the fixed-width integer subset under
// the LP64 psABI.
//
// First increment — the fixed-width integer subset: parameters, locals,
// and results of u8/u16/u32/u64/i8/i16/i32/i64/Bool (or a unit result);
// literals, arithmetic (wrapping, as 20-types.md §11.1 states; division by
// zero traps), shifts (a count at or beyond the width traps), comparisons,
// `&&`/`||` (short-circuit), `!`/`-`/`^`, the primitive conversions
// `u32(x)`, the Bool conditional `c ? a | b` in value and statement
// position, typed locals and assignment, `while`/`break`, `assert`, and
// calls to program functions with scalar signatures. Anything else leaves
// the function to the C backend, with the reason.
//
// Values live in the frame: every parameter and local has an 8-byte slot;
// expressions evaluate into the scratch registers x9–x15 as a small operand
// stack, spilled around calls (the checker forbids reading a caller-saved
// register after `bl`). A value of a narrow type is kept normalized in its
// register — zero-extended when unsigned, sign-extended when signed — so
// comparisons and divisions read it as C does.
package nativegen

import (
	"fmt"
	"math"
	"math/bits"
	"os"
	"reflect"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/machine"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/semir"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// scalar is a fixed-width integer type of the subset.
type scalar struct {
	name    string
	bits    int
	signed  bool
	isBool  bool
	isFloat bool // f32/f64: held in the s/d view of a vector register
	// isVec marks the fixed 128-bit vectors (nativegen/simd.go): held whole
	// in a vector register, lanes of laneBits each.
	isVec    bool
	lanes    int
	laneBits int
	// laneFloat marks the floating-point vectors simd.F32x4/F64x2
	// (docs/spec/93-simd.md section 1.2a): lanes are f32/f64 values.
	laneFloat bool
}

var scalars = map[string]scalar{
	"u8": {name: "u8", bits: 8}, "u16": {name: "u16", bits: 16}, "u32": {name: "u32", bits: 32}, "u64": {name: "u64", bits: 64},
	"i8": {name: "i8", bits: 8, signed: true}, "i16": {name: "i16", bits: 16, signed: true}, "i32": {name: "i32", bits: 32, signed: true}, "i64": {name: "i64", bits: 64, signed: true},
	"Bool": {name: "Bool", bits: 8, isBool: true}, "byte": {name: "u8", bits: 8},
	"f32": {name: "f32", bits: 32, isFloat: true}, "f64": {name: "f64", bits: 64, isFloat: true},
}

// scalarOf reads a type expression of the subset.
func scalarOf(expr ast.Expression) (scalar, bool) {
	if expr == nil {
		return scalar{}, false
	}
	if v, isVec := vecTypeOf(expr); isVec {
		return v, true
	}
	s, ok := scalars[expr.String()]
	return s, ok
}

// wide reports a type held in an x register (64-bit); the rest use w.
func (s scalar) wide() bool { return s.bits == 64 }

// span is a span ([*]T, writable) or view ([]T) parameter of fixed-width
// elements: it arrives as a {base, u32 len} register pair and stays in
// those registers (the checker keys its facts on the bound base register).
type span struct {
	elem     scalar
	writable bool
	// atomic marks a span of cells (`[*]Atomic[T]`, docs/spec/65-machine-memory.md
	// section 1): its elements are reached only by the atomic builtins
	// (nativegen/atomics.go), never by a plain load or store.
	atomic bool
	// elemLayout: the element type when the span holds records (elem unused).
	elemLayout *recordLayout
	baseReg    int // x register holding the base
	lenReg     int // w register holding the length
	// argBase/argLen: the argument registers the pair arrived in. In a
	// function that calls, the pair is parked in callee-saved registers
	// (baseReg/lenReg) by the prologue — the checker follows the copies —
	// so the callee's clobber of x0–x17 never touches it.
	argBase, argLen int
	// frameLen: the constant length of a span bound over an owned frame
	// array or a fixed subrange, 0 for any other span. Its base
	// is a frame address to the checker, whose frame idioms (a frame array
	// access, the element region of a frame array of records) take a
	// constant index guard `cmp wI, #N` — the length register would leave
	// every element of the span unaddressable in the binding function.
	frameLen int64
	// norm: on the rv64 lane, the register holding the length zero-extended
	// (`slli n, aL, 32; srli n, n, 32`, the checker's normalization idiom):
	// the LP64 pair leaves padding above the u32 length, so every bounds
	// guard compares against this copy (nativegen/rv64.go).
	norm int
	// array: for a local view or span over an owned array of the frame
	// (`whole: []u32 = view(&buf)`), the array or its fixed subrange. Its elements are
	// reached through the array's own idiom — the frame address and the
	// constant guard — since the pair's base register carries a frame
	// address the checker forgets at the first call, not a span fact.
	array *arrayLocal
	// overArray: a part of a view or span of an owned array that is not a
	// fixed subrange of the frame (`subslice(view(&buf), s, n)` with a
	// start or count that is no literal, or over an array addressed
	// through a register). Its base is derived from the array's address,
	// a region to the checker and not a span, so a vector access through
	// it has no form the checker admits (vecOverArray).
	overArray bool
}

// spanTypeOf reads a span or view type of scalar or record elements.
func (g *generator) spanTypeOf(expr ast.Expression) (span, bool) {
	if sp, ok := spanOf(expr); ok {
		return sp, true
	}
	index, ok := expr.(*ast.IndexExpression)
	if !ok || index.Dot {
		return span{}, false
	}
	marker, isIdent := index.Index.(*ast.Identifier)
	if !isIdent || (marker.Value != "*" && marker.Value != "") {
		return span{}, false
	}
	name, isRecord := g.recordTypeName(index.Left)
	if !isRecord {
		return span{}, false
	}
	layout, err := g.layoutOf(name)
	if err != nil {
		return span{}, false
	}
	return span{elemLayout: layout, writable: marker.Value == "*"}, true
}

// sameElements reports two span shapes over the same element type.
func sameElements(a, b span) bool { return a.elem == b.elem && a.elemLayout == b.elemLayout }

// stride is the span's element size in bytes.
func (sp span) stride() int64 {
	if sp.elemLayout != nil {
		return sp.elemLayout.size
	}
	return int64(sp.elem.bits / 8)
}

// spanOf reads a span or view type of the subset.
func spanOf(expr ast.Expression) (span, bool) {
	index, ok := expr.(*ast.IndexExpression)
	if !ok || index.Dot {
		return span{}, false
	}
	marker, isIdent := index.Index.(*ast.Identifier)
	if !isIdent || (marker.Value != "*" && marker.Value != "") {
		return span{}, false
	}
	if carrier, isCell := atomicCarrier(index.Left); isCell {
		return span{elem: carrier, writable: marker.Value == "*", atomic: true}, true
	}
	elem, ok := scalarOf(index.Left)
	if !ok || elem.isBool {
		return span{}, false
	}
	return span{elem: elem, writable: marker.Value == "*"}, true
}

// arrayLocal is an owned array `buf: [N]T` living in the frame: N*sizeof(T)
// bytes at a fixed slot offset. Its elements are reached through a frame
// address (`add xB, sp, #off`) under a constant index guard (`cmp wI, #N;
// b.hs trap`) — the checker admits exactly that shape (asm/check.go,
// frameArrayAccess) — and `view(&buf)` / `span(&buf)` hand a callee the
// {address, N} pair.
type arrayLocal struct {
	offset int64 // slot offset (slotMem-relative), or the offset from reg
	elem   scalar
	length int64
	// elemLayout: the element type when the array holds records (elem unused).
	elemLayout *recordLayout
	// inReg: the array lives at [x<reg>, #offset] (inside a dynamically
	// addressed record element) rather than in the frame; temps are the
	// scratch registers to release once the place is consumed.
	inReg bool
	reg   int
	temps []int
	// readOnly: an array field of a view's element: stores are refused.
	readOnly bool
	// paramRef: an in-place by-reference array parameter (recordParam.inPlace).
	paramRef bool
	// resultStorage is minted only by arrayDeclarationStorage for an array
	// whose backing memory is the caller-provided result area.
	resultStorage bool
}

// elemSize is the array's element stride in bytes.
func (a *arrayLocal) elemSize() int64 {
	if a.elemLayout != nil {
		return a.elemLayout.size
	}
	return int64(a.elem.bits / 8)
}

// loc is a memory location: sp-relative (a frame slot) or register-based.
type loc struct {
	inReg  bool
	reg    int
	offset int64
}

func (l loc) plus(delta int64) loc { return loc{inReg: l.inReg, reg: l.reg, offset: l.offset + delta} }

// memOf is the memory operand for a location.
func (g *generator) memOf(l loc) asm.Memory {
	if l.inReg {
		return asm.Memory{Base: xr(l.reg), Offset: l.offset}
	}
	return g.slotMem(l.offset)
}

// reachable is memOf for a size-byte access whose offset from a register
// base may exceed the load/store immediate (4095 scaled units): a field
// past a large array inside a span element (the OS pilot's N2). The base
// is rebased through a fresh register by addOffset and the small remainder
// stays in the operand; temp is that register (or -1), released by the
// caller after the access. The checker narrows the element region through
// the adds (asm/check.go, deriveElement).
func (g *generator) reachable(l loc, size int64) (asm.Memory, int, error) {
	if !l.inReg || size <= 0 || (l.offset >= 0 && l.offset%size == 0 && l.offset/size <= 4095) {
		return g.memOf(l), -1, nil
	}
	temp, err := g.alloc(scalars["u64"])
	if err != nil {
		return asm.Memory{}, -1, err
	}
	high := l.offset &^ 0xfff
	if err := g.addOffset(temp, l.reg, high); err != nil {
		return asm.Memory{}, -1, err
	}
	return asm.Memory{Base: xr(temp), Offset: l.offset - high}, temp, nil
}

// addOffset emits `add xD, xS, #off` for any offset below 2^24: the low
// twelve bits as one add, the rest as `#imm, lsl #12`.
func (g *generator) addOffset(dst, src int, off int64) error {
	if off < 0 || off >= 1<<24 {
		return unsupported("an offset of %d bytes inside an element", off)
	}
	high, low := off>>12, off&0xfff
	current := src
	if high != 0 {
		g.emit("add", xr(dst), xr(current), asm.Immediate{Value: high, Shift: 12})
		current = dst
	}
	if low != 0 || current == src {
		g.emit("add", xr(dst), xr(current), imm(low))
	}
	return nil
}

// alignmentOf is the alignment the checker sees for a location: the frame
// offset's, or the offset from the register (element addresses are
// multiples of the element's alignment).
func (g *generator) alignmentOf(l loc) int64 {
	if l.inReg {
		return l.offset
	}
	return g.slotMem(l.offset).Offset
}

// arrayTypeOf reads an owned array type [N]T of scalar or record elements.
func (g *generator) arrayTypeOf(expr ast.Expression) (elem scalar, elemLayout *recordLayout, length int64, err error) {
	if e, n, ok := arrayOf(expr); ok {
		return e, nil, n, nil
	}
	index, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return scalar{}, nil, 0, unsupported("%s is not an array type", expr.String())
	}
	n, isLit := index.Index.(*ast.IntegerLiteral)
	if !isLit || n.Value <= 0 {
		return scalar{}, nil, 0, unsupported("%s is not an array type", expr.String())
	}
	name, isRecord := g.recordTypeName(index.Left)
	if !isRecord {
		return scalar{}, nil, 0, unsupported("%s is not an array type of scalars or records", expr.String())
	}
	layout, err := g.layoutOf(name)
	if err != nil {
		return scalar{}, nil, 0, err
	}
	return scalar{}, layout, n.Value, nil
}

// isArrayType reports an owned array type of any element.
func (g *generator) isArrayType(expr ast.Expression) bool {
	index, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return false
	}
	n, isLit := index.Index.(*ast.IntegerLiteral)
	if !isLit || n.Value <= 0 {
		return false
	}
	if _, ok := scalarOf(index.Left); ok {
		return true
	}
	_, isRecord := g.recordTypeName(index.Left)
	return isRecord
}

// arrayOf reads an owned array type [N]T of scalar elements.
func arrayOf(expr ast.Expression) (elem scalar, length int64, ok bool) {
	index, isIndex := expr.(*ast.IndexExpression)
	if !isIndex || index.Dot {
		return scalar{}, 0, false
	}
	n, isLit := index.Index.(*ast.IntegerLiteral)
	if !isLit || n.Value <= 0 {
		return scalar{}, 0, false
	}
	elem, ok = scalarOf(index.Left)
	if !ok || elem.isBool {
		return scalar{}, 0, false
	}
	return elem, n.Value, true
}

// recordLayout is a declared record type's placement — the natural ordered
// layout `semir.RecordLayoutWithSpec` computes, the same numbers the C
// backend asserts against the C compiler (codegen/records.go) — restricted
// to scalar fields. A record local occupies size bytes of the frame; a field
// is read and written at its own width at offset.
type recordLayout struct {
	name     string
	size     int64
	align    int64
	hasFloat bool // a float field anywhere inside (the vector save area is reserved)
	// hasVec: a fixed vector field anywhere inside. Such a record lives in
	// the frame or behind a span like any other, but is not passed or
	// returned by value on the native lane (AAPCS64 flattens the lane
	// array into the composite's members, an HFA question v1 leaves to C).
	hasVec bool
	hfa    homogeneousFloats
	fields map[string]recordField
	order  []string
	// A tagged union (ADT) is a synthetic record: the u32 field "tag" at
	// offset 0 and one field per payload-carrying variant, named after the
	// variant, at the payload union's offset (semir.TaggedUnionLayout — the
	// numbers the C backend asserts). variants maps each variant to its
	// tag value and payload field ("" for a bare variant).
	variants map[string]variantInfo
}

type variantInfo struct {
	tag     int64
	payload string
}

func (l *recordLayout) isADT() bool { return l.variants != nil }

// fieldKind: a scalar field, a nested declared record, or an owned array
// of scalars.
type fieldKind int

const (
	fieldScalar fieldKind = iota
	fieldRecord
	fieldArray
)

type recordField struct {
	// atomic marks an Atomic[T] cell placed as its carrier T.
	atomic bool
	kind   fieldKind
	typ    scalar // the scalar, or the array's element type
	offset int64
	size   int64         // the C field's size: a Bool field is the 4-byte enum
	layout *recordLayout // fieldRecord: the nested record
	length int64         // fieldArray: the element count
}

// scalarPlace is a scalar field's location (a frame slot, or an offset from
// an element address register).
type scalarPlace struct {
	offset   int64
	typ      scalar
	inReg    bool
	reg      int
	temps    []int
	readOnly bool
}

func (s *scalarPlace) loc() loc { return loc{inReg: s.inReg, reg: s.reg, offset: s.offset} }

// place is what an access chain names in the frame: a record (a local or a
// nested record field), an array (a local or an array field), or a scalar
// field. An expression that is not such a chain resolves to the zero place.
type place struct {
	rec *recordLocal
	arr *arrayLocal
	sc  *scalarPlace
}

// recordParam is a record parameter's arrival: reg is its first register,
// regs how many chunks it spans (1 when indirect: the address of the
// caller's copy). It becomes the record local `local` in the prologue.
type recordParam struct {
	layout   *recordLayout
	reg      int
	regs     int
	indirect bool
	local    *recordLocal
	// inPlace: a by-reference parameter the body only reads, kept as the
	// caller's memory addressed by the callee-saved register park (the
	// checker's read-only region, copied there by `mov`), never copied into
	// the frame; a callee taking it by reference receives the same address.
	inPlace bool
	park    int
}

// isHFA reports a homogeneous floating-point aggregate (all fields one
// float type, at most four): AAPCS64 passes it in v registers, which v1
// leaves to the C backend.
func (l *recordLayout) isHFA() bool { return l.hfa.members != 0 }

// AAPCS64 counts the fundamental floats of the full composite. Nested
// records already have their classification when their parent is placed.
type homogeneousFloats struct {
	bits    uint8
	members uint8
}

func (l *recordLayout) classifyFloats() homogeneousFloats {
	var aggregate homogeneousFloats
	for _, name := range l.order {
		field := l.fields[name]
		var element homogeneousFloats
		switch {
		case field.layout != nil:
			element = field.layout.hfa
		case field.typ.isVec && field.typ.laneFloat:
			element = homogeneousFloats{uint8(field.typ.laneBits), uint8(field.typ.lanes)}
		case field.typ.isFloat:
			element = homogeneousFloats{uint8(field.typ.bits), 1}
		default:
			return homogeneousFloats{}
		}
		count := int64(1)
		if field.kind == fieldArray {
			count = field.length
		}
		if element.members == 0 || count > int64((4-aggregate.members)/element.members) ||
			(aggregate.members != 0 && element.bits != aggregate.bits) {
			return homogeneousFloats{}
		}
		aggregate.bits = element.bits
		aggregate.members += uint8(count) * element.members
	}
	return aggregate
}

// arrayLayout is an owned array of scalars `[N]T` seen as a value: the
// one-field composite the C backend's wrapper struct is (a `T v[N]` member,
// so the AAPCS64 rules for records apply unchanged — chunks up to 16
// bytes, by reference beyond), docs/spec/94-assembler.md §9, forty-seventh
// increment. The layout is shared per (T, N), so layouts compare by
// identity as record layouts do; its name is the type's spelling.
func (g *generator) arrayLayout(elem scalar, length int64) *recordLayout {
	key := fmt.Sprintf("(%s[%d])", elem.name, length)
	if layout, done := g.layouts[key]; done {
		return layout
	}
	rep := fieldRepresentations[elem.name]
	size := int64(rep.Size) * length
	layout := &recordLayout{name: key, size: size, align: int64(rep.Alignment), hasFloat: elem.isFloat, fields: map[string]recordField{"": {kind: fieldArray, typ: elem, length: length, size: size}}, order: []string{""}}
	layout.hfa = layout.classifyFloats()
	g.layouts[key] = layout
	return layout
}

// arrayLayoutOf is arrayLayout for a written array type of placeable
// scalars (vectors and Bool stay outside: their arrays never cross the
// boundary as values).
func (g *generator) arrayLayoutOf(expr ast.Expression) (*recordLayout, bool) {
	elem, length, ok := arrayOf(expr)
	if !ok {
		return nil, false
	}
	if _, placeable := fieldRepresentations[elem.name]; !placeable {
		return nil, false
	}
	return g.arrayLayout(elem, length), true
}

// valueLayoutOf is the layout of a type that travels as a composite value:
// a declared record or union (layoutOf), or an owned array of scalars.
func (g *generator) valueLayoutOf(typ ast.Expression) (layout *recordLayout, isValue bool, err error) {
	if name, isRecord := g.recordTypeName(typ); isRecord {
		layout, err = g.layoutOf(name)
		if err == nil && layout.align > 8 && !layout.hasVec {
			return nil, true, unsupported("over-aligned record %s requires the platform aggregate ABI", name)
		}
		return layout, true, err
	}
	if layout, isArray := g.arrayLayoutOf(typ); isArray {
		return layout, true, nil
	}
	return nil, false, nil
}

// arrayElem is the element type and count of an array layout.
func (l *recordLayout) arrayElem() (scalar, int64, bool) {
	field, isArray := l.fields[""]
	if !isArray || len(l.order) != 1 || field.kind != fieldArray {
		return scalar{}, 0, false
	}
	return field.typ, field.length, true
}

// isArray reports an array layout.
func (l *recordLayout) isArray() bool {
	_, _, isArray := l.arrayElem()
	return isArray
}

// arrayAsRecord views an owned array of scalars as the record value its
// layout describes: the same storage, the same temps.
func (g *generator) arrayAsRecord(arr *arrayLocal) (*recordLocal, bool) {
	if arr.elemLayout != nil {
		return nil, false
	}
	if _, placeable := fieldRepresentations[arr.elem.name]; !placeable {
		return nil, false
	}
	return &recordLocal{offset: arr.offset, layout: g.arrayLayout(arr.elem, arr.length), inReg: arr.inReg, reg: arr.reg, temps: arr.temps, readOnly: arr.readOnly, paramRef: arr.paramRef}, true
}

// chunks is the number of x registers a record of this size travels in.
func (l *recordLayout) chunks() int { return int((l.size + 7) / 8) }

// Composites is the checker's table of the program's placeable record and
// tagged-union types (asm.Function.Composites): every declaration whose
// layout the backend can place, by name.
func Composites(records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType) map[string]asm.Composite {
	g := &generator{recordDecls: records, adtDecls: adts, layouts: map[string]*recordLayout{}}
	out := map[string]asm.Composite{}
	for name := range records {
		if layout, err := g.layoutOf(name); err == nil {
			out[name] = layout.composite()
		}
	}
	for name := range adts {
		if layout, err := g.layoutOf(name); err == nil {
			out[name] = layout.composite()
		}
	}
	return out
}

// composite is the layout as the checker and verifier see it.
func (l *recordLayout) composite() asm.Composite {
	out := asm.Composite{Size: l.size, HFA: l.isHFA(), OverAligned: l.align > 8}
	for _, name := range l.order {
		field := l.fields[name]
		placed := asm.CompositeField{Name: name, Offset: field.offset, Size: field.size}
		switch field.kind {
		case fieldScalar:
			placed.Scalar = field.typ.name
		case fieldRecord:
			placed.Type = field.layout.name
		default:
			placed.Length = field.length
			if field.layout != nil {
				placed.ElemType = field.layout.name
			} else {
				placed.Elem = field.typ.name
			}
		}
		out.Fields = append(out.Fields, placed)
	}
	if l.variants != nil {
		out.Variants = map[string]int64{}
		for name, v := range l.variants {
			out.Variants[name] = v.tag
		}
	}
	return out
}

// recordLocal is an owned record in the frame, or (inReg) a record
// element addressed through a register: [x<reg>, #offset].
type recordLocal struct {
	offset int64 // slot offset (slotMem-relative), or the offset from reg
	layout *recordLayout
	inReg  bool
	reg    int
	temps  []int // scratch registers to release once the place is consumed
	// readOnly: an element of a view ([]T): stores are refused.
	readOnly bool
	// paramRef: an in-place by-reference parameter (recordParam.inPlace):
	// the caller's memory, passed on by its address.
	paramRef bool
}

func (r *recordLocal) loc() loc { return loc{inReg: r.inReg, reg: r.reg, offset: r.offset} }

func (a *arrayLocal) loc() loc { return loc{inReg: a.inReg, reg: a.reg, offset: a.offset} }

// releaseTemps frees the scratch registers a dynamically addressed place
// holds (the element address).
func (g *generator) releaseTemps(temps []int) {
	for _, r := range temps {
		g.release(r)
	}
}

// fieldRepresentations is the shared primitive placement table
// (semir.FieldRepresentations) the C emitter also reads, so a record lays
// out here exactly as the C compiler ratifies it there. Lookups are
// guarded by scalarOf: only the subset's scalars and vectors are consulted.
var fieldRepresentations = semir.FieldRepresentations

// layoutOf places a declared record type, or reports why it is outside the
// subset (a non-scalar field, a packed layout, an under-aligned field).
func (g *generator) layoutOf(name string) (*recordLayout, error) {
	if layout, done := g.layouts[name]; done {
		return layout, nil
	}
	if typechecker.BuiltinTypeName(name) {
		// Where a type is written a builtin's name is the builtin,
		// whatever the program declares under it. The lane places the
		// builtins it knows as scalars before it comes here; one it does
		// not (int, uint, ptr, uptr, u128, string, ...) was read as the
		// record or the sum type declared under its name, and a
		// parameter `f: uint` was sixteen bytes in two registers where
		// the C backend passes a uint.
		return nil, unsupported("a value of the builtin type %s", name)
	}
	decl, isRecord := g.recordDecls[name]
	if !isRecord {
		if adt, isADT := g.taggedUnion(name); isADT {
			return g.adtLayoutOf(name, adt)
		}
		return nil, unsupported("the type %s is not a declared record", name)
	}
	if decl.Layout != nil && decl.Layout.Packed {
		return nil, unsupported("the packed record %s", name)
	}
	if g.placing[name] {
		return nil, unsupported("the record %s contains itself", name)
	}
	if g.placing == nil {
		g.placing = map[string]bool{}
	}
	g.placing[name] = true
	defer delete(g.placing, name)
	var reps []semir.RecordFieldRepresentation
	layout := &recordLayout{name: name, fields: map[string]recordField{}}
	for _, field := range decl.FieldOrder {
		var rep semir.RecordFieldRepresentation
		var placed recordField
		switch {
		case func() bool { _, ok := atomicCarrier(field.Value); return ok }():
			// An atomic cell is placed as its carrier (docs/spec/65-machine-memory.md
			// section 1); only the atomic builtins reach it.
			typ, _ := atomicCarrier(field.Value)
			rep = fieldRepresentations[typ.name]
			placed = recordField{kind: fieldScalar, typ: typ, atomic: true}
		case func() bool { _, ok := scalarOf(field.Value); return ok }():
			typ, _ := scalarOf(field.Value)
			fixed, placeable := fieldRepresentations[field.Value.String()]
			if !placeable || (typ.isVec && g.rvLane) {
				// The rv64 lane keeps records of vectors with the C
				// backend (docs/spec/93-simd.md section 1.4).
				return nil, unsupported("the record %s (field %s: %s)", name, field.Name, field.Value.String())
			}
			rep = fixed
			placed = recordField{kind: fieldScalar, typ: typ}
			layout.hasFloat = layout.hasFloat || typ.isFloat || typ.isVec
			layout.hasVec = layout.hasVec || typ.isVec
		case func() bool { _, ok := g.recordTypeName(field.Value); return ok }():
			nestedName, _ := g.recordTypeName(field.Value)
			nested, err := g.layoutOf(nestedName)
			if err != nil {
				return nil, err
			}
			rep = semir.RecordFieldRepresentation{Size: uint32(nested.size), Alignment: uint32(nested.align)}
			placed = recordField{kind: fieldRecord, layout: nested}
			layout.hasFloat = layout.hasFloat || nested.hasFloat
			layout.hasVec = layout.hasVec || nested.hasVec
		case g.isArrayType(field.Value):
			arrayRep, arrayField, err := g.fieldOf("the record "+name, field.Value)
			if err != nil {
				return nil, err
			}
			rep, placed = arrayRep, arrayField
			layout.hasFloat = layout.hasFloat || placed.mentionsFloat()
			layout.hasVec = layout.hasVec || (placed.layout != nil && placed.layout.hasVec)
		default:
			return nil, unsupported("the record %s (field %s: %s)", name, field.Name, field.Value.String())
		}
		if field.Align != 0 {
			if field.Align < rep.Alignment {
				return nil, unsupported("the record %s (field %s under-aligned)", name, field.Name)
			}
			rep.Alignment = field.Align
		}
		rep.Name = field.Name
		reps = append(reps, rep)
		placed.size = int64(rep.Size)
		layout.fields[field.Name] = placed
		layout.order = append(layout.order, field.Name)
	}
	spec := semir.RecordLayoutSpec{}
	if decl.Layout != nil {
		spec.Align = decl.Layout.Align
	}
	placed, err := semir.RecordLayoutWithSpec(reps, spec)
	if err != nil || len(reps) == 0 {
		return nil, unsupported("the record %s has no placeable layout", name)
	}
	for _, placedField := range placed.Fields {
		field := layout.fields[placedField.Name]
		field.offset = int64(placedField.Offset)
		layout.fields[placedField.Name] = field
	}
	layout.size = int64(placed.Size)
	layout.align = int64(placed.Alignment)
	layout.hfa = layout.classifyFloats()
	g.layouts[name] = layout
	return layout, nil
}

// fieldOf places one member type (a scalar, a declared record, an owned
// array of scalars) as a record field representation and its field shape.
func (g *generator) fieldOf(owner string, member ast.Expression) (semir.RecordFieldRepresentation, recordField, error) {
	if typ, isScalar := scalarOf(member); isScalar {
		fixed, placeable := fieldRepresentations[member.String()]
		if !placeable {
			return semir.RecordFieldRepresentation{}, recordField{}, unsupported("%s (member type %s)", owner, member.String())
		}
		return fixed, recordField{kind: fieldScalar, typ: typ}, nil
	}
	if nestedName, isRecord := g.recordTypeName(member); isRecord {
		nested, err := g.layoutOf(nestedName)
		if err != nil {
			return semir.RecordFieldRepresentation{}, recordField{}, err
		}
		return semir.RecordFieldRepresentation{Size: uint32(nested.size), Alignment: uint32(nested.align)}, recordField{kind: fieldRecord, layout: nested}, nil
	}
	if elem, length, isArray := arrayOf(member); isArray {
		fixed, placeable := fieldRepresentations[elem.name]
		if !placeable || elem.isVec {
			// Arrays of vectors stay with the C backend (docs/spec/93-simd.md).
			return semir.RecordFieldRepresentation{}, recordField{}, unsupported("%s (member type %s)", owner, member.String())
		}
		return semir.RecordFieldRepresentation{Size: fixed.Size * uint32(length), Alignment: fixed.Alignment}, recordField{kind: fieldArray, typ: elem, length: length}, nil
	}
	if g.isArrayType(member) {
		// An array of records: N contiguous records at the record's alignment.
		_, elemLayout, length, err := g.arrayTypeOf(member)
		if err != nil {
			return semir.RecordFieldRepresentation{}, recordField{}, err
		}
		return semir.RecordFieldRepresentation{Size: uint32(elemLayout.size) * uint32(length), Alignment: uint32(elemLayout.align)}, recordField{kind: fieldArray, layout: elemLayout, length: length}, nil
	}
	return semir.RecordFieldRepresentation{}, recordField{}, unsupported("%s (member type %s)", owner, member.String())
}

func (f recordField) mentionsFloat() bool {
	if f.layout != nil {
		return f.layout.hasFloat
	}
	return f.typ.isFloat || f.typ.isVec
}

// adtLayoutOf places a tagged union as a synthetic record: the u32 tag,
// then every payload at the union's offset (semir.TaggedUnionLayout).
func (g *generator) adtLayoutOf(name string, adt *ast.ADTType) (*recordLayout, error) {
	if adt.Refinement != nil {
		// A refinement is its base (docs/spec/20-types.md section 12): a
		// scalar the C backend passes in one register. Its declaration
		// has the shape of a sum type of one variant, and laid out as
		// one it was a tag and a payload in two registers: a unit took
		// its next parameter from the register after, where nothing was
		// passed.
		return nil, unsupported("a value of the refinement %s", name)
	}
	if len(adt.TypeParams) > 0 {
		return nil, unsupported("the generic type %s", name)
	}
	if g.placing[name] {
		return nil, unsupported("the type %s contains itself", name)
	}
	if g.placing == nil {
		g.placing = map[string]bool{}
	}
	g.placing[name] = true
	defer delete(g.placing, name)
	layout := &recordLayout{name: name, fields: map[string]recordField{}, variants: map[string]variantInfo{}}
	layout.fields["tag"] = recordField{kind: fieldScalar, typ: scalars["u32"], size: 4}
	layout.order = append(layout.order, "tag")
	var payloads []semir.RecordFieldRepresentation
	pending := map[string]recordField{}
	for i, variant := range adt.Variants {
		info := variantInfo{tag: int64(i)}
		if i < len(adt.TagValues) {
			info.tag = int64(adt.TagValues[i])
		}
		if variant.Payload != nil {
			rep, field, err := g.fieldOf("the type "+name, variant.Payload)
			if err != nil {
				return nil, err
			}
			rep.Name = variant.Name.Value
			payloads = append(payloads, rep)
			field.size = int64(rep.Size)
			pending[variant.Name.Value] = field
			info.payload = variant.Name.Value
			layout.hasFloat = layout.hasFloat || field.mentionsFloat()
		}
		layout.variants[variant.Name.Value] = info
	}
	placed, err := semir.TaggedUnionLayout(payloads)
	if err != nil {
		return nil, unsupported("the type %s has no placeable layout", name)
	}
	if len(payloads) > 0 {
		at := int64(placed.Fields[1].Offset)
		for _, variant := range adt.Variants {
			if field, has := pending[variant.Name.Value]; has {
				field.offset = at
				layout.fields[variant.Name.Value] = field
				layout.order = append(layout.order, variant.Name.Value)
			}
		}
	}
	layout.size = int64(placed.Size)
	layout.align = int64(placed.Alignment)
	g.layouts[name] = layout
	return layout, nil
}

// variantTypeName names the ADT a variant expression builds: its written
// type, the checker's resolution, or the expected type.
func (g *generator) variantTypeName(e *ast.VariantExpression, expected *recordLayout) (string, error) {
	if e.TypeName != nil {
		return e.TypeName.Value, nil
	}
	if g.tc != nil {
		if name, resolved := g.tc.VariantResolution(e); resolved {
			return name, nil
		}
	}
	if expected != nil {
		return expected.name, nil
	}
	return "", unsupported("the variant %s without a resolved type", e.String())
}

// placeOf resolves an access chain to its frame place: a record or array
// local, `r.f` on a record place (a scalar, nested record, or array field),
// recursively. An expression that is no such chain is the zero place.
func (g *generator) placeOf(expr ast.Expression) (place, error) {
	return g.resolvePlace(expr, true)
}

// resolvePlace is placeOf; whole marks a use of the resolved record as a
// whole (its memory read or written), which writes its register-resident
// fields back first; a descent into a field passes false.
func (g *generator) resolvePlace(expr ast.Expression, whole bool) (place, error) {
	if index, isIndex := expr.(*ast.IndexExpression); isIndex {
		if _, _, isPromoted := g.promotedFieldOf(index); isPromoted {
			// A promoted field reached as a place (its address taken by a
			// path the pre-scan let through): its memory, made current.
			if err := g.flushPromoted(index.Left.(*ast.Identifier).Value); err != nil {
				return place{}, err
			}
		}
	}
	switch e := expr.(type) {
	case *ast.Identifier:
		if rec, isRecord := g.records[e.Value]; isRecord {
			if whole {
				if err := g.flushPromoted(e.Value); err != nil {
					return place{}, err
				}
			}
			return place{rec: rec}, nil
		}
		if arr, isArray := g.arrays[e.Value]; isArray {
			return place{arr: arr}, nil
		}
		if gl, isTable := g.tables[e.Value]; isTable {
			if err := countBound(e.Value, gl.Length); err != nil {
				return place{}, err
			}
			if !gl.LaidOut() {
				return place{}, largeTable(e.Value, gl)
			}
			// A constant table: its address in a scratch register (adrl),
			// a read-only array at offset 0 from it.
			r, err := g.alloc(scalars["u64"])
			if err != nil {
				return place{}, err
			}
			g.emit("adrl", xr(r), asm.Symbol{Name: gl.Symbol})
			return place{arr: &arrayLocal{elem: scalars[gl.Elem], length: gl.Length, inReg: true, reg: r, temps: []int{r}, readOnly: true}}, nil
		}
		if decl, isAggregate := g.aggregates[e.Value]; isAggregate && !g.shadowed(e.Value) {
			return g.globalAggregatePlace(e.Value, decl)
		}
	case *ast.IndexExpression:
		if !e.Dot {
			// An element of an array or span of records: `pool[i]`.
			if ident, isIdent := e.Left.(*ast.Identifier); isIdent {
				if sp, isSpan := g.spans[ident.Value]; isSpan && sp.elemLayout != nil {
					return g.spanRecordElement(sp, e.Index, &e.Token)
				}
			}
			base, err := g.resolvePlace(e.Left, false)
			if err != nil {
				return place{}, err
			}
			if base.arr == nil || base.arr.elemLayout == nil {
				return place{}, nil
			}
			return g.recordElement(base.arr, e.Index)
		}
		base, err := g.resolvePlace(e.Left, false)
		if err != nil {
			return place{}, err
		}
		if base.rec == nil {
			call, isCall := e.Left.(*ast.InvocationExpression)
			if !isCall {
				return place{}, unsupported("a field access on %s (not a record)", e.Left.String())
			}
			// A field of a call's record result: the call lands in a temp.
			rec, err := g.callRecord(call)
			if err != nil {
				return place{}, err
			}
			base = place{rec: rec}
		}
		name, isName := e.Index.(*ast.Identifier)
		if !isName {
			return place{}, unsupported("a field access %s", e.String())
		}
		field, has := base.rec.layout.fields[name.Value]
		if !has {
			return place{}, unsupported("the field %s of %s", name.Value, base.rec.layout.name)
		}
		at := base.rec.loc().plus(field.offset)
		switch field.kind {
		case fieldScalar:
			return place{sc: &scalarPlace{offset: at.offset, typ: field.typ, inReg: at.inReg, reg: at.reg, temps: base.rec.temps, readOnly: base.rec.readOnly}}, nil
		case fieldRecord:
			return place{rec: &recordLocal{offset: at.offset, layout: field.layout, inReg: at.inReg, reg: at.reg, temps: base.rec.temps, readOnly: base.rec.readOnly}}, nil
		default:
			return place{arr: &arrayLocal{offset: at.offset, elem: field.typ, elemLayout: field.layout, length: field.length, inReg: at.inReg, reg: at.reg, temps: base.rec.temps, readOnly: base.rec.readOnly}}, nil
		}
	}
	return place{}, nil
}

// recordElement addresses one element of an array of records: a literal
// index inside the array is a static place; any other index goes through
// the element idiom the checker admits — the array's frame address, the
// constant guard `cmp wI, #N; b.hs trap`, then `add xE, xB, wI, uxtw #s`
// for a power-of-two stride up to 16 bytes or `movz wK, #stride; umaddl
// xE, wI, wK, xB` otherwise — yielding a record place at [xE].
func (g *generator) recordElement(arr *arrayLocal, index ast.Expression) (place, error) {
	stride := arr.elemLayout.size
	if k, isConst := constantValue(index); isConst && k >= 0 && k < arr.length {
		at := arr.loc().plus(k * stride)
		return place{rec: &recordLocal{offset: at.offset, layout: arr.elemLayout, inReg: at.inReg, reg: at.reg, temps: arr.temps}}, nil
	}
	r, err := g.indexValue(index)
	if err != nil {
		return place{}, err
	}
	base, err := g.alloc(scalars["u64"])
	if err != nil {
		return place{}, err
	}
	element, err := g.alloc(scalars["u64"])
	if err != nil {
		return place{}, err
	}
	if arr.inReg {
		// An array of records inside a register-based place (a global
		// aggregate, a span element): its base is the place's register
		// plus the field offset; the checker narrows the region through
		// the add and derives the element region under the guard.
		if err := g.addOffset(base, arr.reg, arr.offset); err != nil {
			return place{}, err
		}
	} else {
		g.emit("add", xr(base), sp(), imm(g.slotMem(arr.offset).Offset))
	}
	if err := g.constantGuard(r, arr.length); err != nil {
		return place{}, err
	}
	if stride > 0 && stride&(stride-1) == 0 && stride <= 16 {
		g.emit("add", xr(element), xr(base), asm.Extended{Reg: wr(r), Kind: "uxtw", Amount: int64(log2Bytes(int(stride)))})
	} else {
		if stride >= 1<<32 {
			return place{}, unsupported("a record stride of %d bytes", stride)
		}
		// The stride as a 32-bit constant — movz, and movk for the high
		// halfword of a large record (the OS pilot's N2: a 409 600-byte
		// regime) — then one umaddl.
		strideReg, err := g.alloc(scalars["u32"])
		if err != nil {
			return place{}, err
		}
		g.constant(strideReg, uint64(stride), scalars["u32"])
		g.emit("umaddl", xr(element), wr(r), wr(strideReg), xr(base))
		g.release(strideReg)
	}
	g.release(base)
	g.release(r)
	if arr.inReg {
		g.releaseTemps(arr.temps)
	}
	return place{rec: &recordLocal{layout: arr.elemLayout, inReg: true, reg: element, temps: []int{element}, readOnly: arr.readOnly}}, nil
}

// globalAggregatePlace is a top-level record or array at its symbol's
// address (adrp/add, docs/spec/94-assembler.md §9): a record place, or an
// array place, in a fresh register — fields and guarded elements through
// it as through a span element's.
func (g *generator) globalAggregatePlace(name string, decl *ast.VariableDeclaration) (place, error) {
	if typeName, isRecord := g.recordTypeName(decl.Type); isRecord {
		layout, err := g.layoutOf(typeName)
		if err != nil {
			return place{}, err
		}
		global := asm.Global{Type: typeName, Aggregate: true, Size: layout.size}
		addr, err := g.globalAddress(name, global)
		if err != nil {
			return place{}, err
		}
		return place{rec: &recordLocal{layout: layout, inReg: true, reg: addr, temps: []int{addr}}}, nil
	}
	elem, elemLayout, length, err := g.arrayTypeOf(decl.Type)
	if err != nil {
		return place{}, err
	}
	// Before its address is taken: every guard below it would compare
	// against the length in 32 bits (MaxArrayElements).
	if err := countBound(name, length); err != nil {
		return place{}, err
	}
	size := length * int64(elem.bits/8)
	if elemLayout != nil {
		size = length * elemLayout.size
	}
	global := asm.Global{Type: globalArrayTypeText(decl, elem, elemLayout, length), Aggregate: true, Size: size}
	addr, err := g.globalAddress(name, global)
	if err != nil {
		return place{}, err
	}
	return place{arr: &arrayLocal{elem: elem, elemLayout: elemLayout, length: length, inReg: true, reg: addr, temps: []int{addr}}}, nil
}

// recordLayoutOfExpr resolves the record type an expression denotes without
// emitting code (typeOf runs before lowering): a record local, a nested
// record field, a typed literal, or a call returning a record.
func (g *generator) recordLayoutOfExpr(expr ast.Expression) (*recordLayout, error) {
	switch e := expr.(type) {
	case *ast.Identifier:
		if rec, isRecord := g.records[e.Value]; isRecord {
			return rec.layout, nil
		}
		if decl, isAggregate := g.aggregates[e.Value]; isAggregate && !g.shadowed(e.Value) {
			if typeName, isRecord := g.recordTypeName(decl.Type); isRecord {
				return g.layoutOf(typeName)
			}
		}
	case *ast.IndexExpression:
		if e.Dot {
			base, err := g.recordLayoutOfExpr(e.Left)
			if err != nil {
				return nil, err
			}
			name, isName := e.Index.(*ast.Identifier)
			if !isName {
				return nil, unsupported("a field access %s", e.String())
			}
			field, has := base.fields[name.Value]
			if !has {
				return nil, unsupported("the field %s of %s", name.Value, base.name)
			}
			if field.kind == fieldRecord {
				return field.layout, nil
			}
		} else if layout := g.recordArrayElementLayout(e.Left); layout != nil {
			return layout, nil
		}
	case *ast.RecordLiteral:
		if e.TypeName != nil {
			return g.layoutOf(e.TypeName.Value)
		}
	case *ast.VariantExpression:
		name, err := g.variantTypeName(e, nil)
		if err != nil {
			return nil, err
		}
		return g.layoutOf(name)
	case *ast.InvocationExpression:
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent {
			if callee, known := g.functions[ident.Value]; known && callee.ReturnType != nil {
				if name, isRecord := g.recordTypeName(callee.ReturnType); isRecord {
					return g.layoutOf(name)
				}
			}
		}
	}
	return nil, unsupported("%s is not a record", expr.String())
}

// spanRecordElement addresses one element of a span of records through the
// checker's span element idiom: the index guarded against the length
// register, then `add xE, xB, wI, uxtw #s` or `movz`/`umaddl` by the
// record's stride; the place is read-only through a view.
func (g *generator) spanRecordElement(sp span, index ast.Expression, tok *token.Token) (place, error) {
	r, err := g.guardedIndexAt(sp, index, tok)
	if err != nil {
		return place{}, err
	}
	// The index in a variable's own register (the guard compares it
	// there, and the checker keys its fact on that register): no copy,
	// so a second element of the same span through the same index spells
	// the same base — the record-base sharing and the redundant-guard
	// elision read that — and nothing to release.
	fixed := r < -1
	if fixed {
		r = -r - 2
	}
	element, err := g.alloc(scalars["u64"])
	if err != nil {
		return place{}, err
	}
	stride := sp.elemLayout.size
	if stride > 0 && stride&(stride-1) == 0 && stride <= 16 {
		g.emit("add", xr(element), xr(sp.baseReg), asm.Extended{Reg: wr(r), Kind: "uxtw", Amount: int64(log2Bytes(int(stride)))})
	} else {
		if stride >= 1<<32 {
			return place{}, unsupported("a record stride of %d bytes", stride)
		}
		strideReg, err := g.alloc(scalars["u32"])
		if err != nil {
			return place{}, err
		}
		g.constant(strideReg, uint64(stride), scalars["u32"])
		g.emit("umaddl", xr(element), wr(r), wr(strideReg), xr(sp.baseReg))
		g.release(strideReg)
	}
	if !fixed {
		g.release(r)
	}
	return place{rec: &recordLocal{layout: sp.elemLayout, inReg: true, reg: element, temps: []int{element}, readOnly: !sp.writable}}, nil
}

// recordArrayElementLayout is the element type of an array of records the
// expression names (a local, or an array field through any nesting), or
// nil. Resolved without emitting code.
func (g *generator) recordArrayElementLayout(expr ast.Expression) *recordLayout {
	switch e := expr.(type) {
	case *ast.Identifier:
		if arr, isArray := g.arrays[e.Value]; isArray {
			return arr.elemLayout
		}
		if sp, isSpan := g.spans[e.Value]; isSpan {
			return sp.elemLayout
		}
		if decl, isAggregate := g.aggregates[e.Value]; isAggregate && !g.shadowed(e.Value) {
			if _, elemLayout, _, err := g.arrayTypeOf(decl.Type); err == nil {
				return elemLayout
			}
		}
	case *ast.IndexExpression:
		if e.Dot {
			base, err := g.recordLayoutOfExpr(e.Left)
			if err != nil {
				return nil
			}
			if name, isName := e.Index.(*ast.Identifier); isName {
				if field, has := base.fields[name.Value]; has && field.kind == fieldArray {
					return field.layout
				}
			}
		}
	}
	return nil
}

// copyUnit is the widest access (8, 4, 2, 1 bytes) every offset is aligned
// to — the checker requires frame accesses naturally aligned.
func copyUnit(offsets ...int64) int64 {
	unit := int64(8)
	for unit > 1 {
		aligned := true
		for _, offset := range offsets {
			if offset%unit != 0 {
				aligned = false
			}
		}
		if aligned {
			break
		}
		unit /= 2
	}
	return unit
}

// accessPair names the load and store of a byte count through a general
// register (its x view for 8 bytes, w otherwise).
func accessPair(bytes int64) (load, store string) {
	switch bytes {
	case 8, 4:
		return "ldr", "str"
	case 2:
		return "ldrh", "strh"
	}
	return "ldrb", "strb"
}

// copyBytes copies size bytes between two locations through a scratch
// register, in the widest aligned units then a narrowing tail — exactly the
// bytes of the value, never a neighbor's.
func (g *generator) copyBytes(dst, src loc, size int64) error {
	if err := inlineBound("a copy", size, 1); err != nil {
		return err
	}
	tmp, err := g.alloc(scalars["u64"])
	if err != nil {
		return err
	}
	unit := copyUnit(g.alignmentOf(dst), g.alignmentOf(src))
	off := int64(0)
	if unit == 8 && size-off >= 16 && !g.rvLane {
		// Sixteen bytes a step as a register pair (docs/spec/94-assembler.md
		// §9 "Pair copies"; Oak.PairCopies.pair_copy): two scratch
		// registers, `ldp` then `stp`, while a whole pair remains and both
		// offsets fit the pair form's field.
		second, err := g.alloc(scalars["u64"])
		if err != nil {
			return err
		}
		for ; size-off >= 16 && pairable(g.memOf(src.plus(off))) && pairable(g.memOf(dst.plus(off))); off += 16 {
			g.emit("ldp", xr(tmp), xr(second), g.memOf(src.plus(off)))
			g.emit("stp", xr(tmp), xr(second), g.memOf(dst.plus(off)))
		}
		g.release(second)
	}
	for bytes := unit; bytes >= 1; bytes /= 2 {
		for off+bytes <= size {
			load, store := accessPair(bytes)
			r := wr(tmp)
			if bytes == 8 {
				r = xr(tmp)
			}
			g.emit(load, r, g.memOf(src.plus(off)))
			g.emit(store, r, g.memOf(dst.plus(off)))
			off += bytes
		}
	}
	g.release(tmp)
	return nil
}

// pairable reports a memory operand the 64-bit pair forms take: an
// 8-aligned offset within the signed 7-bit scaled field, -512 to 504.
func pairable(m asm.Memory) bool {
	return m.Mode == asm.MemOffset && m.Index == nil && m.Offset%8 == 0 && m.Offset >= -512 && m.Offset <= 504
}

// slotLoc is a frame-slot location.
func slotLoc(offset int64) loc { return loc{offset: offset} }

// recordTypeName reads a type expression naming a declared record or
// tagged union: a name, or an instantiation (Option[u32]) by its mangled
// name, which the compiler specialized into a monomorphic declaration.
func (g *generator) recordTypeName(expr ast.Expression) (string, bool) {
	name, ok := asm.TypeApplicationName(expr)
	if !ok {
		return "", false
	}
	if _, isRecord := g.recordDecls[name]; isRecord {
		return name, true
	}
	_, isADT := g.taggedUnion(name)
	return name, isADT
}

// A refinement declaration also uses ADTType syntax. When it names a
// native scalar, annotations like (n: u8) keep their primitive ABI even
// though a call u8(n) constructs the declared refinement.
func (g *generator) taggedUnion(name string) (*ast.ADTType, bool) {
	decl := g.adtDecls[name]
	if decl != nil && decl.Refinement != nil {
		if _, scalar := scalars[name]; scalar || name == "rune" {
			return nil, false
		}
	}
	return decl, decl != nil
}

// arm64MaxFrame is the largest frame the AArch64 lane lowers
// (docs/spec/90-backend.md section 2c): the frame is made by one `sub sp,
// sp, #imm`, whose immediate is twelve bits, and is a multiple of sixteen
// bytes. A body with a larger frame is left to the C backend. The RV64
// lane's is rvMaxFrame.
const arm64MaxFrame = 4080

// MaxInlineBytes is the most storage of one object the lanes fill or copy
// in place: the zero value of a local, a copy of an array or a record, or
// a result written to the caller's area. They do it with straight-line
// code, a store for every eight or sixteen bytes, so the work of lowering
// and of every pass over the body grows with the object, and no bound on
// it stood between a declaration and that work: `a: [4294967297]u8` asked
// for 268 million instructions before the frame was measured and found
// too large, and a function that returns 65,536 bytes, which no frame
// holds, was not lowered after thirty seconds and seven gigabytes
// (docs/spec/94-assembler.md section 9, "Bounds on what is laid out").
//
// The bound is the largest frame. A local past it is left to the C backend
// whatever is emitted for it, so declining it first loses no body, and the
// same holds of a copy into the frame. A result, and a copy between places
// outside the frame (a global, a caller's memory), are held to the same
// number, 255 pairs of instructions at the most. Those were lowered
// before, at a cost that grew with the square of the size: 1.4 s for a
// result of 4,080 bytes and 5.3 s for one of 8,192.
//
// A loop that fills or copies would lift the bound, and is new machine
// code: the lane has no frame larger than this to put such a local in, and
// the verifier would have to read a counted loop of stores as the zero
// value of the whole array. Until both exist the function is left to the C
// backend, whose compiler has both.
const MaxInlineBytes = arm64MaxFrame

// MaxTableBytes is the most bytes of zero tables the native lane lays out
// for one program (GlobalArrayOf, compiler.nativeGlobalArrays): the
// top-level arrays nothing writes that have no initializer, or an empty
// one. A table is built in memory whole, byte for byte, before any body is
// lowered and whether or not a body reads it, and is then held again by
// the object that carries it. A table whose elements are written out is
// bounded by the source that holds them. A zero table is not, its length
// being one number: `big: [4294967296]u8` cost four gigabytes for a
// program whose `main` is `42`. So the zero tables of a program are laid
// out in the order they are declared while their bytes together stay
// within the bound. One that would pass it stays the C backend's, which
// holds a zero array in no bytes of the file, and a body that names it is
// left to the C backend with it (docs/spec/94-assembler.md section 9,
// "Bounds on what is laid out").
//
// The bound is a limit of this layout and not of the language: a zero
// table is written out in bytes, in the compiler and in the object. A
// symbol of the zero-fill section, which takes no bytes of either, would
// remove its reason. Until there is one the bound is 64 MiB, the largest
// zero table measured to build: the compiler holds five bytes for each
// byte of it, some 360 MB at the bound. Up to it every program is laid
// out as it was, in every mode. Past it a build with a C backend leaves
// the bodies that name the table to it, and a natively linked or verified
// build, which has none, is refused with the array's size and the bound.
const MaxTableBytes = 1 << 26

// MaxArrayElements is the most elements of an array the lanes take: they
// count an array in 32 bits. An index is checked in a 32-bit compare
// against the length as a 32-bit constant, and an index of more bits traps
// when a high one is set, so a length past the count was taken modulo
// 2^32: on `big: [4294967297]u8` the lane trapped for `big[last]` with
// `last: u64 = 4294967296`, an element the specification and the C backend
// store and read (docs/spec/90-backend.md section 6d). An array of more
// elements, as a global, a local or a parameter, leaves the function that
// names it to the C backend where the array is resolved
// (docs/spec/94-assembler.md section 9, "Bounds on what is laid out").
// This is the lanes' limit and not a repair of the count: they are not
// widened to count in 64 bits.
const MaxArrayElements = math.MaxUint32

// countBound declines an array of more than MaxArrayElements elements.
func countBound(name string, length int64) error {
	if length <= MaxArrayElements {
		return nil
	}
	return unsupported("the array %s of %d elements: the lane counts an array in 32 bits", name, length)
}

// arrayBound declines a local array before anything is reserved or emitted
// for it: for its count (MaxArrayElements), then as any local (localBound).
func (g *generator) arrayBound(name string, length, size int64) error {
	if err := countBound(name, length); err != nil {
		return err
	}
	return g.localBound(name, length, size)
}

// paramBound declines a parameter that is an array of more than
// MaxArrayElements elements, before the body is lowered.
func (g *generator) paramBound(p *ast.FunctionParameter) error {
	if _, _, length, err := g.arrayTypeOf(p.Type); err == nil {
		return countBound(p.Name.Value, length)
	}
	return nil
}

// inlineBound declines an object the lane would fill or copy in place when
// it is past MaxInlineBytes: count elements of size bytes each, compared
// without the product, which a type of 2^60 bytes overflows.
func inlineBound(what string, count, size int64) error {
	if size <= 0 || count <= MaxInlineBytes/size {
		return nil
	}
	return unsupported("%s of %s bytes (the lane fills or copies at most %d bytes in place)", what, byteCount(count, size), MaxInlineBytes)
}

// localBound declines a local before anything is reserved or emitted for
// it: one whose storage is past MaxInlineBytes by itself, and any local of
// a function whose slots are already past the lane's largest frame. The
// second keeps the sum bounded as the first keeps each: a function of many
// locals under the bound was left to the C backend for its frame only
// after every one of them had been filled. Neither loses a body, since the
// frame is at least its slots and a frame past the lane's is declined.
func (g *generator) localBound(name string, count, size int64) error {
	if err := inlineBound("the local "+name, count, size); err != nil {
		return err
	}
	frame := int64(arm64MaxFrame)
	if g.rvLane {
		frame = rvMaxFrame
	}
	if 8*g.nslots > frame {
		return unsupported("a frame of more than %d bytes before the local %s", frame, name)
	}
	return nil
}

// byteCount spells count times size, or says that the product does not fit.
func byteCount(count, size int64) string {
	if size > 0 && count > math.MaxInt64/size {
		return "more than 2^63"
	}
	return strconv.FormatInt(count*size, 10)
}

// Unsupported reports why a function is left to the C backend.
type Unsupported struct{ Reason string }

func (u Unsupported) Error() string { return u.Reason }

func unsupported(format string, args ...interface{}) Unsupported {
	return Unsupported{fmt.Sprintf(format, args...)}
}

// generator holds one function's lowering.
type generator struct {
	// rvLane marks the rv64 lane's embedding: the AArch64-only lowerings
	// (the atomics) leave the function to the C backend there.
	rvLane         bool
	recursiveGroup []string
	tailExits      map[string]string // callee symbol to frame-restoring exit label
	fn             *ast.FunctionStatement
	// scalarEligibilityReference is the immutable pre-unroll placement reference.
	// It may only refuse scalar replacement otherwise admitted by fn.
	scalarEligibilityReference ast.Expression
	// scalarArrays: the array locals lowered as their elements
	// (nativegen/scalar_arrays.go).
	scalarArrays map[string]*scalarArray
	// fusedWords counts the word assemblies lowered as one load
	// (nativegen/word_fusion.go).
	fusedWords int
	tc         *typechecker.TypeChecker
	functions  map[string]*ast.FunctionStatement
	result     *scalar
	// utf8Validator is Lane.Utf8Validator: the function is_valid_utf8
	// reaches, named by the build, or empty.
	utf8Validator string

	items  []asm.Item
	slots  map[string]int64       // variable → frame offset (relative to the frame base after the prologue)
	types  map[string]scalar      // variable → type
	spans  map[string]span        // span and view parameters, register-resident
	arrays map[string]*arrayLocal // owned array locals, in the frame
	// Declared record types of the program, their placements, and the
	// record locals in the frame.
	recordDecls map[string]*ast.RecordLiteral
	adtDecls    map[string]*ast.ADTType
	layouts     map[string]*recordLayout
	records     map[string]*recordLocal
	// Record parameters and results under AAPCS64's composite rules: up to
	// 16 bytes as ceil(size/8) x-register chunks, larger by reference to a
	// copy the caller owns (a result beyond 16 bytes is written through the
	// area the caller passes in x8, parked in a callee-saved register when
	// the body calls).
	recordParams   map[string]*recordParam
	placing        map[string]bool // record types being placed (cycle guard)
	resultRecord   *recordLayout
	resultIndirect bool
	resultAreaReg  int // the register holding the result area's address (x8 or its parked copy)
	// returnSlot names the record local built in the result area itself
	// (docs/spec/94-assembler.md §9 "Copies at the boundary"), "" for none.
	returnSlot string
	// returnSlotPlaced is the return slot once declareRecord has placed it
	// in the result area (asm.Function.ResultSlot).
	returnSlotPlaced string
	usedX8           bool
	temps            int
	head             string // the loop header a tail self-call jumps to
	// Variables live in the callee-saved registers x19–x28 in declaration
	// order (saved in the prologue, restored before ret), and in frame
	// slots once those run out; regs maps a variable to its register.
	regs       map[string]int
	usedCallee int
	// Registers and slots of variables whose scope has closed, reused by
	// later declarations (an inlined block's locals die with the block):
	// callee-saved general registers, callee-saved vector registers (as
	// vecBase+n), eight-byte slots, sixteen-byte slots.
	freeCallee  []int
	freeCalleeV []int
	freeSlots8  []int64
	freeSlots16 []int64
	saveArea    int64 // bytes reserved for the callee-saved pairs (fixed once any variable exists)
	// The vector file for floating point: scratch and callee-saved pools,
	// and the d8–d15 save area (fixed once the function mentions a float).
	freeF       []int
	freeV       []int // the rv64 lane's vector scratch registers (rvVBase + n)
	usedVector  bool  // the rv64 lane used the vector extension
	usedCalleeV int
	saveAreaV   int64
	usedFloat   bool
	scopes      []map[string]slotBinding
	nslots      int64
	// frameObjects are the aggregates placed in the frame (arrays and
	// records), by slot-relative offset and size, for the machine
	// package's promotion (FrameObjects).
	frameObjects []machine.FrameObject
	spill        map[int]int64 // scratch register → its spill slot offset
	free         []int         // free scratch registers
	ipScratch    int           // x16/x17 taken as overflow scratch (overflowScratch)
	// argHomes binds leaf parameters to the registers they arrived in.
	// This includes SIMD parameters when VectorHomes is enabled. Unused
	// integer argument registers are available for locals in leafHomes.
	leafHomes []int
	argHomes  map[string]int
	homesUsed map[int]bool // every argument register handed out as a home
	// loopHomes: per loop header label, the registers of the variables in
	// scope when the loop began — the loop-invariant pass never moves or
	// removes a write into one (the value is the variable's, read where
	// the block cannot see: after the loop, at the header, in another arm).
	loopHomes map[string]map[int]bool
	// openLoops: the header labels of the loops being lowered, innermost
	// last — a home handed out inside a loop's body joins the loop's set
	// (a span declared in an arm of the body has no reader the pass can
	// see once its guards are elided, yet its length register carries
	// the checker's facts).
	openLoops []string
	// callerHomes: in a function that calls, the caller-saved registers a
	// variable may live in once the callee-saved ones are taken — x16, x17
	// and available argument registers — each saved before
	// a call and restored after it (callerSpill), one store and one load per
	// call instead of one memory access per read or write from a frame slot.
	callerHomes []int
	peakScratch int // the most integer scratch registers live at once
	// Arguments beyond the register contract (asm/abi.go): packedStack the
	// convention, stackParams each such parameter's place (entry-relative
	// offset), stackArgs the incoming area's size, outgoing the bytes this
	// function's own calls need below its saved registers.
	packedStack bool
	stackParams map[string]asm.ArgPlace
	vecArgs     map[string]int // a float or vector parameter's v register (the layout's place)
	stackArgs   int64
	outgoing    int64
	pressure    bool // a scalar variable took a caller-saved home or a slot
	// lv: the liveness pre-pass (liveness.go) deciding which homes a call
	// saves and which variables cross a call; nil on the rv64 lane.
	lv   *callLiveness
	live []int // allocated scratch registers, allocation order
	// defined marks the live scratch registers an emitted instruction has
	// written: a call spills exactly those (a register allocated for an
	// enclosing expression's result and not yet written holds nothing, and
	// the checker refuses a spill that reads it).
	defined map[int]bool
	// definedAt is the defined set arriving at a label not yet placed,
	// intersected over every branch to it: at the label a register is
	// defined only where every incoming path defined it (a conditional's
	// result register, written in one arm, is not yet written in the
	// other, whose call would spill it unwritten — the checker's "unbound
	// register read", the prover's operand).
	definedAt map[string]map[int]bool
	// tables are the program's constant tables (Lane.Tables), read
	// through their data symbols' addresses.
	tables map[string]GlobalArray
	// constants are the program's folded constant globals
	// (asm.Function.Constants): an identifier naming one, not shadowed by
	// a local, materializes as an immediate at its declared type.
	constants map[string]asm.Constant
	// globals are the program's addressable top-level scalars (Lane.Globals);
	// usedGlobals the ones this body addressed (asm.Function.Globals).
	globals     map[string]asm.Global
	usedGlobals map[string]asm.Global
	// aggregates are the program's addressable top-level records and
	// arrays (Lane.Aggregates), placed at their symbol's address.
	aggregates map[string]*ast.VariableDeclaration
	labels     int
	loops      []string // break targets
	hasCalls   bool
	line       int
	trap       string // the trap block's label (division by zero, shift overflow, assert)
	usedTrap   bool
	// loopFacts: what the enclosing while conditions prove about a span
	// and an index variable inside their bodies (nativegen/simd.go
	// vecGuardedIndex): `len(v) >= N && i <= len(v) - N` proves
	// i + N <= len(v) until i is assigned.
	loopFacts []loopFact
	// equalLens: the spans the enclosing conditionals prove to have one
	// length (`len(a) == len(b) ? { … }`, vector_map.go armFacts): a loop
	// condition's slack fact over one of them holds for the others, which
	// the checker reads off the conditional's own compare (lenEqual).
	equalLens lengthClasses
	// terminated: an unconditional jump was emitted and no label has
	// followed — instructions there are unreachable and are not emitted (the
	// checker refuses them).
	terminated bool
	// system: the body uses an instruction function that needs the
	// checker's system capability (mrs/msr, eret, the DAIF writes);
	// never: the function's result type is never (it leaves by eret).
	system bool
	never  bool
	// elide: an element access the typechecker proved in range
	// (IndexProven) is lowered without its guard, leaving the checker to
	// admit it from the facts already on the path (the loop's own exit
	// test) or to refuse — on refusal the compiler lowers again with
	// guards (compiler/native_bodies.go). Safety stays the checker's.
	elide bool
	// guardLines: accesses on these source lines keep their guards even
	// when proven (Lane.GuardLines, the compiler's per-line fallback).
	guardLines map[int]bool
	// fillBlocks are four-store groups whose first synthetic access emitted
	// a shared slack guard. The next three accesses may omit their individual
	// guards only in order, over the same span and index home; asm.Check then
	// independently transports the first guard through each constant add.
	fillBlocks map[string]fillBlockState
	// reuseFlags (Lane.ReuseFlags): flagsTo records, per label, the compare
	// whose conditional branch reaches it — its operands' spelling — or ""
	// once another kind of transfer does; liveFlags is that compare while
	// nothing has been emitted since the label; reused counts the
	// compares left out.
	reuseFlags bool
	flagsTo    map[string]string
	liveFlags  string
	reused     int
	// held: the register each frame slot's value is in (nativegen/forward.go).
	held map[heldKey]heldSlot
	// promotable/promoted: record fields kept in registers (nativegen/fields.go).
	promotable    map[string][]string
	promoted      map[string]*promotedRecord
	promotedCount int
	// loopArrayHomesEnabled/activeArrayHomes keep selected literal-index
	// array elements in scalar homes for one loop (loop_array_homes.go).
	loopArrayHomesEnabled  bool
	activeArrayHomes       map[string]*loopArrayHomeSet
	arrayHomesCount        int
	loopResultHomesEnabled bool
	resultHomesCount       int
	// licmReserve: callee-saved registers held for the loop-invariant pass,
	// handed back to declarations that would otherwise refuse the body
	// (reclaimReserve).
	licmReserve []int
	// selected: conditional chains lowered as compare-and-select (nativegen/select.go).
	selected int
	// bottomTest (Lane.RotateLoops): bottom-tested loops
	// (nativegen/rotate.go); bottomTested counts them.
	bottomTest   bool
	bottomTested int
	// elided counts the guards left out under elide (reported); elidedBounds
	// carries one proof obligation per elision for the verified profile.
	elided       int
	elidedBounds []asm.ElidedBoundsClaim
	// fuseMultiplies lowers `a + b * c` and its kin as madd/msub/mneg
	// (nativegen/multiply_add.go); fusedMultiplies counts the sites.
	fuseMultiplies  bool
	fusedMultiplies int
	// valueSelect lowers a value-position conditional as one conditional
	// select (nativegen/value_select.go); valueSelects counts the sites.
	valueSelect  bool
	valueSelects int
	// strength lowers constant multiplications, divisions, and remainders
	// to shifts, masks, and untested divisions (Lane.Strength); reduced
	// counts them (reported, and the compiler's cue to fall back).
	strength bool
	reduced  int
	// vectorHomes (Lane.VectorHomes): callerHomesV is the pool of vector
	// registers a calling function hands its vector locals, homesUsedV the
	// ones handed out, vecHomes their count (reported).
	vectorHomes  bool
	vecPoolBuilt bool
	callerHomesV []int
	homesUsedV   map[int]bool
	vecHomes     int
	// leafHomesV holds unused vector argument registers and, on demand,
	// a spare vector scratch register. leafVecHomes counts leaf values
	// kept in caller-saved registers by Lane.VectorHomes.
	leafHomesV    []int
	leafPoolBuilt bool
	leafVecHomes  int
	rotated       int
	scalarCounts  int // population counts of a general register, through a vector register
}

type fillBlockState struct {
	index        string
	next         int64
	width        int64
	baseReg      int
	lenReg       int
	elementBytes int
	addressReg   int
}

type slotBinding struct {
	offset int64
	typ    scalar
	reg    int          // callee-saved register, or -1 for a slot
	arr    *arrayLocal  // an owned array local (offset/typ/reg unused)
	rec    *recordLocal // an owned record local (offset/typ/reg unused)
	sp     *span        // a local span or view, register-resident
	freed  bool         // register or slot already returned after the last use
	// sa: a scalar-replaced array (nativegen/scalar_arrays.go).
	sa *scalarArray
}

const scratchLow, scratchHigh = 9, 15
const calleeLow, calleeHigh = 19, 28

// The vector file: v16–v23 scratch (caller-saved), v8–v15 for float
// variables (callee-saved: their d views are saved and restored).
const vecScratchLow, vecScratchHigh = 16, 31

// vecTempReserve is how many caller-saved vector registers stay scratch
// when a function without calls takes the rest for its vector locals.
const vecTempReserve = 4
const vecCalleeLow, vecCalleeHigh = 8, 15

// Lane names the assembler lane a body is lowered on and the target facts
// the lowering depends on beyond the architecture.
type Lane struct {
	// RecursiveGroup is the sorted multi-function call graph component
	// containing this body, or the single member a direct entry wrapper calls.
	RecursiveGroup []string
	// OptIR is the verified optimized SSA candidate available to the native
	// selectors. UseOptIR is the candidate-search toggle;
	// OptIRFingerprint and OptIRChanges make the materialization recipe and
	// optimization report exact without treating the pointer as identity.
	OptIR            *optir.CFG
	OptIRFingerprint string
	OptIRChanges     int
	UseOptIR         bool
	// RequireBoundsElisionAccounting makes an OptIR-selected body that
	// cannot account for its bounds-check elisions fall back to the
	// ordinary instrumented native lowering, which records them.
	RequireBoundsElisionAccounting bool
	// OptIRMemory, its independently verified SSA evidence, observability,
	// and region bindings form one exact memory-aware emission plan. A nil
	// OptIRMemory selects the ordinary pure OptIR path.
	OptIRMemory    *optir.RegionMemoryMetadata
	OptIRMemorySSA *optir.RegionMemorySSA
	// OptIRMemoryAuthority and OptIRMemoryProjection retain checked source
	// authority across optimization. RegionMemorySSA alone proves consistency
	// with metadata; it cannot authorize self-authored metadata.
	OptIRMemoryAuthority  *optir.CheckedMemoryAuthority
	OptIRMemoryProjection *optir.CheckedMemoryProjection
	// OptIRMemoryCallCertificate independently checks every recursive call
	// summary interpreted by the final region-memory CFG. It is required when
	// that path still has an active checked call ID and is included in candidate
	// identity. A call-only NoModRef CFG does not consume memory-summary facts.
	OptIRMemoryCallCertificate *optir.CheckedMemoryCallCertificate
	OptIRMemoryObservability   optir.RegionMemoryObservability
	OptIRRegionGlobals         map[optir.RegionID]OptIRRegionGlobal
	// VectorReductions rewrites the plain u64 and u32 reductions into
	// vector-accumulator loops (nativegen/vector_reduction.go) instead of
	// the scalar unrolling; the verifier judges the lowering against the
	// rewritten body, the search keeps the scalar forms where it does not
	// prove.
	VectorReductions bool
	// VectorMaps rewrites the element-wise maps over span parameters into a
	// vector main loop and the scalar remainder (nativegen/vector_map.go);
	// the verifier judges the lowering against the rewritten body.
	VectorMaps bool
	// UnrollVectorMaps processes two vectors per map trip. It has no effect
	// without VectorMaps; scalar and single-vector forms remain candidates.
	UnrollVectorMaps bool
	// VectorFolds rewrites the lane-wise float reductions over span
	// parameters into a vector main loop whose lanes are added in order
	// and the scalar remainder (nativegen/vector_fold.go); the verifier
	// judges the lowering against the rewritten body.
	VectorFolds bool
	// UnrollConstant rewrites the constant-trip loops into their trips
	// (nativegen/unroll_constant.go); the verifier judges the lowering
	// against the rewritten body.
	UnrollConstant bool
	// VectorLanes rewrites the lane-wise accumulator loops over span
	// parameters into vector accumulators (nativegen/vector_lanes.go); the
	// verifier judges the lowering against the rewritten body.
	VectorLanes bool
	// UnrollVectorFolds takes two vectors a trip in the vectorized folds
	// (nativegen/vector_fold.go), a one-vector loop cleaning up.
	UnrollVectorFolds bool
	// UnrollSmall is the separately gated constant-trip strategy: a fixed
	// copy budget and an extra pre-unroll scalar-array placement veto.
	// It is mutually exclusive with UnrollConstant and runs only on AArch64.
	UnrollSmall bool
	// NoReductions leaves the plain integer reductions as written
	// (nativegen/reduction.go): the compiler's second lowering when the
	// unrolled form did not prove.
	NoReductions bool
	// UnrollFills rewrites a checked scalar u64 zero-fill loop into four
	// ordered scalar stores per main trip and the original remainder.
	UnrollFills bool
	// UnrollFillsEligible is a cheap search-planning hint computed from the
	// checked source body. It prevents the candidate search from lowering an
	// unroll-fills configuration for functions where the exact matcher cannot
	// fire. It is not proof authority and does not affect lowering by itself.
	UnrollFillsEligible bool
	// LoopRewrites is the corresponding non-authoritative preflight for the
	// other source-level loop rewrites. It is computed once from checked syntax
	// and prevents known no-op configurations from entering candidate search.
	LoopRewrites LoopRewriteEligibility
	// HoistInvariants runs the loop-invariant code motion pass
	// (nativegen/licm.go) on the AArch64 lane; the compiler clears it and
	// lowers again when the checker refuses the hoisted form.
	HoistInvariants bool
	// Arch is asm.ArchArm64 (the default) or asm.ArchRV64.
	Arch string
	// SoftFloat marks a RISC-V target without the F/D calling convention
	// (freestanding/riscv64 compiles soft-float, lp64): a body touching
	// floating point stays with the C backend there, as an F/D unit is
	// refused (docs/spec/94-assembler.md §9).
	SoftFloat bool
	// NoSIMD marks a general-registers-only target (freestanding/arm64):
	// auto-vectorization and vector-register passes are suppressed so a
	// scalar body never introduces NEON instructions or v-register state.
	NoSIMD bool
	// ElideProven lowers element accesses the typechecker proved in range
	// without their guards on the AArch64 lane; the checker admits or
	// refuses the body, and the compiler falls back to guards on refusal.
	ElideProven bool
	// ReuseFlags lets a conditional chain's else arm reuse the compare its
	// guard already made — `k == t ? … | k < t ? …` compares once — where
	// the else label's only predecessor is that compare's branch; the
	// checker admits flags across the label or the compiler lowers the
	// body again without the reuse (docs/spec/94-assembler.md §9
	// "Condition selection").
	ReuseFlags bool
	// RotateLoops lowers a `while` whose condition is one comparison of
	// simple operands (or a Bool in a register) bottom-tested: the test
	// once before the loop, then the body and the test with a conditional
	// back edge — one branch per iteration instead of two. The verifier
	// recognizes the shape (asm/loops.go tailLoopShape); a body that
	// proves less falls back to the top-tested form
	// (docs/spec/94-assembler.md §9 "Bottom-tested loops").
	RotateLoops bool
	// CarryLoopIndices replaces recomputed base+i indices in scalar fills
	// with a carried index and modular endpoint. Selected only when proven.
	CarryLoopIndices bool
	// ElideRedundantGuards removes an identical repeated trapping span guard
	// when an earlier guard dominates it and its operands stay unchanged.
	// Selected only when the whole machine body proves.
	ElideRedundantGuards bool
	// ShareRecordBases carries one computed record-span element base through
	// later identical materializations when a declared scratch stays unused.
	// It composes only with scheduling and is selected only when the whole
	// machine body proves.
	ShareRecordBases bool
	// ReuseRecordBaseDestinations carries a repeated record base in the first
	// computed destination when no surviving instruction overwrites it. It is
	// a separate child candidate of ShareRecordBases.
	ReuseRecordBaseDestinations bool
	// ReuseRemainingRecordBaseDestinations repeats carrier reuse to a fixed
	// point after the first group. It is a separate child candidate so the
	// established one-group body remains a fallback.
	ReuseRemainingRecordBaseDestinations bool
	// RescheduleRecordBaseCarriers reruns scheduling after record-base and
	// scalar-address rewrites expose the carrier's final dependencies. It is a
	// separate child candidate of ReuseRecordBaseDestinations.
	RescheduleRecordBaseCarriers bool
	// ShareGlobalAddresses carries one exact adrp/add address of a declared
	// scalar package global through later materializations on call-free paths.
	// It composes only with scheduling and requires a whole-body verdict.
	ShareGlobalAddresses bool
	// ForwardGlobalLoads forwards an exact scalar-global load immediately
	// following a store to the same cell. It runs on the final scheduled form
	// and requires a whole-body verdict.
	ForwardGlobalLoads bool
	// ElideGlobalLoadMasks proposes the stronger form of narrow scalar-global
	// forwarding: the mask is a move, or disappears, when the unchanged Oak
	// body proves the stored value was already normalized to the cell width.
	// The masked ForwardGlobalLoads form remains a separate fallback.
	ElideGlobalLoadMasks bool
	// GuardLines names source lines whose element accesses keep their
	// guards under ElideProven: the compiler adds the line of an access
	// the checker could not admit and lowers again, so the accesses the
	// checker does admit stay elided (compiler/native_bodies.go).
	GuardLines map[int]bool
	// Strength lowers a multiplication, division, or remainder by a
	// constant to the cheaper instruction on the AArch64 lane — a power
	// of two as a shift or a mask, a nonzero divisor without its zero
	// test (docs/spec/90-backend.md §16, docs/spec/94-assembler.md §9).
	// The verifier proves the body or the compiler lowers it again
	// without the reduction.
	Strength bool
	// VectorHomes keeps the vector locals of a function that calls in the
	// caller-saved vector registers v16–v31, saved around a call only when
	// live after it, instead of sixteen-byte frame slots reloaded at every
	// use (docs/spec/94-assembler.md §9.ao); the checker and the verifier
	// decide, and the compiler falls back to slots on refusal.
	VectorHomes bool
	// LoopArrayHomes keeps selected literal-index u32/u64 array elements in
	// callee-saved registers for one loop. The verifier judges the machine
	// candidate against its unchanged Oak reference.
	LoopArrayHomes bool
	// LoopResultHomes keeps selected literal-index elements of an eligible
	// result-buffer array in callee-saved registers for one loop. The verifier
	// judges this candidate independently against the unchanged Oak reference.
	LoopResultHomes bool
	// MultiplyAdd lowers an integer product and its addend in one
	// instruction (nativegen/multiply_add.go): madd, msub, mneg where the
	// lowering emitted a mul and an add, a sub, or a zero and a sub.
	MultiplyAdd bool
	// ValueSelect lowers a value-position conditional over integers as a
	// compare and one conditional select (nativegen/value_select.go):
	// csel, or csinc/csneg/csinv when the arms share an operand, where the
	// lowering emitted a branch over two moves.
	ValueSelect bool
	// VectorBlocks reads the vector loads of one basic block off a single
	// element address at immediate offsets (nativegen/vector_blocks.go)
	// instead of an address register per load; the checker and the
	// verifier judge the body, and the search keeps the per-load form
	// where they refuse it.
	VectorBlocks bool
	// ShareVectorAddresses retries address sharing after copy cleanup and
	// includes stores. The search requires a semantic verdict for this lane.
	ShareVectorAddresses bool
	// Cleanup runs the late copy and branch cleanup over the lowered items
	// on the AArch64 lane (nativegen/cleanup.go): a copy read once by the
	// next instruction is forwarded, a definition copied once writes its
	// destination, a branch to the following label goes. The checker and
	// the verifier judge the cleaned body; the compiler keeps the
	// uncleaned lowering where they refuse it.
	Cleanup bool
	// PostScheduleCleanup reruns block-local cleanup after allocation and the
	// final machine passes, then removes branches to adjacent alias labels. It
	// is a separate candidate so the earlier cleaned form remains available to
	// the whole-body verifier. The historical name predates the unscheduled
	// final-cleanup case.
	PostScheduleCleanup bool
	// Globals are the program's mutable top-level scalars a body may
	// address (docs/spec/94-assembler.md §9, the OS pilot's N3), by Oak
	// name with their storage width; the generator records the ones a body
	// uses in asm.Function.Globals. Nil leaves every global unsupported.
	Globals map[string]asm.Global
	// Aggregates are the program's mutable top-level records and arrays
	// (the OS pilot's N9): addressed as a record or array place at the
	// symbol's address, fields and guarded elements through it.
	Aggregates map[string]*ast.VariableDeclaration
	// Tables are the program's constant tables by Oak name (GlobalArrayOf):
	// a body reads one through its data symbol's address.
	Tables map[string]GlobalArray
	// Utf8Validator is the standard library's UTF-8 validator under its
	// internal name, when the build carries the library's package
	// (docs/spec/70-strings.md section 8): the function a call of
	// is_valid_utf8 reaches. The build names it; empty leaves such a call to
	// the C backend (calleeName).
	Utf8Validator string
	// Vector marks a RISC-V processor with the vector extension (`--cpu
	// ...+v`): the rv64 lane lowers the fixed simd vectors there
	// (nativegen/rv64_simd.go) and leaves them to the C backend otherwise.
	Vector bool
	// Reallocate recolors the lowered body's registers with the machine
	// package's global allocator (machine.Reallocate): def-use webs as
	// virtual registers, copies coalesced, the frame and the prologue as
	// emitted. A body the lift refuses does not lower under the flag, so
	// the candidate search keeps the body as emitted.
	Reallocate bool
	// EvictLeafCalleeSaves lets non-call-crossing AArch64 GPR webs parked in
	// x19–x28 try free caller-saved registers. Candidate search enables this
	// on its ordinary AArch64 reallocation path.
	EvictLeafCalleeSaves bool
	// RetainCalleeSaveCarriers marks the carrier-aware stable-coloring fallback.
	// It has no independent machine effect: the fallback recompiles with
	// EvictLeafCalleeSaves disabled, while this marker keeps its recipe and
	// transform accounting distinct from the aggressive parent.
	RetainCalleeSaveCarriers bool
	// TrimCalleeSaves removes callee-saved general-register homes left dead
	// by reallocation, together with their matched prologue/epilogue traffic.
	// It keeps the frame layout fixed and is independently verifier-gated.
	TrimCalleeSaves bool
	// ElideEmptyFrame removes the exact stack-adjustment pair left when
	// callee-save trimming emptied a frame. It refuses every remaining stack
	// use and is independently verifier-gated.
	ElideEmptyFrame bool
	// Fuse folds instruction pairs into the one instruction that does both
	// (machine.Fuse: a shift into an add's shifted operand, an increment
	// into a csinc); the candidate search turns it on, the verifier judges.
	Fuse bool
	// FuseExits folds a loop tail's two exit tests into a conditional
	// compare and one branch (machine.FuseExits); gated like Fuse.
	FuseExits bool
	// Schedule reorders each block's instructions between barriers so a
	// value's consumer follows its producer by its latency where the
	// block has independent work (machine.Schedule); the candidate search
	// keeps the body as emitted where the lift refuses.
	Schedule bool
	// PackedStackArgs selects Apple's arm64 convention for arguments beyond
	// the registers (natural size and alignment on the stack) over the
	// standard 8-byte slots (asm/abi.go).
	PackedStackArgs bool
}

// OptIRRegionGlobal carries checked region identity to an already-authorized
// assembler-template global. Machine selection rechecks the exact descriptor.
type OptIRRegionGlobal struct {
	Symbol string
	Global asm.Global
}

// GlobalStorage is the addressed storage of a top-level scalar of the
// named type: its C storage width (a Bool is the C backend's 4-byte
// `Bool`), or false for a type the native subset does not address.
func GlobalStorage(typeName string) (asm.Global, bool) {
	typ, ok := scalars[typeName]
	if !ok || typ.isVec {
		return asm.Global{}, false
	}
	return asm.Global{Type: typ.name, Bits: globalStorageBits(typ)}, true
}

func globalStorageBits(typ scalar) int {
	if typ.isBool {
		return 32
	}
	return typ.bits
}

// GlobalArray is a constant top-level array the program reads — a table:
// its data symbol in the object (asm.DataSymbol), its element type by
// name, and its length. A body addresses it with `adrl` (AArch64) or `la`
// (RV64) and reads guarded elements through the address, read-only
// (docs/spec/94-assembler.md §9, constant tables).
//
// A zero table past MaxTableBytes is not laid out: it has no symbol and no
// bytes, and a body that names it is left to the C backend, which keeps
// the array.
type GlobalArray struct {
	Symbol string
	Elem   string
	Length int64
	// Zero marks a table with no element written out: all of it is zero,
	// and its bytes count against MaxTableBytes.
	Zero bool
}

// LaidOut reports a table the object carries: one whose elements are
// written out, or a zero table within MaxTableBytes.
func (gl GlobalArray) LaidOut() bool { return gl.Symbol != "" }

// Declined is the table as one that is not laid out.
func (gl GlobalArray) Declined() GlobalArray {
	gl.Symbol = ""
	return gl
}

// Bytes spells the table's size, for the reason a body is declined with.
func (gl GlobalArray) Bytes() string { return byteCount(gl.Length, gl.ElemSize()) }

// ElemSize is the width of one element in bytes (the table's alignment).
func (gl GlobalArray) ElemSize() int64 {
	if elem, ok := scalars[gl.Elem]; ok {
		return int64(elem.bits / 8)
	}
	return 1
}

// TableSymbol is the data symbol of the table declared under name
// (asm.TableName is its inverse).
func TableSymbol(name string) string { return "data_" + name }

// TableShape reads a top-level declaration as a constant table without
// building it: an owned array `[N]T` of fixed-width integers or floats,
// with no initializer or with a literal one. The table has its symbol when
// its literal writes every element out, or when it is a zero table within
// MaxTableBytes by itself; a zero table past the bound has none
// (GlobalArray). Nothing is allocated: the length is compared before any
// byte of the table exists, and without the product, which a type of 2^60
// bytes overflows. The caller checks that the array is immutable, and
// holds the zero tables of a program to the bound together
// (compiler.nativeGlobalArrays).
func TableShape(decl *ast.VariableDeclaration) (GlobalArray, bool) {
	if decl == nil || decl.Name == nil || decl.Type == nil {
		return GlobalArray{}, false
	}
	elem, length, isArray := arrayOf(decl.Type)
	if !isArray || elem.isVec || elem.bits < 8 || elem.bits > 64 {
		return GlobalArray{}, false
	}
	// written: the literal has an element for each of the table's, so the
	// table is no larger than the source that spells it.
	written := false
	if decl.Value != nil {
		literal, isLiteral := decl.Value.(*ast.ArrayLiteral)
		if !isLiteral {
			return GlobalArray{}, false
		}
		if len(literal.Elements) != 0 && int64(len(literal.Elements)) != length {
			return GlobalArray{}, false
		}
		written = len(literal.Elements) != 0
	}
	table := GlobalArray{Elem: elem.name, Length: length, Zero: !written}
	if written || length <= MaxTableBytes/int64(elem.bits/8) {
		table.Symbol = TableSymbol(decl.Name.Value)
	}
	return table, true
}

// GlobalArrayOf reads a top-level declaration as a constant table
// (TableShape) and builds its bytes. Float literals round directly to the
// element width. An empty literal denotes an all-zero table. The object
// stores little-endian bytes at data_<name> with the same symbol prefix as
// its functions. The caller checks that the array is immutable.
//
// A zero table past MaxTableBytes is returned without bytes and without a
// symbol: the bound is checked before the bytes are made.
func GlobalArrayOf(decl *ast.VariableDeclaration) (GlobalArray, []byte, bool) {
	table, isTable := TableShape(decl)
	if !isTable {
		return GlobalArray{}, nil, false
	}
	if !table.LaidOut() {
		return table, nil, true
	}
	elem := scalars[table.Elem]
	width := table.ElemSize()
	bytes := make([]byte, table.Length*width)
	if literal, isLiteral := decl.Value.(*ast.ArrayLiteral); isLiteral {
		for i, element := range literal.Elements {
			bits, ok := tableElementBits(element, elem)
			if !ok {
				return GlobalArray{}, nil, false
			}
			for b := int64(0); b < width; b++ {
				bytes[int64(i)*width+b] = byte(bits >> (8 * uint(b)))
			}
		}
	}
	return table, bytes, true
}

// largeTable is the reason a body that names a zero table past
// MaxTableBytes is left to the C backend.
func largeTable(name string, gl GlobalArray) error {
	return unsupported("the zero table %s of %s bytes (the lane lays out at most %d bytes of zero tables)", name, gl.Bytes(), MaxTableBytes)
}

func tableElementBits(operand ast.Expression, elem scalar) (uint64, bool) {
	negative := false
	if prefix, ok := operand.(*ast.PrefixExpression); ok && prefix.Operator == "-" {
		operand, negative = prefix.Right, true
	}
	if elem.isFloat {
		literal, ok := operand.(*ast.FloatLiteral)
		if !ok {
			return 0, false
		}
		value, ok := typechecker.FloatLiteralValue(literal.Text, elem.name)
		if !ok {
			return 0, false
		}
		if negative {
			value = -value
		}
		if elem.bits == 32 {
			return uint64(math.Float32bits(float32(value))), true
		}
		return math.Float64bits(value), true
	}
	value, ok := constantValue(operand)
	if !ok || (negative && !elem.signed) {
		return 0, false
	}
	if negative {
		value = -value
	}
	return uint64(value), true
}

// tableSizes is the checkers' and the verifier's table of the data
// symbols a body may address: each with its size, element width, and
// signedness.
func tableSizes(tables map[string]GlobalArray) map[string]asm.Table {
	out := map[string]asm.Table{}
	for _, gl := range tables {
		if !gl.LaidOut() {
			// A zero table past MaxTableBytes: no symbol, and no body
			// addresses it.
			continue
		}
		if elem, ok := scalars[gl.Elem]; ok {
			out[gl.Symbol] = asm.Table{Size: gl.Length * int64(elem.bits/8), Elem: int64(elem.bits / 8), Signed: elem.signed}
		}
	}
	return out
}

// CompileFor lowers one Oak function on a lane (docs/spec/94-assembler.md
// §9). A lane without a native backend leaves the function to the C
// backend with the reason.
func CompileFor(lane Lane, fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant, tc *typechecker.TypeChecker) (*asm.Function, error) {
	return (*CompileSession)(nil).CompileFor(lane, fn, functions, records, adts, constants, tc)
}

// CompileFor lowers a candidate, reusing identical allocation inputs within
// this session. A nil session retains the standalone, uncached path.
func (session *CompileSession) CompileFor(lane Lane, fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant, tc *typechecker.TypeChecker) (*asm.Function, error) {
	if name := asm.NativePrimitiveRefinement(fn, functions, adts); name != "" {
		return nil, unsupported("the refinement %s shadows a native primitive", name)
	}
	if lane.UnrollConstant && lane.UnrollSmall {
		return nil, fmt.Errorf("native lane cannot combine full and small constant unrolling")
	}
	// CompileFor historically defaults to ARM64. Normalize at this API
	// boundary; target resolution and proof consumers require explicit names.
	arch := lane.Arch
	if arch == "" {
		arch = asm.ArchArm64
	}
	native, targetErr := asm.ResolveNativeTarget(arch)
	if targetErr != nil {
		return nil, unsupported("%v", targetErr)
	}
	switch native.Arch() {
	case asm.ArchArm64:
		if lane.RecursiveGroup == nil {
			lane.RecursiveGroup = standaloneSiblingTargets(fn, functions)
		}
		var out *asm.Function
		var err error
		if lane.UseOptIR {
			if lane.OptIR == nil || lane.OptIRChanges <= 0 || lane.OptIRFingerprint == "" {
				return nil, unsupported("an incomplete OptIR emission plan")
			}
			fingerprint, fingerprintErr := lane.optIRFingerprint()
			if fingerprintErr != nil {
				return nil, unsupported("an invalid OptIR emission plan: %v", fingerprintErr)
			}
			if fingerprint != lane.OptIRFingerprint {
				return nil, unsupported("an OptIR emission plan whose CFG does not match its fingerprint")
			}
			// The ordinary lowering supplies only checked signature/ABI metadata.
			// Its executable items are discarded by the selector.
			var template *asm.Function
			template, err = session.compileArm64(fn, lane.RecursiveGroup, functions, records, adts, constants, lane.Globals, lane.Aggregates, tc, false, nil, false, false, false, false, false, lane.Tables, lane.PackedStackArgs, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, lane.Utf8Validator)
			if err == nil {
				if factsOf(template).siblingJumps {
					return nil, unsupported("the OptIR selector does not preserve recursive sibling jumps")
				}
				template.Callees = functions
				if lane.OptIRMemory == nil {
					out, err = machine.LowerOptIRArm64(*lane.OptIR, template)
				} else if lane.OptIRMemorySSA == nil || lane.OptIRMemoryAuthority == nil || lane.OptIRMemoryProjection == nil {
					err = unsupported("an OptIR region-memory plan without complete checked evidence")
				} else if optIRHasActiveMemoryCalls(*lane.OptIR) {
					if lane.OptIRMemoryCallCertificate == nil {
						err = unsupported("an OptIR region-memory call plan without a checked call certificate")
					} else {
						out, err = machine.LowerOptIRArm64WithCertifiedRegionMemory(*lane.OptIR, template, *lane.OptIRMemoryAuthority, *lane.OptIRMemoryProjection, *lane.OptIRMemorySSA, *lane.OptIRMemoryCallCertificate, lane.machineOptIRRegionGlobals())
					}
				} else if lane.OptIRMemoryCallCertificate != nil {
					err = unsupported("an OptIR region-memory plan with an unexpected call certificate")
				} else {
					out, err = machine.LowerOptIRArm64WithCheckedRegionMemory(*lane.OptIR, template, *lane.OptIRMemoryAuthority, *lane.OptIRMemoryProjection, *lane.OptIRMemorySSA, lane.machineOptIRRegionGlobals())
				}
			}
			if err == nil {
				out.Globals = verificationGlobals(fn, functions, withArrayAggregates(lane.Globals, lane.Aggregates), out.Globals)
				// The OptIR selector has no elision instrumentation: its
				// template's coverage does not describe the selected body.
				out.BoundsElisionsAccounted = false
				if lane.RequireBoundsElisionAccounting && !out.BoundsElisionsAccounted {
					out, err = session.compileArm64(fn, lane.RecursiveGroup, functions, records, adts, constants, lane.Globals, lane.Aggregates, tc, lane.ElideProven, lane.GuardLines, lane.Strength, lane.VectorHomes, lane.LoopArrayHomes, lane.LoopResultHomes, lane.ReuseFlags, lane.Tables, lane.PackedStackArgs, !lane.NoReductions, lane.UnrollFills, lane.HoistInvariants, lane.RotateLoops, lane.VectorBlocks, lane.MultiplyAdd, lane.ValueSelect, lane.VectorReductions, lane.VectorMaps, lane.VectorFolds, lane.UnrollVectorMaps, lane.UnrollVectorFolds, lane.VectorLanes, lane.UnrollConstant, lane.UnrollSmall, lane.Utf8Validator)
				} else {
					editFacts(out).optIRLowered = lane.OptIRChanges
				}
			}
		} else {
			out, err = session.compileArm64(fn, lane.RecursiveGroup, functions, records, adts, constants, lane.Globals, lane.Aggregates, tc, lane.ElideProven, lane.GuardLines, lane.Strength, lane.VectorHomes, lane.LoopArrayHomes, lane.LoopResultHomes, lane.ReuseFlags, lane.Tables, lane.PackedStackArgs, !lane.NoReductions, lane.UnrollFills, lane.HoistInvariants, lane.RotateLoops, lane.VectorBlocks, lane.MultiplyAdd, lane.ValueSelect, lane.VectorReductions, lane.VectorMaps, lane.VectorFolds, lane.UnrollVectorMaps, lane.UnrollVectorFolds, lane.VectorLanes, lane.UnrollConstant, lane.UnrollSmall, lane.Utf8Validator)
		}
		if err != nil {
			return out, err
		}
		if err := checkSiblingCalls(out, lane.RecursiveGroup, functions); err != nil {
			return nil, err
		}
		if lane.NoSIMD && factsOf(out).scalarCounts > 0 {
			// A scalar population count is NEON (`cnt`, `addv`): on a
			// general-registers-only target the body stays with the C
			// backend, and no function is realized as one.
			return nil, unsupported("the instruction function arm64.cnt32 or cnt64, which counts through a vector register, on a target without SIMD")
		}
		if lane.Cleanup {
			// Late copy and branch cleanup (nativegen/cleanup.go).
			out.Items, editFacts(out).cleanedCopies = cleanupItems(out.Items)
		}
		if lane.ShareVectorAddresses {
			out.Items, editFacts(out).sharedVectorAddresses = shareVectorAddresses(out.Items)
		}
		// Global register reallocation (machine.Reallocate): the body's
		// webs recolored and its copies coalesced; a lift the package
		// refuses leaves this configuration without a lowering.
		if lane.RetainCalleeSaveCarriers && lane.EvictLeafCalleeSaves {
			return nil, unsupported("callee-save carrier retention with leaf eviction")
		}
		if lane.Reallocate {
			if err := session.reallocate(out, lane.EvictLeafCalleeSaves); err != nil {
				return nil, err
			}
		} else if lane.EvictLeafCalleeSaves || lane.RetainCalleeSaveCarriers {
			return nil, unsupported("callee-save coloring choice without reallocation")
		}
		if lane.TrimCalleeSaves {
			if !lane.Reallocate {
				return nil, unsupported("callee-save trimming without reallocation")
			}
			trimmed, sites, err := machine.TrimCalleeSaves(out)
			if err != nil {
				return nil, unsupported("%v", err)
			}
			out.Items, out.Clobbers = trimmed.Items, trimmed.Clobbers
			editFacts(out).trimmedCalleeSaves = sites
		}
		if lane.ElideEmptyFrame {
			if !lane.TrimCalleeSaves {
				return nil, unsupported("empty-frame elision without callee-save trimming")
			}
			elided, frames, err := machine.ElideEmptyFrame(out)
			if err != nil {
				return nil, unsupported("%v", err)
			}
			out.Items, out.Frame, out.OutgoingArgs = elided.Items, elided.Frame, elided.OutgoingArgs
			editFacts(out).elidedEmptyFrames = frames
		}
		if lane.CarryLoopIndices {
			out.Items, editFacts(out).carriedLoopIndices = carryLoopIndices(out.Items)
		}
		if lane.ElideRedundantGuards {
			out.Items, editFacts(out).redundantGuards = elideRedundantGuards(out.Items)
		}
		return scheduleLane(lane, out)
	case asm.ArchRV64:
		if lane.EvictLeafCalleeSaves || lane.RetainCalleeSaveCarriers || lane.TrimCalleeSaves || lane.ElideEmptyFrame {
			return nil, unsupported("callee-save and empty-frame trimming are not implemented on the RV64 lane")
		}
		var out *asm.Function
		var err error
		if lane.UseOptIR {
			if lane.OptIR == nil || lane.OptIRChanges <= 0 || lane.OptIRFingerprint == "" {
				return nil, unsupported("an incomplete OptIR emission plan")
			}
			fingerprint, fingerprintErr := lane.optIRFingerprint()
			if fingerprintErr != nil {
				return nil, unsupported("an invalid OptIR emission plan: %v", fingerprintErr)
			}
			if fingerprint != lane.OptIRFingerprint {
				return nil, unsupported("an OptIR emission plan whose CFG does not match its fingerprint")
			}
			// The ordinary lowering supplies only checked signature/ABI metadata.
			// Its executable items are discarded by the selector.
			var template *asm.Function
			template, err = session.compileRV64(fn, functions, records, adts, constants, tc, lane.SoftFloat, lane.Tables, lane.Globals, lane.Vector, false, false, false, false, nil, false, lane.Utf8Validator)
			if err == nil {
				template.Callees = functions
				if lane.OptIRMemory == nil {
					out, err = machine.LowerOptIRRV64(*lane.OptIR, template)
				} else if lane.OptIRMemorySSA == nil || lane.OptIRMemoryAuthority == nil || lane.OptIRMemoryProjection == nil {
					err = unsupported("an OptIR region-memory plan without complete checked evidence")
				} else if optIRHasActiveMemoryCalls(*lane.OptIR) {
					if lane.OptIRMemoryCallCertificate == nil {
						err = unsupported("an OptIR region-memory call plan without a checked call certificate")
					} else {
						out, err = machine.LowerOptIRRV64WithCertifiedRegionMemory(*lane.OptIR, template, *lane.OptIRMemoryAuthority, *lane.OptIRMemoryProjection, *lane.OptIRMemorySSA, *lane.OptIRMemoryCallCertificate, lane.machineOptIRRegionGlobals())
					}
				} else if lane.OptIRMemoryCallCertificate != nil {
					err = unsupported("an OptIR region-memory plan with an unexpected call certificate")
				} else {
					out, err = machine.LowerOptIRRV64WithCheckedRegionMemory(*lane.OptIR, template, *lane.OptIRMemoryAuthority, *lane.OptIRMemoryProjection, *lane.OptIRMemorySSA, lane.machineOptIRRegionGlobals())
				}
			}
			if err == nil {
				out.Globals = verificationGlobals(fn, functions, withArrayAggregates(lane.Globals, lane.Aggregates), out.Globals)
				// The OptIR selector has no elision instrumentation: its
				// template's coverage does not describe the selected body.
				out.BoundsElisionsAccounted = false
				if lane.RequireBoundsElisionAccounting && !out.BoundsElisionsAccounted {
					out, err = session.compileRV64(fn, functions, records, adts, constants, tc, lane.SoftFloat, lane.Tables, lane.Globals, lane.Vector, !lane.NoReductions, lane.UnrollFills, lane.VectorMaps, lane.ElideProven, lane.GuardLines, lane.Strength, lane.Utf8Validator)
				} else {
					editFacts(out).optIRLowered = lane.OptIRChanges
				}
			}
		} else {
			out, err = session.compileRV64(fn, functions, records, adts, constants, tc, lane.SoftFloat, lane.Tables, lane.Globals, lane.Vector, !lane.NoReductions, lane.UnrollFills, lane.VectorMaps, lane.ElideProven, lane.GuardLines, lane.Strength, lane.Utf8Validator)
		}
		if err != nil {
			return nil, err
		}
		if !lane.Reallocate {
			return scheduleLane(lane, out)
		}
		if err := session.reallocate(out, false); err != nil {
			return nil, err
		}
		return scheduleLane(lane, out)
	}
	return nil, unsupported("no native backend for the %s lane", lane.Arch)
}

func (lane Lane) optIRFingerprint() (string, error) {
	if lane.OptIR == nil {
		return "", fmt.Errorf("missing OptIR CFG")
	}
	if lane.OptIRMemory == nil {
		if lane.OptIRMemorySSA != nil || lane.OptIRMemoryAuthority != nil || lane.OptIRMemoryProjection != nil || lane.OptIRMemoryCallCertificate != nil || len(lane.OptIRRegionGlobals) != 0 || len(lane.OptIRMemoryObservability.LiveOut) != 0 {
			return "", fmt.Errorf("memory evidence or bindings without region metadata")
		}
		return optir.FingerprintCFG(*lane.OptIR)
	}
	if lane.OptIRMemorySSA == nil || lane.OptIRMemoryAuthority == nil || lane.OptIRMemoryProjection == nil {
		return "", fmt.Errorf("region metadata without complete checked evidence")
	}
	if err := optir.VerifyCheckedMemoryProjection(*lane.OptIR, *lane.OptIRMemoryAuthority, *lane.OptIRMemoryProjection); err != nil {
		return "", err
	}
	if !reflect.DeepEqual(lane.OptIRMemoryProjection.Metadata, *lane.OptIRMemory) ||
		!reflect.DeepEqual(lane.OptIRMemoryProjection.Observability, lane.OptIRMemoryObservability) {
		return "", fmt.Errorf("checked memory projection disagrees with the emission plan")
	}
	if optIRHasActiveMemoryCalls(*lane.OptIR) {
		if lane.OptIRMemoryCallCertificate == nil {
			return "", fmt.Errorf("checked memory call authority without a call certificate")
		}
		return optir.FingerprintCertifiedRegionMemoryInput(*lane.OptIR, *lane.OptIRMemory, lane.OptIRMemoryObservability, lane.OptIR.Name, *lane.OptIRMemoryAuthority, *lane.OptIRMemoryCallCertificate)
	}
	if lane.OptIRMemoryCallCertificate != nil {
		return "", fmt.Errorf("call certificate without checked memory call authority")
	}
	return optir.FingerprintRegionMemoryInput(*lane.OptIR, *lane.OptIRMemory, lane.OptIRMemoryObservability)
}

// optIRHasActiveMemoryCalls consults the exact final CFG rather than the
// source authority's upper bound: verified transformations may remove a call,
// and an unused call record cannot affect machine selection.
func optIRHasActiveMemoryCalls(cfg optir.CFG) bool {
	for _, block := range cfg.Blocks {
		for _, operation := range block.Operations {
			if operation.MemoryCallID != "" {
				return true
			}
		}
	}
	return false
}

func (lane Lane) machineOptIRRegionGlobals() map[optir.RegionID]machine.OptIRRegionGlobal {
	out := make(map[optir.RegionID]machine.OptIRRegionGlobal, len(lane.OptIRRegionGlobals))
	for region, binding := range lane.OptIRRegionGlobals {
		out[region] = machine.OptIRRegionGlobal{Symbol: binding.Symbol, Global: binding.Global}
	}
	return out
}

// Compile lowers one Oak function on the AArch64 lane. functions maps every
// program function by name (callees' signatures), records every declared
// record type by name (their field lists), constants the program's folded
// constant globals (docs/spec/90-backend.md §8a); tc is the checker that
// typed the program.
func Compile(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant, tc *typechecker.TypeChecker) (*asm.Function, error) {
	if name := asm.NativePrimitiveRefinement(fn, functions, adts); name != "" {
		return nil, unsupported("the refinement %s shadows a native primitive", name)
	}
	group := standaloneSiblingTargets(fn, functions)
	out, err := (*CompileSession)(nil).compileArm64(fn, group, functions, records, adts, constants, nil, nil, tc, false, nil, false, false, false, false, false, nil, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, "")
	if err == nil {
		err = checkSiblingCalls(out, group, functions)
	}
	if err != nil {
		return nil, err
	}
	return out, nil
}

// scheduleLane applies the machine scheduler under Lane.Schedule; a lift
// the machine package refuses leaves the configuration without a
// lowering, so the candidate search keeps the body as emitted.
func scheduleLane(lane Lane, out *asm.Function) (*asm.Function, error) {
	facts := editFacts(out)
	if lane.Fuse {
		// Peephole fusion first (machine.Fuse): the scheduler then orders
		// the fused instructions.
		fused, n, err := machine.Fuse(out)
		if err != nil {
			return nil, unsupported("%v", err)
		}
		out.Items = fused.Items
		facts.fused = n
	}
	if lane.FuseExits {
		fused, n, err := machine.FuseExits(out)
		if err != nil {
			return nil, unsupported("%v", err)
		}
		out.Items = fused.Items
		facts.fusedExits = n
	}
	if lane.Schedule {
		scheduled, moved, err := machine.Schedule(out)
		if err != nil {
			return nil, unsupported("%v", err)
		}
		out.Items = scheduled.Items
		facts.scheduled = moved
	}
	// Record-base sharing recognizes final local materializations, including
	// nearby independent instructions interleaved by this scheduler. Running it
	// afterward also prevents scheduling from shortening or splitting the
	// deliberately longer-lived carried value.
	if lane.ShareRecordBases && lane.Schedule {
		facts.sharedRecordBases = shareRecordBase(out)
	}
	if lane.ReuseRecordBaseDestinations && lane.ShareRecordBases && lane.Schedule {
		facts.reusedRecordBaseDestinations = reuseRecordBaseDestination(out)
	}
	if lane.ReuseRemainingRecordBaseDestinations && facts.reusedRecordBaseDestinations > 0 {
		facts.reusedRemainingRecordBaseDestinations = reuseRemainingRecordBaseDestinations(out)
	}
	if lane.ShareGlobalAddresses && lane.Schedule {
		facts.sharedGlobalAddresses = shareGlobalAddresses(out)
	}
	if lane.ForwardGlobalLoads && lane.Schedule {
		facts.forwardedGlobalLoads = forwardGlobalLoads(out)
	}
	if lane.ElideGlobalLoadMasks && lane.ForwardGlobalLoads && lane.Schedule {
		facts.elidedGlobalLoadMasks = elideGlobalLoadMasks(out)
	}
	if lane.PostScheduleCleanup {
		facts.postScheduledCleanup = postScheduleCleanup(out)
	}
	if lane.RescheduleRecordBaseCarriers && facts.reusedRecordBaseDestinations > 0 {
		moved, err := rescheduleForFewerStalls(out)
		if err != nil {
			return nil, unsupported("%v", err)
		}
		if moved > 0 {
			facts.rescheduledRecordBaseCarriers = moved
		}
	}
	if lane.PostScheduleCleanup {
		facts.postScheduledCleanup += postScheduleAliasLabelCleanup(out)
	}
	return out, nil
}

// rescheduleForFewerStalls adopts a second schedule only when the final
// dependency graph strictly improves the target's stall estimate. Candidate
// search still compares the complete target cost; this local guard keeps a
// neutral reorder from displacing its byte-stable parent on a tie.
func rescheduleForFewerStalls(fn *asm.Function) (int, error) {
	beforeStalls, _ := machine.StallEstimate(fn)
	rescheduled, moved, err := machine.Schedule(fn)
	if err != nil {
		return 0, err
	}
	afterStalls, _ := machine.StallEstimate(rescheduled)
	if moved == 0 || afterStalls >= beforeStalls {
		return 0, nil
	}
	fn.Items = rescheduled.Items
	return moved, nil
}

// Scheduled reports how many instructions a lowering moved under
// Lane.Schedule.
func Scheduled(fn *asm.Function) int { return factsOf(fn).scheduled }

// Fused reports how many instruction pairs a lowering fused under
// Lane.Fuse.
func Fused(fn *asm.Function) int { return factsOf(fn).fused }

// FusedExits reports how many loop tails a lowering fused under
// Lane.FuseExits.
func FusedExits(fn *asm.Function) int { return factsOf(fn).fusedExits }

// Reallocated reports how many webs a lowering recolored and copies it
// coalesced under Lane.Reallocate.
func Reallocated(fn *asm.Function) int { return factsOf(fn).reallocated }

// EvictedLeafCalleeSaves reports how many non-call-crossing AArch64 GPR webs
// moved from callee-saved to caller-saved registers under the optional
// allocation hint.
func EvictedLeafCalleeSaves(fn *asm.Function) int { return factsOf(fn).evictedLeafCalleeSaves }

// RetainedCalleeSaveCarriers reports how many non-call-crossing AArch64 GPR
// webs had a free caller-saved alternative but kept their stable callee-saved
// color in the carrier-aware fallback candidate.
func RetainedCalleeSaveCarriers(fn *asm.Function) int { return factsOf(fn).retainedCalleeSaveCarriers }

// TrimmedCalleeSaves reports the dead callee homes and saved registers removed
// under Lane.TrimCalleeSaves.
func TrimmedCalleeSaves(fn *asm.Function) int { return factsOf(fn).trimmedCalleeSaves }

// ElidedEmptyFrames reports whether Lane.ElideEmptyFrame removed the exact
// adjustment pair around an otherwise stack-free body.
func ElidedEmptyFrames(fn *asm.Function) int { return factsOf(fn).elidedEmptyFrames }

// OptIRLowered reports the generic SSA operations eliminated or hoisted by
// the optimized CFG selected into fn. Zero means the body came from the
// existing direct lowering.
func OptIRLowered(fn *asm.Function) int { return factsOf(fn).optIRLowered }

// FrameObjects reports the aggregates a lowering placed in its frame, by
// sp-relative offset and size, for the machine package's slot promotion.
func FrameObjects(fn *asm.Function) []machine.FrameObject { return factsOf(fn).frameObjects }

// recordFrameObjects translates the generator's slot-relative aggregates
// to sp-relative offsets for the function.
func recordFrameObjects(fn *asm.Function, objects []machine.FrameObject, slotBase int64) {
	if len(objects) == 0 {
		return
	}
	out := make([]machine.FrameObject, 0, len(objects))
	for _, obj := range objects {
		out = append(out, machine.FrameObject{Offset: slotBase + obj.Offset, Size: obj.Size, Name: obj.Name, Elem: obj.Elem})
	}
	editFacts(fn).frameObjects = out
	fn.FrameObjects = out
}

// PromotedSlots reports how many frame slots a lowering moved into
// registers under Lane.Reallocate (machine.Promote).
func PromotedSlots(fn *asm.Function) int { return factsOf(fn).promotedSlots }

// ElidedGuards reports how many element guards a lowering left out under
// Lane.ElideProven (for the compiler's diagnostics).
func ElidedGuards(fn *asm.Function) int { return factsOf(fn).elidedGuards }

// ElidedBounds returns one proof obligation per elided element bounds check
// (docs/spec/94-assembler.md §9 "Check elision"), in lowering order.
func ElidedBounds(fn *asm.Function) []asm.ElidedBoundsClaim {
	claims := factsOf(fn).elidedBounds
	out := make([]asm.ElidedBoundsClaim, len(claims))
	copy(out, claims)
	return out
}

// elidedBoundsSource is the token's source scope, in the same spelling the
// typechecker records for a proof (typechecker/extents.go fmtScope).
func elidedBoundsSource(tok token.Token) string {
	if tok.SemanticContext != "" {
		return fmt.Sprintf("%s:%d:%d", tok.SemanticContext, tok.Line, tok.Column)
	}
	return fmt.Sprintf("line %d:%d", tok.Line, tok.Column)
}

// noteElided records an elided element bounds check and its proof
// obligation. The obligation is complete only when the typechecker holds an
// independent IndexProof for the access token; a proof ID without a record
// is never invented from other lowering facts.
func (g *generator) noteElided(tok *token.Token) {
	g.elided++
	claim := asm.ElidedBoundsClaim{FactKind: "index-in-extent", Missing: true}
	if g.fn != nil {
		claim.Function = g.fn.Name.Value
	}
	if tok != nil {
		claim.Token = tok.Literal
		claim.Source = elidedBoundsSource(*tok)
		if g.tc != nil {
			if proof, ok := g.tc.IndexProof(*tok); ok && proof.ID != "" {
				claim.Token = proof.Token
				claim.FactKind = proof.Proposition
				claim.ProofID = proof.ID
				claim.Proposition = proof.Proposition
				claim.Container = proof.Container
				claim.Extent = proof.Extent
				claim.Scope = proof.Scope
				claim.Source = proof.Scope
				claim.Provenance = proof.Provenance
				claim.Witness = proof.Witness
				claim.Missing = false
			}
		}
	}
	g.elidedBounds = append(g.elidedBounds, claim)
}

// Reduced reports how many constant multiplications, divisions, and
// remainders a lowering strength-reduced under Lane.Strength.
func Reduced(fn *asm.Function) int { return factsOf(fn).reducedOps }

// ReusedCompares reports how many compares a lowering left out under
// Lane.ReuseFlags (an else arm reading its guard's flags).
func ReusedCompares(fn *asm.Function) int { return factsOf(fn).reusedCompares }

// Hoisted reports how many loops the loop-invariant pass changed under
// Lane.HoistInvariants (the compiler's fallback lowers again without it
// when the checker refuses the hoisted form).
func Hoisted(fn *asm.Function) int { return factsOf(fn).hoistedLoops }

// RotatedLoops reports how many loops a lowering bottom-tested under
// Lane.RotateLoops.
func RotatedLoops(fn *asm.Function) int { return factsOf(fn).rotatedLoops }

// VectorHomes reports how many vector locals a lowering kept in registers
// across calls under Lane.VectorHomes.
func VectorHomes(fn *asm.Function) int { return factsOf(fn).vectorHomes }

// LeafVectorHomes reports the leaf's vector parameters and locals
// kept in caller-saved registers under Lane.VectorHomes.
func LeafVectorHomes(fn *asm.Function) int { return factsOf(fn).leafVectorHomes }

// Rotated reports how many shift-spelled rotations a lowering emitted as
// `ror` (docs/spec/94-assembler.md §9 "Rotates").
func Rotated(fn *asm.Function) int { return factsOf(fn).rotatedOps }

// pressured marks a lowering in which some scalar variable had to take a
// caller-saved home or a frame slot: the second pass is worth its cost.

func (session *CompileSession) compileArm64(fn *ast.FunctionStatement, recursiveGroup []string, functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant, globals map[string]asm.Global, aggregates map[string]*ast.VariableDeclaration, tc *typechecker.TypeChecker, elide bool, guardLines map[int]bool, strength bool, vhomes bool, arrayHomes bool, resultHomes bool, reuse bool, tables map[string]GlobalArray, packed bool, unroll bool, fills bool, hoist bool, rotate bool, vblocks bool, fuse bool, selects bool, vectorize bool, vmaps bool, vfolds bool, unrollMaps bool, unrollFolds bool, vlanes bool, constant bool, small bool, utf8Validator string) (*asm.Function, error) {
	if fn.Body == nil || fn.ExternSymbol != "" || fn.Receiver != nil || len(fn.TypeParams) > 0 || fn.AsmBacked {
		return nil, unsupported("not an ordinary function body")
	}
	// Layer A (nativegen/rewrite.go): the body's verified rewrites, the
	// most rewritten shape tried first; a lowering a rewritten shape makes
	// unsupported falls back to the shape before it, the source last.
	for _, stage := range session.rewriteStages(fn, functions, constants, tc, true, unroll, fills, vectorize, vmaps, unrollMaps, vfolds, unrollFolds, vlanes, constant, small, strength) {
		if stage.body == fn.Body {
			break
		}
		expanded := *fn
		expanded.Body = stage.body
		if out, err := compileArm64Body(&expanded, recursiveGroup, stage.scalarEligibilityReference, functions, records, adts, constants, globals, aggregates, tc, elide, guardLines, strength, vhomes, arrayHomes, resultHomes, reuse, tables, packed, hoist, rotate, vblocks, fuse, selects, utf8Validator); err == nil {
			if stage.judged {
				out.Body = stage.body
			}
			editFacts(out).rewriteSites = stage.sites
			return out, nil
		} else if _, outside := err.(Unsupported); !outside {
			return nil, err
		} else if os.Getenv("OAK_NATIVE_TRACE_STAGES") != "" {
			// OAK_NATIVE_TRACE_STAGES (default off): which rewritten shape a
			// lowering refused, and why, before falling back to the shape
			// before it.
			names := make([]string, 0, len(stage.sites))
			for _, site := range stage.sites {
				names = append(names, site.Rewrite)
			}
			fmt.Fprintf(os.Stderr, "// stage fallback in %s after %s: %v\n", fn.Name.Value, strings.Join(names, ", "), err)
		}
	}
	return compileArm64Body(fn, recursiveGroup, nil, functions, records, adts, constants, globals, aggregates, tc, elide, guardLines, strength, vhomes, arrayHomes, resultHomes, reuse, tables, packed, hoist, rotate, vblocks, fuse, selects, utf8Validator)
}

// compileArm64Body lowers one function body as given — twice: the first
// pass measures the most scratch registers any expression of the body
// holds at once, the second hands the scratch registers that pass never
// reached (from x15 down) to the variables as caller-saved homes, so a
// body whose expressions need three temporaries keeps four more variables
// in registers instead of frame slots. A second pass the lowering refuses
// (it should not: a variable in a register needs no temporary a slot did)
// leaves the first pass's code.
func compileArm64Body(fn *ast.FunctionStatement, recursiveGroup []string, scalarEligibilityReference ast.Expression, functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant, globals map[string]asm.Global, aggregates map[string]*ast.VariableDeclaration, tc *typechecker.TypeChecker, elide bool, guardLines map[int]bool, strength bool, vhomes bool, arrayHomes bool, resultHomes bool, reuse bool, tables map[string]GlobalArray, packed bool, hoist bool, rotate bool, vblocks bool, fuse bool, selects bool, utf8Validator string) (*asm.Function, error) {
	first, peak, wanted, err := compileArm64Pass(fn, recursiveGroup, scalarEligibilityReference, functions, records, adts, constants, globals, aggregates, tc, elide, guardLines, strength, vhomes, arrayHomes, resultHomes, reuse, tables, packed, hoist, rotate, vblocks, fuse, selects, 0, 0, false, utf8Validator)
	if err != nil {
		return nil, err
	}
	spare := scratchHigh - scratchLow + 1 - peak
	if spare <= 0 || !factsOf(first).pressured {
		spare = 0 // nothing to gain: every variable already has a register
	}
	// The loop-invariant pass reports the values it could not hoist for
	// want of a register (nativegen/licm.go): a second lowering reserves
	// that many callee-saved registers for them. The reserve is bounded by
	// the callee-saved registers left after the parameters and yields to
	// every other taker (variables, field homes, span pairs, overflow
	// scratch: reclaimReserve), so it only ever holds what would sit idle.
	reserve := wanted
	// A cycle with only sibling jumps can keep its parameters in the incoming
	// argument registers and leave the link register alone. Inspect actual
	// instructions so ordinary calls nested in conditions or arguments keep
	// their normal calling convention.
	tailLeaf := first.Frame != 0 && onlySiblingJumps(first)
	if spare == 0 && reserve == 0 && !tailLeaf {
		return first, nil
	}
	second, _, _, err := compileArm64Pass(fn, recursiveGroup, scalarEligibilityReference, functions, records, adts, constants, globals, aggregates, tc, elide, guardLines, strength, vhomes, arrayHomes, resultHomes, reuse, tables, packed, hoist, rotate, vblocks, fuse, selects, spare, reserve, tailLeaf, utf8Validator)
	if err != nil || (tailLeaf && !onlySiblingJumps(second)) {
		return first, nil
	}
	return second, nil
}

// compileArm64Pass is one lowering of a body; spare is how many scratch
// registers, from x15 down, serve as variable homes instead of
// temporaries. It reports the peak number of integer scratch registers
// live at once.
func compileArm64Pass(fn *ast.FunctionStatement, recursiveGroup []string, scalarEligibilityReference ast.Expression, functions map[string]*ast.FunctionStatement, records map[string]*ast.RecordLiteral, adts map[string]*ast.ADTType, constants map[string]asm.Constant, globals map[string]asm.Global, aggregates map[string]*ast.VariableDeclaration, tc *typechecker.TypeChecker, elide bool, guardLines map[int]bool, strength bool, vhomes bool, arrayHomes bool, resultHomes bool, reuse bool, tables map[string]GlobalArray, packed bool, hoist bool, rotate bool, vblocks bool, fuse bool, selects bool, spare int, reserve int, tailLeaf bool, utf8Validator string) (*asm.Function, int, int, error) {
	g := &generator{fn: fn, recursiveGroup: recursiveGroup, scalarEligibilityReference: scalarEligibilityReference, tc: tc, functions: functions, slots: map[string]int64{}, types: map[string]scalar{}, spans: map[string]span{}, arrays: map[string]*arrayLocal{}, recordDecls: records, adtDecls: adts, layouts: map[string]*recordLayout{}, records: map[string]*recordLocal{}, recordParams: map[string]*recordParam{}, regs: map[string]int{}, spill: map[int]int64{}, defined: map[int]bool{}, constants: constants, globals: globals, aggregates: aggregates, usedGlobals: map[string]asm.Global{}, tables: tables, line: fn.Token.Line, elide: elide, guardLines: guardLines, fillBlocks: map[string]fillBlockState{}, strength: strength, vectorHomes: vhomes, homesUsedV: map[int]bool{}, loopArrayHomesEnabled: arrayHomes, loopResultHomesEnabled: resultHomes, reuseFlags: reuse, flagsTo: map[string]string{}, packedStack: packed, bottomTest: rotate, fuseMultiplies: fuse, valueSelect: selects, stackParams: map[string]asm.ArgPlace{}, vecArgs: map[string]int{}}
	g.utf8Validator = utf8Validator
	// A span pair parked in callee-saved registers survives a call, and a
	// result: the result leaves in x0 (and x1), where a span parameter's
	// pair is bound, and the checker's span facts flow in text order — a
	// result placed in one arm would end the span before a later arm
	// walks it.
	g.hasCalls = !tailLeaf && mentionsCall(fn.Body, g.functions)
	g.argHomes = map[string]int{}
	g.homesUsed = map[int]bool{}
	g.loopHomes = map[string]map[int]bool{}
	if g.hasCalls {
		g.outgoing = g.outgoingArea(fn.Body)
	}
	if g.hasCalls {
		g.lv = analyzeLiveness(fn, g.functions)
	}
	// A leaf returning in v0 keeps its integer span registers intact on
	// every return path. Integer and composite results can occupy x0/x1.
	result, _ := scalarOf(fn.ReturnType)
	parkSpans := g.hasCalls || (returnsValue(fn) && !result.isFloat && !result.isVec)
	if hasVariables(fn) || parkSpans {
		g.saveArea = 8 * (calleeHigh - calleeLow + 1)
	}
	for r := scratchHigh; r >= scratchLow; r-- {
		g.free = append(g.free, r)
	}
	// The spare scratch registers (the first pass never held that many
	// temporaries at once) become variable homes: caller-saved, so saved
	// around calls like the other homes.
	var scratchHomes []int
	for i := 0; i < spare && len(g.free) > 1; i++ {
		scratchHomes = append(scratchHomes, g.free[0])
		g.free = g.free[1:]
	}
	for r := vecScratchHigh; r >= vecScratchLow; r-- {
		g.freeF = append(g.freeF, vecBase+r)
	}
	if mentionsFloat(fn) || g.recordsMentionFloat(fn) {
		g.saveAreaV = 8 * (vecCalleeHigh - vecCalleeLow + 1)
	}
	// Parameters take AAPCS64's integer registers in order — a scalar one, a
	// span or view two (base, then the 32-bit length), a record its chunks
	// or one for a reference — and past the registers the caller's outgoing
	// area (asm.LayoutArguments), read in the prologue.
	type paramClass struct {
		p      *ast.FunctionParameter
		s      scalar
		layout *recordLayout
		sp     span
		kind   int // 0 scalar, 1 record, 2 span, 3 float or vector (the vector class)
	}
	var intParams []paramClass
	var classes []asm.ArgClass
	for _, p := range fn.Parameters {
		if p.Variadic {
			return nil, 0, 0, unsupported("variadic parameter %s", p.Name.Value)
		}
		if err := g.paramBound(p); err != nil {
			return nil, 0, 0, err
		}
		if s, ok := scalarOf(p.Type); ok {
			if s.isFloat || s.isVec {
				// Floats and fixed vectors: the vector class of the shared
				// layout — v0–v7 while they fit, then the caller's outgoing
				// area at their natural size and alignment (asm/abi.go).
				class, _ := g.argClassOfAll(p.Type)
				intParams = append(intParams, paramClass{p: p, s: s, kind: 3})
				classes = append(classes, class)
				continue
			}
			size := int64(s.bits / 8)
			if s.isBool {
				size = 4
			}
			intParams = append(intParams, paramClass{p: p, s: s})
			classes = append(classes, asm.ArgClass{Words: 1, Bytes: size, Align: size})
			continue
		}
		if layout, isValue, err := g.valueLayoutOf(p.Type); isValue {
			if err != nil {
				return nil, 0, 0, err
			}
			if layout.isHFA() {
				return nil, 0, 0, unsupported("parameter %s: %s is a homogeneous floating-point aggregate", p.Name.Value, layout.name)
			}
			if layout.hasVec {
				return nil, 0, 0, unsupported("parameter %s: %s holds a vector (by value)", p.Name.Value, layout.name)
			}
			regs := 1
			if layout.size <= 16 {
				regs = layout.chunks()
			}
			intParams = append(intParams, paramClass{p: p, layout: layout, kind: 1})
			classes = append(classes, asm.ArgClass{Words: regs, Bytes: int64(regs) * 8, Align: 8})
			continue
		}
		if sp, ok := g.spanTypeOf(p.Type); ok {
			intParams = append(intParams, paramClass{p: p, sp: sp, kind: 2})
			classes = append(classes, asm.ArgClass{Words: 2, Bytes: 16, Align: 8})
			continue
		}
		return nil, 0, 0, unsupported("parameter %s of type %s", p.Name.Value, p.Type.String())
	}
	places, stackArgs := asm.LayoutArguments(classes, g.packedStack)
	g.stackArgs = stackArgs
	nextReg := 0
	for i, pc := range intParams {
		place := places[i]
		name := pc.p.Name.Value
		if !place.OnStack && !place.Vector && place.Reg+place.Regs > nextReg {
			nextReg = place.Reg + place.Regs
		}
		switch pc.kind {
		case 3:
			// A float or vector: its v register, or its bytes in the outgoing area.
			if place.OnStack {
				g.stackParams[name] = place
			} else {
				g.vecArgs[name] = place.Reg
				if pc.s.isVec && g.vectorHomes && !g.hasCalls && !tailLeaf {
					// The parameter can stay where the ABI put it throughout
					// a leaf with no outgoing argument moves.
					g.argHomes[name] = vecBase + place.Reg
				}
			}
		case 0:
			if place.OnStack {
				g.stackParams[name] = place
			} else {
				g.argHomes[name] = place.Reg
			}
		case 1:
			layout := pc.layout
			regs, indirect := 1, layout.size > 16
			if !indirect {
				regs = layout.chunks()
			}
			rp := &recordParam{layout: layout, reg: place.Reg, regs: regs, indirect: indirect}
			if place.OnStack {
				rp.reg = -1
				g.stackParams[name] = place
			}
			if indirect && !recordParamTouched(fn, name) && g.usedCallee < calleeHigh-calleeLow+1 {
				// Read in place: the address parked in a callee-saved
				// register, the fields loaded through it (the checker's
				// region rule), no copy into the frame. Types drive it: a
				// parameter the body never writes, borrows, or addresses is
				// the caller's copy for the whole call.
				rp.inPlace, rp.park = true, calleeLow+g.usedCallee
				g.noteLoopHomes(rp.park)
				g.usedCallee++
				g.saveArea = 8 * (calleeHigh - calleeLow + 1)
			}
			g.recordParams[name] = rp
		case 2:
			sp := pc.sp
			sp.argBase, sp.argLen = place.Reg, place.Reg+1
			sp.baseReg, sp.lenReg = sp.argBase, sp.argLen
			if place.OnStack {
				// No register pair arrives: the pair is loaded into
				// callee-saved registers in the prologue.
				sp.argBase, sp.argLen = -1, -1
				g.stackParams[name] = place
			}
			if parkSpans || place.OnStack {
				// Two callee-saved registers, from the pool variables use.
				if g.usedCallee+2 > calleeHigh-calleeLow+1 {
					return nil, 0, 0, unsupported("the span parameters and locals exhaust the callee-saved registers")
				}
				sp.baseReg, sp.lenReg = calleeLow+g.usedCallee, calleeLow+g.usedCallee+1
				g.usedCallee += 2
				g.saveArea = 8 * (calleeHigh - calleeLow + 1)
			}
			g.spans[name] = sp
		}
	}
	if len(g.stackParams) > 0 {
		g.saveArea = 8 * (calleeHigh - calleeLow + 1)
	}
	if !g.hasCalls {
		// x0 (and x1) are left out: the result's registers, written at the
		// end, whatever the result's type.
		for r := nextReg; r < 8; r++ {
			if r <= 1 {
				continue
			}
			g.leafHomes = append(g.leafHomes, r)
		}
	} else {
		g.callerHomes = []int{16, 17}
		for r := nextReg; r < 8; r++ {
			if r <= 1 {
				continue
			}
			g.callerHomes = append(g.callerHomes, r)
		}
	}
	if !g.hasCalls {
		g.leafHomes = append(g.leafHomes, scratchHomes...)
	} else {
		g.callerHomes = append(g.callerHomes, scratchHomes...)
	}
	if fn.ReturnType != nil && fn.ReturnType.String() == "never" {
		// The function leaves by an exception return, never by ret.
		g.never = true
	}
	if fn.ReturnType != nil && !g.never {
		if fn.ReturnType.String() != "()" {
			if layout, isValue, err := g.valueLayoutOf(fn.ReturnType); isValue {
				if err != nil {
					return nil, 0, 0, err
				}
				if layout.isHFA() {
					return nil, 0, 0, unsupported("result of type %s (a homogeneous floating-point aggregate)", layout.name)
				}
				if layout.hasVec {
					return nil, 0, 0, unsupported("result of type %s (a record holding a vector)", layout.name)
				}
				g.resultRecord = layout
				g.resultIndirect = layout.size > 16
				g.resultAreaReg = 8
				if g.resultIndirect {
					g.returnSlot = returnSlotLocal(fn)
				}
				if g.resultIndirect && g.hasCalls {
					// A call clobbers x8: park the result area's address.
					if g.usedCallee+1 > calleeHigh-calleeLow+1 {
						return nil, 0, 0, unsupported("the parameters and locals exhaust the callee-saved registers")
					}
					g.resultAreaReg = calleeLow + g.usedCallee
					g.usedCallee++
				}
			} else {
				s, ok := scalarOf(fn.ReturnType)
				if !ok {
					return nil, 0, 0, unsupported("result of type %s", fn.ReturnType.String())
				}
				g.result = &s
			}
		}
	}
	// Scalar parameters occupy the first slots, in order.
	g.pushScope()
	for _, p := range fn.Parameters {
		if s, ok := scalarOf(p.Type); ok {
			if home, isHome := g.argHomes[p.Name.Value]; isHome && !g.hasCalls {
				g.declareAt(p.Name.Value, s, home)
			} else {
				g.declare(p.Name.Value, s)
			}
		}
		if rp, isRecord := g.recordParams[p.Name.Value]; isRecord {
			elem, length, isArray := rp.layout.arrayElem()
			switch {
			case isArray && rp.inPlace:
				rp.local = g.bindArrayParamRef(p.Name.Value, rp, elem, length)
			case isArray:
				// An array parameter is an array local whose storage the
				// prologue fills from the chunks or the caller's copy.
				arr := g.declareArray(p.Name.Value, elem, length)
				rp.local = &recordLocal{offset: arr.offset, layout: rp.layout}
			case rp.inPlace:
				rp.local = g.bindParamRef(p.Name.Value, rp)
			default:
				rp.local = g.declareRecord(p.Name.Value, rp.layout)
			}
		}
	}
	// The prologue has moved each incoming GPR argument to its parameter
	// home before the body runs. Reuse those argument registers for locals
	// just like the remaining caller-saved homes. Parameter homes are
	// assigned first so the entry moves cannot overwrite an unread input.
	if g.hasCalls {
		for r := 2; r < nextReg; r++ {
			g.callerHomes = append(g.callerHomes, r)
		}
	}
	g.head = g.newLabel("head")
	// Callee-saved registers reserved for the loop-invariant pass, saved
	// and restored with the variables' (the count the first lowering
	// wanted; the epilogue and the prologue read usedCallee after this).
	for k := 0; k < reserve && g.usedCallee < calleeHigh-calleeLow+1; k++ {
		g.licmReserve = append(g.licmReserve, calleeLow+g.usedCallee)
		g.usedCallee++
	}
	g.promotable = g.promotableFields(fn)
	body, err := g.lowerBody(fn.Body)
	if err != nil {
		return nil, 0, 0, err
	}
	// The frame: [x29, x30] when the body calls, then the slots, rounded to
	// 16 bytes; sp moves once at entry and once before ret.
	frame := g.frameSize()
	if frame > arm64MaxFrame {
		return nil, 0, 0, unsupported("a frame of %d bytes", frame)
	}
	if err := g.checkStackParamOffsets(fn, frame); err != nil {
		return nil, 0, 0, err
	}
	out := &asm.Function{Name: NativeSymbol(fn), Signature: fn, Line: fn.Token.Line, Arch: asm.ArchArm64, Fallback: true, Records: records, ADTs: adts, System: g.system, Tables: tableSizes(g.tables)}
	facts := editFacts(out)
	recordFrameObjects(out, g.frameObjects, g.slotMem(0).Offset)
	out.ResultSlot = g.returnSlotPlaced
	out.Globals = g.reachableGlobals()
	g.line = fn.Token.Line
	var prologue []asm.Item
	if frame > 0 {
		out.Frame = frame
		prologue = append(prologue, g.ins("sub", sp(), sp(), imm(frame)))
	}
	if g.hasCalls {
		if pairable(mem(g.outgoing)) {
			prologue = append(prologue, g.ins("stp", xr(29), xr(30), mem(g.outgoing)))
		} else {
			prologue = append(prologue, g.ins("str", xr(29), mem(g.outgoing)), g.ins("str", xr(30), mem(g.outgoing+8)))
		}
	}
	// Save the callee-saved registers the variables occupy, in pairs while
	// the offset fits stp's signed 7-bit scaled field (-512..504).
	for i := 0; i < g.usedCallee; i += 2 {
		offset := g.saveBase() + int64(8*i)
		if i+1 < g.usedCallee && pairable(mem(offset)) {
			prologue = append(prologue, g.ins("stp", xr(calleeLow+i), xr(calleeLow+i+1), mem(offset)))
		} else if i+1 < g.usedCallee {
			prologue = append(prologue, g.ins("str", xr(calleeLow+i), mem(offset)), g.ins("str", xr(calleeLow+i+1), mem(offset+8)))
		} else {
			prologue = append(prologue, g.ins("str", xr(calleeLow+i), mem(offset)))
		}
	}
	for i := 0; i < g.usedCalleeV; i += 2 {
		offset := g.saveBaseV() + int64(8*i)
		if i+1 < g.usedCalleeV && pairable(mem(offset)) {
			prologue = append(prologue, g.ins("stp", dr(vecCalleeLow+i), dr(vecCalleeLow+i+1), mem(offset)))
		} else if i+1 < g.usedCalleeV {
			prologue = append(prologue, g.ins("str", dr(vecCalleeLow+i), mem(offset)), g.ins("str", dr(vecCalleeLow+i+1), mem(offset+8)))
		} else {
			prologue = append(prologue, g.ins("str", dr(vecCalleeLow+i), mem(offset)))
		}
	}
	// Bind and store the parameters (narrow ones normalized: the caller's
	// upper bits are unspecified under AAPCS64); a span's pair stays bound.
	// Floating-point parameters take v0–v7 by their own count.
	regIndex := 0
	if g.resultIndirect && g.resultAreaReg != 8 {
		prologue = append(prologue, g.ins("mov", xr(g.resultAreaReg), xr(8)))
	}
	for _, p := range fn.Parameters {
		if place, onStack := g.stackParams[p.Name.Value]; onStack {
			// Beyond the register contract: the argument lies in the
			// caller's outgoing area, at place.Offset above the entry sp —
			// frame + place.Offset from the moved sp.
			out.Bindings = append(out.Bindings, asm.Binding{Param: p.Name.Value, OnStack: true, Stack: place.Offset, Line: fn.Token.Line})
			at := frame + place.Offset
			if rp, isRecord := g.recordParams[p.Name.Value]; isRecord {
				switch {
				case rp.inPlace:
					prologue = append(prologue, g.ins("ldr", xr(rp.park), mem(at)))
				case rp.indirect:
					prologue = append(prologue, g.ins("ldr", xr(scratchLow), mem(at)))
					prologue = append(prologue, g.copyIn(rp.local, scratchLow)...)
				default:
					for i := 0; i < rp.regs; i++ {
						prologue = append(prologue, g.ins("ldr", xr(scratchLow), mem(at+int64(8*i))), g.ins("str", xr(scratchLow), g.slotMem(rp.local.offset+int64(8*i))))
					}
				}
				continue
			}
			if sp, isSpan := g.spans[p.Name.Value]; isSpan {
				prologue = append(prologue, g.ins("ldr", xr(sp.baseReg), mem(at)), g.ins("ldr", wr(sp.lenReg), mem(at+8)))
				continue
			}
			if s, ok := scalarOf(p.Type); ok && (s.isVec || s.isFloat) {
				// A vector or float past v0–v7: loaded whole from the
				// outgoing area into a scratch vector register, then
				// homed like one that arrived in a register.
				if s.isVec {
					prologue = append(prologue, g.ins("ldr", qreg(vecScratchLow), mem(at)))
				} else {
					prologue = append(prologue, g.ins("ldr", vr(vecScratchLow, s), mem(at)))
				}
				prologue = append(prologue, g.storeVar(p.Name.Value, vecBase+vecScratchLow))
				continue
			}
			s, _ := scalarOf(p.Type)
			load := "ldr"
			switch {
			case s.isBool || s.bits == 32:
			case s.bits == 8:
				load = "ldrb"
			case s.bits == 16:
				load = "ldrh"
			}
			prologue = append(prologue, g.ins(load, reg(scratchLow, s), mem(at)))
			prologue = append(prologue, g.normalizeInto(scratchLow, s)...)
			prologue = append(prologue, g.storeVar(p.Name.Value, scratchLow))
			continue
		}
		if rp, isRecord := g.recordParams[p.Name.Value]; isRecord {
			binding := asm.Binding{Register: xr(rp.reg), Param: p.Name.Value, Line: fn.Token.Line}
			if rp.regs == 2 {
				second := xr(rp.reg + 1)
				binding.Length = &second
			}
			out.Bindings = append(out.Bindings, binding)
			if rp.inPlace {
				// The caller's copy stays where it is: its address parks in
				// a callee-saved register (the region fact follows the mov).
				prologue = append(prologue, g.ins("mov", xr(rp.park), xr(rp.reg)))
			} else if rp.indirect {
				// The caller's copy, addressed by the register: copy it into
				// the frame (the body may write its own copy).
				prologue = append(prologue, g.copyIn(rp.local, rp.reg)...)
			} else {
				for i := 0; i < rp.regs; i++ {
					prologue = append(prologue, g.ins("str", xr(rp.reg+i), g.slotMem(rp.local.offset+int64(8*i))))
				}
			}
			regIndex += rp.regs
			continue
		}
		if sp, isSpan := g.spans[p.Name.Value]; isSpan {
			length := wr(sp.argLen)
			out.Bindings = append(out.Bindings, asm.Binding{Register: xr(sp.argBase), Length: &length, Param: p.Name.Value, Line: fn.Token.Line})
			if sp.baseReg != sp.argBase {
				// Park the pair in its callee-saved registers (saved above).
				prologue = append(prologue, g.ins("mov", xr(sp.baseReg), xr(sp.argBase)), g.ins("mov", wr(sp.lenReg), wr(sp.argLen)))
			}
			regIndex += 2
			continue
		}
		s, _ := scalarOf(p.Type)
		if s.isFloat || s.isVec {
			i := g.vecArgs[p.Name.Value]
			out.Bindings = append(out.Bindings, asm.Binding{Register: vr(i, s), Param: p.Name.Value, Line: fn.Token.Line})
			if g.regs[p.Name.Value] != vecBase+i {
				prologue = append(prologue, g.storeVar(p.Name.Value, vecBase+i))
			}
			continue
		}
		i := regIndex
		regIndex++
		bound := wr(i)
		if s.wide() {
			bound = xr(i)
		}
		out.Bindings = append(out.Bindings, asm.Binding{Register: bound, Param: p.Name.Value, Line: fn.Token.Line})
		prologue = append(prologue, g.normalizeInto(i, s)...)
		if v, inReg := g.regs[p.Name.Value]; !inReg || v != i {
			prologue = append(prologue, g.storeVar(p.Name.Value, i))
		}
	}
	// The loop header a tail self-call re-enters: after the parameters are
	// in their slots.
	prologue = append(prologue, asm.Label{Name: g.head, Line: fn.Token.Line})
	// Adjacent element loads of one span pair up (nativegen/pair_loads.go).
	body = pairLoads(body)
	// The vector loads of a block read off one element address
	// (nativegen/vector_blocks.go).
	if vblocks {
		body, facts.fusedVectorBlocks = blockVectorLoads(body)
	}
	// Loop-invariant code motion (nativegen/licm.go): the registers a rename
	// may take are those neither the prologue nor the body names.
	hoistWanted := 0
	if hoist {
		named := registersNamed(append(append([]asm.Item(nil), prologue...), body...))
		var hoistedInto []int
		var moved int
		body, hoistedInto, moved, hoistWanted = hoistInvariants(body, named, g.loopHomes, g.licmReserve, g.globals, g.trap)
		facts.hoistedLoops = moved
		for _, r := range hoistedInto {
			if r >= 16 && r-16 >= g.ipScratch {
				g.ipScratch = r - 16 + 1 // x16/x17 taken: declared as clobbers below
			}
		}
	}
	// Bottom-tested loops (nativegen/rotate.go), after the invariant pass,
	// whose loop finder reads the top-tested shape.
	if rotate {
		body, g.bottomTested = rotateLoops(body)
	}
	out.Items = pruneUnreachableItems(append(prologue, body...))
	// Clobbers: the scratch registers, the argument registers a call
	// writes beyond the bound parameters, and the link register.
	for r := scratchLow; r <= scratchHigh; r++ {
		out.Clobbers = append(out.Clobbers, xr(r))
	}
	for i := 0; i < g.ipScratch; i++ {
		out.Clobbers = append(out.Clobbers, xr(16+i)) // overflow scratch (overflowScratch)
	}
	for i := 0; i < g.usedCallee; i++ {
		out.Clobbers = append(out.Clobbers, xr(calleeLow+i))
	}
	if g.usedFloat {
		for r := vecScratchLow; r <= vecScratchHigh; r++ {
			out.Clobbers = append(out.Clobbers, dr(r))
		}
		for i := 0; i < g.usedCalleeV; i++ {
			out.Clobbers = append(out.Clobbers, dr(vecCalleeLow+i))
		}
		if g.hasCalls {
			for r := len(g.vecArgs); r <= 7; r++ {
				if !(g.result != nil && g.result.isFloat && r == 0) {
					out.Clobbers = append(out.Clobbers, dr(r))
				}
			}
		} else {
			// A leaf's argument-register vector homes (leafVectorPool).
			for r := 1; r <= 7; r++ {
				if g.homesUsedV[vecBase+r] {
					out.Clobbers = append(out.Clobbers, dr(r))
				}
			}
		}
	}
	if g.hasCalls {
		// x0 is the result's register where the result is an integer; a
		// function with a float or a vector result returns in v0, and a
		// call in it writes x0 as an argument like any other: left out
		// of the clobbers, `movz w0, #16` before `bl` was a write to an
		// undeclared register and the lane's own check refused the body.
		integerResult := g.result != nil && !g.result.isFloat && !g.result.isVec
		for r := regIndex; r <= 7; r++ {
			if !(integerResult && r == 0) {
				out.Clobbers = append(out.Clobbers, xr(r))
			}
		}
		out.Clobbers = append(out.Clobbers, xr(29), xr(30)) // saved by the prologue's stp, restored by ldp
		for _, r := range []int{16, 17} {
			if g.homesUsed[r] {
				out.Clobbers = append(out.Clobbers, xr(r))
			}
		}
	} else {
		// A leaf writes the argument registers that are homes (a parameter
		// assigned, a local placed there).
		integerResult := g.result != nil && !g.result.isFloat && !g.result.isVec
		for r := 0; r <= 7; r++ {
			if g.homesUsed[r] && !(integerResult && r == 0) {
				out.Clobbers = append(out.Clobbers, xr(r))
			}
		}
	}
	if g.usedX8 {
		out.Clobbers = append(out.Clobbers, xr(8))
	}
	// Every placeable record and union of the program, for the checker's
	// composite binding rules and the verifier's leaf model (nested types
	// included) — also under each signature type's own spelling, which is
	// what the checker and verifier look up (an instantiation is spelled
	// Option[u32] in the signature and Option_u32 in the table).
	out.Composites = Composites(records, adts)
	out.Constants = constants
	out.StackArgs, out.PackedStackArgs = g.stackArgs, g.packedStack
	out.OutgoingArgs = g.outgoing
	facts.siblingJumps = len(g.tailExits) != 0
	facts.pressured = g.pressure
	spell := func(expr ast.Expression) {
		if expr == nil {
			return
		}
		if name, isRecord := g.recordTypeName(expr); isRecord {
			if comp, placed := out.Composites[name]; placed {
				out.Composites[expr.String()] = comp
			}
		}
		if layout, isArray := g.arrayLayoutOf(expr); isArray {
			// An owned array of scalars as a value: its one-field composite
			// under the type's spelling.
			out.Composites[expr.String()] = layout.composite()
		}
		if index, isIndex := expr.(*ast.IndexExpression); isIndex && !index.Dot {
			if marker, isMarker := index.Index.(*ast.Identifier); isMarker && (marker.Value == "" || marker.Value == "*") {
				if name, isRecord := g.recordTypeName(index.Left); isRecord {
					if comp, placed := out.Composites[name]; placed {
						out.Composites[index.Left.String()] = comp
					}
				}
			}
		}
	}
	for _, p := range fn.Parameters {
		spell(p.Type)
	}
	spell(fn.ReturnType)
	// The result types of the program's functions too: the verifier
	// summarizes a call returning a record or a sum type from the callee's
	// aggregate value packed by this table (asm/verify.go summarizeCall).
	for _, callee := range g.functions {
		if callee != nil {
			spell(callee.ReturnType)
			for _, p := range callee.Parameters {
				if p != nil {
					spell(p.Type)
				}
			}
		}
	}
	facts.elidedGuards = g.elided
	facts.elidedBounds = g.elidedBounds
	out.ElidedGuards = g.elided
	out.ElidedBounds = g.elidedBounds
	out.BoundsElisionsAccounted = true
	if g.reduced > 0 {
		facts.reducedOps = g.reduced
	}
	if g.fusedMultiplies > 0 {
		facts.fusedMultiplies = g.fusedMultiplies
	}
	if g.valueSelects > 0 {
		facts.valueSelects = g.valueSelects
	}
	if g.vecHomes > 0 {
		facts.vectorHomes = g.vecHomes
	}
	if g.leafVecHomes > 0 {
		facts.leafVectorHomes = g.leafVecHomes
	}
	if g.rotated > 0 {
		facts.rotatedOps = g.rotated
	}
	if g.scalarCounts > 0 {
		facts.scalarCounts = g.scalarCounts
	}
	if g.reused > 0 {
		facts.reusedCompares = g.reused
	}
	if g.bottomTested > 0 {
		facts.rotatedLoops = g.bottomTested
	}
	if g.arrayHomesCount > 0 {
		facts.loopArrayHomes = g.arrayHomesCount
	}
	if g.resultHomesCount > 0 {
		facts.loopResultHomes = g.resultHomesCount
	}
	return out, g.peakScratch, hoistWanted, nil
}

// pruneUnreachableItems drops basic-block items that no control path from
// entry can reach (for example the dead `done:` label and epilogue after an
// unconditional `while true` loop or unconditional tail jump). Every branch
// target label inside items is preserved, and normal functions with no dead
// blocks are returned unchanged.
func pruneUnreachableItems(items []asm.Item) []asm.Item {
	if len(items) == 0 {
		return items
	}
	labelIndex := make(map[string]int)
	for i, item := range items {
		if lbl, ok := item.(asm.Label); ok {
			labelIndex[lbl.Name] = i
		}
	}
	reachable := make([]bool, len(items))
	queue := []int{0}
	reachable[0] = true
	enqueue := func(idx int) {
		if idx >= 0 && idx < len(items) && !reachable[idx] {
			reachable[idx] = true
			queue = append(queue, idx)
		}
	}
	for head := 0; head < len(queue); head++ {
		i := queue[head]
		switch it := items[i].(type) {
		case asm.Label:
			enqueue(i + 1)
		case asm.Instruction:
			for _, op := range it.Operands {
				if sym, ok := op.(asm.Symbol); ok {
					if target, isLabel := labelIndex[sym.Name]; isLabel {
						enqueue(target)
					}
				}
			}
			switch it.Mnemonic {
			case "b", "ret", "brk", "eret", "j", "ebreak":
				// Unconditional terminators do not fall through.
			default:
				enqueue(i + 1)
			}
		default:
			enqueue(i + 1)
		}
	}
	allReachable := true
	for _, r := range reachable {
		if !r {
			allReachable = false
			break
		}
	}
	if allReachable {
		return items
	}
	pruned := make([]asm.Item, 0, len(items))
	for i, item := range items {
		if reachable[i] {
			pruned = append(pruned, item)
		}
	}
	return pruned
}

// copyIn copies a record from the memory a register addresses into a
// record local: whole words, then a 4/2/1-byte tail, through x9.
func (g *generator) copyIn(dst *recordLocal, base int) []asm.Item {
	var items []asm.Item
	size := dst.layout.size
	off := int64(0)
	if !g.rvLane {
		// Pairs first (§9 "Pair copies"): x9 and x10 are free in the prologue.
		for ; off+16 <= size && pairable(asm.Memory{Base: xr(base), Offset: off}) && pairable(g.slotMem(dst.offset+off)); off += 16 {
			items = append(items, g.ins("ldp", xr(scratchLow), xr(scratchLow+1), asm.Memory{Base: xr(base), Offset: off}), g.ins("stp", xr(scratchLow), xr(scratchLow+1), g.slotMem(dst.offset+off)))
		}
	}
	for ; off+8 <= size; off += 8 {
		items = append(items, g.ins("ldr", xr(scratchLow), asm.Memory{Base: xr(base), Offset: off}), g.ins("str", xr(scratchLow), g.slotMem(dst.offset+off)))
	}
	for _, piece := range []struct {
		bytes       int64
		load, store string
	}{{4, "ldr", "str"}, {2, "ldrh", "strh"}, {1, "ldrb", "strb"}} {
		if off+piece.bytes <= size {
			items = append(items, g.ins(piece.load, wr(scratchLow), asm.Memory{Base: xr(base), Offset: off}), g.ins(piece.store, wr(scratchLow), g.slotMem(dst.offset+off)))
			off += piece.bytes
		}
	}
	return items
}

// copyOut copies a record local into the memory a register addresses (the
// caller's result area), the same way.
func (g *generator) copyOut(base int, src *recordLocal) error {
	if err := inlineBound("a result", src.layout.size, 1); err != nil {
		return err
	}
	tmp, err := g.alloc(scalars["u64"])
	if err != nil {
		return err
	}
	size := src.layout.size
	unit := copyUnit(g.alignmentOf(src.loc()))
	off := int64(0)
	if unit == 8 && size >= 16 && !g.rvLane {
		// Pairs into the result area (§9 "Pair copies").
		second, err := g.alloc(scalars["u64"])
		if err != nil {
			return err
		}
		for ; size-off >= 16 && pairable(g.memOf(src.loc().plus(off))) && pairable(asm.Memory{Base: xr(base), Offset: off}); off += 16 {
			g.emit("ldp", xr(tmp), xr(second), g.memOf(src.loc().plus(off)))
			g.emit("stp", xr(tmp), xr(second), asm.Memory{Base: xr(base), Offset: off})
		}
		g.release(second)
	}
	for bytes := unit; bytes >= 1; bytes /= 2 {
		for off+bytes <= size {
			load, store := accessPair(bytes)
			r := wr(tmp)
			if bytes == 8 {
				r = xr(tmp)
			}
			g.emit(load, r, g.memOf(src.loc().plus(off)))
			g.emit(store, r, asm.Memory{Base: xr(base), Offset: off})
			off += bytes
		}
	}
	g.release(tmp)
	return nil
}

// tempRecord declares an anonymous record local (a literal or call result
// in value position, a copy handed to a callee).
func (g *generator) tempRecord(layout *recordLayout) *recordLocal {
	g.temps++
	return g.declareRecord(fmt.Sprintf("$rec%d", g.temps), layout)
}

// recordValue lowers a record-typed expression to a record local: a
// named local or parameter, a typed literal (into a fresh temp), or a call
// returning a record.
func (g *generator) recordValue(expr ast.Expression) (*recordLocal, error) {
	return g.recordValueAs(expr, nil)
}

// recordValueAs is recordValue with the expected type (a variant literal
// without a written type takes it).
func (g *generator) recordValueAs(expr ast.Expression, expected *recordLayout) (*recordLocal, error) {
	switch e := expr.(type) {
	case *ast.VariantExpression:
		name, err := g.variantTypeName(e, expected)
		if err != nil {
			return nil, err
		}
		layout, err := g.layoutOf(name)
		if err != nil {
			return nil, err
		}
		return g.buildVariant(layout, e)
	case *ast.MatchExpression:
		// A record-valued match: every arm lands in one temp.
		layout := expected
		if layout == nil {
			var err error
			if layout, err = g.recordLayoutOfExpr(e.Arms[0].Body); err != nil {
				return nil, err
			}
		}
		out := g.tempRecord(layout)
		err := g.lowerMatch(e, func(body ast.Expression) error {
			src, err := g.recordValueAs(body, layout)
			if err != nil {
				return err
			}
			if src.layout != layout {
				return unsupported("a %s arm where %s is expected", src.layout.name, layout.name)
			}
			err = g.copyBytes(out.loc(), src.loc(), layout.size)
			g.releaseTemps(src.temps)
			return err
		})
		if err != nil {
			return nil, err
		}
		return out, nil
	case *ast.Identifier, *ast.IndexExpression:
		p, err := g.placeOf(e)
		if err != nil {
			return nil, err
		}
		if p.rec == nil {
			if p.arr != nil {
				if rec, isValue := g.arrayAsRecord(p.arr); isValue {
					return rec, nil
				}
			}
			return nil, unsupported("%s is not a record", expr.String())
		}
		return p.rec, nil
	case *ast.ArrayLiteral:
		return g.arrayLiteralValue(e, expected)
	case *ast.RecordLiteral:
		if e.TypeName == nil {
			return nil, unsupported("an untyped record literal")
		}
		layout, err := g.layoutOf(e.TypeName.Value)
		if err != nil {
			return nil, err
		}
		return g.fillRecord(layout, e, "")
	case *ast.InvocationExpression:
		return g.callRecord(e)
	case *ast.BlockExpression:
		// An expanded aggregate helper (nativegen/inline.go): its
		// statements, then its tail as the value. A record local the tail
		// names keeps its storage past the scope (popScope frees no
		// record's slots).
		if e.Block == nil || len(e.Block.Statements) == 0 {
			return nil, unsupported("an empty block in record position")
		}
		stmts := e.Block.Statements
		tail, isExpr := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !isExpr || tail.Discard {
			return nil, unsupported("a block whose last statement is not its record value")
		}
		g.pushScope()
		if err := g.lowerStatementsBefore(stmts[:len(stmts)-1], tail); err != nil {
			g.popScope()
			return nil, err
		}
		rec, err := g.recordValueAs(tail.Expression, expected)
		g.popScope()
		return rec, err
	}
	return nil, unsupported("a record value %s", expr.String())
}

// arrayLiteralValue builds an array literal (`[8]u32{…}`, or an untyped
// one where an array value is expected) in fresh frame storage, one
// element at a time, and yields it as the array's record view.
func (g *generator) arrayLiteralValue(e *ast.ArrayLiteral, expected *recordLayout) (*recordLocal, error) {
	layout := expected
	if e.Type != nil {
		typed, isArray := g.arrayLayoutOf(e.Type)
		if !isArray {
			return nil, unsupported("an array literal of type %s as a value", e.Type.String())
		}
		layout = typed
	}
	if layout == nil {
		return nil, unsupported("an untyped array literal as a value")
	}
	elem, length, isArray := layout.arrayElem()
	if !isArray {
		return nil, unsupported("an array literal where %s is expected", layout.name)
	}
	if int64(len(e.Elements)) != length {
		return nil, unsupported("an array literal of %d elements for %s", len(e.Elements), layout.name)
	}
	if elem.isFloat {
		g.usedFloat = true
	}
	arr := g.allocArray(elem, length)
	if err := g.storeArrayLiteral(arr, e); err != nil {
		return nil, err
	}
	rec, _ := g.arrayAsRecord(arr)
	return rec, nil
}

// buildVariant constructs `.Variant(payload)` in a fresh temp: the tag as a
// 32-bit store, the payload at its field.
func (g *generator) buildVariant(layout *recordLayout, e *ast.VariantExpression) (*recordLocal, error) {
	if !layout.isADT() {
		return nil, unsupported("the variant %s of the record %s", e.Variant.Value, layout.name)
	}
	info, known := layout.variants[e.Variant.Value]
	if !known {
		return nil, unsupported("the variant %s of %s", e.Variant.Value, layout.name)
	}
	if (e.Payload == nil) != (info.payload == "") {
		return nil, unsupported("the variant %s.%s with the wrong payload shape", layout.name, e.Variant.Value)
	}
	// The payload evaluates first (it may call), then the temp is filled.
	var payloadReg = -1
	var payloadSrc *recordLocal
	var field recordField
	if e.Payload != nil {
		field = layout.fields[info.payload]
		switch field.kind {
		case fieldScalar:
			typ := field.typ
			r, err := g.expr(e.Payload, &typ)
			if err != nil {
				return nil, err
			}
			payloadReg = r
		case fieldRecord:
			src, err := g.recordValueAs(e.Payload, field.layout)
			if err != nil {
				return nil, err
			}
			if src.layout != field.layout {
				return nil, unsupported("a %s payload where %s is expected", src.layout.name, field.layout.name)
			}
			payloadSrc = src
		default:
			return nil, unsupported("an array payload for %s.%s", layout.name, e.Variant.Value)
		}
	}
	rec := g.tempRecord(layout)
	// Every byte defined: inactive payloads and padding are zero (the C
	// backend leaves them unspecified; zero is one value both realizations'
	// readers never observe, and it lets the verifier compare whole chunks).
	zero, err := g.alloc(scalars["u64"])
	if err != nil {
		return nil, err
	}
	g.emit("mov", xr(zero), imm(0))
	for w := int64(0); w < (layout.size+7)/8; w++ {
		g.emit("str", xr(zero), g.slotMem(rec.offset+8*w))
	}
	g.release(zero)
	tag, err := g.alloc(scalars["u32"])
	if err != nil {
		return nil, err
	}
	g.constant(tag, uint64(info.tag), scalars["u32"])
	g.emit("str", wr(tag), g.slotMem(rec.offset))
	g.release(tag)
	switch {
	case payloadReg >= 0:
		if err := g.fieldStore(&scalarPlace{offset: rec.offset + field.offset, typ: field.typ}, payloadReg); err != nil {
			return nil, err
		}
		g.release(payloadReg)
	case payloadSrc != nil:
		if err := g.copyBytes(slotLoc(rec.offset+field.offset), payloadSrc.loc(), field.size); err != nil {
			return nil, err
		}
		g.releaseTemps(payloadSrc.temps)
	}
	return rec, nil
}

// lowerMatch lowers a general match: over a tagged union (the tag loaded
// once and compared per arm, a payload binding declared as a local from the
// payload field — a record payload copied, as the C backend binds a copy),
// or over a scalar with literal patterns. arm lowers one arm's body in the
// caller's position (statement, value, or result). A wildcard or bare
// binding ends the chain; without one, falling off every arm reaches the
// trap block (the checker proved exhaustiveness, so it never runs).
// underArmFacts lowers one arm's body with the length equalities its
// condition proves in force (equalLens), restoring the enclosing ones after.
func (g *generator) underArmFacts(match *ast.MatchExpression, matchArm *ast.MatchArm, arm func(body ast.Expression) error) error {
	saved := g.equalLens
	g.equalLens = armFacts(match, matchArm, saved)
	err := arm(matchArm.Body)
	g.equalLens = saved
	return err
}

// underCondition lowers a conditional's true path with the length
// equalities its condition proves in force (equalLens), restoring the
// enclosing ones after.
func (g *generator) underCondition(cond ast.Expression, whenTrue func() error) error {
	saved := g.equalLens
	g.equalLens = lengthFactsOf(cond, saved)
	err := whenTrue()
	g.equalLens = saved
	return err
}

func (g *generator) lowerMatch(match *ast.MatchExpression, arm func(body ast.Expression) error) error {
	end := g.newLabel("match_end")
	if layout, err := g.recordLayoutOfExpr(match.Scrutinee); err == nil {
		if !layout.isADT() {
			return unsupported("a match over the record %s", layout.name)
		}
		rec, err := g.recordValueAs(match.Scrutinee, layout)
		if err != nil {
			return err
		}
		tag, err := g.alloc(scalars["u32"])
		if err != nil {
			return err
		}
		g.emit("ldr", wr(tag), g.memOf(rec.loc()))
		closed := false
		for _, matchArm := range match.Arms {
			next := g.newLabel("arm")
			g.pushScope()
			if isWildcard(matchArm.Pattern) {
				closed = true
			}
			switch pattern := matchArm.Pattern.(type) {
			case *ast.VariantPattern:
				info, known := layout.variants[pattern.Variant.Value]
				if !known {
					g.popScope()
					return unsupported("the variant %s of %s in a pattern", pattern.Variant.Value, layout.name)
				}
				g.emit("cmp", wr(tag), imm(info.tag))
				g.branch("ne", next)
				if binding, isBinding := pattern.Payload.(*ast.BindingPattern); isBinding && binding.Name != nil && !isWildcard(pattern.Payload) {
					if info.payload == "" {
						g.popScope()
						return unsupported("a binding on the bare variant %s", pattern.Variant.Value)
					}
					if err := g.bindPayload(binding.Name.Value, rec, layout.fields[info.payload]); err != nil {
						g.popScope()
						return err
					}
				} else if pattern.Payload != nil && !isWildcard(pattern.Payload) {
					g.popScope()
					return unsupported("the payload pattern %s", pattern.Payload.String())
				}
			case *ast.WildcardPattern:
			case *ast.BindingPattern:
				if !closed {
					if err := g.bindWhole(pattern.Name.Value, rec); err != nil {
						g.popScope()
						return err
					}
					closed = true
				}
			default:
				g.popScope()
				return unsupported("the pattern %s over %s", matchArm.Pattern.String(), layout.name)
			}
			err := g.underArmFacts(match, matchArm, arm)
			g.popScope()
			if err != nil {
				return err
			}
			g.emit("b", asm.Symbol{Name: end})
			if closed {
				break
			}
			g.label(next)
		}
		if !closed {
			g.usedTrap = true
			g.emit("b", asm.Symbol{Name: g.trap})
		}
		if g.reachesJoin(end) {
			g.label(end)
		}
		g.release(tag)
		g.releaseTemps(rec.temps)
		return nil
	}
	// A scalar scrutinee with literal patterns: a variable in a register
	// is compared where it lives, anything else evaluated into a scratch.
	typ, err := g.typeOf(match.Scrutinee, nil)
	if err != nil {
		return err
	}
	value, fixed := -1, false
	if ident, isIdent := match.Scrutinee.(*ast.Identifier); isIdent && !typ.isFloat {
		if v, inReg := g.regs[ident.Value]; inReg && v >= 0 && v < vecBase {
			if t, ok := g.types[ident.Value]; ok && !t.isFloat && !t.isVec && t.wide() == typ.wide() {
				value, fixed = v, true
			}
		}
	}
	if !fixed {
		value, err = g.expr(match.Scrutinee, &typ)
		if err != nil {
			return err
		}
	}
	closed := false
	for _, matchArm := range match.Arms {
		next := g.newLabel("arm")
		switch pattern := matchArm.Pattern.(type) {
		case *ast.LiteralPattern:
			// A small literal is the compare's immediate; anything else
			// is materialized.
			if op, isImm := g.simpleOperand(pattern.Value, typ, true); isImm && !typ.isFloat {
				g.emit("cmp", reg(value, typ), op)
			} else {
				lit, err := g.expr(pattern.Value, &typ)
				if err != nil {
					return err
				}
				g.emit("cmp", reg(value, typ), reg(lit, typ))
				g.release(lit)
			}
			g.branch("ne", next)
		default:
			if !isWildcard(matchArm.Pattern) {
				return unsupported("the pattern %s over %s", matchArm.Pattern.String(), typ.name)
			}
			closed = true
		}
		g.pushScope()
		err := g.underArmFacts(match, matchArm, arm)
		g.popScope()
		if err != nil {
			return err
		}
		g.emit("b", asm.Symbol{Name: end})
		if closed {
			break
		}
		g.label(next)
	}
	if !closed {
		g.usedTrap = true
		g.emit("b", asm.Symbol{Name: g.trap})
	}
	if g.reachesJoin(end) {
		g.label(end)
	}
	if !fixed {
		g.release(value)
	}
	return nil
}

// isWildcard reports a pattern that matches anything without binding: `_`
// (spelled as a wildcard, or as a binding named "_").
func isWildcard(pattern ast.Pattern) bool {
	switch p := pattern.(type) {
	case *ast.WildcardPattern:
		return true
	case *ast.BindingPattern:
		return p.Name != nil && p.Name.Value == "_"
	}
	return false
}

// bindPayload declares a match arm's payload binding: a scalar loaded into
// a variable, a record copied into a fresh local.
func (g *generator) bindPayload(name string, rec *recordLocal, field recordField) error {
	switch field.kind {
	case fieldScalar:
		at := rec.loc().plus(field.offset)
		r, err := g.fieldLoad(&scalarPlace{offset: at.offset, typ: field.typ, inReg: at.inReg, reg: at.reg})
		if err != nil {
			return err
		}
		g.declare(name, field.typ)
		g.put(g.storeVar(name, r))
		g.release(r)
		return nil
	case fieldRecord:
		local := g.declareRecord(name, field.layout)
		return g.copyBytes(local.loc(), rec.loc().plus(field.offset), field.size)
	}
	return unsupported("a binding of an array payload")
}

// bindWhole binds a match arm's name to a copy of the whole value.
func (g *generator) bindWhole(name string, rec *recordLocal) error {
	local := g.declareRecord(name, rec.layout)
	return g.copyRecord(local, rec)
}

// fillRecord evaluates a literal's fields (in layout order, before the
// record is bound) into a new record local named name (a temp when empty).
func (g *generator) fillRecord(layout *recordLayout, literal *ast.RecordLiteral, name string) (*recordLocal, error) {
	if len(literal.Fields) != len(layout.order) {
		return nil, unsupported("a partial %s literal", layout.name)
	}
	// Phase one, before the name is bound: scalar values into registers,
	// record and array sources resolved to their places or literals.
	type pending struct {
		reg      int
		src      *recordLocal
		arraySrc *arrayLocal
		elements *ast.ArrayLiteral
	}
	var values []pending
	for _, fieldName := range layout.order {
		expr, given := literal.Fields[fieldName]
		if !given {
			return nil, unsupported("a %s literal without the field %s", layout.name, fieldName)
		}
		field := layout.fields[fieldName]
		switch field.kind {
		case fieldScalar:
			typ := field.typ
			r, err := g.expr(expr, &typ)
			if err != nil {
				return nil, err
			}
			values = append(values, pending{reg: r})
		case fieldRecord:
			src, err := g.recordValueAs(expr, field.layout)
			if err != nil {
				return nil, err
			}
			if src.layout != field.layout {
				return nil, unsupported("a %s where the field %s is a %s", src.layout.name, fieldName, field.layout.name)
			}
			values = append(values, pending{src: src})
		default:
			switch value := expr.(type) {
			case *ast.ArrayLiteral:
				if int64(len(value.Elements)) != field.length {
					return nil, unsupported("an array literal of %d elements for the field %s ([%d]%s)", len(value.Elements), fieldName, field.length, field.typ.name)
				}
				values = append(values, pending{elements: value})
			default:
				p, err := g.placeOf(expr)
				if err != nil {
					return nil, err
				}
				if p.arr == nil || p.arr.elem != field.typ || p.arr.elemLayout != field.layout || p.arr.length != field.length {
					return nil, unsupported("the array field %s initialized from %s", fieldName, expr.String())
				}
				values = append(values, pending{arraySrc: p.arr})
			}
		}
	}
	var rec *recordLocal
	if name == "" {
		rec = g.tempRecord(layout)
	} else {
		rec = g.declareRecord(name, layout)
	}
	for i, fieldName := range layout.order {
		field := layout.fields[fieldName]
		at := rec.offset + field.offset
		switch {
		case field.kind == fieldScalar:
			if err := g.fieldStore(&scalarPlace{offset: at, typ: field.typ}, values[i].reg); err != nil {
				return nil, err
			}
			g.release(values[i].reg)
		case values[i].src != nil:
			if err := g.copyBytes(slotLoc(at), values[i].src.loc(), field.size); err != nil {
				return nil, err
			}
			g.releaseTemps(values[i].src.temps)
		case values[i].arraySrc != nil:
			if err := g.copyBytes(slotLoc(at), values[i].arraySrc.loc(), field.size); err != nil {
				return nil, err
			}
			g.releaseTemps(values[i].arraySrc.temps)
		default:
			if field.layout != nil {
				// An array of records: each element copied in.
				for j, element := range values[i].elements.Elements {
					src, err := g.recordValueAs(element, field.layout)
					if err != nil {
						return nil, err
					}
					if src.layout != field.layout {
						return nil, unsupported("a %s element in the field %s", src.layout.name, fieldName)
					}
					if err := g.copyBytes(slotLoc(at+int64(j)*field.layout.size), src.loc(), field.layout.size); err != nil {
						return nil, err
					}
					g.releaseTemps(src.temps)
				}
				continue
			}
			elemSize := int64(field.typ.bits / 8)
			for j, element := range values[i].elements.Elements {
				typ := field.typ
				r, err := g.expr(element, &typ)
				if err != nil {
					return nil, err
				}
				g.emit(storeOf(typ), reg(r, typ), g.slotMem(at+int64(j)*elemSize))
				g.release(r)
			}
		}
	}
	return rec, nil
}

// callRecord lowers a call returning a record into a fresh temp: up to 16
// bytes arrive as chunks in x0/x1, larger ones are written by the callee
// into the temp through x8.
func (g *generator) callRecord(e *ast.InvocationExpression) (*recordLocal, error) {
	ident, isIdent := e.Function.(*ast.Identifier)
	if !isIdent {
		return nil, unsupported("a call through a value")
	}
	callee, known := g.functions[ident.Value]
	if !known || callee.ReturnType == nil {
		return nil, unsupported("a call to %s", ident.Value)
	}
	layout, isValue, err := g.valueLayoutOf(callee.ReturnType)
	if !isValue {
		return nil, unsupported("a call to %s in record position", ident.Value)
	}
	if err != nil {
		return nil, err
	}
	if layout.isHFA() {
		return nil, unsupported("a call to %s returning a homogeneous floating-point aggregate", ident.Value)
	}
	if layout.hasVec {
		return nil, unsupported("a call to %s returning a record holding a vector", ident.Value)
	}
	dst := g.tempRecord(layout)
	if _, err := g.callWith(e, dst, false); err != nil {
		return nil, err
	}
	return dst, nil
}

// resultRecordExpr places a record-typed result: chunks in x0/x1, or a
// copy into the caller's result area.
func (g *generator) resultRecordExpr(expr ast.Expression) error {
	switch e := expr.(type) {
	case *ast.MatchExpression:
		if !g.resultIndirect && g.valueOnly(e) {
			// The arms meet in one frame temporary and the result chunks
			// load into x0 (and x1) once, at the join — as a scalar result
			// does (resultInto): a chunk loaded inside an arm would forget
			// the parameters' span and record facts in the linear checker.
			var outs []int
			for i := 0; i < g.resultRecord.chunks(); i++ {
				out, err := g.alloc(scalars["u64"])
				if err != nil {
					return err
				}
				g.emit("mov", xr(out), xr(31)) // defined before the arms (see resultExpr)
				outs = append(outs, out)
			}
			if err := g.resultRecordInto(e, outs); err != nil {
				return err
			}
			for i, out := range outs {
				g.emit("mov", xr(i), xr(out))
				g.release(out)
			}
			return nil
		}
		if arm, isConstant := constantArm(e); isConstant && arm != nil {
			return g.resultRecordExpr(arm)
		}
		if _, _, isBool := boolConditional(e); !isBool {
			return g.lowerMatch(e, g.resultRecordExpr)
		}
		if whenTrue, whenFalse, ok := boolConditional(e); ok {
			elseLabel, end := g.newLabel("else"), g.newLabel("endif")
			if err := g.condition(e.Scrutinee, elseLabel); err != nil {
				return err
			}
			if err := g.underCondition(e.Scrutinee, func() error { return g.resultRecordExpr(whenTrue) }); err != nil {
				return err
			}
			g.emit("b", asm.Symbol{Name: end})
			g.label(elseLabel)
			if err := g.resultRecordExpr(whenFalse); err != nil {
				return err
			}
			g.label(end)
			return nil
		}
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) > 0 {
			g.pushScope()
			defer g.popScope()
			stmts := e.Block.Statements
			if err := g.lowerStatementsBefore(stmts[:len(stmts)-1], stmts[len(stmts)-1]); err != nil {
				return err
			}
			if es, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement); ok && !es.Discard {
				return g.resultRecordExpr(es.Expression)
			}
			return unsupported("a block whose last statement is not its record result")
		}
	}
	if ident, isIdent := expr.(*ast.Identifier); isIdent {
		if sa, isScalar := g.scalarArrays[ident.Value]; isScalar {
			return g.resultScalarArray(sa)
		}
	}
	rec, err := g.recordValueAs(expr, g.resultRecord)
	if err != nil {
		return err
	}
	if rec.layout != g.resultRecord {
		return unsupported("a %s result where %s is declared", rec.layout.name, g.resultRecord.name)
	}
	if g.resultIndirect {
		if rec.inReg && rec.reg == g.resultAreaReg && rec.offset == 0 {
			// The local built in the result area: nothing to copy.
			g.releaseTemps(rec.temps)
			return nil
		}
		err := g.copyOut(g.resultAreaReg, rec)
		g.releaseTemps(rec.temps)
		return err
	}
	if rec.inReg || g.slotMem(rec.offset).Offset%8 != 0 {
		aligned := g.tempRecord(g.resultRecord)
		if err := g.copyRecord(aligned, rec); err != nil {
			return err
		}
		g.releaseTemps(rec.temps)
		rec = aligned
	}
	for i := 0; i < g.resultRecord.chunks(); i++ {
		g.emit("ldr", xr(i), g.slotMem(rec.offset+int64(8*i)))
	}
	return nil
}

// resultScalarArray places a scalar-replaced array as the result: each
// element's hidden local stored at its offset — into the caller's result
// area when the result is indirect, else into a frame temporary whose
// chunks then load into x0 (and x1) as a record result's do.
func (g *generator) resultScalarArray(sa *scalarArray) error {
	bytes := int64(sa.elem.bits / 8)
	if bytes*sa.length != g.resultRecord.size {
		return unsupported("a scalar-replaced array of %d bytes as a %d-byte result", bytes*sa.length, g.resultRecord.size)
	}
	_, store := accessPair(bytes)
	if sa.elem.isFloat {
		store = "str"
	}
	var tmp *recordLocal
	if !g.resultIndirect {
		tmp = g.tempRecord(g.resultRecord)
	}
	for k := int64(0); k < sa.length; k++ {
		r, err := g.alloc(sa.elem)
		if err != nil {
			return err
		}
		g.put(g.loadVar(sa.names[k], r))
		if g.resultIndirect {
			g.emit(store, reg(r, sa.elem), asm.Memory{Base: xr(g.resultAreaReg), Offset: k * bytes})
		} else {
			g.emit(store, reg(r, sa.elem), g.memOf(tmp.loc().plus(k*bytes)))
		}
		g.release(r)
	}
	if g.resultIndirect {
		return nil
	}
	for i := 0; i < g.resultRecord.chunks(); i++ {
		g.emit("ldr", xr(i), g.slotMem(tmp.offset+int64(8*i)))
	}
	return nil
}

// resultRecordInto lowers a value-only record result into the scratch
// registers outs, one per chunk: a conditional's arms each load their
// record's chunks there and meet at the join (registers merge in the
// verifier's path model where frame slots do not); a block runs its
// statements and yields its tail.
func (g *generator) resultRecordInto(expr ast.Expression, outs []int) error {
	switch e := expr.(type) {
	case *ast.MatchExpression:
		if arm, isConstant := constantArm(e); isConstant && arm != nil {
			return g.resultRecordInto(arm, outs)
		}
		if whenTrue, whenFalse, ok := boolConditional(e); ok {
			elseLabel, end := g.newLabel("else"), g.newLabel("endif")
			if err := g.condition(e.Scrutinee, elseLabel); err != nil {
				return err
			}
			if err := g.underCondition(e.Scrutinee, func() error { return g.resultRecordInto(whenTrue, outs) }); err != nil {
				return err
			}
			g.emit("b", asm.Symbol{Name: end})
			g.label(elseLabel)
			if err := g.resultRecordInto(whenFalse, outs); err != nil {
				return err
			}
			g.label(end)
			return nil
		}
		return g.lowerMatch(e, func(body ast.Expression) error { return g.resultRecordInto(body, outs) })
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) > 0 {
			g.pushScope()
			defer g.popScope()
			stmts := e.Block.Statements
			// The trailing expression still reads the block's locals: its
			// uses count before any register is released (nativegen/liveness.go).
			if err := g.lowerStatementsBefore(stmts[:len(stmts)-1], stmts[len(stmts)-1]); err != nil {
				return err
			}
			if es, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement); ok && !es.Discard {
				return g.resultRecordInto(es.Expression, outs)
			}
			return unsupported("a block whose last statement is not its record result")
		}
	}
	rec, err := g.recordValueAs(expr, g.resultRecord)
	if err != nil {
		return err
	}
	if rec.layout != g.resultRecord {
		return unsupported("a %s result where %s is declared", rec.layout.name, g.resultRecord.name)
	}
	if rec.inReg || g.slotMem(rec.offset).Offset%8 != 0 {
		aligned := g.tempRecord(g.resultRecord)
		if err := g.copyRecord(aligned, rec); err != nil {
			return err
		}
		g.releaseTemps(rec.temps)
		rec = aligned
	}
	for i, out := range outs {
		g.emit("ldr", xr(out), g.slotMem(rec.offset+int64(8*i)))
	}
	g.releaseTemps(rec.temps)
	return nil
}

// frameSize includes the outgoing arguments, saved registers and local slots.
// Only the end of the frame may be trimmed: slot and vector offsets have
// already been emitted relative to the reserved GPR save area.
func (g *generator) frameSize() int64 {
	end := g.saveBase() + g.saveArea + g.saveAreaV + 8*g.nslots
	if g.nslots == 0 && g.usedCalleeV == 0 && len(g.stackParams) == 0 && len(g.frameObjects) == 0 {
		if !g.hasCalls && g.usedCallee == 0 {
			return 0
		}
		end = g.saveBase() + 8*int64(g.usedCallee)
	}
	return (end + 15) / 16 * 16
}

// saveBaseV is the frame offset of the d8–d15 save area: past the
// general callee-saved area.
func (g *generator) saveBaseV() int64 { return g.saveBase() + g.saveArea }

// saveBase is the frame offset of the callee-saved save area: past the
// [x29, x30] pair when the body calls.
func (g *generator) saveBase() int64 {
	base := g.outgoing // the outgoing argument area sits at the bottom
	if g.hasCalls {
		base += 16
	}
	return base
}

// hasVariables reports scalar parameters or local declarations: what the
// callee-saved registers are reserved for.
func hasVariables(fn *ast.FunctionStatement) bool {
	for _, p := range fn.Parameters {
		if _, ok := scalarOf(p.Type); ok {
			return true
		}
	}
	found := false
	walk(fn.Body, func(n ast.Node) {
		switch e := n.(type) {
		case *ast.VariableDeclaration:
			found = true
		case *ast.MatchExpression:
			// A payload binding in a match arm is a variable too.
			for _, arm := range e.Arms {
				if pattern, isVariant := arm.Pattern.(*ast.VariantPattern); isVariant && pattern.Payload != nil {
					if _, isBinding := pattern.Payload.(*ast.BindingPattern); isBinding {
						found = true
					}
				}
			}
		}
	})
	return found
}

// storeVar moves a value held in register r into a variable's home.
func (g *generator) storeVar(name string, r int) asm.Instruction {
	typ := g.types[name]
	if v, inReg := g.regs[name]; inReg && v >= 0 {
		if typ.isVec {
			return g.ins("orr", vreg(v-vecBase, "16b"), vreg(r-vecBase, "16b"), vreg(r-vecBase, "16b"))
		}
		return g.ins(moveOf(typ), reg(v, typ), reg(r, typ))
	}
	if typ.isVec {
		return g.ins("str", qreg(r-vecBase), g.slotMem(g.slots[name]))
	}
	return g.ins("str", reg(r, typ), g.slotMem(g.slots[name]))
}

// loadVar brings a variable's value into register r.
func (g *generator) loadVar(name string, r int) asm.Instruction {
	typ := g.types[name]
	if v, inReg := g.regs[name]; inReg && v >= 0 {
		if typ.isVec {
			return g.ins("orr", vreg(r-vecBase, "16b"), vreg(v-vecBase, "16b"), vreg(v-vecBase, "16b"))
		}
		return g.ins(moveOf(typ), reg(r, typ), reg(v, typ))
	}
	if typ.isVec {
		return g.ins("ldr", qreg(r-vecBase), g.slotMem(g.slots[name]))
	}
	return g.ins("ldr", reg(r, typ), g.slotMem(g.slots[name]))
}

// moveOf is the register move of a type's file.
func moveOf(s scalar) string {
	if s.isFloat {
		return "fmov"
	}
	return "mov"
}

// ---- items ------------------------------------------------------------

func xr(n int) asm.Register {
	if n == 31 {
		return asm.Register{Text: "xzr", Class: asm.ClassX, Num: 31, Lane: -1}
	}
	return asm.Register{Text: "x" + strconv.Itoa(n), Class: asm.ClassX, Num: n, Lane: -1}
}

func wr(n int) asm.Register {
	if n == 31 {
		return asm.Register{Text: "wzr", Class: asm.ClassW, Num: 31, Lane: -1}
	}
	return asm.Register{Text: "w" + strconv.Itoa(n), Class: asm.ClassW, Num: n, Lane: -1}
}

func sp() asm.Register { return asm.Register{Text: "sp", Class: asm.ClassSP, Num: -1, Lane: -1} }

func imm(v int64) asm.Immediate { return asm.Immediate{Value: v} }

func mem(offset int64) asm.Memory { return asm.Memory{Base: sp(), Offset: offset} }

// zeroPair stores two zero words at a frame slot: `stp` while the offset is
// within the pair form's scaled 7-bit immediate (-512..504), two `str`
// otherwise (the single form reaches 32760) — the encoder refuses an
// offset outside its field rather than truncating it.
func (g *generator) zeroPair(zero int, slot asm.Memory) {
	if slot.Offset >= -512 && slot.Offset <= 504 {
		g.emit("stp", xr(zero), xr(zero), slot)
		return
	}
	g.emit("str", xr(zero), slot)
	g.emit("str", xr(zero), asm.Memory{Base: slot.Base, Offset: slot.Offset + 8})
}

func (g *generator) ins(mnemonic string, operands ...asm.Operand) asm.Instruction {
	g.noteWrite(mnemonic, operands)
	return asm.Instruction{Mnemonic: mnemonic, Operands: operands, Line: g.line}
}

// noteWrite records that an instruction writes a scratch register (its
// first operand, unless the mnemonic only reads it), for the call spill.
func (g *generator) noteWrite(mnemonic string, operands []asm.Operand) {
	if len(operands) == 0 || !writesFirstOperand(mnemonic) {
		return
	}
	reg, isReg := operands[0].(asm.Register)
	if !isReg {
		return
	}
	switch reg.Class {
	case asm.ClassV, asm.ClassRV64F:
		g.defined[vecBase+reg.Num] = true
	case asm.ClassRV64V:
		g.defined[rvVBase+reg.Num] = true
	default:
		g.defined[reg.Num] = true
	}
}

// writesFirstOperand reports whether a mnemonic's first operand is its
// destination: every instruction of either lane except the stores, the
// comparisons, and the control transfers.
func writesFirstOperand(mnemonic string) bool {
	switch mnemonic {
	case "stxr", "stlxr", "stxrb", "stlxrb", "stxrh", "stlxrh":
		return true // the store-exclusive status register
	case "cmp", "cmn", "tst", "fcmp", "fcmpe", "cbz", "cbnz", "tbz", "tbnz", "ret", "brk", "bl", "b",
		"beq", "bne", "blt", "bge", "bltu", "bgeu", "j", "jal", "jalr", "call", "ebreak",
		"sd", "sw", "sh", "sb", "fsd", "fsw", "vsetivli", "vsetvli", "vse8.v", "vse16.v", "vse32.v", "vse64.v":
		return false
	}
	return !strings.HasPrefix(mnemonic, "st") && !strings.HasPrefix(mnemonic, "b.")
}

// returnsValue reports whether a function has a result (anything but unit).
func returnsValue(fn *ast.FunctionStatement) bool {
	return fn.ReturnType != nil && fn.ReturnType.String() != "()"
}

// reachableGlobals is the package state a unit's verification ranges
// over: the globals this body addressed (usedGlobals), and every global the
// source body or a callee names, transitively — the verifier summarizes a callee at
// its Oak body over the package cells (docs/spec/94-assembler.md §9), so
// a cell only the callee touches (`st = u8(1)` in alloc_table, reached
// from walk_leaf) must be declared to the caller's unit too. Declaring a
// global the body never addresses admits nothing at the checker: a fact
// arises only from an `adrp` of the name. Nil when there are none.
func (g *generator) reachableGlobals() map[string]asm.Global {
	return verificationGlobals(g.fn, g.functions, withArrayAggregates(g.globals, g.aggregates), g.usedGlobals)
}

// withArrayAggregates is the globals map with the program's top-level
// arrays of scalars added as aggregate globals (their type text and
// size, as globalAggregatePlace declares them): the verifier reads such
// an array as a span memory (asm.declareGlobalArrays), and a caller
// whose callee writes it — write_byte through write_flush's out_buf —
// must declare it too, as it declares the cells a callee touches. The
// scalar globals map itself stays as it is: the backend's own lookups
// (globalOf) and the optimizer read it as the cells.
func withArrayAggregates(globals map[string]asm.Global, aggregates map[string]*ast.VariableDeclaration) map[string]asm.Global {
	if len(aggregates) == 0 {
		return globals
	}
	out := make(map[string]asm.Global, len(globals)+len(aggregates))
	for name, global := range globals {
		out[name] = global
	}
	for name, decl := range aggregates {
		if decl == nil || decl.Type == nil {
			continue
		}
		if _, has := out[name]; has {
			continue
		}
		if elem, length, isArray := arrayOf(decl.Type); isArray {
			out[name] = asm.Global{Type: globalArrayTypeText(decl, elem, nil, length), Aggregate: true, Size: length * int64(elem.bits/8)}
		}
	}
	return out
}

// globalArrayTypeText is the type text an array global carries to the
// verifier: for an array of integer scalars, asm.GlobalArrayType's
// canonical `[N]uB` built from the array's shape, which the verifier reads
// back as a span memory; otherwise (records, floats, vectors) the
// declaration's own text, which it treats as an unmodeled aggregate. The
// AST printer's spelling is never the contract: when it changed, every
// writable top-level array silently stopped verifying.
func globalArrayTypeText(decl *ast.VariableDeclaration, elem scalar, elemLayout *recordLayout, length int64) string {
	if elemLayout == nil && !elem.isFloat && !elem.isVec && !elem.isBool && elem.bits > 0 {
		return asm.GlobalArrayType(elem.bits, elem.signed, length)
	}
	return decl.Type.String()
}

// verificationGlobals retains declarations needed to interpret the original
// Oak body even when optimization removes its accesses or calls. These are
// arbitrary entry-state cells, not facts that their initializers still hold.
// Unreferenced declarations add no instructions or memory access authority.
func verificationGlobals(root *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, globals, addressed map[string]asm.Global) map[string]asm.Global {
	out := map[string]asm.Global{}
	for name, global := range addressed {
		out[name] = global
	}
	seen := map[string]bool{}
	var visit func(fn *ast.FunctionStatement)
	visit = func(fn *ast.FunctionStatement) {
		walk(fn.Body, func(n ast.Node) {
			switch e := n.(type) {
			case *ast.Identifier:
				if global, isGlobal := globals[e.Value]; isGlobal {
					if _, has := out[e.Value]; !has {
						out[e.Value] = global
					}
				}
			case *ast.AssignmentStatement:
				if e.Name != nil {
					if global, isGlobal := globals[e.Name.Value]; isGlobal {
						if _, has := out[e.Name.Value]; !has {
							out[e.Name.Value] = global
						}
					}
				}
			case *ast.InvocationExpression:
				if ident, isIdent := e.Function.(*ast.Identifier); isIdent && !seen[ident.Value] {
					if callee, declared := functions[ident.Value]; declared && callee != nil && callee.Body != nil {
						seen[ident.Value] = true
						visit(callee)
					}
				}
			}
		})
	}
	if root != nil && root.Body != nil {
		if root.Name != nil {
			seen[root.Name.Value] = true
		}
		visit(root)
	}
	if len(out) == 0 {
		return nil
	}
	return out
}

// globalOf resolves a name to an addressable global (Lane.Globals) when no
// local of any kind shadows it, with the scalar type its reads and writes
// take.
func (g *generator) globalOf(name string) (asm.Global, scalar, bool) {
	global, isGlobal := g.globals[name]
	if !isGlobal || g.shadowed(name) {
		return asm.Global{}, scalar{}, false
	}
	typ, ok := scalars[global.Type]
	if !ok {
		return asm.Global{}, scalar{}, false
	}
	return global, typ, true
}

// globalAddress materializes a global's address in a fresh 64-bit
// scratch register — `adrp xA, G` then `add xA, xA, :lo12:G`, the pair the
// checker follows and the linker resolves — and records the global as
// one the body addresses.
func (g *generator) globalAddress(name string, global asm.Global) (int, error) {
	if g.rvLane {
		return 0, unsupported("the global %s on the rv64 lane", name)
	}
	addr, err := g.alloc(scalars["u64"])
	if err != nil {
		return 0, err
	}
	g.emit("adrp", xr(addr), asm.Symbol{Name: name})
	g.emit("add", xr(addr), xr(addr), asm.Symbol{Name: name, Lo12: true})
	g.usedGlobals[name] = global
	return addr, nil
}

// globalLoad reads a global's cell into r at its storage width.
func (g *generator) globalLoad(name string, global asm.Global, typ scalar, r int) error {
	addr, err := g.globalAddress(name, global)
	if err != nil {
		return err
	}
	g.emit(globalAccessOf("ldr", global), reg(r, typ), asm.Memory{Base: xr(addr)})
	g.release(addr)
	return nil
}

// globalStore writes r into a global's cell at its storage width.
func (g *generator) globalStore(name string, global asm.Global, typ scalar, r int) error {
	addr, err := g.globalAddress(name, global)
	if err != nil {
		return err
	}
	g.emit(globalAccessOf("str", global), reg(r, typ), asm.Memory{Base: xr(addr)})
	g.release(addr)
	return nil
}

// globalAccessOf is the load or store of a global's storage width: a Bool
// is the C backend's 4-byte cell, read and written whole.
func globalAccessOf(base string, global asm.Global) string {
	switch global.Bits {
	case 8:
		return base + "b"
	case 16:
		return base + "h"
	}
	return base
}

// shadowed reports a local of any kind under the name.
func (g *generator) shadowed(name string) bool {
	if _, isVar := g.types[name]; isVar {
		return true
	}
	if _, isSpan := g.spans[name]; isSpan {
		return true
	}
	if _, isArray := g.arrays[name]; isArray {
		return true
	}
	if _, isRecord := g.records[name]; isRecord {
		return true
	}
	if _, isRecordParam := g.recordParams[name]; isRecordParam {
		return true
	}
	return false
}

// constantOf resolves a name to a constant global when no local of any
// kind shadows it.
func (g *generator) constantOf(name string) (asm.Constant, bool) {
	c, isConst := g.constants[name]
	if !isConst {
		return asm.Constant{}, false
	}
	if _, isVar := g.types[name]; isVar {
		return asm.Constant{}, false
	}
	if _, isSpan := g.spans[name]; isSpan {
		return asm.Constant{}, false
	}
	if _, isArray := g.arrays[name]; isArray {
		return asm.Constant{}, false
	}
	if _, isRecord := g.records[name]; isRecord {
		return asm.Constant{}, false
	}
	if _, isRecordParam := g.recordParams[name]; isRecordParam {
		return asm.Constant{}, false
	}
	if _, known := scalars[c.Type]; !known {
		return asm.Constant{}, false
	}
	return c, true
}

func (g *generator) emit(mnemonic string, operands ...asm.Operand) {
	g.emitInstruction(g.ins(mnemonic, operands...))
}

// emitCheckedIndex attaches the exact typechecker proof consumed by an
// unguarded indexed memory operation. The reference identifies the memory
// operand, not its current register spelling, so MachineIR rewrites carry it
// with the use they rewrite. A missing proof or non-indexed operand emits the
// ordinary instruction; the seam checker therefore still fails closed.
func (g *generator) emitCheckedIndex(tok *token.Token, extent int64, mnemonic string, operands ...asm.Operand) {
	ins := g.ins(mnemonic, operands...)
	if tok != nil && extent > 0 && g.tc != nil {
		if proof, ok := g.tc.IndexProof(*tok); ok && proof.Proposition == FactIndexInExtent {
			for position, operand := range operands {
				memory, isMemory := operand.(asm.Memory)
				if !isMemory || memory.Index == nil {
					continue
				}
				ins.CheckedFacts = append(ins.CheckedFacts, asm.CheckedFactRef{
					ID: proof.ID, Kind: proof.Proposition, Container: proof.Container,
					Operand: position, Extent: extent,
				})
				break
			}
		}
	}
	g.emitInstruction(ins)
}

func (g *generator) emitInstruction(ins asm.Instruction) {
	if g.terminated {
		return
	}
	g.noteWrite(ins.Mnemonic, ins.Operands)
	g.liveFlags = ""
	if forwarded, keep := g.forward(ins); keep {
		g.items = append(g.items, forwarded)
	}
	switch ins.Mnemonic {
	case "b", "cbz", "cbnz", "tbz", "tbnz":
		// A transfer that is not a compare's branch: the target's flags
		// are not one compare's.
		if sym, isSym := ins.Operands[len(ins.Operands)-1].(asm.Symbol); isSym {
			g.flagsTo[sym.Name] = ""
		}
	}
	switch ins.Mnemonic {
	case "b", "b.", "cbz", "cbnz", "tbz", "tbnz":
		if sym, isSym := ins.Operands[len(ins.Operands)-1].(asm.Symbol); isSym {
			g.noteDefinedAt(sym.Name)
		}
	}
	if ins.Mnemonic == "b" || ins.Mnemonic == "ret" || ins.Mnemonic == "brk" {
		g.terminated = true
	}
}

// noteDefinedAt records the defined set a branch carries to label: the
// intersection over the branches to it.
func (g *generator) noteDefinedAt(label string) {
	if g.definedAt == nil {
		g.definedAt = map[string]map[int]bool{}
	}
	arriving, seen := g.definedAt[label]
	if !seen {
		arriving = make(map[int]bool, len(g.defined))
		for r, ok := range g.defined {
			if ok {
				arriving[r] = true
			}
		}
		g.definedAt[label] = arriving
		return
	}
	for r := range arriving {
		if !g.defined[r] {
			delete(arriving, r)
		}
	}
}

func (g *generator) branch(cond, label string) {
	g.branchFlags(cond, label, "")
}

// branchFlags is branch recording the compare (its operands' spelling)
// whose flags the branch reads, for the reuse at the label; "" records a
// branch whose flags are not one compare's.
func (g *generator) branchFlags(cond, label, compare string) {
	if g.terminated {
		return
	}
	g.liveFlags = ""
	if known, seen := g.flagsTo[label]; !seen {
		g.flagsTo[label] = compare
	} else if known != compare {
		g.flagsTo[label] = ""
	}
	g.noteDefinedAt(label)
	g.items = append(g.items, asm.Instruction{Mnemonic: "b.", Cond: cond, Operands: []asm.Operand{asm.Symbol{Name: label}}, Line: g.line})
}

func (g *generator) label(name string) {
	// A jump to the label about to be placed is a fall-through: the last
	// arm of a match or conditional ends with `b end` right before `end:`.
	if n := len(g.items); n > 0 {
		if ins, isIns := g.items[n-1].(asm.Instruction); isIns && ins.Mnemonic == "b" && len(ins.Operands) == 1 {
			if sym, isSym := ins.Operands[0].(asm.Symbol); isSym && sym.Name == name {
				g.items = g.items[:n-1]
				g.terminated = false
			}
		}
	}
	// The flags at the label are one compare's when every transfer to it
	// is that compare's branch and nothing falls through (the label
	// follows an unconditional transfer); a backward branch to a label
	// never carries a compare (loop heads are fall-through labels).
	g.liveFlags = ""
	if g.terminated && g.reuseFlags {
		g.liveFlags = g.flagsTo[name]
	}
	// The defined registers at the label: what every path arriving here
	// defined — the branches' (definedAt) and the fall-through's, unless
	// the label follows an unconditional transfer and nothing falls in.
	if arriving, seen := g.definedAt[name]; seen {
		if g.terminated {
			g.defined = arriving
		} else {
			for r := range g.defined {
				if !arriving[r] {
					delete(g.defined, r)
				}
			}
		}
		delete(g.definedAt, name)
	}
	g.items = append(g.items, asm.Label{Name: name, Line: g.line})
	g.terminated = false
	g.forgetAll()
}

func (g *generator) newLabel(hint string) string {
	for {
		g.labels++
		name := fmt.Sprintf("%s_%d", hint, g.labels)
		// A generated label must not be a name a call or a tail transfer
		// can target: the encoder resolves a label of the body first.
		if _, function := g.functions[name]; function {
			continue
		}
		if !slices.Contains(g.recursiveGroup, name) {
			return name
		}
	}
}

// reg spells scratch register r at the type's width.
func reg(r int, s scalar) asm.Register {
	if s.isVec {
		return vreg(r-vecBase, s.arr())
	}
	if s.isFloat {
		return vr(r-vecBase, s)
	}
	if s.wide() {
		return xr(r)
	}
	return wr(r)
}

// vecBase offsets the vector register file in the generator's register
// numbering: register vecBase+n is vN (its s or d view by the type).
const vecBase = 100

// vr spells vector register n in the type's scalar view.
func vr(n int, s scalar) asm.Register {
	if s.isVec {
		return wholeV(n)
	}
	view := "s"
	if s.wide() {
		view = "d"
	}
	return asm.Register{Text: view + strconv.Itoa(n), Class: asm.ClassV, Num: n, Vec: view, Lane: -1}
}

// dr spells vector register n's d view (the callee-saved width, spills).
func dr(n int) asm.Register {
	return asm.Register{Text: "d" + strconv.Itoa(n), Class: asm.ClassV, Num: n, Vec: "d", Lane: -1}
}

// ---- scratch registers and slots --------------------------------------

func (g *generator) alloc(typ scalar) (int, error) {
	pool := &g.free
	if typ.isVec && g.rvLane {
		// The rv64 lane's vector file is its own (nativegen/rv64_simd.go).
		pool = &g.freeV
	} else if typ.isFloat || typ.isVec {
		pool = &g.freeF
		g.usedFloat = true
	}
	if len(*pool) == 0 {
		if typ.isFloat || (typ.isVec && g.rvLane) {
			return 0, unsupported("an expression deeper than the scratch registers")
		}
		r, ok := g.overflowScratch()
		if !ok {
			return 0, unsupported("an expression deeper than the scratch registers")
		}
		delete(g.defined, r) // a fresh register holds nothing until written
		g.live = append(g.live, r)
		g.peakScratch = scratchHigh - scratchLow + 1 // every scratch register held, and more
		return r, nil
	}
	r := (*pool)[len(*pool)-1]
	*pool = (*pool)[:len(*pool)-1]
	delete(g.defined, r) // a fresh register holds nothing until written
	g.live = append(g.live, r)
	g.notePeak()
	return r, nil
}

// notePeak records the most integer scratch registers live at once (the
// first pass's measurement for the second's homes).
func (g *generator) notePeak() {
	n := 0
	for _, r := range g.live {
		if r < vecBase {
			n++
		}
	}
	if n > g.peakScratch {
		g.peakScratch = n
	}
}

// overflowScratch widens the integer scratch pool when x9–x15 are all live
// in one expression (the OS pilot's N6, a deep expression that fell back):
// x16 and x17 in a function that makes no call (the intra-procedure-call
// registers, unused by the generator and clobbered only by a veneer at a
// `bl`), then the next unclaimed callee-saved register, counted with the
// locals so the prologue saves it and the epilogue restores it. Once
// released the register stays in the pool. The rv64 lane keeps its own
// pools.
func (g *generator) overflowScratch() (int, bool) {
	if g.rvLane {
		return 0, false
	}
	if !g.hasCalls && g.ipScratch < 2 {
		r := 16 + g.ipScratch
		g.ipScratch++
		return r, true
	}
	if g.usedCallee >= calleeHigh-calleeLow+1 {
		if r, ok := g.reclaimReserve(); ok {
			return r, true
		}
		return 0, false
	}
	if g.saveArea == 0 {
		if g.nslots != 0 {
			// Slot offsets already emitted assume no save area.
			return 0, false
		}
		g.saveArea = 8 * (calleeHigh - calleeLow + 1)
	}
	r := calleeLow + g.usedCallee
	g.usedCallee++
	return r, true
}

// put appends one item built elsewhere (ins marks its write for the
// call spill); the emission paths that build their own instruction go
// through here or emit.
func (g *generator) put(item asm.Item) {
	g.liveFlags = ""
	if ins, isIns := item.(asm.Instruction); isIns {
		g.noteWrite(ins.Mnemonic, ins.Operands) // an instruction built elsewhere writes like one built here
		forwarded, keep := g.forward(ins)
		if !keep {
			return
		}
		item = forwarded
	} else {
		g.forgetAll()
	}
	g.items = append(g.items, item)
}

func (g *generator) release(r int) {
	delete(g.defined, r)
	for i, live := range g.live {
		if live == r {
			g.live = append(g.live[:i], g.live[i+1:]...)
			break
		}
	}
	if r >= rvVBase {
		g.freeV = append(g.freeV, r)
		return
	}
	if r >= vecBase {
		g.freeF = append(g.freeF, r)
		return
	}
	g.free = append(g.free, r)
}

func (g *generator) pushScope() { g.scopes = append(g.scopes, map[string]slotBinding{}) }

func (g *generator) popScope() {
	top := g.scopes[len(g.scopes)-1]
	g.scopes = g.scopes[:len(g.scopes)-1]
	// In name order: the pools' order decides which register a later
	// declaration takes, and a map's order would make the lowering differ
	// between two builds of one source.
	names := make([]string, 0, len(top))
	for name := range top {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		// The variable's register or slot returns to the pool for the
		// declarations that follow.
		if b := top[name]; b.arr == nil && b.rec == nil && b.sp == nil && b.sa == nil && !b.freed {
			switch {
			case b.reg >= vecBase:
				g.releaseVectorHome(b.reg)
			case b.reg >= 0:
				g.freeCallee = append(g.freeCallee, b.reg)
			case b.offset >= 0 && b.typ.isVec:
				g.freeSlots16 = append(g.freeSlots16, b.offset)
			case b.offset >= 0:
				g.freeSlots8 = append(g.freeSlots8, b.offset)
				traceSlot("pop-scope", name, b.offset, b.reg, g.nslots, len(g.freeSlots8))
			}
		}
		delete(g.slots, name)
		delete(g.types, name)
		delete(g.regs, name)
		delete(g.arrays, name)
		delete(g.records, name)
		if top[name].sp != nil {
			delete(g.spans, name)
		}
		if top[name].sa != nil {
			// An array lowered as its elements goes with its scope, as
			// its elements do: a later local of the name, in a sibling
			// block, is not read as this one's elements.
			delete(g.scalarArrays, name)
		}
		// A shadowed outer binding comes back into view.
		for i := len(g.scopes) - 1; i >= 0; i-- {
			if b, ok := g.scopes[i][name]; ok {
				if b.arr != nil {
					g.arrays[name] = b.arr
				} else if b.rec != nil {
					g.records[name] = b.rec
				} else if b.sp != nil {
					g.spans[name] = *b.sp
				} else if b.sa != nil {
					g.scalarArrays[name] = b.sa
				} else {
					g.slots[name], g.types[name], g.regs[name] = b.offset, b.typ, b.reg
				}
				break
			}
		}
	}
}

// allocNamedArray is allocArray for a declared local: the frame object it
// records carries the local's name and element size, which the verifier's
// memory model of a large array reads (asm.FrameObject).
func (g *generator) allocNamedArray(name string, elem scalar, length int64) *arrayLocal {
	before := len(g.frameObjects)
	arr := g.allocArray(elem, length)
	if n := len(g.frameObjects); n == before+1 {
		g.frameObjects[n-1].Name, g.frameObjects[n-1].Elem = name, int64(elem.bits/8)
	}
	return arr
}

// declareArray gives an owned array local its frame storage: whole 8-byte
// slots, so every element access stays aligned and spills never overlap.
func (g *generator) declareArray(name string, elem scalar, length int64) *arrayLocal {
	arr := g.allocNamedArray(name, elem, length)
	g.bindArray(name, arr)
	return arr
}

// allocArray reserves an array's frame storage without binding a name.
func (g *generator) allocArray(elem scalar, length int64) *arrayLocal {
	traceSlot("alloc-array", elem.name, 8*g.nslots, int(length), g.nslots, len(g.freeSlots8))
	bytes := length * int64(elem.bits/8)
	arr := &arrayLocal{offset: 8 * g.nslots, elem: elem, length: length}
	g.frameObjects = append(g.frameObjects, machine.FrameObject{Offset: 8 * g.nslots, Size: (bytes + 7) / 8 * 8})
	g.nslots += (bytes + 7) / 8
	return arr
}

// bindArray brings an array's storage into scope under a name. The frame
// object recorded for the storage takes the name and the element size
// (a scalar-element array in the frame), which the verifier's memory
// model of a large array reads (asm.FrameObject).
func (g *generator) bindArray(name string, arr *arrayLocal) {
	if arr != nil && !arr.inReg && arr.elemLayout == nil {
		for i := range g.frameObjects {
			if g.frameObjects[i].Offset == arr.offset && g.frameObjects[i].Name == "" {
				g.frameObjects[i].Name, g.frameObjects[i].Elem = name, int64(arr.elem.bits/8)
				break
			}
		}
	}
	delete(g.slots, name)
	delete(g.types, name)
	delete(g.regs, name)
	g.arrays[name] = arr
	g.scopes[len(g.scopes)-1][name] = slotBinding{reg: -1, arr: arr}
}

// scalarArrayReplaceable adds a placement-only veto from before unrolling.
// The current function remains authoritative; absent/ambiguous original
// declarations cannot authorize newly generated scalar-array homes.
func (g *generator) scalarArrayReplaceable(name string, elem scalar, length int64) bool {
	if !scalarReplaceable(g.fn, name, length) {
		return false
	}
	if g.scalarEligibilityReference == nil {
		return true
	}
	declarations := 0
	var original *ast.VariableDeclaration
	walk(g.scalarEligibilityReference, func(node ast.Node) {
		if declaration, ok := node.(*ast.VariableDeclaration); ok && declaration.Name != nil && declaration.Name.Value == name {
			declarations++
			original = declaration
		}
	})
	if declarations != 1 || original.Type == nil {
		return false
	}
	// Read only the scalar-array syntax; an unknown type alias or record
	// element is not evidence for this additional eligibility check.
	if originalElem, originalLength, scalarArray := arrayOf(original.Type); !scalarArray || originalLength != length || originalElem != elem {
		return false
	}
	reference := *g.fn
	reference.Body = g.scalarEligibilityReference
	return scalarReplaceable(&reference, name, length)
}

// lowerArrayDeclaration lowers `buf: [N]T` (zero-filled, as the C backend
// leaves no storage uninitialized) or `buf: [N]T = [e0, …]` (each element
// stored at its slot).
func (g *generator) lowerArrayDeclaration(s *ast.VariableDeclaration, elem scalar, length int64) error {
	if elem.isFloat {
		g.usedFloat = true
	}
	// Before anything is reserved or emitted for it: every path below
	// writes the whole array (MaxInlineBytes), and counts it in 32 bits
	// (MaxArrayElements).
	if err := g.arrayBound(s.Name.Value, length, int64(elem.bits/8)); err != nil {
		return err
	}
	_, fromIdent := s.Value.(*ast.Identifier)
	replaceable := !elem.isVec && !elem.isBool && g.scalarArrayReplaceable(s.Name.Value, elem, length)
	if _, isLiteral := s.Value.(*ast.ArrayLiteral); s.Value != nil && !isLiteral && !(fromIdent && replaceable) {
		// `state: [8]u32 = h` / `= f(…)`: the value evaluates first (an
		// initializer never sees the array it fills), then copies into
		// storage reserved for the name. A replaceable array initialized
		// from another array reads its elements instead (below).
		if _, placeable := fieldRepresentations[elem.name]; !placeable || elem.isBool {
			return unsupported("an array local initialized from %s", s.Value.String())
		}
		from, err := g.recordValueAs(s.Value, g.arrayLayout(elem, length))
		if err != nil {
			return err
		}
		arr := g.arrayDeclarationStorage(s.Name.Value, elem, length)
		dst, _ := g.arrayAsRecord(arr)
		if from.layout != dst.layout {
			return unsupported("an array local %s initialized from a %s", s.Name.Value, from.layout.name)
		}
		if err := g.copyRecord(dst, from); err != nil {
			return err
		}
		g.releaseTemps(from.temps)
		g.bindArray(s.Name.Value, arr)
		return nil
	}
	if replaceable {
		// Every use an element at a literal index: the elements are
		// scalars in registers (nativegen/scalar_arrays.go).
		var literal *ast.ArrayLiteral
		if s.Value != nil {
			lit, isLiteral := s.Value.(*ast.ArrayLiteral)
			if source, isIdent := s.Value.(*ast.Identifier); isIdent && !isLiteral {
				// `m: [16]u32 = block`: the elements read from the source
				// array one by one, as a literal of its element reads.
				lit = &ast.ArrayLiteral{Token: s.Token, Type: s.Type}
				for k := int64(0); k < length; k++ {
					lit.Elements = append(lit.Elements, &ast.IndexExpression{Token: s.Token, Left: &ast.Identifier{Token: source.Token, Value: source.Value}, Index: &ast.IntegerLiteral{Token: s.Token, Value: k}})
				}
				isLiteral = true
			}
			if !isLiteral {
				return unsupported("an array local initialized from %s", s.Value.String())
			}
			if int64(len(lit.Elements)) != length {
				return unsupported("an array literal of %d elements for [%d]%s", len(lit.Elements), length, elem.name)
			}
			literal = lit
		}
		return g.declareScalarArray(s, elem, length, literal)
	}
	if s.Value == nil {
		arr := g.arrayDeclarationStorage(s.Name.Value, elem, length)
		zero, err := g.alloc(scalars["u64"])
		if err != nil {
			return err
		}
		g.emit("mov", xr(zero), imm(0))
		bytes := length * int64(elem.bits/8)
		words := (bytes + 7) / 8
		for w := int64(0); w < words; w += 2 {
			if w+1 < words {
				g.zeroPair(zero, g.memOf(arr.loc().plus(8*w)))
			} else {
				g.emit("str", xr(zero), g.memOf(arr.loc().plus(8*w)))
			}
		}
		g.release(zero)
		g.bindArray(s.Name.Value, arr)
		return nil
	}
	literal, isLiteral := s.Value.(*ast.ArrayLiteral)
	if !isLiteral {
		return unsupported("an array local initialized from %s", s.Value.String())
	}
	if int64(len(literal.Elements)) != length {
		return unsupported("an array literal of %d elements for [%d]%s", len(literal.Elements), length, elem.name)
	}
	// The elements evaluate one at a time into storage reserved before the
	// name is bound (an initializer never sees the array it fills).
	arr := g.arrayDeclarationStorage(s.Name.Value, elem, length)
	if err := g.storeArrayLiteral(arr, literal); err != nil {
		return err
	}
	g.bindArray(s.Name.Value, arr)
	return nil
}

// storeArrayLiteral writes a scalar array in source order. Only a full,
// aligned group of eight literal bytes can share an ARM64 word store.
func (g *generator) storeArrayLiteral(arr *arrayLocal, literal *ast.ArrayLiteral) error {
	elem := arr.elem
	for i := 0; i < len(literal.Elements); {
		if !g.rvLane && elem.name == "u8" && i%8 == 0 {
			if word, ok := literal.PackedByteWord(i); ok {
				r, err := g.alloc(scalars["u64"])
				if err != nil {
					return err
				}
				g.constant(r, word, scalars["u64"])
				g.emit("str", xr(r), g.memOf(arr.loc().plus(int64(i))))
				g.release(r)
				i += 8
				continue
			}
		}
		r, err := g.expr(literal.Elements[i], &elem)
		if err != nil {
			return err
		}
		g.emit(storeOf(elem), reg(r, elem), g.memOf(arr.loc().plus(int64(i)*int64(elem.bits/8))))
		g.release(r)
		i++
	}
	return nil
}

// declareRecord gives an owned record local its frame storage in whole
// 8-byte slots.
// bindParamRef binds an in-place record parameter: the caller's memory at
// the parked address register, read-only.
func (g *generator) bindParamRef(name string, rp *recordParam) *recordLocal {
	rec := &recordLocal{inReg: true, reg: rp.park, layout: rp.layout, readOnly: true, paramRef: true}
	delete(g.slots, name)
	delete(g.types, name)
	delete(g.regs, name)
	g.records[name] = rec
	g.scopes[len(g.scopes)-1][name] = slotBinding{reg: -1, rec: rec}
	return rec
}

// bindArrayParamRef binds an in-place array parameter: the caller's array
// at the parked address register, read-only; the record view of it is
// what a call passing it on uses.
func (g *generator) bindArrayParamRef(name string, rp *recordParam, elem scalar, length int64) *recordLocal {
	arr := &arrayLocal{elem: elem, length: length, inReg: true, reg: rp.park, readOnly: true, paramRef: true}
	g.bindArray(name, arr)
	rec, _ := g.arrayAsRecord(arr)
	return rec
}

// recordParamTouched reports whether a body assigns a record parameter or
// a path under it, takes its address (`&p`, `&p.f`: view, span,
// address_of), or calls the function itself (a tail self-call rebinds the
// parameters) — the uses under which the parameter needs a copy of its own.
func recordParamTouched(fn *ast.FunctionStatement, name string) bool {
	// A read-only borrow, `view(&p…)`, reads the parameter and nothing
	// else: it leaves the parameter untouched (docs/spec/94-assembler.md §9
	// "Read-only borrows"; Oak.ReadOnlyBorrow.view_of_copy). A writable
	// span, `span(&p…)`, and the address taken by any other call touch it.
	readOnly := map[*ast.PrefixExpression]bool{}
	walk(fn.Body, func(n ast.Node) {
		call, isCall := n.(*ast.InvocationExpression)
		if !isCall || len(call.Arguments) != 1 {
			return
		}
		if fnName, isIdent := call.Function.(*ast.Identifier); isIdent && fnName.Value == "view" {
			if borrow, isBorrow := call.Arguments[0].(*ast.PrefixExpression); isBorrow && borrow.Operator == "&" {
				readOnly[borrow] = true
			}
		}
	})
	touched := false
	walk(fn.Body, func(n ast.Node) {
		switch e := n.(type) {
		case *ast.AssignmentStatement:
			if e.Name != nil && e.Name.Value == name {
				touched = true
			}
		case *ast.IndexAssignmentStatement:
			if root, ok := pathRoot(e.Target); ok && root == name {
				touched = true
			}
		case *ast.PrefixExpression:
			if e.Operator == "&" && !readOnly[e] {
				if root, ok := pathRoot(e.Right); ok && root == name {
					touched = true
				}
			}
		case *ast.InvocationExpression:
			if ident, isIdent := e.Function.(*ast.Identifier); isIdent && fn.Name != nil && ident.Value == fn.Name.Value {
				touched = true
			}
		}
	})
	return touched
}

// pathRoot is the identifier at the root of an access path (`p.f[i].g`).
func pathRoot(expr ast.Expression) (string, bool) {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value, true
		case *ast.IndexExpression:
			expr = e.Left
		default:
			return "", false
		}
	}
}

// layoutHasArray reports an owned-array field anywhere in a layout: such a
// field is walked through a frame address, which an in-place parameter
// has none of.
func layoutHasArray(l *recordLayout) bool {
	for _, f := range l.fields {
		switch f.kind {
		case fieldArray:
			return true
		case fieldRecord:
			if f.layout != nil && layoutHasArray(f.layout) {
				return true
			}
		}
	}
	return false
}

func (g *generator) declareRecord(name string, layout *recordLayout) *recordLocal {
	rec := g.allocRecord(layout)
	if name != "" && name == g.returnSlot && layout == g.resultRecord {
		// The local the body returns is the caller's result area: its
		// fields live behind the parked result register and no copy
		// closes the function (docs/spec/94-assembler.md §9 "Copies at
		// the boundary"; Oak.BoundaryCopies.build_in_place).
		rec = &recordLocal{inReg: true, reg: g.resultAreaReg, layout: layout}
		g.returnSlotPlaced = name
	}
	g.bindRecord(name, rec)
	return rec
}

// allocRecord reserves a record's frame storage without binding a name.
func (g *generator) allocRecord(layout *recordLayout) *recordLocal {
	traceSlot("alloc-record", layout.name, 8*g.nslots, -1, g.nslots, len(g.freeSlots8))
	rec := &recordLocal{offset: 8 * g.nslots, layout: layout}
	g.frameObjects = append(g.frameObjects, machine.FrameObject{Offset: 8 * g.nslots, Size: (layout.size + 7) / 8 * 8})
	g.nslots += (layout.size + 7) / 8
	return rec
}

// bindRecord brings a record's storage into scope under a name.
func (g *generator) bindRecord(name string, rec *recordLocal) {
	delete(g.slots, name)
	delete(g.types, name)
	delete(g.regs, name)
	g.records[name] = rec
	g.scopes[len(g.scopes)-1][name] = slotBinding{reg: -1, rec: rec}
	g.promoteFields(name, rec)
	if name != "" && !rec.inReg && rec.layout != nil {
		// A large array field of a frame record is a frame object of its
		// own, named `local.field`: the verifier reads it as a span
		// memory of the local (asm.Function.FrameObjects, as an owned
		// array's object; docs/spec/94-assembler.md §9).
		for _, fieldName := range rec.layout.order {
			f := rec.layout.fields[fieldName]
			if f.kind != fieldArray || f.length < asm.SpanArrayFieldElements || f.typ.isFloat || f.typ.isBool || f.typ.isVec || f.length <= 0 || f.size%f.length != 0 {
				continue
			}
			g.frameObjects = append(g.frameObjects, machine.FrameObject{Offset: rec.offset + f.offset, Size: f.size, Name: name + "." + fieldName, Elem: f.size / f.length})
		}
	}
}

// returnSlotLocal selects a record or array local for the result area:
// the body's tail is its bare name, declared once at the body's top level
// with the result type, and its address is never taken. Record literals
// are excluded because their initializer fills frame storage; array
// literals remain candidates under arrayDeclarationStorage's additional
// type, extent, and whole-assignment guards.
func returnSlotLocal(fn *ast.FunctionStatement) string { return asm.ReturnSlotLocal(fn) }

// lowerSpanDeclaration lowers `w: []T = subslice(v, s, n)` / `w: [*]T = …`
// / `w: []T = v`: the local span takes a callee-saved register pair (so it
// survives calls and the checker's fact stays on it) and joins the spans
// the element paths know.
func (g *generator) lowerSpanDeclaration(s *ast.VariableDeclaration, target span) error {
	if s.Value == nil {
		return unsupported("the span local %s without an initializer", s.Name.Value)
	}
	baseReg, lenReg, ok := g.takeCalleePair()
	if !ok {
		return unsupported("the span local %s: the callee-saved registers are exhausted", s.Name.Value)
	}
	value, owned, err := g.spanValue(s.Value, &target, baseReg, lenReg)
	if err != nil {
		return err
	}
	if owned {
		// Another named span's pair: copy it.
		g.emit("mov", xr(baseReg), xr(value.baseReg))
		g.emit("mov", wr(lenReg), wr(value.lenReg))
	}
	local := span{elem: target.elem, elemLayout: target.elemLayout, writable: target.writable, baseReg: baseReg, lenReg: lenReg, argBase: -1, argLen: -1, array: value.array, frameLen: value.frameLen, overArray: value.overArray}
	delete(g.slots, s.Name.Value)
	delete(g.types, s.Name.Value)
	delete(g.regs, s.Name.Value)
	g.spans[s.Name.Value] = local
	g.noteLoopHomes(local.baseReg, local.lenReg)
	g.scopes[len(g.scopes)-1][s.Name.Value] = slotBinding{reg: -1, sp: &local}
	return nil
}

// spanValue lowers a span-typed expression: a named span (a parameter or
// local; returned as is, owned=true: its registers are never released),
// `view(&buf)`/`span(&buf)` over an array place, or `subslice(v, start,
// n)` (owned=false). When baseReg/lenReg are given (>= 0) a computed pair
// is produced there; otherwise in fresh scratch registers the caller
// releases. target, when non-nil, is the expected shape.
func (g *generator) spanValue(expr ast.Expression, target *span, baseReg, lenReg int) (span, bool, error) {
	if source := ast.ViewedSpan(expr); source != nil {
		if target != nil && target.writable {
			return span{}, false, unsupported("a view where a span is expected")
		}
		value, named, err := g.spanValue(source, target, baseReg, lenReg)
		value.writable = false
		return value, named, err
	}
	if ident, isIdent := expr.(*ast.Identifier); isIdent {
		sp, isSpan := g.spans[ident.Value]
		if !isSpan {
			return span{}, false, unsupported("%s is not a span", ident.Value)
		}
		if target != nil && (!sameElements(sp, *target) || (target.writable && !sp.writable)) {
			return span{}, false, unsupported("%s does not fit the span type", ident.Value)
		}
		return sp, true, nil
	}
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return span{}, false, unsupported("a span value %s", expr.String())
	}
	fn, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return span{}, false, unsupported("a call through a value")
	}
	if baseReg < 0 {
		var err error
		if baseReg, err = g.alloc(scalars["u64"]); err != nil {
			return span{}, false, err
		}
		if lenReg, err = g.alloc(scalars["u32"]); err != nil {
			return span{}, false, err
		}
	}
	out := span{baseReg: baseReg, lenReg: lenReg, argBase: -1, argLen: -1}
	switch {
	case (fn.Value == "view" || fn.Value == "span") && len(call.Arguments) == 1:
		shape := span{writable: fn.Value == "span"}
		if target != nil {
			shape.elem = target.elem
			if target.writable && !shape.writable {
				return span{}, false, unsupported("a view where a span is expected")
			}
		}
		borrow, isBorrow := call.Arguments[0].(*ast.PrefixExpression)
		if !isBorrow || borrow.Operator != "&" {
			return span{}, false, unsupported("%s of %s (only &buf over an owned array)", fn.Value, call.Arguments[0].String())
		}
		arr, err := g.arrayOperand(borrow.Right)
		if err != nil {
			return span{}, false, err
		}
		if arr == nil {
			return span{}, false, unsupported("%s of %s (only an owned array)", fn.Value, borrow.Right.String())
		}
		if target != nil && (arr.elem != target.elem || arr.elemLayout != target.elemLayout) {
			return span{}, false, unsupported("%s over %s where the span type's elements are expected", fn.Value, borrow.Right.String())
		}
		out.elem, out.elemLayout, out.writable, out.array, out.frameLen = arr.elem, arr.elemLayout, shape.writable, arr, arr.length
		if arr.inReg {
			// A constant table's address (the checker copies the region), or
			// an array field of a computed element — `view(&stages[k].coeffs)`
			// through a span of records (docs/spec/50-borrowing.md section 8):
			// the field's address is the element's plus its offset, the
			// region the checker narrows; the borrow's elements are then
			// addressed from the view's own base register.
			if shape.writable && arr.readOnly {
				return span{}, false, unsupported("span of the read-only %s", borrow.Right.String())
			}
			if err := g.addOffset(baseReg, arr.reg, arr.offset); err != nil {
				return span{}, false, err
			}
			g.releaseTemps(arr.temps)
			// The view's elements are addressed from its own base register
			// (the table's temporary is released here and may be reused).
			rebased := *arr
			rebased.reg, rebased.offset, rebased.temps = baseReg, 0, nil
			out.array = &rebased
		} else {
			g.emit("add", xr(baseReg), sp(), imm(g.slotMem(arr.offset).Offset))
		}
		g.constant(lenReg, uint64(arr.length), scalars["u32"])
		return out, false, nil
	case fn.Value == "subslice" && len(call.Arguments) == 3:
		src, srcOwned, err := g.spanValue(call.Arguments[0], nil, -1, -1)
		if err != nil {
			return span{}, false, err
		}
		if !srcOwned {
			defer func() {
				g.release(src.baseReg)
				g.release(src.lenReg)
			}()
		}
		if target != nil && (!sameElements(src, *target) || (target.writable && !src.writable)) {
			return span{}, false, unsupported("subslice of %s does not fit the span type", call.Arguments[0].String())
		}
		if stride := src.stride(); stride&(stride-1) != 0 || stride > 16 {
			return span{}, false, unsupported("subslice over %d-byte elements (the derived-span idiom scales by a power of two up to 16)", stride)
		}
		u32 := scalars["u32"]
		for _, bound := range call.Arguments[1:] {
			typ, err := g.typeOf(bound, &u32)
			if err != nil {
				return span{}, false, err
			}
			if typ != u32 {
				return span{}, false, unsupported("a subslice bound of type %s (the native subset takes u32)", typ.name)
			}
		}
		out.elem, out.elemLayout, out.writable = src.elem, src.elemLayout, src.writable
		if part := g.fixedFrameSubslice(src, call.Arguments[1], call.Arguments[2]); part != nil {
			g.emit("add", xr(baseReg), sp(), imm(g.slotMem(part.offset).Offset))
			g.constant(lenReg, uint64(part.length), u32)
			out.array, out.frameLen = part, part.length
			return out, false, nil
		}
		out.overArray = src.array != nil || src.overArray
		start, err := g.expr(call.Arguments[1], &u32)
		if err != nil {
			return span{}, false, err
		}
		count, err := g.expr(call.Arguments[2], &u32)
		if err != nil {
			return span{}, false, err
		}
		rest, err := g.alloc(u32)
		if err != nil {
			return span{}, false, err
		}
		// The C helper's check: start > len || n > len - start traps.
		g.usedTrap = true
		g.emit("cmp", wr(start), wr(src.lenReg))
		g.branch("hi", g.trap)
		g.emit("sub", wr(rest), wr(src.lenReg), wr(start))
		g.emit("cmp", wr(count), wr(rest))
		g.branch("hi", g.trap)
		g.emit("add", xr(baseReg), xr(src.baseReg), asm.Extended{Reg: wr(start), Kind: "uxtw", Amount: int64(log2Bytes(int(src.stride())))})
		g.emit("mov", wr(lenReg), wr(count))
		g.release(rest)
		g.release(count)
		g.release(start)
		return out, false, nil
	}
	return span{}, false, unsupported("a span value %s", expr.String())
}

// A constant subrange of an owned frame array can use the same addressing
// and index guards as its owner, based at the subrange's first element.
func (g *generator) fixedFrameSubslice(src span, startExpr, countExpr ast.Expression) *arrayLocal {
	if g.rvLane || src.array == nil || src.array.inReg || src.elemLayout != nil {
		return nil
	}
	bound := func(expr ast.Expression) (int64, bool) {
		if call, ok := expr.(*ast.InvocationExpression); ok {
			id, named := call.Function.(*ast.Identifier)
			if !named || id.Value != "u32" || call.CheckedBinding != ast.CallIntrinsic || len(call.Arguments) != 1 {
				return 0, false
			}
			expr = call.Arguments[0]
		}
		n, literal := expr.(*ast.IntegerLiteral)
		if !literal || n.Magnitude() > 0xffffffff {
			return 0, false
		}
		return n.Value, true
	}
	start, haveStart := bound(startExpr)
	count, haveCount := bound(countExpr)
	if !haveStart || !haveCount || count == 0 || start > src.array.length || count > src.array.length-start {
		return nil
	}
	part := *src.array
	part.offset += start * src.stride()
	part.length = count
	// Use a single unshifted ADD immediate for the SP-relative address.
	if g.slotMem(part.offset).Offset > 4095 {
		return nil
	}
	return &part
}

// lowerRecordDeclaration lowers `p: Point = Point { x: e, … }` (every field
// stored at its offset) or `p: Point = q` (a slot-wise copy). A record
// without an initializer is left to the C backend, which leaves it
// uninitialized — no semantics are invented here.
func (g *generator) lowerRecordDeclaration(s *ast.VariableDeclaration, typeName string) error {
	if err := g.lowerRecordDeclarationInto(s, typeName); err != nil {
		return err
	}
	// The record's memory is initialized: its register-resident fields
	// take their values from it (nativegen/fields.go).
	return g.reloadPromoted(s.Name.Value)
}

func (g *generator) lowerRecordDeclarationInto(s *ast.VariableDeclaration, typeName string) error {
	layout, err := g.layoutOf(typeName)
	if err != nil {
		return err
	}
	// A record with an array field can be as large as an array
	// (MaxInlineBytes): zeroed or filled whole, so declined first.
	if err := g.localBound(s.Name.Value, layout.size, 1); err != nil {
		return err
	}
	if s.Value == nil {
		// Value-less storage is zero (docs/spec/90-backend.md §6: the C
		// emitter's `{0}`, the interpreter's zero value): the slots are
		// zero-filled whole, as an owned array's are.
		rec := g.declareRecord(s.Name.Value, layout)
		zero, err := g.alloc(scalars["u64"])
		if err != nil {
			return err
		}
		g.emit("mov", xr(zero), imm(0))
		words := (layout.size + 7) / 8
		if rec.inReg {
			// The result area: a record's size, not whole slots.
			words = layout.size / 8
		}
		for w := int64(0); w < words; w += 2 {
			if w+1 < words {
				g.zeroPair(zero, g.memOf(rec.loc().plus(8*w)))
			} else {
				g.emit("str", xr(zero), g.memOf(rec.loc().plus(8*w)))
			}
		}
		if rec.inReg {
			off := 8 * words
			if off+4 <= layout.size {
				g.emit("str", wr(zero), g.memOf(rec.loc().plus(off)))
				off += 4
			}
			if off+2 <= layout.size {
				g.emit("strh", wr(zero), g.memOf(rec.loc().plus(off)))
				off += 2
			}
			if off+1 <= layout.size {
				g.emit("strb", wr(zero), g.memOf(rec.loc().plus(off)))
			}
		}
		g.release(zero)
		return nil
	}
	if literal, isLiteral := s.Value.(*ast.RecordLiteral); isLiteral {
		if literal.TypeName != nil && literal.TypeName.Value != typeName {
			return unsupported("a %s literal for the %s local %s", literal.TypeName.Value, typeName, s.Name.Value)
		}
		_, err := g.fillRecord(layout, literal, s.Name.Value)
		return err
	}
	if call, isCall := s.Value.(*ast.InvocationExpression); isCall && layout.size > 16 && g.callReturns(call, typeName) {
		// `y: Big = f(x)`: the callee writes the fresh local through x8;
		// the storage is reserved before the arguments evaluate and bound
		// after (an argument may name an outer binding of the same name).
		rec := g.allocRecord(layout)
		if s.Name.Value == g.returnSlot && layout == g.resultRecord {
			rec = &recordLocal{inReg: true, reg: g.resultAreaReg, layout: layout}
		}
		if _, err := g.callWith(call, rec, false); err != nil {
			return err
		}
		g.bindRecord(s.Name.Value, rec)
		return nil
	}
	// A copy of another record value: a local, a parameter, a call's
	// result, a variant literal.
	src, err := g.recordValueAs(s.Value, layout)
	if err != nil {
		return err
	}
	if src.layout != layout {
		return unsupported("the %s local %s initialized from a %s", typeName, s.Name.Value, src.layout.name)
	}
	rec := g.declareRecord(s.Name.Value, layout)
	// A return-slot local initialized from a by-reference parameter copies
	// even where a caller passed one storage as both (destination passing,
	// aliasSafeCall) and the copy is an identity: the verifier reads the
	// result area as memory of its own that every field must reach.
	err = g.copyRecord(rec, src)
	g.releaseTemps(src.temps)
	return err
}

// aliasSafeCall reports that a call's record result may be written into
// the storage of the variable name while name is also among the call's
// arguments: the callee never reads a parameter bound to name after it
// starts writing its result area. A callee that builds its result in a
// frame local and copies it out at its end writes the area only after
// every read. A callee that builds its result in place (returnSlotLocal)
// writes the area from its first statement, so a parameter bound to
// name must be mentioned exactly once, as the whole initializer of that
// return-slot local — the copy that is an identity when the two alias,
// and which the callee skips then (lowerRecordDeclarationInto).
func (g *generator) aliasSafeCall(call *ast.InvocationExpression, name string) bool {
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return false
	}
	callee, known := g.functions[g.calleeName(ident)]
	if !known || callee == nil || callee.Body == nil || len(callee.Parameters) != len(call.Arguments) {
		return false
	}
	slot := returnSlotLocal(callee)
	for i, arg := range call.Arguments {
		if !isName(arg, name) {
			continue
		}
		p := callee.Parameters[i]
		if p == nil || p.Name == nil {
			return false
		}
		if slot == "" {
			continue // written only by the copy-out at the end
		}
		mentions := 0
		walk(callee.Body, func(n ast.Node) {
			if id, isId := n.(*ast.Identifier); isId && id.Value == p.Name.Value {
				mentions++
			}
		})
		initializer := false
		if block, isBlock := callee.Body.(*ast.BlockExpression); isBlock && block.Block != nil {
			for _, stmt := range block.Block.Statements {
				if decl, isDecl := stmt.(*ast.VariableDeclaration); isDecl && decl.Name != nil && decl.Name.Value == slot {
					initializer = isName(decl.Value, p.Name.Value)
					break
				}
			}
		}
		if mentions != 1 || !initializer {
			return false
		}
	}
	return true
}

// callReturns reports a call to a program function whose declared result
// is the named record type.
func (g *generator) callReturns(call *ast.InvocationExpression, typeName string) bool {
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return false
	}
	callee, known := g.functions[g.calleeName(ident)]
	if !known || callee.ReturnType == nil {
		return false
	}
	name, isRecord := g.recordTypeName(callee.ReturnType)
	return isRecord && name == typeName
}

// readsInPlace reports a by-reference argument the callee only reads: its
// body never assigns, borrows, or addresses the parameter (and is a body,
// not an extern or a unit), and no parameter of the callee is a writable
// span, through which the callee could reach the caller's storage. The
// caller then passes the address of its own storage instead of a copy's
// (docs/spec/94-assembler.md §9 "Copies at the boundary";
// Oak.BoundaryCopies.read_in_place).
func (g *generator) readsInPlace(callee *ast.FunctionStatement, param *ast.FunctionParameter) bool {
	if callee.Body == nil || callee.ExternSymbol != "" || param.Name == nil || recordParamTouched(callee, param.Name.Value) {
		return false
	}
	for _, q := range callee.Parameters {
		if sp, isSpan := g.spanTypeOf(q.Type); isSpan && sp.writable {
			return false
		}
	}
	return true
}

// copyRecord copies a record slot-wise (the padding travels too, as the C
// struct assignment copies it).
func (g *generator) copyRecord(dst, src *recordLocal) error {
	return g.copyBytes(dst.loc(), src.loc(), dst.layout.size)
}

// fieldLoad reads a scalar field into a fresh register at its type: a Bool
// field is the 4-byte C enum holding 0 or 1, so its load is a 32-bit `ldr`.
func (g *generator) fieldLoad(sc *scalarPlace) (int, error) {
	r, err := g.alloc(sc.typ)
	if err != nil {
		return 0, err
	}
	load := loadOf(sc.typ)
	size := int64(sc.typ.bits / 8)
	if sc.typ.isBool {
		load, size = "ldr", 4
	}
	mem, temp, err := g.reachable(sc.loc(), size)
	if err != nil {
		return 0, err
	}
	if sc.typ.isVec {
		// A vector field moves whole through its q register.
		g.emit("ldr", qreg(r-vecBase), mem)
	} else {
		g.emit(load, reg(r, sc.typ), mem)
	}
	if temp >= 0 {
		g.release(temp)
	}
	return r, nil
}

// fieldStore writes a normalized value of the field's type.
func (g *generator) fieldStore(sc *scalarPlace, r int) error {
	store := storeOf(sc.typ)
	size := int64(sc.typ.bits / 8)
	if sc.typ.isBool {
		store, size = "str", 4
	}
	mem, temp, err := g.reachable(sc.loc(), size)
	if err != nil {
		return err
	}
	if sc.typ.isVec {
		g.emit("str", qreg(r-vecBase), mem)
	} else {
		g.emit(store, reg(r, sc.typ), mem)
	}
	if temp >= 0 {
		g.release(temp)
	}
	return nil
}

// fieldOperand resolves `p.f` (through any nesting) to a scalar field.
func (g *generator) fieldOperand(e *ast.IndexExpression) (*scalarPlace, error) {
	p, err := g.placeOf(e)
	if err != nil {
		return nil, err
	}
	if p.sc == nil {
		return nil, unsupported("%s is not a scalar field", e.String())
	}
	return p.sc, nil
}

// recordsMentionFloat reports a record local whose type has a float field:
// the vector file's save area is then reserved up front like any float use.
func (g *generator) recordsMentionFloat(fn *ast.FunctionStatement) bool {
	found := false
	walk(fn.Body, func(n ast.Node) {
		decl, isDecl := n.(*ast.VariableDeclaration)
		if !isDecl || decl.Type == nil {
			return
		}
		if name, isRecord := g.recordTypeName(decl.Type); isRecord {
			if layout, err := g.layoutOf(name); err == nil && layout.hasFloat {
				found = true
			}
			return
		}
		if g.isArrayType(decl.Type) {
			if _, elemLayout, _, err := g.arrayTypeOf(decl.Type); err == nil && elemLayout != nil && elemLayout.hasFloat {
				found = true
			}
		}
	})
	return found
}

// lowerRecordArrayDeclaration lowers `pool: [N]Rec` (zero-filled, as the C
// backend's `{0}`) or `pool: [N]Rec = [r0, …]` (each element copied in).
func (g *generator) lowerRecordArrayDeclaration(s *ast.VariableDeclaration, elemLayout *recordLayout, length int64) error {
	if err := g.arrayBound(s.Name.Value, length, elemLayout.size); err != nil {
		return err
	}
	if elemLayout.hasFloat {
		g.usedFloat = true
	}
	arr := &arrayLocal{offset: 8 * g.nslots, elemLayout: elemLayout, length: length}
	g.frameObjects = append(g.frameObjects, machine.FrameObject{Offset: 8 * g.nslots, Size: (length*elemLayout.size + 7) / 8 * 8})
	g.nslots += (length*elemLayout.size + 7) / 8
	if s.Value == nil {
		zero, err := g.alloc(scalars["u64"])
		if err != nil {
			return err
		}
		g.emit("mov", xr(zero), imm(0))
		words := (length*elemLayout.size + 7) / 8
		for w := int64(0); w < words; w += 2 {
			if w+1 < words {
				g.zeroPair(zero, g.slotMem(arr.offset+8*w))
			} else {
				g.emit("str", xr(zero), g.slotMem(arr.offset+8*w))
			}
		}
		g.release(zero)
		g.bindArray(s.Name.Value, arr)
		return nil
	}
	literal, isLiteral := s.Value.(*ast.ArrayLiteral)
	if !isLiteral {
		return unsupported("an array of records initialized from %s", s.Value.String())
	}
	if int64(len(literal.Elements)) != length {
		return unsupported("an array literal of %d elements for [%d]%s", len(literal.Elements), length, elemLayout.name)
	}
	for i, element := range literal.Elements {
		src, err := g.recordValueAs(element, elemLayout)
		if err != nil {
			return err
		}
		if src.layout != elemLayout {
			return unsupported("a %s element in [%d]%s", src.layout.name, length, elemLayout.name)
		}
		if err := g.copyBytes(slotLoc(arr.offset+int64(i)*elemLayout.size), src.loc(), elemLayout.size); err != nil {
			return err
		}
		g.releaseTemps(src.temps)
	}
	g.bindArray(s.Name.Value, arr)
	return nil
}

// storeOf is the whole-element store of a type.
func storeOf(s scalar) string {
	switch {
	case s.isFloat || s.bits >= 32:
		return "str"
	case s.bits == 16:
		return "strh"
	default:
		return "strb"
	}
}

// loadOf is the whole-element load of a type, zero- or sign-extending as the
// element type reads in C.
func loadOf(s scalar) string {
	switch {
	case s.isFloat || s.bits >= 32:
		return "ldr"
	case s.bits == 16 && s.signed:
		return "ldrsh"
	case s.bits == 16:
		return "ldrh"
	case s.signed:
		return "ldrsb"
	default:
		return "ldrb"
	}
}

// declare gives a variable a fresh slot in the current scope.
func (g *generator) declare(name string, s scalar) int64 {
	offset := int64(-1)
	r := -1
	if s.isVec {
		// Prefer a leaf's caller-saved registers under VectorHomes.
		// Calling functions cannot keep full vectors in d8–d15 homes:
		// a callee may clobber their upper halves.
		g.usedFloat = true
		switch {
		case !g.hasCalls && g.leafVectorPool() > 0:
			// These fresh homes exclude the live inputs and v0.
			r, g.leafHomesV = g.leafHomesV[0], g.leafHomesV[1:]
			g.homesUsedV[r] = true
			g.leafVecHomes++
		case !g.hasCalls && len(g.freeCalleeV) > 0:
			r, g.freeCalleeV = g.freeCalleeV[len(g.freeCalleeV)-1], g.freeCalleeV[:len(g.freeCalleeV)-1]
		case !g.hasCalls && g.usedCalleeV < vecCalleeHigh-vecCalleeLow+1:
			r = vecBase + vecCalleeLow + g.usedCalleeV
			g.usedCalleeV++
		case !g.hasCalls && len(g.freeF) > vecTempReserve:
			// No call clobbers the caller-saved vector registers, so a
			// function without calls keeps locals in them too, leaving the
			// deepest expression its temporaries.
			r, g.freeF = g.freeF[0], g.freeF[1:]
		case g.hasCalls && g.vectorHomePool() > 0:
			// A calling function's vector local in a caller-saved vector
			// register (Lane.VectorHomes): saved around a call only when
			// live after it (callerHomesLive), like the scalar homes.
			r, g.callerHomesV = g.callerHomesV[0], g.callerHomesV[1:]
			g.homesUsedV[r] = true
			g.vecHomes++
		case len(g.freeSlots16) > 0:
			offset, g.freeSlots16 = g.freeSlots16[len(g.freeSlots16)-1], g.freeSlots16[:len(g.freeSlots16)-1]
		default:
			if g.nslots%2 != 0 {
				g.nslots++
			}
			offset = 8 * g.nslots
			g.nslots += 2
		}
	} else if s.isFloat {
		g.usedFloat = true
		switch {
		case len(g.freeCalleeV) > 0:
			r, g.freeCalleeV = g.freeCalleeV[len(g.freeCalleeV)-1], g.freeCalleeV[:len(g.freeCalleeV)-1]
		case g.usedCalleeV < vecCalleeHigh-vecCalleeLow+1:
			r = vecBase + vecCalleeLow + g.usedCalleeV
			g.usedCalleeV++
		case len(g.freeSlots8) > 0:
			offset, g.freeSlots8 = g.freeSlots8[len(g.freeSlots8)-1], g.freeSlots8[:len(g.freeSlots8)-1]
		default:
			offset = 8 * g.nslots
			g.nslots++
		}
	} else if !g.hasCalls && len(g.leafHomes) > 0 {
		r = g.leafHomes[0]
		g.leafHomes = g.leafHomes[1:]
		g.homesUsed[r] = true
	} else if g.lv != nil && len(g.callerHomes) > 0 && !g.lv.crossing(name) {
		// Never live across a call: a caller-saved home costs nothing.
		r = g.callerHomes[0]
		g.callerHomes = g.callerHomes[1:]
		g.homesUsed[r] = true
	} else {
		switch {
		case len(g.freeCallee) > 0:
			r, g.freeCallee = g.freeCallee[len(g.freeCallee)-1], g.freeCallee[:len(g.freeCallee)-1]
		case g.usedCallee < calleeHigh-calleeLow+1:
			r = calleeLow + g.usedCallee
			g.usedCallee++
		case len(g.licmReserve) > 0:
			// The loop-invariant pass's reserve yields to a variable that
			// would otherwise take a caller-saved home or a slot.
			r, _ = g.reclaimReserve()
		case len(g.callerHomes) > 0:
			r = g.callerHomes[0]
			g.callerHomes = g.callerHomes[1:]
			g.homesUsed[r] = true
			g.pressure = true
		case len(g.freeSlots8) > 0:
			g.pressure = true
			offset, g.freeSlots8 = g.freeSlots8[len(g.freeSlots8)-1], g.freeSlots8[:len(g.freeSlots8)-1]
		default:
			g.pressure = true
			offset = 8 * g.nslots
			g.nslots++
		}
	}
	g.slots[name], g.types[name], g.regs[name] = offset, s, r
	g.scopes[len(g.scopes)-1][name] = slotBinding{offset: offset, typ: s, reg: r}
	traceSlot("declare", name, offset, r, g.nslots, len(g.freeSlots8))
	g.noteLoopHomes(r)
	return offset
}

// vectorHomePool is the pool of vector homes for a calling function
// (Lane.VectorHomes), built on first demand from the caller-saved vector
// registers beyond what the deepest expression (vecTempReserve) and the
// widest call's vector arguments need as scratch; its size.
func (g *generator) vectorHomePool() int {
	if !g.vectorHomes || g.rvLane || !g.hasCalls {
		return 0
	}
	if !g.vecPoolBuilt {
		g.vecPoolBuilt = true
		reserve := vecTempReserve + g.maxVectorArgs(g.fn.Body)
		if n := len(g.freeF) - reserve; n > 0 {
			g.callerHomesV = append(g.callerHomesV, g.freeF[:n]...)
			g.freeF = g.freeF[n:]
		}
	}
	return len(g.callerHomesV)
}

// leafVectorPool supplies unused argument registers first. A leaf can
// also borrow one scratch register per declaration while enough remain
// for expression evaluation. releaseVectorHome returns it to freeF.
func (g *generator) leafVectorPool() int {
	if !g.vectorHomes || g.rvLane || g.hasCalls {
		return 0
	}
	if !g.leafPoolBuilt {
		g.leafPoolBuilt = true
		params := 0
		for _, p := range g.fn.Parameters {
			if p != nil {
				if s, ok := scalarOf(p.Type); ok && (s.isVec || s.isFloat) {
					params++
				}
			}
		}
		for r := params; r <= 7; r++ {
			if r == 0 {
				continue
			}
			g.leafHomesV = append(g.leafHomesV, vecBase+r)
		}
	}
	if len(g.leafHomesV) == 0 && len(g.freeF) > vecTempReserve {
		g.leafHomesV = append(g.leafHomesV, g.freeF[0])
		g.freeF = g.freeF[1:]
	}
	return len(g.leafHomesV)
}

// releaseVectorHome returns a vector register home to the pool it came
// from: a caller-saved one (v16–v31) to the calling function's home pool
// or a leaf's scratch, a callee-saved one (v8–v15) to freeCalleeV.
func (g *generator) releaseVectorHome(r int) {
	switch {
	case r >= vecBase && r <= vecBase+7 && !g.hasCalls:
		if g.homesUsedV[r] {
			g.leafHomesV = append(g.leafHomesV, r)
		}
	case r >= vecBase+vecScratchLow && r <= vecBase+vecScratchHigh && g.hasCalls:
		g.callerHomesV = append(g.callerHomesV, r)
	case r >= vecBase+vecScratchLow && r <= vecBase+vecScratchHigh:
		g.freeF = append([]int{r}, g.freeF...)
	default:
		g.freeCalleeV = append(g.freeCalleeV, r)
	}
}

// maxVectorArgs is the most vector or float arguments any call in the
// body passes: each is held in a scratch register until moved into
// v0–v7, so that many stay out of the vector home pool.
func (g *generator) maxVectorArgs(body ast.Node) int {
	most := 0
	walk(body, func(n ast.Node) {
		call, isCall := n.(*ast.InvocationExpression)
		if !isCall {
			return
		}
		ident, isIdent := call.Function.(*ast.Identifier)
		if !isIdent {
			return
		}
		callee, known := g.functions[g.calleeName(ident)]
		if !known {
			return
		}
		count := 0
		for _, p := range callee.Parameters {
			if p != nil {
				if s, ok := scalarOf(p.Type); ok && (s.isVec || s.isFloat) {
					count++
				}
			}
		}
		if count > most {
			most = count
		}
	})
	return most
}

// noteLoopHomes adds registers handed out as homes inside the loops being
// lowered to those loops' home sets.
func (g *generator) noteLoopHomes(regs ...int) {
	if g.loopHomes == nil {
		return
	}
	for _, head := range g.openLoops {
		set := g.loopHomes[head]
		if set == nil {
			set = map[int]bool{}
			g.loopHomes[head] = set
		}
		for _, r := range regs {
			if r >= 0 && r < vecBase {
				set[r] = true
			}
		}
	}
}

// liveHomes is the set of general registers the variables in scope live
// in: scalar homes, a span local's base and length registers (the length
// register is also the checker's fact carrier for the span), and a record
// local parked in a register.
func (g *generator) liveHomes() map[int]bool {
	homes := map[int]bool{}
	for _, r := range g.regs {
		if r >= 0 && r < vecBase {
			homes[r] = true
		}
	}
	for _, sp := range g.spans {
		if sp.baseReg >= 0 {
			homes[sp.baseReg] = true
		}
		if sp.lenReg >= 0 {
			homes[sp.lenReg] = true
		}
	}
	for _, rec := range g.records {
		if rec != nil && rec.inReg && rec.reg >= 0 && rec.reg < vecBase {
			homes[rec.reg] = true
		}
	}
	return homes
}

// reclaimReserve hands back the last callee-saved register reserved for
// the loop-invariant pass (docs/spec/94-assembler.md §9 "The register
// budget"): a declaration that would otherwise refuse the body, or fall to
// a slot, takes it, and the pass hoists into what remains. The register
// is already counted in usedCallee, so the prologue saves it either way.
func (g *generator) reclaimReserve() (int, bool) {
	if len(g.licmReserve) == 0 {
		return 0, false
	}
	r := g.licmReserve[len(g.licmReserve)-1]
	g.licmReserve = g.licmReserve[:len(g.licmReserve)-1]
	return r, true
}

// takeCalleePair claims two callee-saved registers for a span local's
// base and length: the unclaimed ones, then the invariant pass's reserve.
func (g *generator) takeCalleePair() (base, length int, ok bool) {
	if g.usedCallee+2 <= calleeHigh-calleeLow+1 {
		base, length = calleeLow+g.usedCallee, calleeLow+g.usedCallee+1
		g.usedCallee += 2
		return base, length, true
	}
	if g.usedCallee+1 <= calleeHigh-calleeLow+1 && len(g.licmReserve) >= 1 {
		base = calleeLow + g.usedCallee
		g.usedCallee++
		length, _ = g.reclaimReserve()
		return base, length, true
	}
	if len(g.licmReserve) >= 2 {
		base, _ = g.reclaimReserve()
		length, _ = g.reclaimReserve()
		return base, length, true
	}
	return 0, 0, false
}

// declareAt binds a variable to a specific register. An incoming vector
// parameter already has a binding in the assembly contract.
func (g *generator) declareAt(name string, s scalar, r int) {
	if s.isVec {
		g.usedFloat = true
		g.leafVecHomes++
	} else {
		g.homesUsed[r] = true
	}
	g.slots[name], g.types[name], g.regs[name] = -1, s, r
	g.scopes[len(g.scopes)-1][name] = slotBinding{offset: -1, typ: s, reg: r}
	g.noteLoopHomes(r)
}

// slotMem is the frame address of a slot: past the [x29, x30] pair and the
// callee-saved save area.
func (g *generator) slotMem(offset int64) asm.Memory {
	return mem(g.saveBase() + g.saveArea + g.saveAreaV + offset)
}

// ---- types --------------------------------------------------------------

// typeOf infers an expression's type in the subset; hint is the type the
// context expects (a literal takes it).
func (g *generator) typeOf(expr ast.Expression, hint *scalar) (scalar, error) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		if hint != nil && !hint.isFloat {
			return *hint, nil
		}
		return scalars["i32"], nil
	case *ast.FloatLiteral:
		if hint != nil && hint.isFloat {
			return *hint, nil
		}
		if name, known := g.tc.ArithmeticType(e.Token); known && typechecker.IsFloatName(name) {
			return scalars[name], nil
		}
		return scalars["f64"], nil
	case *ast.Boolean:
		return scalars["Bool"], nil
	case *ast.Identifier:
		if s, ok := g.types[e.Value]; ok {
			return s, nil
		}
		if c, isConst := g.constantOf(e.Value); isConst {
			return scalars[c.Type], nil
		}
		if _, typ, isGlobal := g.globalOf(e.Value); isGlobal {
			return typ, nil
		}
		return scalar{}, unsupported("identifier %s", e.Value)
	case *ast.InfixExpression:
		switch e.Operator {
		case "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return scalars["Bool"], nil
		case "<<", ">>":
			if width, known := g.tc.ShiftWidth(e.Token); known {
				return scalars["u"+strconv.Itoa(width)], nil
			}
			return g.typeOf(e.Left, hint)
		}
		if name, known := g.tc.ArithmeticType(e.Token); known {
			if s, ok := scalars[name]; ok {
				return s, nil
			}
			return scalar{}, unsupported("arithmetic on %s", name)
		}
		// A literal-only expression carries no record: the context types
		// it, as it types a literal. Beside a typed operand a literal-only
		// one takes that operand's type (typechecker.checkInfixExpression):
		// `7 | x` over a u64 `x` is a u64, where the left operand's own
		// reading made it an i32.
		if literalOnly(e.Left) && !literalOnly(e.Right) {
			if right, err := g.typeOf(e.Right, hint); err == nil {
				return right, nil
			}
		}
		left, err := g.typeOf(e.Left, hint)
		if err == nil {
			return left, nil
		}
		return g.typeOf(e.Right, hint)
	case *ast.PrefixExpression:
		if e.Operator == "!" {
			return scalars["Bool"], nil
		}
		if lit, isLiteral := e.Right.(*ast.IntegerLiteral); isLiteral && e.Operator == "-" && hint != nil && !hint.isFloat {
			// A negated literal is one constant typed by its context, as the
			// checker's own literal rule reads it (typechecker.checkPrefixExpression);
			// the negation's recorded width is the operand literal's default
			// type, which a literal beyond `int` does not fit.
			_ = lit
			return *hint, nil
		}
		if name, known := g.tc.ArithmeticType(e.Token); known {
			if s, ok := scalars[name]; ok {
				return s, nil
			}
		}
		return g.typeOf(e.Right, hint)
	case *ast.IndexExpression:
		if e.Dot {
			base, err := g.recordLayoutOfExpr(e.Left)
			if err != nil {
				return scalar{}, err
			}
			name, isName := e.Index.(*ast.Identifier)
			if !isName {
				return scalar{}, unsupported("a field access %s", e.String())
			}
			field, has := base.fields[name.Value]
			if !has || field.kind != fieldScalar {
				return scalar{}, unsupported("%s is not a scalar field", e.String())
			}
			return field.typ, nil
		}
		if elem, _, _, isArray := g.staticArrayOf(e.Left); isArray {
			return elem, nil
		}
		sp, err := g.spanOperand(e.Left)
		if err != nil {
			return scalar{}, err
		}
		return sp.elem, nil
	case *ast.InvocationExpression:
		if member, isSimd := simdCallee(e); isSimd {
			return g.simdResultType(member, e.Arguments)
		}
		if member, isLibrary := libraryMember(e); isLibrary {
			return instructionFunctionType(member)
		}
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return scalar{}, unsupported("a call through a value")
		}
		if ident.Value == "len" && len(e.Arguments) == 1 {
			if _, _, _, isArray := g.staticArrayOf(e.Arguments[0]); isArray {
				return scalars["u32"], nil
			}
			if _, err := g.spanOperand(e.Arguments[0]); err != nil {
				return scalar{}, err
			}
			return scalars["u32"], nil
		}
		if spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value); isAtomic {
			if !spec.ReturnsValue() {
				return scalar{}, unsupported("the atomic %s in value position", ident.Value)
			}
			return g.atomicCellType(e.Arguments[0])
		}
		if s, isConv := scalars[ident.Value]; isConv && len(e.Arguments) == 1 && ident.Value != "byte" {
			return s, nil
		}
		if target, op, source, isConv := typechecker.ConversionParts(ident.Value); isConv && len(e.Arguments) == 1 {
			t, okT := scalars[target]
			src, okS := scalars[source]
			if !okT || !okS {
				return scalar{}, unsupported("a conversion between %s and %s", source, target)
			}
			switch {
			case op == "trunc" || op == "bits":
			case op == "round" && t.isFloat:
			case op == "saturating" && src.isFloat && !t.isFloat:
			default:
				return scalar{}, unsupported("a %s conversion", op)
			}
			return t, nil
		}
		if typechecker.FloatIntrinsicName(ident.Value) {
			if _, shadowed := g.functions[ident.Value]; !shadowed {
				name, known := g.tc.ArithmeticType(e.Token)
				if !known || !typechecker.IsFloatName(name) {
					return scalar{}, unsupported("the intrinsic %s without a recorded width", ident.Value)
				}
				if _, ok := floatIntrinsicOps[ident.Value]; !ok {
					return scalar{}, unsupported("the intrinsic %s", ident.Value)
				}
				return scalars[name], nil
			}
		}
		if callee, ok := g.functions[g.calleeName(ident)]; ok {
			if callee.ReturnType == nil || callee.ReturnType.String() == "()" {
				return scalar{}, unsupported("a call to %s (no result) in value position", ident.Value)
			}
			if s, ok := scalarOf(callee.ReturnType); ok {
				return s, nil
			}
			return scalar{}, unsupported("a call to %s returning %s", ident.Value, callee.ReturnType.String())
		}
		return scalar{}, unsupported("a call to %s", ident.Value)
	case *ast.MatchExpression:
		if len(e.Arms) == 0 {
			return scalar{}, unsupported("a match without arms")
		}
		first := e.Arms[0].Body
		if whenTrue, _, ok := boolConditional(e); ok {
			first = whenTrue
		}
		typ, err := g.typeOf(first, hint)
		if err != nil {
			return scalar{}, err
		}
		return g.joinArmTypes(e, first, typ, hint)
	case *ast.BlockExpression:
		if r := e.Result(); r != nil {
			return g.typeOf(r, hint)
		}
		return scalar{}, unsupported("a block without a result")
	}
	return scalar{}, unsupported("%T", expr)
}

// joinArmTypes is the type of a conditional whose first arm has the type
// typ: the type every arm widens into (docs/spec/20-types.md section
// 11.1). The arms of `c ? n | x` with an i32 `n` and an i64 `x` are an
// i64: read at the first arm's type the conditional cut `x` to 32 bits
// and extended what was left. A literal takes the type of the arms beside
// it, and an arm with no type of its own (one that leaves the function)
// has no say. Arms neither of which widens into the other are outside the
// subset.
func (g *generator) joinArmTypes(match *ast.MatchExpression, first ast.Expression, typ scalar, hint *scalar) (scalar, error) {
	literal := func(arm ast.Expression) bool {
		if prefix, isPrefix := arm.(*ast.PrefixExpression); isPrefix {
			arm = prefix.Right
		}
		_, isLiteral := arm.(*ast.IntegerLiteral)
		return isLiteral
	}
	settled := !literal(first)
	for _, arm := range match.Arms {
		if arm == nil || arm.Body == nil || arm.Body == first || literal(arm.Body) {
			continue
		}
		other, err := g.typeOf(arm.Body, hint)
		if err != nil {
			continue
		}
		switch {
		case other == typ, other.bits == typ.bits && other.signed == typ.signed && other.isBool == typ.isBool &&
			other.isFloat == typ.isFloat && other.isVec == typ.isVec && other.lanes == typ.lanes && other.laneFloat == typ.laneFloat:
		case !settled, implicitlyWidens(typ, other), floatWidens(typ, other):
			typ = other
		case implicitlyWidens(other, typ), floatWidens(other, typ):
		default:
			return scalar{}, unsupported("a conditional whose arms are %s and %s", typ.name, other.name)
		}
		settled = true
	}
	return typ, nil
}

// ---- the body -------------------------------------------------------------

// lowerBody lowers the function body; the result (if any) ends in w0/x0
// and control reaches ret with the frame released.
func (g *generator) lowerBody(body ast.Expression) ([]asm.Item, error) {
	retLabel := g.newLabel("ret")
	trapLabel := g.newLabel("trap")
	g.trap = trapLabel
	switch b := body.(type) {
	case *ast.BlockExpression:
		if b.Block == nil {
			return nil, unsupported("an empty body")
		}
		if err := g.lowerStatements(b.Block.Statements, true, retLabel); err != nil {
			return nil, err
		}
	default:
		if g.resultRecord != nil {
			if err := g.resultRecordExpr(body); err != nil {
				return nil, err
			}
			break
		}
		if g.result == nil {
			return nil, unsupported("an expression body in a function without a result")
		}
		if err := g.resultExpr(body); err != nil {
			return nil, err
		}
	}
	if g.never {
		// The body ended in an exception return: nothing falls through to
		// a ret (the checker refuses one from a never function).
		if !g.terminated {
			return nil, unsupported("a never function whose body does not end in an exception return")
		}
		if g.usedTrap {
			g.label(trapLabel)
			g.emit("brk", imm(1))
		}
		return g.items, nil
	}
	if g.reachesJoin(retLabel) {
		g.label(retLabel)
		g.releaseFrame()
		g.emit("ret")
	}
	g.emitSiblingExits()
	if g.usedTrap {
		g.label(trapLabel)
		g.emit("brk", imm(1))
	}
	return g.items, nil
}

func (g *generator) checkStackParamOffsets(fn *ast.FunctionStatement, frame int64) error {
	for _, p := range fn.Parameters {
		place, onStack := g.stackParams[p.Name.Value]
		if !onStack {
			continue
		}
		at := frame + place.Offset
		if rp, isRecord := g.recordParams[p.Name.Value]; isRecord {
			maxAt := at
			if !rp.inPlace && !rp.indirect && rp.regs > 1 {
				maxAt += int64(8 * (rp.regs - 1))
			}
			if maxAt > 32760 {
				return unsupported("stack parameter %s at frame offset %d exceeds ldr immediate", p.Name.Value, maxAt)
			}
			continue
		}
		if _, isSpan := g.spans[p.Name.Value]; isSpan {
			if at > 32760 || at+8 > 16380 {
				return unsupported("stack parameter %s at frame offset %d exceeds ldr immediate", p.Name.Value, at+8)
			}
			continue
		}
		if s, ok := scalarOf(p.Type); ok && (s.isVec || s.isFloat) {
			maxOff := int64(65520)
			if !s.isVec {
				if s.wide() {
					maxOff = 32760
				} else {
					maxOff = 16380
				}
			}
			if at > maxOff {
				return unsupported("stack parameter %s at frame offset %d exceeds ldr immediate", p.Name.Value, at)
			}
			continue
		}
		s, _ := scalarOf(p.Type)
		maxOff := int64(16380)
		switch {
		case s.isBool || s.bits == 32:
		case s.bits == 8:
			maxOff = 4095
		case s.bits == 16:
			maxOff = 8190
		default:
			maxOff = 32760
		}
		if at > maxOff {
			return unsupported("stack parameter %s at frame offset %d exceeds load immediate", p.Name.Value, at)
		}
	}
	return nil
}

func (g *generator) releaseFrame() {
	frame := g.frameSize()
	for i := 0; i < g.usedCalleeV; i += 2 {
		offset := g.saveBaseV() + int64(8*i)
		if i+1 < g.usedCalleeV && pairable(mem(offset)) {
			g.emit("ldp", dr(vecCalleeLow+i), dr(vecCalleeLow+i+1), mem(offset))
		} else if i+1 < g.usedCalleeV {
			g.emit("ldr", dr(vecCalleeLow+i), mem(offset))
			g.emit("ldr", dr(vecCalleeLow+i+1), mem(offset+8))
		} else {
			g.emit("ldr", dr(vecCalleeLow+i), mem(offset))
		}
	}
	for i := 0; i < g.usedCallee; i += 2 {
		offset := g.saveBase() + int64(8*i)
		if i+1 < g.usedCallee && pairable(mem(offset)) {
			g.emit("ldp", xr(calleeLow+i), xr(calleeLow+i+1), mem(offset))
		} else if i+1 < g.usedCallee {
			g.emit("ldr", xr(calleeLow+i), mem(offset))
			g.emit("ldr", xr(calleeLow+i+1), mem(offset+8))
		} else {
			g.emit("ldr", xr(calleeLow+i), mem(offset))
		}
	}
	if g.hasCalls {
		if pairable(mem(g.outgoing)) {
			g.emit("ldp", xr(29), xr(30), mem(g.outgoing))
		} else {
			g.emit("ldr", xr(29), mem(g.outgoing))
			g.emit("ldr", xr(30), mem(g.outgoing+8))
		}
	}
	if frame > 0 {
		g.emit("add", sp(), sp(), imm(frame))
	}
}

// moveResult places a value in the result register.
func (g *generator) moveResult(r int, s scalar) {
	if s.isVec {
		g.vmove(0, r-vecBase)
		return
	}
	if s.isFloat {
		g.emit("fmov", reg(vecBase, s), reg(r, s))
		return
	}
	g.emit("mov", reg(0, s), reg(r, s))
}

// lowerStatements lowers a block; in a function body the last expression
// statement is the result.
func (g *generator) lowerStatements(stmts []ast.Statement, functionBody bool, retLabel string) error {
	return g.lowerStatementList(stmts, functionBody, retLabel, nil)
}

// lowerStatementsBefore lowers a list whose scope continues into `trailing`
// (a block's result expression): a local the trailing node mentions is
// not released within the list.
func (g *generator) lowerStatementsBefore(stmts []ast.Statement, trailing ast.Node) error {
	return g.lowerStatementList(stmts, false, "", trailing)
}

func (g *generator) lowerStatementList(stmts []ast.Statement, functionBody bool, retLabel string, trailing ast.Node) error {
	// Parameter homes share the outermost scope with the function body.
	// A calling function can release its callee-saved scalar homes after
	// their last complete statement, including any nested loops. A tail
	// self-call re-enters the body through the original parameter homes.
	var params []string
	if functionBody && g.lv != nil {
		recursive := false
		for call := range g.lv.calls {
			if name, ok := call.Function.(*ast.Identifier); ok && name.Value == g.fn.Name.Value {
				recursive = true
				break
			}
		}
		if !recursive {
			for _, param := range g.fn.Parameters {
				name := param.Name.Value
				if r, ok := g.regs[name]; ok && r >= calleeLow && r <= calleeHigh {
					params = append(params, name)
				}
			}
		}
	}
	release := lastUseOrder(lastUses(stmts, trailing, params...), len(stmts))
	for i := 0; i < len(stmts); i++ {
		stmt := stmts[i]
		last := functionBody && i == len(stmts)-1
		g.line = statementLine(stmt)
		if combine, ok := g.horizontalReduction(stmts[i:]); ok {
			if err := g.lowerHorizontalReduction(combine); err != nil {
				return err
			}
			// All three source statements remain the verifier's reference.
			// Their operands must stay live until the whole combine finishes.
			for j := i; j < i+3; j++ {
				g.releaseNames(release[j])
			}
			i += 2
			continue
		}
		if err := g.lowerStatement(stmt, last, retLabel); err != nil {
			return err
		}
		g.releaseNames(release[i])
	}
	if functionBody && (g.result != nil || g.resultRecord != nil) {
		if len(stmts) == 0 {
			return unsupported("an empty body with a result")
		}
		if es, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement); !ok || es.Discard {
			return unsupported("a body whose last statement is not its result")
		}
	}
	return nil
}

// lowerStatement lowers one statement of a block; last marks the function
// body's result statement.
func (g *generator) lowerStatement(stmt ast.Statement, last bool, retLabel string) error {
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		if elem, length, isArray := arrayOf(s.Type); isArray {
			if err := g.lowerArrayDeclaration(s, elem, length); err != nil {
				return err
			}
			return nil
		}
		if s.Type != nil && g.isArrayType(s.Type) {
			_, elemLayout, length, err := g.arrayTypeOf(s.Type)
			if err != nil {
				return err
			}
			if err := g.lowerRecordArrayDeclaration(s, elemLayout, length); err != nil {
				return err
			}
			return nil
		}
		if typeName, isRecord := g.recordTypeName(s.Type); isRecord {
			if err := g.lowerRecordDeclaration(s, typeName); err != nil {
				return err
			}
			return nil
		}
		if target, isSpan := g.spanTypeOf(s.Type); isSpan {
			if err := g.lowerSpanDeclaration(s, target); err != nil {
				return err
			}
			return nil
		}
		if s.Value == nil {
			return unsupported("a local without an initializer")
		}
		var typ scalar
		if s.Type != nil {
			t, ok := scalarOf(s.Type)
			if !ok {
				return unsupported("a local of type %s", s.Type.String())
			}
			typ = t
		} else {
			t, err := g.typeOf(s.Value, nil)
			if err != nil {
				return err
			}
			typ = t
		}
		r, err := g.expr(s.Value, &typ)
		if err != nil {
			return err
		}
		g.declare(s.Name.Value, typ)
		g.assignVar(s.Name.Value, r)
	case *ast.AssignmentStatement:
		if sa, isScalar := g.scalarArrays[s.Name.Value]; isScalar {
			// `m = [16]u32{ m[2], … }`: a replaced array assigned whole from
			// a literal, element by element (nativegen/scalar_arrays.go).
			return g.assignScalarArray(sa, s)
		}
		if dst, isRecord := g.records[s.Name.Value]; isRecord {
			if call, isCall := s.Value.(*ast.InvocationExpression); isCall && dst.layout.size > 16 && !dst.readOnly && !dst.paramRef && g.callReturns(call, dst.layout.name) && g.aliasSafeCall(call, s.Name.Value) {
				// `next = f(next, …)`: the callee writes its result into
				// the variable's own storage — no temporary, no copy —
				// where it cannot observe that the result area is also its
				// argument (aliasSafeCall; docs/spec/94-assembler.md §9
				// "Copies at the boundary", destination passing).
				if _, err := g.callWith(call, dst, false); err != nil {
					return err
				}
				return g.reloadPromoted(s.Name.Value)
			}
			// `q = p` / `q = f(p)` / `q = .Some(x)`: a whole-record copy.
			from, err := g.recordValueAs(s.Value, dst.layout)
			if err != nil {
				return err
			}
			if from.layout != dst.layout {
				return unsupported("an assignment of a %s to the %s %s", from.layout.name, dst.layout.name, s.Name.Value)
			}
			if err := g.copyRecord(dst, from); err != nil {
				return err
			}
			g.releaseTemps(from.temps)
			return g.reloadPromoted(s.Name.Value)
		}
		if arr, isArray := g.arrays[s.Name.Value]; isArray {
			// `h = f(h)`: a whole owned array of scalars assigned as a value.
			dst, isValue := g.arrayAsRecord(arr)
			if !isValue {
				return unsupported("an assignment to the array %s", s.Name.Value)
			}
			if dst.readOnly {
				return unsupported("an assignment to the read-only array %s", s.Name.Value)
			}
			if source, isPermutation := g.selfPermutation(s.Name.Value, arr, s.Value); isPermutation {
				return g.lowerSelfPermutation(arr, source)
			}
			from, err := g.recordValueAs(s.Value, dst.layout)
			if err != nil {
				return err
			}
			if from.layout != dst.layout {
				return unsupported("an assignment of a %s to the %s %s", from.layout.name, dst.layout.name, s.Name.Value)
			}
			if err := g.copyRecord(dst, from); err != nil {
				return err
			}
			g.releaseTemps(from.temps)
			return nil
		}
		typ, ok := g.types[s.Name.Value]
		if !ok {
			global, globalType, isGlobal := g.globalOf(s.Name.Value)
			if !isGlobal {
				return unsupported("an assignment to %s", s.Name.Value)
			}
			// `G = e`: the global's cell written through its address.
			r, err := g.expr(s.Value, &globalType)
			if err != nil {
				return err
			}
			if err := g.globalStore(s.Name.Value, global, globalType, r); err != nil {
				return err
			}
			g.release(r)
			return nil
		}
		r, err := g.expr(s.Value, &typ)
		if err != nil {
			return err
		}
		g.assignVar(s.Name.Value, r)
		g.killLoopFacts(s.Name.Value)
	case *ast.IndexAssignmentStatement:
		if err := g.elementStore(s); err != nil {
			return err
		}
	case *ast.WhileStatement:
		if err := g.lowerWhile(s); err != nil {
			return err
		}
	case *ast.IfStatement:
		if err := g.lowerIf(s); err != nil {
			return err
		}
	case *ast.BreakStatement:
		if len(g.loops) == 0 {
			return unsupported("break outside a loop")
		}
		g.emit("b", asm.Symbol{Name: g.loops[len(g.loops)-1]})
	case *ast.BlockStatement:
		g.pushScope()
		err := g.lowerStatements(s.Statements, false, "")
		g.popScope()
		if err != nil {
			return err
		}
	case *ast.ExpressionStatement:
		if last && !s.Discard {
			if g.resultRecord != nil {
				if err := g.resultRecordExpr(s.Expression); err != nil {
					return err
				}
				return nil
			}
			if g.result == nil {
				// A unit function whose last statement is an expression:
				// a call, an assert, or a conditional or match in
				// statement position.
				if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
					return g.lowerConditionalStatement(match)
				}
				if err := g.effect(s.Expression); err != nil {
					return err
				}
				return nil
			}
			if err := g.resultExpr(s.Expression); err != nil {
				return err
			}
			return nil
		}
		if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch {
			if err := g.lowerConditionalStatement(match); err != nil {
				return err
			}
			return nil
		}
		if err := g.effect(s.Expression); err != nil {
			return err
		}
	default:
		return unsupported("%T", stmt)
	}
	return nil
}

// effect evaluates an expression for its effects: a call, or assert.
func (g *generator) effect(expr ast.Expression) error {
	call, isCall := expr.(*ast.InvocationExpression)
	if !isCall {
		return unsupported("an expression statement that is not a call")
	}
	if member, isSimd := simdCallee(call); isSimd {
		r, err := g.simdOp(member, call.Arguments)
		if err != nil {
			return err
		}
		if r >= 0 {
			g.release(r)
		}
		return nil
	}
	if member, isLibrary := libraryMember(call); isLibrary {
		return g.instructionEffect(member, call)
	}
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return unsupported("a call through a value")
	}
	if ident.Value == "assert" && len(call.Arguments) == 1 {
		g.usedTrap = true
		return g.conditionBranch(call.Arguments[0], g.trap, true)
	}
	if spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value); isAtomic {
		// A store, a fence, or a read-modify-write whose result is dropped.
		r, err := g.atomic(call, spec, true)
		if err != nil {
			return err
		}
		if r >= 0 {
			g.release(r)
		}
		return nil
	}
	r, err := g.call(call)
	if err != nil {
		return err
	}
	if r >= 0 {
		g.release(r)
	}
	return nil
}

func (g *generator) lowerWhile(loop *ast.WhileStatement) error {
	finishHomes := g.beginLoopArrayHomes(loop)
	homesFinished := false
	if finishHomes != nil {
		defer func() {
			if !homesFinished {
				finishHomes()
			}
		}()
	}
	head, end := g.newLabel("loop"), g.newLabel("done")
	g.label(head)
	if g.loopHomes != nil {
		g.loopHomes[head] = g.liveHomes() // for the loop-invariant pass
		g.openLoops = append(g.openLoops, head)
		defer func() { g.openLoops = g.openLoops[:len(g.openLoops)-1] }()
	}
	if err := g.condition(loop.Condition, end); err != nil {
		return err
	}
	g.loops = append(g.loops, end)
	facts := len(g.loopFacts)
	g.loopFacts = append(g.loopFacts, loopFactsOf(loop.Condition)...)
	g.pushScope()
	err := g.lowerStatements(loop.Body.Statements, false, "")
	g.popScope()
	g.loopFacts = g.loopFacts[:facts]
	g.loops = g.loops[:len(g.loops)-1]
	if err != nil {
		return err
	}
	g.emit("b", asm.Symbol{Name: head})
	g.label(end)
	if finishHomes != nil {
		finishHomes()
		homesFinished = true
	}
	return nil
}

func (g *generator) lowerIf(s *ast.IfStatement) error {
	if arms, final, isChain := ifArms(s); isChain {
		if chain, ok := g.recognizeSelectChain(arms, final); ok {
			return g.lowerSelectChain(chain)
		}
	}
	elseLabel, end := g.newLabel("else"), g.newLabel("endif")
	if err := g.condition(s.Condition, elseLabel); err != nil {
		return err
	}
	if s.Consequence != nil {
		g.pushScope()
		err := g.underCondition(s.Condition, func() error { return g.lowerStatements(s.Consequence.Statements, false, "") })
		g.popScope()
		if err != nil {
			return err
		}
	}
	g.emit("b", asm.Symbol{Name: end})
	g.label(elseLabel)
	switch alt := s.Alternative.(type) {
	case nil:
	case *ast.IfStatement:
		if err := g.lowerIf(alt); err != nil {
			return err
		}
	case *ast.BlockStatement:
		g.pushScope()
		err := g.lowerStatements(alt.Statements, false, "")
		g.popScope()
		if err != nil {
			return err
		}
	default:
		return unsupported("an else of %T", alt)
	}
	g.label(end)
	return nil
}

// lowerConditionalStatement: `c ? { ... } | { ... }` in statement position.
func (g *generator) lowerConditionalStatement(match *ast.MatchExpression) error {
	whenTrue, whenFalse, ok := statementConditional(match)
	if !ok {
		return g.lowerMatch(match, g.lowerArm)
	}
	if arm, isConstant := constantArm(match); isConstant {
		// `true ? { … }`: the arm alone; `false ? { … }`: nothing.
		if arm == nil {
			return nil
		}
		return g.lowerArm(arm)
	}
	// If-conversion (nativegen/select.go): a chain over one comparison
	// whose arms only assign lowers as compare and select.
	if arms, final, isChain := conditionalArms(match); isChain {
		if chain, ok := g.recognizeSelectChain(arms, final); ok {
			return g.lowerSelectChain(chain)
		}
	}
	elseLabel, end := g.newLabel("else"), g.newLabel("endif")
	if err := g.condition(match.Scrutinee, elseLabel); err != nil {
		return err
	}
	if err := g.underCondition(match.Scrutinee, func() error { return g.lowerArm(whenTrue) }); err != nil {
		return err
	}
	if whenFalse == nil {
		// `cond ? { ... }`: nothing on the other path.
		g.label(elseLabel)
		return nil
	}
	g.emit("b", asm.Symbol{Name: end})
	g.label(elseLabel)
	if err := g.lowerArm(whenFalse); err != nil {
		return err
	}
	g.label(end)
	return nil
}

func (g *generator) lowerArm(arm ast.Expression) error {
	if arm == nil {
		return nil
	}
	if chained, isMatch := arm.(*ast.MatchExpression); isMatch {
		// `c1 ? { … } | c2 ? { … } | { … }`: the else arm is a conditional.
		return g.lowerConditionalStatement(chained)
	}
	block, isBlock := arm.(*ast.BlockExpression)
	if !isBlock {
		// An arm that is a call or assert in statement position.
		return g.effect(arm)
	}
	if block.Block == nil {
		return nil
	}
	g.pushScope()
	defer g.popScope()
	return g.lowerStatements(block.Block.Statements, false, "")
}

// condition evaluates a Bool expression and branches to target when false.
func (g *generator) condition(expr ast.Expression, target string) error {
	return g.conditionBranch(expr, target, true)
}

var inverseCondition = map[string]string{"eq": "ne", "ne": "eq", "lo": "hs", "hs": "lo", "ls": "hi", "hi": "ls", "lt": "ge", "ge": "lt", "le": "gt", "gt": "le"}

// compareZeroBranch selects a register zero test for an equivalent comparison
// against an immediate. The #0 forms use the ARM64 condition lane. The
// unsigned #1 identity also remains available to the translated RV lane.
func compareZeroBranch(left, right asm.Operand, code string, arm64 bool) (string, asm.Register, bool) {
	r, isRegister := left.(asm.Register)
	imm, isImmediate := right.(asm.Immediate)
	if !isRegister || (r.Class != asm.ClassW && r.Class != asm.ClassX) ||
		r.Num < 0 || r.Num > 30 || r.ZeroRegister() || !isImmediate ||
		imm.Shift != 0 || imm.MSL {
		return "", asm.Register{}, false
	}
	switch imm.Value {
	case 0:
		if arm64 {
			switch code {
			case "ls":
				return "cbz", r, true
			case "hi":
				return "cbnz", r, true
			}
		}
	case 1:
		switch code {
		case "lo":
			return "cbz", r, true
		case "hs":
			return "cbnz", r, true
		}
	}
	return "", asm.Register{}, false
}

// conditionBranch evaluates a Bool expression and branches to target when
// it is false (jumpIfFalse) or true. A comparison of simple operands —
// variables in registers, a span length, a small constant — emits directly
// as `cmp` then `b.cond`, the shape the checker's guards and the
// verifier's loop recognizer read.
func (g *generator) conditionBranch(expr ast.Expression, target string, jumpIfFalse bool) error {
	// Selection in condition position (docs/spec/94-assembler.md §9 "Condition
	// selection"): a negation inverts the branch instead of materializing
	// a Bool, and a Bool variable in a register is tested where it lives.
	switch e := expr.(type) {
	case *ast.Boolean:
		// A literal condition: the branch is always or never taken.
		if e.Value != jumpIfFalse {
			g.emit("b", asm.Symbol{Name: target})
		}
		return nil
	case *ast.PrefixExpression:
		if e.Operator == "!" {
			return g.conditionBranch(e.Right, target, !jumpIfFalse)
		}
	case *ast.Identifier:
		if v, inReg := g.regs[e.Value]; inReg && v >= 0 && v < vecBase {
			if t, ok := g.types[e.Value]; ok && t.isBool {
				if jumpIfFalse {
					g.emit("cbz", wr(v), asm.Symbol{Name: target})
				} else {
					g.emit("cbnz", wr(v), asm.Symbol{Name: target})
				}
				return nil
			}
		}
	}
	if infix, ok := expr.(*ast.InfixExpression); ok {
		// Short-circuit connectives branch per operand, so each comparison
		// keeps the `cmp; b.cond` shape whose facts the checker reads
		// (a loop guard `len(v) >= N && i <= len(v) - N` proves the body's
		// vector accesses).
		switch infix.Operator {
		case "&&":
			if jumpIfFalse {
				if err := g.conditionBranch(infix.Left, target, true); err != nil {
					return err
				}
				return g.conditionBranch(infix.Right, target, true)
			}
			skip := g.newLabel("and")
			if err := g.conditionBranch(infix.Left, skip, true); err != nil {
				return err
			}
			if err := g.conditionBranch(infix.Right, target, false); err != nil {
				return err
			}
			g.label(skip)
			return nil
		case "||":
			if !jumpIfFalse {
				if err := g.conditionBranch(infix.Left, target, false); err != nil {
					return err
				}
				return g.conditionBranch(infix.Right, target, false)
			}
			skip := g.newLabel("or")
			if err := g.conditionBranch(infix.Left, skip, false); err != nil {
				return err
			}
			if err := g.conditionBranch(infix.Right, target, true); err != nil {
				return err
			}
			g.label(skip)
			return nil
		}
		if codes, isComparison := conditionCodes[infix.Operator]; isComparison {
			if operand, err := g.operandType(infix); err == nil && !operand.isFloat {
				left, leftOK := g.simpleOperand(infix.Left, operand, false)
				if leftOK && operandsMayWrite(infix.Right) {
					leftOK = false // capture the left value before the right is evaluated
				}
				computedLeft := -1
				if !leftOK && !g.rvLane {
					// A computed left operand (a record field, `next.filled
					// == u32(64)`): into a scratch, then the same
					// compare-and-branch rather than a Bool materialized
					// and tested (docs/spec/94-assembler.md §9 "Slot
					// forwarding"; Oak.Forwarding.cbz_cset).
					l, err := g.expr(infix.Left, &operand)
					if err != nil {
						return err
					}
					computedLeft, left, leftOK = l, reg(l, operand), true
				}
				right, rightOK := g.simpleOperand(infix.Right, operand, true)
				if leftOK && !rightOK {
					// A named constant, or a folded conversion: the compare
					// immediate, as a literal's.
					if c, isConst := g.constantOperand(infix.Right, operand); isConst && !narrowNegative(c, operand) {
						if immediate, encodable := g.addSubImmediate(c); encodable {
							right, rightOK = immediate, true
						}
					}
				}
				computed := -1
				if leftOK && !rightOK {
					// A computed right operand (`len(v) - u32(N)`): into a
					// scratch, then the same compare-and-branch.
					r, err := g.expr(infix.Right, &operand)
					if err != nil {
						return err
					}
					computed, right, rightOK = r, reg(r, operand), true
				}
				if leftOK && rightOK {
					code := codes[0]
					if operand.signed {
						code = codes[1]
					}
					if jumpIfFalse {
						code = inverseCondition[code]
					}
					if mnemonic, tested, zeroTest := compareZeroBranch(left, right, code, !g.rvLane); zeroTest {
						g.emit(mnemonic, tested, asm.Symbol{Name: target})
						if computed >= 0 {
							g.release(computed)
						}
						if computedLeft >= 0 {
							g.release(computedLeft)
						}
						return nil
					}
					// The compare a conditional chain's guard made stands at
					// the else label: the same operands (variables in their
					// homes, a length register, an immediate) need no second
					// compare (Lane.ReuseFlags).
					compare := fmt.Sprintf("%v %v", left, right)
					if computedLeft >= 0 {
						compare = "" // a scratch's spelling names no operand at the label
					}
					if g.reuseFlags && g.liveFlags != "" && g.liveFlags == compare {
						g.reused++
					} else {
						g.emit("cmp", left, right)
					}
					g.branchFlags(code, target, compare)
					if computed >= 0 {
						g.release(computed)
					}
					if computedLeft >= 0 {
						g.release(computedLeft)
					}
					return nil
				}
				if computedLeft >= 0 {
					g.release(computedLeft)
				}
			}
		}
	}
	b := scalars["Bool"]
	r, err := g.expr(expr, &b)
	if err != nil {
		return err
	}
	if jumpIfFalse {
		g.emit("cbz", wr(r), asm.Symbol{Name: target})
	} else {
		g.emit("cbnz", wr(r), asm.Symbol{Name: target})
	}
	g.release(r)
	return nil
}

// simpleOperand spells an operand `cmp` takes directly: a variable in its
// register, a span's length register, or (on the right) a target add/sub
// immediate, possibly under a widening constructor.
func (g *generator) simpleOperand(expr ast.Expression, typ scalar, allowImm bool) (asm.Operand, bool) {
	switch e := expr.(type) {
	case *ast.IndexExpression:
		if hidden, elem, isPromoted := g.promotedFieldOf(e); isPromoted && !elem.isFloat && elem.wide() == typ.wide() {
			if v, inReg := g.regs[hidden]; inReg && v >= 0 {
				return reg(v, typ), true
			}
		}
	case *ast.Identifier:
		if v, inReg := g.regs[e.Value]; inReg && v >= 0 && !typ.isFloat {
			if t, ok := g.types[e.Value]; ok && !t.isFloat && t.wide() == typ.wide() {
				return reg(v, typ), true
			}
		}
	case *ast.InvocationExpression:
		if ident, ok := e.Function.(*ast.Identifier); ok && len(e.Arguments) == 1 {
			if ident.Value == "len" && !typ.wide() {
				if sp, err := g.spanOperand(e.Arguments[0]); err == nil {
					return wr(sp.lenReg), true
				}
			}
			if _, isConv := scalars[ident.Value]; isConv && allowImm {
				if v, ok := constantValue(e.Arguments[0]); ok && v >= 0 {
					if immediate, encodable := g.addSubImmediate(uint64(v)); encodable {
						return immediate, true
					}
				}
			}
		}
	case *ast.IntegerLiteral:
		if allowImm && e.Value >= 0 {
			if immediate, encodable := g.addSubImmediate(uint64(e.Value)); encodable {
				return immediate, true
			}
		}
	}
	return nil, false
}

// ---- expressions ------------------------------------------------------------

// expr evaluates an expression into a fresh scratch register, normalized at
// its own type; hint types literals.
func (g *generator) expr(expr ast.Expression, hint *scalar) (int, error) {
	r, err := g.ownExpr(expr, hint)
	if err != nil || hint == nil {
		return r, err
	}
	typ, err := g.typeOf(expr, hint)
	if err != nil {
		return r, nil
	}
	switch {
	case implicitlyWidens(typ, *hint):
		g.widen(r, typ, *hint)
	case floatWidens(typ, *hint):
		// docs/spec/20-types.md section 11.3.4: widening between
		// floating-point types is implicit and exact. The f32 sits in the
		// S view; read as a D register its bits are not the f64 of that
		// value, so the context's width needs the conversion.
		g.emit("fcvt", reg(r, *hint), reg(r, typ))
	}
	return r, nil
}

// floatWidens reports the implicit float widening the checker admits
// without a conversion (docs/spec/20-types.md section 11.3.4): f32 to f64.
func floatWidens(from, to scalar) bool {
	return from.isFloat && to.isFloat && !from.isVec && !to.isVec && from.bits < to.bits
}

// implicitlyWidens reports the integer widening the checker admits
// without a conversion (docs/spec/20-types.md section 11.1): to a
// strictly wider type of the same signedness, or from unsigned to a
// strictly wider signed type.
func implicitlyWidens(from, to scalar) bool {
	if from.isFloat || to.isFloat || from.isVec || to.isVec || from.isBool || to.isBool || from.bits == 0 || to.bits <= from.bits {
		return false
	}
	return from.signed == to.signed || !from.signed
}

// widen extends a value of type from in r to the wider type to, as the
// widening constructor does (convert). A narrow value sits in its W
// register already extended by its own signedness (normalize), so a
// widening within 32 bits is that value; into 64 bits a signed value
// sign-extends and an unsigned one has its upper half cleared. Computing
// at the operand's width left the upper half as it was: an i32 -1 summed
// into an i64 added 4294967295.
func (g *generator) widen(r int, from, to scalar) {
	if from.wide() || !to.wide() {
		return
	}
	if from.signed {
		g.emit("sxtw", xr(r), wr(r))
	} else if !lastWroteW(g.items, r) {
		g.emit("mov", wr(r), wr(r))
	}
}

// ownExpr lowers an expression at its own type: expr widens the result
// into the context's.
func (g *generator) ownExpr(expr ast.Expression, hint *scalar) (int, error) {
	typ, err := g.typeOf(expr, hint)
	if err != nil {
		return 0, err
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		r, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		g.constant(r, uint64(e.Value), typ)
		return r, nil
	case *ast.FloatLiteral:
		value, ok := typechecker.FloatLiteralValue(e.Text, typ.name)
		if !ok {
			return 0, unsupported("the float literal %s at %s", e.Text, typ.name)
		}
		r, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		if err := g.floatConstant(r, value, typ); err != nil {
			return 0, err
		}
		return r, nil
	case *ast.Boolean:
		r, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		v := uint64(0)
		if e.Value {
			v = 1
		}
		g.constant(r, v, typ)
		return r, nil
	case *ast.Identifier:
		r, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		if c, isConst := g.constantOf(e.Value); isConst {
			g.constant(r, c.Value, typ)
			return r, nil
		}
		if global, globalType, isGlobal := g.globalOf(e.Value); isGlobal {
			if globalType != typ {
				return 0, unsupported("the global %s (%s) read as %s", e.Value, globalType.name, typ.name)
			}
			if err := g.globalLoad(e.Value, global, typ, r); err != nil {
				return 0, err
			}
			return r, nil
		}
		if held, ok := g.forwardedSlot(e.Value); ok {
			// The value just stored to the variable's slot is still in the
			// register that stored it: read it from there (or it is r).
			if held != r {
				g.emit(moveOf(typ), reg(r, typ), reg(held, typ))
			}
			g.defined[r] = true // it holds the value: a call in between spills it
			return r, nil
		}
		g.put(g.loadVar(e.Value, r))
		return r, nil
	case *ast.InfixExpression:
		return g.infix(e, typ)
	case *ast.PrefixExpression:
		return g.prefix(e, typ)
	case *ast.IndexExpression:
		return g.element(e)
	case *ast.InvocationExpression:
		if member, isSimd := simdCallee(e); isSimd {
			r, err := g.simdOp(member, e.Arguments)
			if err != nil {
				return 0, err
			}
			if r < 0 {
				return 0, unsupported("simd.%s in value position", member)
			}
			return r, nil
		}
		if member, isLibrary := libraryMember(e); isLibrary {
			return g.instructionValue(member, e, typ)
		}
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return 0, unsupported("a call through a value")
		}
		if ident.Value == "len" && len(e.Arguments) == 1 {
			r, err := g.alloc(scalars["u32"])
			if err != nil {
				return 0, err
			}
			if _, _, length, isArray := g.staticArrayOf(e.Arguments[0]); isArray {
				g.constant(r, uint64(length), scalars["u32"])
				return r, nil
			}
			sp, err := g.spanOperand(e.Arguments[0])
			if err != nil {
				return 0, err
			}
			g.emit("mov", wr(r), wr(sp.lenReg))
			return r, nil
		}
		if target, isConv := scalars[ident.Value]; isConv && len(e.Arguments) == 1 && ident.Value != "byte" {
			return g.convert(e.Arguments[0], target, "", nil)
		}
		if targetName, op, sourceName, isConv := typechecker.ConversionParts(ident.Value); isConv && len(e.Arguments) == 1 {
			// The {target}_{op}_{source} family typeOf admitted.
			return g.convert(e.Arguments[0], scalars[targetName], op, namedSource(sourceName))
		}
		if typechecker.FloatIntrinsicName(ident.Value) {
			if _, shadowed := g.functions[ident.Value]; !shadowed {
				return g.intrinsic(e, typ)
			}
		}
		if spec, isAtomic := semir.LookupAtomicBuiltin(ident.Value); isAtomic {
			return g.atomic(e, spec, false)
		}
		return g.call(e)
	case *ast.MatchExpression:
		if arm, isConstant := constantArm(e); isConstant && arm != nil {
			return g.expr(arm, &typ)
		}
		if out, selected, err := g.valueSelectForm(e, typ); selected || err != nil {
			return out, err
		}
		whenTrue, whenFalse, isBool := boolConditional(e)
		if !isBool {
			out, err := g.alloc(typ)
			if err != nil {
				return 0, err
			}
			err = g.lowerMatch(e, func(body ast.Expression) error {
				r, err := g.expr(body, &typ)
				if err != nil {
					return err
				}
				g.emit(moveOf(typ), reg(out, typ), reg(r, typ))
				g.release(r)
				return nil
			})
			if err != nil {
				return 0, err
			}
			return out, nil
		}
		elseLabel, end := g.newLabel("else"), g.newLabel("endif")
		if err := g.condition(e.Scrutinee, elseLabel); err != nil {
			return 0, err
		}
		out, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		var t int
		if err := g.underCondition(e.Scrutinee, func() error { t, err = g.expr(whenTrue, &typ); return err }); err != nil {
			return 0, err
		}
		g.emit(moveOf(typ), reg(out, typ), reg(t, typ))
		g.release(t)
		g.emit("b", asm.Symbol{Name: end})
		g.label(elseLabel)
		f, err := g.expr(whenFalse, &typ)
		if err != nil {
			return 0, err
		}
		g.emit(moveOf(typ), reg(out, typ), reg(f, typ))
		g.release(f)
		g.label(end)
		return out, nil
	case *ast.BlockExpression:
		if e.Block == nil || len(e.Block.Statements) == 0 {
			return 0, unsupported("an empty block in value position")
		}
		g.pushScope()
		defer g.popScope()
		stmts := e.Block.Statements
		es, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement)
		if !ok {
			return 0, unsupported("a block whose last statement is not an expression")
		}
		// The result still mentions the block's locals: their last use is
		// past the statements lowered here.
		if err := g.lowerStatementsBefore(stmts[:len(stmts)-1], es); err != nil {
			return 0, err
		}
		return g.expr(es.Expression, &typ)
	}
	if _, isQuantifier := expr.(*ast.QuantifierExpression); isQuantifier {
		// A bounded quantifier enumerates a domain: the C backend's loop
		// realizes it (docs/spec/10-syntax.md section 3e).
		return 0, unsupported("a bounded quantifier")
	}
	return 0, unsupported("%T", expr)
}

// constant materializes a value at a type (movz/movk pieces).
// floatConstant materializes a float: its IEEE bit pattern through an
// integer scratch register and fmov (exact for every value).
func (g *generator) floatConstant(r int, value float64, s scalar) error {
	bits := scalars["u64"]
	pattern := math.Float64bits(value)
	if !s.wide() {
		bits = scalars["u32"]
		pattern = uint64(math.Float32bits(float32(value)))
	}
	t, err := g.alloc(bits)
	if err != nil {
		return err
	}
	g.constant(t, pattern, bits)
	g.emit("fmov", reg(r, s), reg(t, bits))
	g.release(t)
	return nil
}

func (g *generator) constant(r int, v uint64, s scalar) {
	if !s.wide() {
		v &= 0xffffffff
		// Narrow signed values keep their sign extension within the word.
		if s.signed && s.bits < 32 {
			v = uint64(int64(int32(v)<<uint(32-s.bits)>>uint(32-s.bits))) & 0xffffffff
		}
	}
	dst := reg(r, s)
	// MOV #-1 aliases MOVN #0. A W write zero-extends the
	// low-word mask even when the requested result occupies an X register.
	if !g.rvLane {
		switch v {
		case 0xffffffff:
			g.emit("mov", wr(r), imm(-1))
			return
		case ^uint64(0):
			g.emit("mov", dst, imm(-1))
			return
		}
	}
	if v == 0 {
		g.emit("mov", dst, reg(31, s))
		return
	}
	first := true
	for shift := 0; shift < 64; shift += 16 {
		if !s.wide() && shift >= 32 {
			break
		}
		piece := (v >> uint(shift)) & 0xffff
		if piece == 0 {
			continue
		}
		if first {
			g.emit("movz", dst, asm.Immediate{Value: int64(piece), Shift: int64(shift)})
			first = false
		} else {
			g.emit("movk", dst, asm.Immediate{Value: int64(piece), Shift: int64(shift)})
		}
	}
}

// normalize re-establishes a narrow type's representation after an
// operation on the whole register.
func (g *generator) normalize(r int, s scalar) {
	for _, it := range g.normalizeInto(r, s) {
		g.put(it)
	}
}

func (g *generator) normalizeInto(r int, s scalar) []asm.Item {
	switch {
	case s.isFloat, s.bits >= 32:
		return nil
	case s.signed && s.bits == 8:
		return []asm.Item{g.ins("sxtb", wr(r), wr(r))}
	case s.signed:
		return []asm.Item{g.ins("sxth", wr(r), wr(r))}
	case s.bits == 8:
		return []asm.Item{g.ins("and", wr(r), wr(r), imm(0xff))}
	default:
		return []asm.Item{g.ins("and", wr(r), wr(r), imm(0xffff))}
	}
}

var conditionCodes = map[string][2]string{
	"==": {"eq", "eq"}, "!=": {"ne", "ne"},
	"<": {"lo", "lt"}, "<=": {"ls", "le"}, ">": {"hi", "gt"}, ">=": {"hs", "ge"},
}

// floatConditionCodes read fcmp's flags as C does: an unordered pair is
// unequal and neither less nor greater (mi, ls, gt, ge are all false when
// V is set; ne is true).
var floatConditionCodes = map[string]string{"==": "eq", "!=": "ne", "<": "mi", "<=": "ls", ">": "gt", ">=": "ge"}

// floatIntrinsicOps are the correctly rounded intrinsics that are one
// instruction each; fma is fmadd (nothing else is ever contracted).
var floatIntrinsicOps = map[string]string{
	"sqrt": "fsqrt", "abs": "fabs", "floor": "frintm", "ceil": "frintp", "trunc": "frintz", "round": "frinta", "round_even": "frintn",
	"min": "fmin", "max": "fmax", "min_num": "fminnm", "max_num": "fmaxnm", "fma": "fmadd",
}

func (g *generator) infix(e *ast.InfixExpression, typ scalar) (int, error) {
	if k, ok := g.extentQuotient(e, typ); ok {
		r, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		g.constant(r, k, typ)
		g.reduced++
		return r, nil
	}
	if !g.rvLane {
		// The rv64 lane hooks the same recognizer in its own infix
		// (rvFusedWordLoad); this emission is the AArch64 idiom.
		if w, isWord := g.recognizeWordAssembly(e, typ); isWord {
			return g.fusedWordLoad(w, typ) // nativegen/word_fusion.go
		}
		if k, isConst := constantValue(e); isConst && !typ.isBool && !typ.isFloat && !typ.isVec && !typ.signed {
			// A sum or product of literals (`u32(8) + u32(8)`, an inlined
			// helper's constant guard) is its folded constant: a compare
			// against it then takes the immediate form the seam checker
			// reads a minimum length off (`cmp wL, #16; b.lo`).
			r, err := g.alloc(typ)
			if err != nil {
				return 0, err
			}
			g.constant(r, uint64(k)&mask64(typ.bits), typ)
			return r, nil
		}
	}
	switch e.Operator {
	case "&&", "||":
		out, err := g.alloc(scalars["Bool"])
		if err != nil {
			return 0, err
		}
		end := g.newLabel("short")
		b := scalars["Bool"]
		l, err := g.expr(e.Left, &b)
		if err != nil {
			return 0, err
		}
		if !g.retargetLast(l, out) {
			g.emit("mov", wr(out), wr(l))
		}
		g.release(l)
		if e.Operator == "&&" {
			g.emit("cbz", wr(out), asm.Symbol{Name: end})
		} else {
			g.emit("cbnz", wr(out), asm.Symbol{Name: end})
		}
		rr, err := g.expr(e.Right, &b)
		if err != nil {
			return 0, err
		}
		if !g.retargetLast(rr, out) {
			g.emit("mov", wr(out), wr(rr))
		}
		g.release(rr)
		g.label(end)
		return out, nil
	case "==", "!=", "<", "<=", ">", ">=":
		operand, err := g.operandType(e)
		if err != nil {
			return 0, err
		}
		if operand.isFloat {
			l, err := g.expr(e.Left, &operand)
			if err != nil {
				return 0, err
			}
			r, err := g.expr(e.Right, &operand)
			if err != nil {
				return 0, err
			}
			// IEEE comparison: unordered operands compare false except for !=.
			g.emit("fcmp", reg(l, operand), reg(r, operand))
			g.release(l)
			g.release(r)
			out, err := g.alloc(scalars["Bool"])
			if err != nil {
				return 0, err
			}
			g.emit("cset", wr(out), asm.Condition{Code: floatConditionCodes[e.Operator]})
			return out, nil
		}
		// The operands where they are: a variable in its own register, a
		// constant as the immediate `cmp` takes; the result in the left
		// operand's scratch, or a fresh one when the left is a variable.
		l, lfixed, err := g.operand(e.Left, operand, e.Right)
		if err != nil {
			return 0, err
		}
		right, r, rfixed, err := g.sourceOperand(e.Right, operand, "cmp")
		if err != nil {
			return 0, err
		}
		g.emit("cmp", reg(l, operand), right)
		if r >= 0 && !rfixed {
			g.release(r)
		}
		out := l
		if lfixed {
			if out, err = g.alloc(scalars["Bool"]); err != nil {
				return 0, err
			}
		}
		code := conditionCodes[e.Operator][0]
		if operand.signed {
			code = conditionCodes[e.Operator][1]
		}
		g.emit("cset", wr(out), asm.Condition{Code: code})
		return out, nil
	}
	if x, count, isRotate := g.rotate(e, typ); isRotate {
		// `(x >> k) | (x << (W - k))` is one `ror` (docs/spec/94-assembler.md
		// §9 "Rotates"; Oak.AssemblerSemantics.ror_spelling).
		l, lfixed, err := g.operand(x, typ)
		if err != nil {
			return 0, err
		}
		out := l
		if lfixed {
			if out, err = g.alloc(typ); err != nil {
				return 0, err
			}
		}
		g.emit("ror", reg(out, typ), reg(l, typ), imm(count))
		g.rotated++
		return out, nil
	}
	if g.fuseMultiplies && (e.Operator == "+" || e.Operator == "-") {
		// A product and its addend in one instruction
		// (nativegen/multiply_add.go).
		if out, fused, err := g.multiplyAddForm(e, typ); fused || err != nil {
			return out, err
		}
	}
	if mnemonic, direct := directArithmetic[e.Operator]; direct && !typ.isFloat && !typ.isVec && !g.reducesMultiply(e, typ) {
		return g.directInfix(e, typ, mnemonic)
	}
	if (e.Operator == "<<" || e.Operator == ">>") && !typ.signed && !typ.isFloat && !typ.isVec {
		if count, isConst := constantValue(e.Right); isConst && count >= 0 && count < int64(typ.bits) {
			// A constant-count shift reads its operand where it lies.
			l, lfixed, err := g.operand(e.Left, typ)
			if err != nil {
				return 0, err
			}
			out := l
			if lfixed {
				if out, err = g.alloc(typ); err != nil {
					return 0, err
				}
			}
			op := "lsl"
			if e.Operator == ">>" {
				op = "lsr"
			}
			g.emit(op, reg(out, typ), reg(l, typ), imm(count))
			// An unsigned value shifted right stays inside its width: no
			// mask after `lsr`.
			if op != "lsr" {
				g.normalize(out, typ)
			}
			return out, nil
		}
	}
	if typ.isFloat {
		// A float local in a register home is read in place, as an
		// integer one is (operand); the result then needs its own
		// register, which assignVar may rename to the home (retargetLast)
		// — `total = total + x` becomes one fadd into the home.
		l, lfixed, err := g.operand(e.Left, typ, e.Right)
		if err != nil {
			return 0, err
		}
		r, rfixed := l, true
		if !g.sameOperand(e) {
			if r, rfixed, err = g.operand(e.Right, typ); err != nil {
				return 0, err
			}
		}
		op, ok := map[string]string{"+": "fadd", "-": "fsub", "*": "fmul", "/": "fdiv"}[e.Operator]
		if !ok {
			return 0, unsupported("operator %s on %s", e.Operator, typ.name)
		}
		out := l
		if lfixed {
			if out, err = g.alloc(typ); err != nil {
				return 0, err
			}
		}
		g.emit(op, reg(out, typ), reg(l, typ), reg(r, typ))
		if !rfixed {
			g.release(r)
		}
		return out, nil
	}
	// A strength-reduced power of two reads its operand where it lies:
	// `lsl w10, w23, #9` for `mid * u32(512)`, not a copy then the shift
	// in place (docs/spec/90-backend.md §16; the general path below keeps
	// the other constants).
	if g.strength && !g.rvLane && !typ.isFloat && !typ.isVec && (e.Operator == "*" || e.Operator == "/" || e.Operator == "%") {
		if c, isConst := g.constantOperand(e.Right, typ); isConst {
			c &= mask64(typ.bits)
			power := c != 0 && c&(c-1) == 0
			k := int64(bits.TrailingZeros64(c))
			if power && (e.Operator == "*" && k > 0 || e.Operator != "*" && !typ.signed) {
				l, lfixed, err := g.operand(e.Left, typ)
				if err != nil {
					return 0, err
				}
				out := l
				if lfixed {
					if out, err = g.alloc(typ); err != nil {
						return 0, err
					}
				}
				switch {
				case e.Operator == "*":
					g.emit("lsl", reg(out, typ), reg(l, typ), imm(k))
					g.normalize(out, typ)
				case e.Operator == "/" && k > 0:
					g.emit("lsr", reg(out, typ), reg(l, typ), imm(k))
				case e.Operator == "/":
					if out != l {
						g.emit("mov", reg(out, typ), reg(l, typ))
					}
				case k == 0:
					g.emit("movz", reg(out, typ), imm(0))
				default:
					g.emit("and", reg(out, typ), reg(l, typ), imm(int64(c-1)))
				}
				g.reduced++
				return out, nil
			}
		}
	}
	l, err := g.expr(e.Left, &typ)
	if err != nil {
		return 0, err
	}
	switch e.Operator {
	case "<<", ">>":
		if typ.signed {
			return 0, unsupported("a shift of a signed operand")
		}
		count, isConst := constantValue(e.Right)
		if isConst && (count < 0 || count >= int64(typ.bits)) {
			return 0, unsupported("a constant shift count of %d", count)
		}
		if !isConst {
			// A named constant's count folds the same way (`ipa >> l0_shift`
			// for `l0_shift: u64 = u64(25)`, the page walkers' index
			// extraction): one immediate shift, no register for the count
			// and no range check before it. A named count at or beyond the
			// width keeps the run-time path, which traps as the semantics
			// say (10-syntax.md §3b).
			if named, ok := g.constantOperand(e.Right, typ); ok && named < uint64(typ.bits) {
				count, isConst = int64(named), true
			}
		}
		if isConst {
			op := "lsl"
			if e.Operator == ">>" {
				op = "lsr"
			}
			g.emit(op, reg(l, typ), reg(l, typ), imm(count))
			if e.Operator == "<<" {
				g.normalize(l, typ)
			}
			return l, nil
		}
		r, err := g.expr(e.Right, &typ)
		if err != nil {
			return 0, err
		}
		// A count at or beyond the width traps (10-syntax.md §3b).
		g.usedTrap = true
		g.emit("cmp", reg(r, typ), imm(int64(typ.bits)))
		g.branch("hs", g.trap)
		op := "lsl"
		if e.Operator == ">>" {
			op = "lsr"
		}
		g.emit(op, reg(l, typ), reg(l, typ), reg(r, typ))
		g.release(r)
		if e.Operator == "<<" {
			g.normalize(l, typ)
		}
		return l, nil
	}
	// Strength reduction (Lane.Strength, docs/spec/90-backend.md §16): a
	// constant right operand of *, /, or % lowers to the instruction the
	// constant licenses — a power of two as a shift (or a mask for %), a
	// nonzero divisor without the zero test — on the AArch64 lane. The
	// verifier proves the body against the Oak semantics or the compiler
	// lowers it again without the reduction (compiler/native_bodies.go).
	if g.strength && !g.rvLane && !typ.isFloat && (e.Operator == "*" || e.Operator == "/" || e.Operator == "%") {
		if c, isConst := g.constantOperand(e.Right, typ); isConst {
			c &= mask64(typ.bits)
			power := c != 0 && c&(c-1) == 0
			k := int64(bits.TrailingZeros64(c))
			switch {
			case e.Operator == "*" && power && k > 0:
				g.emit("lsl", reg(l, typ), reg(l, typ), imm(k))
				g.reduced++
				g.normalize(l, typ)
				return l, nil
			case e.Operator == "/" && power && !typ.signed:
				if k > 0 {
					g.emit("lsr", reg(l, typ), reg(l, typ), imm(k))
				}
				g.reduced++
				g.normalize(l, typ)
				return l, nil
			case e.Operator == "%" && power && !typ.signed:
				if k == 0 {
					g.emit("movz", reg(l, typ), imm(0))
				} else {
					g.emit("and", reg(l, typ), reg(l, typ), imm(int64(c-1)))
				}
				g.reduced++
				g.normalize(l, typ)
				return l, nil
			case (e.Operator == "/" || e.Operator == "%") && c != 0:
				// A nonzero constant divisor cannot trap: the quotient
				// or remainder without the zero test.
				r, err := g.expr(e.Right, &typ)
				if err != nil {
					return 0, err
				}
				div := "udiv"
				if typ.signed {
					div = "sdiv"
				}
				if e.Operator == "/" {
					g.emit(div, reg(l, typ), reg(l, typ), reg(r, typ))
				} else {
					q, err := g.alloc(typ)
					if err != nil {
						return 0, err
					}
					g.emit(div, reg(q, typ), reg(l, typ), reg(r, typ))
					g.emit("msub", reg(l, typ), reg(q, typ), reg(r, typ), reg(l, typ))
					g.release(q)
				}
				g.reduced++
				g.release(r)
				g.normalize(l, typ)
				return l, nil
			}
		}
	}
	// The same pure expression on both sides (`x * x`) is evaluated once.
	same := g.sameOperand(e)
	r := l
	if !same {
		var err error
		if r, err = g.expr(e.Right, &typ); err != nil {
			return 0, err
		}
	}
	switch e.Operator {
	case "+":
		g.emit("add", reg(l, typ), reg(l, typ), reg(r, typ))
	case "-":
		g.emit("sub", reg(l, typ), reg(l, typ), reg(r, typ))
	case "*":
		g.emit("mul", reg(l, typ), reg(l, typ), reg(r, typ))
	case "&":
		g.emit("and", reg(l, typ), reg(l, typ), reg(r, typ))
	case "|":
		g.emit("orr", reg(l, typ), reg(l, typ), reg(r, typ))
	case "^":
		g.emit("eor", reg(l, typ), reg(l, typ), reg(r, typ))
	case "/", "%":
		// Division by zero traps; MIN / -1 and MIN % -1 wrap as the C
		// helpers state (sdiv and msub give exactly that).
		g.usedTrap = true
		g.emit("cbz", reg(r, typ), asm.Symbol{Name: g.trap})
		div := "udiv"
		if typ.signed {
			div = "sdiv"
		}
		if e.Operator == "/" {
			g.emit(div, reg(l, typ), reg(l, typ), reg(r, typ))
		} else {
			q, err := g.alloc(typ)
			if err != nil {
				return 0, err
			}
			g.emit(div, reg(q, typ), reg(l, typ), reg(r, typ))
			g.emit("msub", reg(l, typ), reg(q, typ), reg(r, typ), reg(l, typ))
			g.release(q)
		}
	default:
		return 0, unsupported("operator %s", e.Operator)
	}
	if !same {
		g.release(r)
	}
	g.normalize(l, typ)
	return l, nil
}

// reducesMultiply reports a multiplication by a constant power of two
// under Lane.Strength: it lowers to a shift in the general path rather
// than to a mul of a materialized constant in the direct one.
func (g *generator) reducesMultiply(e *ast.InfixExpression, typ scalar) bool {
	if !g.strength || g.rvLane || e.Operator != "*" {
		return false
	}
	c, isConst := g.constantOperand(e.Right, typ)
	c &= mask64(typ.bits)
	return isConst && c > 1 && c&(c-1) == 0
}

// directArithmetic names the operations whose operands are read where they
// lie (directInfix): a variable in its callee-saved register, a constant
// as an immediate where the instruction's field admits it.
var directArithmetic = map[string]string{"+": "add", "-": "sub", "*": "mul", "&": "and", "|": "orr", "^": "eor"}

// commutative marks the operations whose constant operand may move to the
// right, where the immediate field is.
var commutative = map[string]bool{"add": true, "mul": true, "and": true, "orr": true, "eor": true}

// directInfix lowers `a op b` with the operands in place: `add w9, w19,
// w20` for two variables, `add w9, w19, #1` for a constant right operand,
// instead of moving each into a scratch register first. The result lands
// in the left operand's scratch when it has one, otherwise in a fresh one
// (so the scratch pressure never exceeds the moving form's). The semantics
// are the moving form's: the checker reads the variable registers as any
// source, and the verifier's terms are the same.
func (g *generator) directInfix(e *ast.InfixExpression, typ scalar, mnemonic string) (int, error) {
	left, right := e.Left, e.Right
	c, constant := g.constantOperand(right, typ)
	if !constant && commutative[mnemonic] {
		if v, ok := g.constantOperand(left, typ); ok {
			left, right = right, left
			c, constant = v, true
		}
	}
	if zero, leftConst := g.constantOperand(left, typ); leftConst && zero == 0 && mnemonic == "sub" && !g.rvLane {
		if _, rightConst := g.constantOperand(right, typ); !rightConst {
			// `0 - x` is one `neg`, not a zero materialized and subtracted
			// from (a left rotation's count, `ror` by the negation).
			r, rfixed, err := g.operand(right, typ)
			if err != nil {
				return 0, err
			}
			out := r
			if rfixed {
				if out, err = g.alloc(typ); err != nil {
					return 0, err
				}
			}
			g.emit("neg", reg(out, typ), reg(r, typ))
			g.normalize(out, typ)
			return out, nil
		}
	}
	l, lfixed, err := g.operand(left, typ, right)
	if err != nil {
		return 0, err
	}
	// Multiplication by 1 + 2^k needs only a shifted add. Read the
	// nonconstant operand once even when its evaluation has effects.
	var src asm.Operand
	r, rfixed := -1, false
	if mnemonic == "mul" && g.strength && !g.rvLane && constant &&
		c > 2 && c <= mask64(typ.bits) && bits.OnesCount64(c-1) == 1 {
		mnemonic = "add"
		src = asm.Shifted{Reg: reg(l, typ), Kind: "lsl", Amount: int64(bits.TrailingZeros64(c - 1))}
		g.reduced++
	} else {
		src, r, rfixed, err = g.sourceOperand(right, typ, mnemonic)
		if err != nil {
			return 0, err
		}
	}
	out := l
	if lfixed {
		if out, err = g.alloc(typ); err != nil {
			return 0, err
		}
	}
	g.emit(mnemonic, reg(out, typ), reg(l, typ), src)
	if r >= 0 && !rfixed {
		g.release(r)
	}
	// A bitwise operation with a constant inside the type's mask leaves a
	// normalized unsigned operand normalized: no mask after it.
	if !(constant && !typ.signed && (mnemonic == "and" || mnemonic == "orr" || mnemonic == "eor") && c <= mask64(typ.bits)) {
		g.normalize(out, typ)
	}
	return out, nil
}

// operand evaluates an expression as a source operand: a variable of the
// type in its callee-saved register is read there (fixed: the caller never
// releases it); anything else evaluates into a fresh scratch register.
// sameOperand reports a binary operation whose two operands are the same
// pure expression (`a[i] * a[i]`: the square): evaluated once, the one
// register serves both sides. Repeating a read is equivalent only when
// evaluating the operand cannot itself write to storage.
func (g *generator) sameOperand(e *ast.InfixExpression) bool {
	if e.Left == nil || e.Right == nil {
		return false
	}
	if _, isLiteral := e.Left.(*ast.IntegerLiteral); isLiteral {
		return false
	}
	return e.Left.String() == e.Right.String() && !operandsMayWrite(e.Left)
}

// rotate recognizes a rotation spelled with shifts — `(x >> k) | (x << (W -
// k))` or `(x << k) | (x >> (W - k))` over an unsigned x of 32 or 64 bits,
// both counts constant and summing to the width, the operand one pure
// expression — and reports the operand and the right-rotate count. The
// AArch64 lane lowers it to `ror`; a rotation's result is normalized
// whenever its operand is, so no mask follows.
func (g *generator) rotate(e *ast.InfixExpression, typ scalar) (ast.Expression, int64, bool) {
	if e.Operator != "|" || g.rvLane || typ.signed || typ.isFloat || typ.isVec || typ.isBool || (typ.bits != 32 && typ.bits != 64) {
		return nil, 0, false
	}
	left, leftIsShift := e.Left.(*ast.InfixExpression)
	right, rightIsShift := e.Right.(*ast.InfixExpression)
	if !leftIsShift || !rightIsShift {
		return nil, 0, false
	}
	if left.Operator == "<<" && right.Operator == ">>" {
		left, right = right, left
	}
	if left.Operator != ">>" || right.Operator != "<<" {
		return nil, 0, false
	}
	rightCount, rightConst := g.constantOperand(left.Right, typ)
	leftCount, leftConst := g.constantOperand(right.Right, typ)
	width := uint64(typ.bits)
	if !rightConst || !leftConst || rightCount == 0 || rightCount >= width || leftCount != width-rightCount {
		return nil, 0, false
	}
	x := left.Left
	if _, isLiteral := x.(*ast.IntegerLiteral); isLiteral || x.String() != right.Left.String() || operandsMayWrite(x) {
		return nil, 0, false
	}
	for _, shift := range []*ast.InfixExpression{left, right} {
		if t, err := g.typeOf(shift, &typ); err != nil || t != typ {
			return nil, 0, false
		}
	}
	return x, int64(rightCount), true
}

func (g *generator) operand(expr ast.Expression, typ scalar, following ...ast.Expression) (int, bool, error) {
	// A register home is read by the eventual instruction. Snapshot its
	// value at the source evaluation point if a later operand can write.
	if operandsMayWrite(following...) {
		r, err := g.expr(expr, &typ)
		return r, false, err
	}
	if ident, isIdent := expr.(*ast.Identifier); isIdent && !typ.isVec {
		if v, inReg := g.regs[ident.Value]; inReg && v >= 0 {
			if t, ok := g.types[ident.Value]; ok && t == typ {
				return v, true, nil
			}
		}
	}
	if index, isIndex := expr.(*ast.IndexExpression); isIndex && !typ.isVec {
		if hidden, elem, isScalar := g.scalarElement(index); isScalar && elem == typ {
			if v, inReg := g.regs[hidden]; inReg && v >= 0 {
				return v, true, nil
			}
		}
		if hidden, elem, isPromoted := g.promotedFieldOf(index); isPromoted && elem == typ {
			if v, inReg := g.regs[hidden]; inReg && v >= 0 {
				return v, true, nil
			}
		}
	}
	// A span's length is read from its length register (`sub w9, w20, #4`
	// for `len(v) - u32(4)`, not a copy then the subtraction in place).
	if call, isCall := expr.(*ast.InvocationExpression); isCall && !typ.wide() && !typ.isFloat && !typ.isVec && !typ.signed && typ.bits == 32 && len(call.Arguments) == 1 {
		if ident, isIdent := call.Function.(*ast.Identifier); isIdent && ident.Value == "len" {
			if sp, err := g.spanOperand(call.Arguments[0]); err == nil && sp.lenReg >= 0 {
				return sp.lenReg, true, nil
			}
		}
	}
	r, err := g.expr(expr, &typ)
	return r, false, err
}

// sourceOperand is the right operand of an instruction: an immediate when
// the expression is a constant the instruction's field admits (a 12-bit
// unsigned for add/sub/cmp, a bitmask immediate for and/orr/eor), else a
// register from operand (r < 0 when an immediate was spelled).
func (g *generator) sourceOperand(expr ast.Expression, typ scalar, mnemonic string) (asm.Operand, int, bool, error) {
	if v, isConst := g.constantOperand(expr, typ); isConst {
		switch mnemonic {
		case "add", "sub", "cmp":
			if mnemonic == "cmp" && narrowNegative(v, typ) {
				break // compared as the register holds it: see narrowNegative
			}
			if immediate, encodable := g.addSubImmediate(v); encodable {
				return immediate, -1, false, nil
			}
		case "and", "orr", "eor":
			width := 32
			if typ.wide() {
				width = 64
			}
			if asm.LogicalImmediate(v&mask64(width), width) {
				return imm(int64(v & mask64(width))), -1, false, nil
			}
		}
	}
	if !g.rvLane && (mnemonic == "add" || mnemonic == "sub") {
		if index, shift, ok := g.scaledAddend(expr, typ); ok {
			r, fixed, err := g.operand(index, typ)
			if err != nil {
				return nil, 0, false, err
			}
			return asm.Shifted{Reg: reg(r, typ), Kind: "lsl", Amount: shift}, r, fixed, nil
		}
	}
	r, fixed, err := g.operand(expr, typ)
	if err != nil {
		return nil, 0, false, err
	}
	return reg(r, typ), r, fixed, nil
}

// AArch64 ADD/SUB can scale their right register in the instruction. A
// full-width product by 2^k has exactly the same low bits as that shift.
// Require the product itself to have the result width, so a preceding
// narrow multiplication still wraps before a wider addition.
func (g *generator) scaledAddend(expr ast.Expression, typ scalar) (ast.Expression, int64, bool) {
	product, ok := expr.(*ast.InfixExpression)
	if !ok || product.Operator != "*" || g.tc == nil || typ.isFloat || typ.isVec ||
		(typ.bits != 32 && typ.bits != 64) {
		return nil, 0, false
	}
	productType, err := g.typeOf(product, &typ)
	if err != nil || productType != typ {
		return nil, 0, false
	}
	index := product.Left
	scale, constant := g.literalScale(product.Right, typ)
	if !constant {
		index = product.Right
		scale, constant = g.literalScale(product.Left, typ)
	}
	if !constant || scale < 2 || scale > mask64(typ.bits) || scale&(scale-1) != 0 {
		return nil, 0, false
	}
	return index, int64(bits.TrailingZeros64(scale)), true
}

// Only skip an operand whose bits come directly from a checked literal or
// a named constant. A compound scale must retain its own Oak arithmetic.
func (g *generator) literalScale(expr ast.Expression, typ scalar) (uint64, bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		if c, ok := g.constantOf(e.Value); ok && scalars[c.Type] == typ {
			return c.Value & mask64(typ.bits), true
		}
	case *ast.IntegerLiteral:
		return g.constantOperand(expr, typ)
	case *ast.InvocationExpression:
		if id, ok := e.Function.(*ast.Identifier); ok && scalars[id.Value] == typ && len(e.Arguments) == 1 {
			if _, literal := e.Arguments[0].(*ast.IntegerLiteral); literal {
				return g.constantOperand(expr, typ)
			}
		}
	}
	return 0, false
}

// addSubImmediate spells the constant field shared by AArch64 add, sub, and
// their cmp alias. Besides the unshifted 12-bit form, AArch64 admits the same
// field shifted left by 12. RV64 keeps the established unshifted spelling: its
// immediate and legalization rules are separate.
func (g *generator) addSubImmediate(value uint64) (asm.Immediate, bool) {
	if value < 1<<12 {
		return asm.Immediate{Value: int64(value)}, true
	}
	if !g.rvLane && value&0xfff == 0 && value>>12 < 1<<12 {
		return asm.Immediate{Value: int64(value >> 12), Shift: 12}, true
	}
	return asm.Immediate{}, false
}

// narrowNegative reports a constant of a signed type narrower than its
// register that is negative: constantOperand gives its bits at the
// type's width, 252 for an i8 -4, and the register holds the value
// extended by its sign (constant, normalize), 0xfffffffc. A sum or a
// difference is normalized after it, so the bits serve as its immediate;
// a comparison reads the register as it is, and against the bits as an
// immediate `-4 == -4` was false.
func narrowNegative(v uint64, typ scalar) bool {
	return typ.signed && typ.bits < 32 && typ.bits > 0 && v>>uint(typ.bits-1)&1 == 1
}

// constantOperand reads a constant expression's value at a type: a
// literal, a widening constructor over one, a constant global, or an
// expression over those — `page_size - u64(1)`, `^(page_size - u64(1))`,
// `u32(entries)` — folded at the type's width. Oak's fixed-width
// arithmetic wraps (docs/spec/20-types.md §11.1), so the fold modulo the
// width is the run-time value, and the verifier proves the body against
// the Oak semantics whatever the spelling; the page walkers' `ipa &
// (page_size - u64(1))` and `d & ^(page_size - u64(1))` then meet
// sourceOperand as one logical immediate rather than three or four
// instructions building the mask.
func (g *generator) constantOperand(expr ast.Expression, typ scalar) (uint64, bool) {
	if typ.isFloat || typ.isVec {
		return 0, false
	}
	if v, ok := constantValue(expr); ok && v >= 0 {
		return uint64(v), true
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		// The parser stores a wide u64 literal's bits in the signed Value.
		if e.Wide && typ.bits == 64 && !typ.signed {
			return uint64(e.Value), true
		}
	case *ast.Identifier:
		if c, isConst := g.constantOf(e.Value); isConst {
			return c.Value & mask64(scalars[c.Type].bits), true
		}
	case *ast.InfixExpression:
		// The operator folds at its own type, which a caller reading the
		// right side of a wider operator does not pass (constantSide).
		if own, known := g.constantOperatorType(e, typ); !known || own.isBool {
			return 0, false
		} else if own.bits != typ.bits || own.signed != typ.signed {
			if own.signed {
				return 0, false
			}
			v, ok := g.constantOperand(e, own)
			return v & mask64(own.bits), ok
		}
		l, lok := g.constantSide(e.Left, typ)
		r, rok := g.constantSide(e.Right, typ)
		if !lok || !rok {
			return 0, false
		}
		m := mask64(typ.bits)
		switch e.Operator {
		case "+":
			return (l + r) & m, true
		case "-":
			return (l - r) & m, true
		case "*":
			return (l * r) & m, true
		case "&":
			return l & r & m, true
		case "|":
			return (l | r) & m, true
		case "^":
			return (l ^ r) & m, true
		case "<<":
			if r < uint64(typ.bits) {
				return (l << r) & m, true
			}
		case ">>":
			if r < uint64(typ.bits) {
				return (l & m) >> r, true
			}
		}
	case *ast.PrefixExpression:
		if e.Operator == "^" {
			if v, ok := g.constantOperand(e.Right, typ); ok {
				return ^v & mask64(typ.bits), true
			}
		}
	case *ast.InvocationExpression:
		// A conversion folds its operand at the operand's checked width,
		// then applies the destination width. In particular,
		// `u64(max8 + u8(1))` is zero: the addition wraps as u8 before
		// it widens. Evaluating the addition as u64 would invent 256.
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && len(e.Arguments) == 1 {
			if to, isConv := scalars[ident.Value]; isConv && !to.isFloat && !to.isVec && !to.signed {
				source, known := g.constantOperandSourceType(e.Arguments[0], to)
				if !known {
					return 0, false
				}
				if v, ok := g.constantOperand(e.Arguments[0], source); ok {
					return v & mask64(to.bits), true
				}
			}
		}
	}
	return 0, false
}

// constantSide reads one side of a constant operator at the side's own
// type. A side narrower than the operator, `u8(255) + u8(1)` under a u16
// sum (an inlined `a + (b + c)` with literal arguments), wraps at its own
// width before it widens (docs/spec/20-types.md §11.1): it is 0, and
// folding it at the operator's width would invent 256. A bare literal
// takes the operator's type. A signed side of another type is not folded:
// its widening extends the sign, which this fold does not model.
func (g *generator) constantSide(expr ast.Expression, typ scalar) (uint64, bool) {
	if _, bare := expr.(*ast.IntegerLiteral); bare {
		return g.constantOperand(expr, typ)
	}
	own, known := g.constantOperatorType(expr, typ)
	if !known || own.isBool {
		return 0, false
	}
	if own.bits == typ.bits && own.signed == typ.signed {
		return g.constantOperand(expr, typ)
	}
	if own.signed {
		return 0, false
	}
	v, ok := g.constantOperand(expr, own)
	return v & mask64(own.bits), ok
}

// constantOperandSourceType is the source width at an explicit scalar
// conversion. The checked compiler supplies typeOf's recorded arithmetic
// widths. A direct CompileFor caller may omit the checker; in that mode
// only a structurally unambiguous leaf has enough authority. A compound
// expression refuses rather than borrowing the destination width.
func (g *generator) constantOperandSourceType(expr ast.Expression, hint scalar) (scalar, bool) {
	if g.tc != nil {
		inferred, err := g.typeOf(expr, &hint)
		return inferred, err == nil && !inferred.isFloat && !inferred.isVec
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return hint, true
	case *ast.Identifier:
		if c, isConst := g.constantOf(e.Value); isConst {
			typ, known := scalars[c.Type]
			return typ, known && !typ.isFloat && !typ.isVec
		}
	case *ast.InvocationExpression:
		if ident, isIdent := e.Function.(*ast.Identifier); isIdent && len(e.Arguments) == 1 {
			typ, known := scalars[ident.Value]
			return typ, known && !typ.isFloat && !typ.isVec
		}
	}
	return scalar{}, false
}

// constantOperatorType is the type a constant operator folds at: the one
// the checker recorded. Without a checker (a direct CompileFor) it is
// read from the structure: an operator over two sides of one type has
// that type, a shift has its left side's, a complement its operand's, and
// sides of two types refuse. An explicit conversion asks
// constantOperandSourceType instead, which refuses every compound operand
// without a checker.
func (g *generator) constantOperatorType(expr ast.Expression, hint scalar) (scalar, bool) {
	if g.tc != nil {
		return g.constantOperandSourceType(expr, hint)
	}
	switch e := expr.(type) {
	case *ast.PrefixExpression:
		if e.Operator == "^" {
			return g.constantOperatorType(e.Right, hint)
		}
		return scalar{}, false
	case *ast.InfixExpression:
		switch e.Operator {
		case "<<", ">>":
			return g.constantOperatorType(e.Left, hint)
		case "+", "-", "*", "&", "|", "^":
			left, leftKnown := g.constantOperatorType(e.Left, hint)
			right, rightKnown := g.constantOperatorType(e.Right, hint)
			if leftKnown && rightKnown && left.bits == right.bits && left.signed == right.signed {
				return left, true
			}
		}
		return scalar{}, false
	}
	return g.constantOperandSourceType(expr, hint)
}

func mask64(bits int) uint64 {
	if bits >= 64 {
		return ^uint64(0)
	}
	return uint64(1)<<uint(bits) - 1
}

// assignVar stores a computed value into a variable and releases the
// scratch: when the value's producing instruction is the last one emitted
// and the variable lives in a register, the instruction is retargeted to
// write the variable directly (`add w19, w19, #1` instead of `add w9, w19,
// #1; mov w19, w9`); otherwise the move or store as before.
func (g *generator) assignVar(name string, r int) {
	if v, inReg := g.regs[name]; inReg && v >= 0 && (r < vecBase) == (v < vecBase) && g.retargetLast(r, v) {
		g.release(r)
		return
	}
	g.put(g.storeVar(name, r))
	g.release(r)
}

// lastWroteW reports whether the immediately preceding item is an unconditional
// write to Wr. A label may admit another incoming value of Xr.
// `umov Wr, Vn.T[i]` counts: it is not retargetable, but like every write of
// a W register it clears the upper half of Xr (Arm ARM C7.2.371, UMOV:
// X[d] = ZeroExtend(element)), which is the premise of
// Oak.AssemblerSemantics.movW_self_eq_iff.
func lastWroteW(items []asm.Item, r int) bool {
	n := len(items)
	if n == 0 {
		return false
	}
	ins, isIns := items[n-1].(asm.Instruction)
	if !isIns || ins.Cond != "" || !(retargetable[ins.Mnemonic] || ins.Mnemonic == "umov") || len(ins.Operands) == 0 {
		return false
	}
	dst, isReg := ins.Operands[0].(asm.Register)
	return isReg && dst.Num == r && dst.Class == asm.ClassW
}

// retargetable names the instructions whose destination may be renamed
// without changing their meaning: they read their sources only (movk reads
// its destination, the exclusives write a status).
var retargetable = map[string]bool{"movi": true, "umin": true, "umax": true, "cmeq": true, "uqsub": true, "ushr": true, "sshr": true, "fmin": true, "fmax": true, "dup": true, "tbl": true, "ext": true, "cnt": true, "fadd": true, "fsub": true, "fmul": true, "fdiv": true, "fneg": true, "fabs": true, "fsqrt": true, "fmadd": true, "fmov": true, "scvtf": true, "ucvtf": true, "fcvt": true, "add": true, "sub": true, "mul": true, "and": true, "orr": true, "eor": true, "lsl": true, "lsr": true, "asr": true, "udiv": true, "sdiv": true, "msub": true, "madd": true, "mov": true, "movz": true, "mvn": true, "neg": true, "cset": true, "csel": true, "sxtb": true, "sxth": true, "uxtb": true, "uxth": true, "ldr": true, "ldrb": true, "ldrh": true, "ldrsb": true, "ldrsh": true, "ldrsw": true, "clz": true, "rbit": true, "rev": true, "rev16": true, "rev32": true}

// retargetLast rewrites the last emitted instruction's destination from
// scratch register r to register v, when that instruction is the one that
// wrote r and may be renamed.
func (g *generator) retargetLast(r, v int) bool {
	n := len(g.items)
	if n == 0 {
		return false
	}
	ins, isIns := g.items[n-1].(asm.Instruction)
	if !isIns || !retargetable[ins.Mnemonic] || len(ins.Operands) == 0 {
		return false
	}
	dst, isReg := ins.Operands[0].(asm.Register)
	if !isReg {
		return false
	}
	renamed := dst
	switch {
	case (dst.Class == asm.ClassW || dst.Class == asm.ClassX) && dst.Num == r && v < vecBase:
		renamed.Num = v
		renamed.Text = dst.Text[:1] + strconv.Itoa(v)
	case dst.Class == asm.ClassV && (dst.Vec == "s" || dst.Vec == "d") && dst.Lane < 0 && dst.Num == r-vecBase && v >= vecBase:
		// A float scratch in its s or d view: the home keeps the view.
		renamed.Num = v - vecBase
		renamed.Text = dst.Vec + strconv.Itoa(v-vecBase)
	case dst.Class == asm.ClassV && dst.Vec == "q" && dst.Lane < 0 && dst.Num == r-vecBase && v >= vecBase:
		// A vector loaded whole (`ldr q16`): the home takes the load.
		renamed.Num = v - vecBase
		renamed.Text = "q" + strconv.Itoa(v-vecBase)
	case dst.Class == asm.ClassV && isArrangement(dst.Vec) && dst.Lane < 0 && dst.Num == r-vecBase && v >= vecBase:
		// A vector scratch in an arrangement (`v16.16b`): the operation
		// writes the variable's home directly.
		renamed.Num = v - vecBase
		renamed.Text = "v" + strconv.Itoa(v-vecBase) + "." + dst.Vec
	default:
		return false
	}
	operands := append([]asm.Operand{renamed}, ins.Operands[1:]...)
	ins.Operands = operands
	g.items[n-1] = ins
	// The rewritten instruction writes the home, not the scratch: the
	// written set follows it, or a home assigned this way (`depth: u32 =
	// 0` as `mov w16, wzr`) read as unwritten and a later call's spill of
	// it was inconsistent — the checker's unbound register read in the
	// prover's pattern_text.
	delete(g.defined, r)
	g.noteWrite(ins.Mnemonic, ins.Operands)
	g.forget(r)
	g.forget(v)
	return true
}

// isArrangement reports a whole-vector arrangement (`16b`, `8h`, `4s`,
// `2d`, and the 64-bit halves), never a scalar view or a lane.
func isArrangement(vec string) bool {
	switch vec {
	case "16b", "8b", "8h", "4h", "4s", "2s", "2d", "1d":
		return true
	}
	return false
}

// operandType is the common type of a comparison's operands: one
// signedness with widths promoting to the wider (docs/spec/20-types.md
// section 11.1), so `a < b` over i32 and i64 compares 64-bit values. The
// left operand's type alone compared at 32 bits.
func (g *generator) operandType(e *ast.InfixExpression) (scalar, error) {
	left, errL := g.typeOf(e.Left, nil)
	right, errR := g.typeOf(e.Right, nil)
	leftTyped := errL == nil && !isLiteral(e.Left) && !literalOnly(e.Left)
	rightTyped := errR == nil && !isLiteral(e.Right) && !literalOnly(e.Right)
	switch {
	case leftTyped && rightTyped && (implicitlyWidens(left, right) || floatWidens(left, right)):
		return right, nil
	case leftTyped:
		return left, nil
	case rightTyped:
		return right, nil
	}
	return g.typeOf(e.Left, nil)
}

// literalOnly reports an integer expression built from literals alone, as
// the checker reads one (typechecker.literalOnlyWalk): it has no type of
// its own and takes its context's.
func literalOnly(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return true
	case *ast.PrefixExpression:
		return (e.Operator == "-" || e.Operator == "+") && literalOnly(e.Right)
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>":
			return literalOnly(e.Left) && literalOnly(e.Right)
		}
	}
	return false
}

func isLiteral(expr ast.Expression) bool {
	switch expr.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	}
	return false
}

func constantValue(expr ast.Expression) (int64, bool) {
	switch e := expr.(type) {
	case *ast.IntegerLiteral:
		return e.Value, true
	case *ast.InfixExpression:
		// A sum or product of two literals converted to one unsigned type,
		// `u32(8) + u32(8)` (an inlined helper's guard once its literal
		// argument substitutes, compiler/inline.go), folds when the result
		// fits the type, so the fold is exact whatever the context;
		// `u8(200) + u8(100)` wraps at run time and is left to the
		// instructions. The extents checker and the Oak-side lowering fold
		// the same shape by the same rule.
		return foldLiteralPair(e, constantValue)
	case *ast.InvocationExpression:
		if ident, ok := e.Function.(*ast.Identifier); ok && len(e.Arguments) == 1 {
			if _, isConv := scalars[ident.Value]; isConv {
				return constantValue(e.Arguments[0])
			}
		}
	}
	return 0, false
}

// foldLiteralPair folds `T(a) + T(b)`, `T(a) * T(b)`, and `T(a) - T(b)` for
// an unsigned integer type T when the result fits T (a difference when it
// does not go below zero), reading each side with value; a wrapping
// result, a signed or mixed type, or a bare literal is not folded. The
// difference is the shift count of an inlined rotate, `u32(32) - u32(7)`
// (docs/spec/94-assembler.md §9 "Rotates").
func foldLiteralPair(e *ast.InfixExpression, value func(ast.Expression) (int64, bool)) (int64, bool) {
	if e.Operator != "+" && e.Operator != "*" && e.Operator != "-" {
		return 0, false
	}
	typeName := ""
	for _, side := range []ast.Expression{e.Left, e.Right} {
		call, isCall := side.(*ast.InvocationExpression)
		if !isCall || len(call.Arguments) != 1 {
			return 0, false
		}
		conv, isIdent := call.Function.(*ast.Identifier)
		if !isIdent || (typeName != "" && conv.Value != typeName) {
			return 0, false
		}
		typeName = conv.Value
	}
	typ, isScalar := scalars[typeName]
	if !isScalar || typ.signed || typ.isFloat || typ.isBool || typ.isVec || typ.bits > 64 {
		return 0, false
	}
	left, leftConst := value(e.Left)
	right, rightConst := value(e.Right)
	if !leftConst || !rightConst || left < 0 || right < 0 {
		return 0, false
	}
	var result uint64
	switch e.Operator {
	case "+":
		result = uint64(left) + uint64(right)
	case "-":
		if left < right {
			return 0, false
		}
		result = uint64(left - right)
	default:
		if right != 0 && uint64(left) > ^uint64(0)/uint64(right) {
			return 0, false
		}
		result = uint64(left) * uint64(right)
	}
	if typ.bits < 64 && result >= uint64(1)<<uint(typ.bits) || result > 1<<62 {
		return 0, false
	}
	return int64(result), true
}

// isConversion reports the conversion spellings the subset lowers inline
// (not calls): `u32(x)`, `u16_trunc_u64(x)`, `i32_bits_u32(x)`,
// `f64_round_i32(x)`, `i32_saturating_f64(x)`.
func isConversion(name string) bool {
	if _, isCtor := scalars[name]; isCtor && name != "byte" {
		return true
	}
	_, op, _, ok := typechecker.ConversionParts(name)
	return ok && (op == "trunc" || op == "bits" || op == "round" || op == "saturating")
}

// mentionsFloat reports a function touching floating point: a float
// parameter, result, or span element, a float literal, or a float name in
// a local's type or a conversion.
func mentionsFloat(fn *ast.FunctionStatement) bool {
	// The vector file serves floats and the fixed vectors alike: a function
	// mentioning either reserves the d8–d15 save area.
	isFloatType := func(expr ast.Expression) bool {
		if s, ok := scalarOf(expr); ok && (s.isFloat || s.isVec) {
			return true
		}
		if sp, ok := spanOf(expr); ok && sp.elem.isFloat {
			return true
		}
		return false
	}
	for _, p := range fn.Parameters {
		if isFloatType(p.Type) {
			return true
		}
	}
	if fn.ReturnType != nil && isFloatType(fn.ReturnType) {
		return true
	}
	found := false
	walk(fn.Body, func(n ast.Node) {
		switch e := n.(type) {
		case *ast.FloatLiteral:
			found = true
		case *ast.VariableDeclaration:
			if e.Type != nil && isFloatType(e.Type) {
				found = true
			}
		case *ast.InvocationExpression:
			if _, isSimd := simdCallee(e); isSimd {
				found = true
			}
			if ident, ok := e.Function.(*ast.Identifier); ok && (strings.Contains(ident.Value, "f32") || strings.Contains(ident.Value, "f64") || typechecker.FloatIntrinsicName(ident.Value)) {
				found = true
			}
		}
	})
	return found
}

func (g *generator) prefix(e *ast.PrefixExpression, typ scalar) (int, error) {
	switch e.Operator {
	case "!":
		b := scalars["Bool"]
		r, err := g.expr(e.Right, &b)
		if err != nil {
			return 0, err
		}
		g.emit("eor", wr(r), wr(r), imm(1))
		return r, nil
	case "-":
		r, err := g.expr(e.Right, &typ)
		if err != nil {
			return 0, err
		}
		if typ.isFloat {
			g.emit("fneg", reg(r, typ), reg(r, typ))
			return r, nil
		}
		g.emit("neg", reg(r, typ), reg(r, typ))
		g.normalize(r, typ)
		return r, nil
	case "^":
		r, err := g.expr(e.Right, &typ)
		if err != nil {
			return 0, err
		}
		g.emit("mvn", reg(r, typ), reg(r, typ))
		g.normalize(r, typ)
		return r, nil
	}
	return 0, unsupported("prefix operator %s", e.Operator)
}

// namedSource is the type a named conversion states for its operand, nil
// where the lane does not place it.
func namedSource(name string) *scalar {
	if s, placed := scalars[name]; placed {
		return &s
	}
	return nil
}

// convert lowers `T(x)`: the operand's bits at the new width — a widening
// of a signed operand sign-extends, everything else truncates or zero-fills.
//
// A named conversion `{T}_{row}_{S}` states its operand's type, and the
// checker types the operand by it (docs/spec/20-types.md §11.3.4): named
// is S, and the operand is lowered at it. Read by the target instead, an
// integer literal under a float target had no integer type to take and
// was an i32: `f32_round_u64(18446744073709551614)` converted the low 32
// bits as signed, -2.0.
func (g *generator) convert(operand ast.Expression, target scalar, op string, named *scalar) (int, error) {
	source, err := g.typeOf(operand, &target)
	if err != nil {
		return 0, err
	}
	if named != nil && !source.isVec && !named.isVec && source.isFloat == named.isFloat {
		source = *named
	}
	if op == "" && !source.isFloat && !target.isFloat && !source.isVec && !target.isVec && !target.signed {
		// A plain constructor over a constant is the constant at the
		// target width — `u8(1)`, `u8(0)`, `u64(page_size)` — materialized
		// once, normalized by construction: no `and wN, wN, #255` after
		// the `movz`, no mask after a `mov wN, wzr` (the page walkers'
		// status conditionals spent two instructions per constant). The
		// checker admits the constructor only where the value fits.
		if v, isConst := g.constantOperand(operand, source); isConst {
			r, err := g.alloc(target)
			if err != nil {
				return 0, err
			}
			g.constant(r, v&mask64(target.bits), target)
			return r, nil
		}
	}
	r, err := g.expr(operand, &source)
	if err != nil {
		return 0, err
	}
	if source.isFloat || target.isFloat {
		return g.convertFloat(r, source, target, op)
	}
	switch {
	case source.wide() && target.wide():
	case !source.wide() && target.wide():
		if source.signed {
			g.emit("sxtw", xr(r), wr(r))
		} else if !lastWroteW(g.items, r) {
			// A w write clears the upper half: a value just computed by one
			// needs nothing, a value that arrived otherwise (an argument
			// register, whose upper half the caller leaves unspecified) is
			// written once as w.
			g.emit("mov", wr(r), wr(r))
		}
	case source.wide() && !target.wide():
		g.emit("mov", wr(r), wr(r))
		g.normalize(r, target)
	default:
		g.normalize(r, target)
	}
	return r, nil
}

// convertFloat lowers the conversions with a float on either side
// (docs/spec/20-types.md §11.3.4): widening and `round` between floats
// through fcvt, integer to float through scvtf/ucvtf, `bits` through fmov,
// `saturating` float to integer through fcvtzs/fcvtzu (which saturate and
// send NaN to 0, the helper's semantics), and `trunc` float to integer with
// the C backend's range check first — NaN or a value outside the target's
// open interval traps.
func (g *generator) convertFloat(r int, source, target scalar, op string) (int, error) {
	switch {
	case source.isFloat && target.isFloat:
		if source.bits == target.bits {
			return r, nil
		}
		g.emit("fcvt", reg(r, target), reg(r, source))
		return r, nil
	case !source.isFloat && target.isFloat:
		f, err := g.alloc(target)
		if err != nil {
			return 0, err
		}
		if op == "bits" {
			g.emit("fmov", reg(f, target), reg(r, source))
		} else if source.signed {
			g.emit("scvtf", reg(f, target), reg(r, source))
		} else {
			g.emit("ucvtf", reg(f, target), reg(r, source))
		}
		g.release(r)
		return f, nil
	}
	// Float to integer.
	out, err := g.alloc(target)
	if err != nil {
		return 0, err
	}
	switch op {
	case "bits":
		g.emit("fmov", reg(out, target), reg(r, source))
	case "saturating":
		// fcvtzs/fcvtzu saturate at the register's range and send NaN to 0;
		// a narrower target is clamped to its own range afterwards.
		if target.signed {
			g.emit("fcvtzs", reg(out, target), reg(r, source))
		} else {
			g.emit("fcvtzu", reg(out, target), reg(r, source))
		}
		if target.bits < 32 {
			if err := g.clampNarrow(out, target); err != nil {
				return 0, err
			}
		}
		g.normalize(out, target)
	case "trunc":
		low, lowInclusive, high := floatIntegerBounds(source, target)
		bound, err := g.alloc(source)
		if err != nil {
			return 0, err
		}
		g.usedTrap = true
		if err := g.floatConstant(bound, low, source); err != nil {
			return 0, err
		}
		g.emit("fcmp", reg(r, source), reg(bound, source))
		if lowInclusive {
			g.branch("lt", g.trap) // x < low, or unordered
		} else {
			g.branch("le", g.trap) // x <= low, or unordered
		}
		if err := g.floatConstant(bound, high, source); err != nil {
			return 0, err
		}
		g.emit("fcmp", reg(r, source), reg(bound, source))
		g.branch("ge", g.trap) // x >= high (NaN already trapped)
		g.release(bound)
		if target.signed {
			g.emit("fcvtzs", reg(out, target), reg(r, source))
		} else {
			g.emit("fcvtzu", reg(out, target), reg(r, source))
		}
		g.normalize(out, target)
	default:
		return 0, unsupported("a %s conversion from %s to %s", op, source.name, target.name)
	}
	g.release(r)
	return out, nil
}

// clampNarrow clamps a 32-bit value in register r into a narrow integer
// type's range (cmp then csel), the saturation fcvtz* cannot do for u8/u16
// and i8/i16.
func (g *generator) clampNarrow(r int, target scalar) error {
	word := scalars["u32"]
	if target.signed {
		word = scalars["i32"]
	}
	t, err := g.alloc(word)
	if err != nil {
		return err
	}
	var max, min int64
	if target.signed {
		max, min = int64(1)<<uint(target.bits-1)-1, -(int64(1) << uint(target.bits-1))
	} else {
		max = int64(1)<<uint(target.bits) - 1
	}
	g.constant(t, uint64(max), word)
	g.emit("cmp", wr(r), wr(t))
	if target.signed {
		g.emit("csel", wr(r), wr(t), wr(r), asm.Condition{Code: "gt"})
		g.constant(t, uint64(min), word)
		g.emit("cmp", wr(r), wr(t))
		g.emit("csel", wr(r), wr(t), wr(r), asm.Condition{Code: "lt"})
	} else {
		g.emit("csel", wr(r), wr(t), wr(r), asm.Condition{Code: "hi"})
	}
	g.release(t)
	return nil
}

// floatIntegerBounds is the C backend's admitted interval for a
// float-to-integer trunc: (low, high) or [low, high) when -2^(bits-1) - 1
// cannot be represented distinctly from -2^(bits-1) at the source float
// precision (i64 from any float, and i32 from f32 where ULP at -2^31 is 256).
func floatIntegerBounds(source, target scalar) (low float64, lowInclusive bool, high float64) {
	switch {
	case target.signed && target.bits == 64:
		return -9223372036854775808.0, true, 9223372036854775808.0
	case target.signed && target.bits == 32 && source.bits == 32:
		return -2147483648.0, true, 2147483648.0
	case target.signed:
		return float64(-(int64(1) << uint(target.bits-1))) - 1, false, float64(int64(1) << uint(target.bits-1))
	case target.bits == 64:
		return -1.0, false, 18446744073709551616.0
	default:
		return -1.0, false, float64(uint64(1) << uint(target.bits))
	}
}

// intrinsic lowers a correctly rounded float intrinsic: every operand at
// the call's recorded width (narrower operands widen exactly first).
func (g *generator) intrinsic(e *ast.InvocationExpression, typ scalar) (int, error) {
	ident := e.Function.(*ast.Identifier)
	op := floatIntrinsicOps[ident.Value]
	var regs []int
	var fixedAddend bool
	for i, arg := range e.Arguments {
		argType, err := g.typeOf(arg, &typ)
		if err != nil {
			return 0, err
		}
		var r int
		if i == 2 && argType == typ {
			// FMADD reads its final operand at the instruction. A resident
			// addend at the operation's width needs no intervening move.
			r, fixedAddend, err = g.operand(arg, typ)
		} else {
			r, err = g.expr(arg, &argType)
		}
		if err != nil {
			return 0, err
		}
		if !argType.isFloat {
			return 0, unsupported("a non-float operand of %s", ident.Value)
		}
		if argType.bits != typ.bits {
			g.emit("fcvt", reg(r, typ), reg(r, argType))
		}
		regs = append(regs, r)
	}
	switch len(regs) {
	case 1:
		g.emit(op, reg(regs[0], typ), reg(regs[0], typ))
		return regs[0], nil
	case 2:
		g.emit(op, reg(regs[0], typ), reg(regs[0], typ), reg(regs[1], typ))
		g.release(regs[1])
		return regs[0], nil
	case 3:
		// fma(a, b, c) = a*b + c: fmadd d, a, b, c.
		g.emit(op, reg(regs[0], typ), reg(regs[0], typ), reg(regs[1], typ), reg(regs[2], typ))
		g.release(regs[1])
		if !fixedAddend {
			g.release(regs[2])
		}
		return regs[0], nil
	}
	return 0, unsupported("the intrinsic %s with %d operands", ident.Value, len(regs))
}

// call evaluates a call: arguments into x0–x7, live scratch spilled around
// the bl, the result (if any) into a fresh scratch register (-1 for unit).
func (g *generator) call(e *ast.InvocationExpression) (int, error) {
	return g.callWith(e, nil, false)
}

// callWith lowers a call; recordResult, when the callee returns a record,
// is the temp that receives it (chunks stored from x0/x1, or written by
// the callee through x8).
func (g *generator) callWith(e *ast.InvocationExpression, recordResult *recordLocal, tail bool) (int, error) {
	ident := e.Function.(*ast.Identifier)
	callee, ok := g.functions[g.calleeName(ident)]
	if !ok {
		return 0, unsupported("a call to %s", ident.Value)
	}
	if len(e.Arguments) != len(callee.Parameters) {
		return 0, unsupported("a call to %s with %d arguments", ident.Value, len(e.Arguments))
	}
	var resultType *scalar
	if callee.ReturnType != nil && callee.ReturnType.String() != "()" {
		if _, isValue, _ := g.valueLayoutOf(callee.ReturnType); isValue {
			if recordResult == nil {
				return 0, unsupported("a call to %s (returning a record) in scalar position", ident.Value)
			}
		} else {
			s, ok := scalarOf(callee.ReturnType)
			if !ok {
				return 0, unsupported("a call to %s returning %s", ident.Value, callee.ReturnType.String())
			}
			resultType = &s
		}
	}
	// Arguments evaluate into scratch registers first (an argument may
	// itself call), then move to the argument registers: a scalar one, a
	// span or view (`view(&buf)` / `span(&buf)` over an owned array local)
	// its {frame address, u32 length} pair.
	type argument struct {
		regs  []int
		types []scalar
		fixed bool // the registers are a parked span's or a variable's home, never released
		// A constant scalar is materialized straight into its place at the
		// move; an argument already stored to its stack slot needs nothing.
		isConst  bool
		constant uint64
		stored   bool
		stagedAt int64 // stack-pointer offset of a private copy, past the outgoing area
	}
	classes := make([]asm.ArgClass, 0, len(callee.Parameters))
	for _, p := range callee.Parameters {
		class, ok := g.argClassOfAll(p.Type)
		if !ok {
			return 0, unsupported("a call to %s (parameter %s: %s)", ident.Value, p.Name.Value, p.Type.String())
		}
		classes = append(classes, class)
	}
	places, stackBytes := asm.LayoutArguments(classes, g.packedStack)
	if stackBytes > g.outgoing {
		return 0, unsupported("a call to %s: %d bytes of stack arguments, more than the frame reserved", ident.Value, stackBytes)
	}
	// Nested calls use the same outgoing area. Publish a stack argument
	// only after the last later expression that may write that area.
	lastStackCall := -1
	if stackBytes > 0 {
		firstStack := 0
		for !places[firstStack].OnStack {
			firstStack++
		}
		for i := len(e.Arguments) - 1; i > firstStack; i-- {
			if g.outgoingArea(e.Arguments[i]) > 0 {
				lastStackCall = i
				break
			}
		}
	}
	args := make([]argument, 0, len(e.Arguments))
	push := func(i int, a argument) {
		place := places[i]
		if place.OnStack && !a.fixed && !a.isConst && len(a.regs) > 0 {
			offset := place.Offset
			if i < lastStackCall {
				// Keep even a long sequence of arguments out of scratch
				// registers while the nested call evaluates its own arguments.
				if a.types[0].isVec && g.nslots%2 != 0 {
					g.nslots++
				}
				offset = g.slotMem(8 * g.nslots).Offset
				a.stagedAt = offset
				g.nslots += int64(len(a.regs))
				if a.types[0].isVec {
					g.nslots++ // a vector occupies two adjacent slots
				}
			}
			for j, r := range a.regs {
				operand := reg(r, a.types[j])
				if a.types[j].isVec {
					operand = qreg(r - vecBase) // a vector's sixteen bytes, whole
				}
				store := stackStoreOf(a.types[j], len(a.regs) == 1 && a.stagedAt == 0)
				g.emit(store, operand, mem(offset+int64(8*j)))
				g.release(r)
			}
			a.regs, a.stored = nil, a.stagedAt == 0
		}
		args = append(args, a)
	}
	// Sibling calls use only scalar GPR arguments. When all actuals live
	// in registers, evaluating them cannot change any of their homes.
	registerArgs := tail && g.registerSiblingArgs(e.Arguments)
	lastWrite := lastArgumentWrite(e.Arguments)
	for i, arg := range e.Arguments {
		p := callee.Parameters[i]
		if p.Variadic {
			return 0, unsupported("a call to %s (parameter %s is variadic)", ident.Value, p.Name.Value)
		}
		if s, ok := scalarOf(p.Type); ok {
			if !s.isFloat && !s.isVec {
				// Constants and homes that survive earlier outgoing moves
				// can be read when their argument is placed.
				if v, isConst := g.constantOperand(arg, s); isConst {
					push(i, argument{types: []scalar{s}, isConst: true, constant: v})
					continue
				}
				if ident, isIdent := arg.(*ast.Identifier); isIdent && i >= lastWrite {
					if v, inReg := g.regs[ident.Value]; inReg && v < vecBase && (v > 7 || registerArgs && v >= places[i].Reg) {
						if t, known := g.types[ident.Value]; known && t == s {
							push(i, argument{regs: []int{v}, types: []scalar{s}, fixed: true})
							continue
						}
					}
				}
			}
			r, err := g.expr(arg, &s)
			if err != nil {
				return 0, err
			}
			push(i, argument{regs: []int{r}, types: []scalar{s}})
			continue
		}
		if layout, isValue, err := g.valueLayoutOf(p.Type); isValue {
			if err != nil {
				return 0, err
			}
			if layout.isHFA() {
				return 0, unsupported("a call to %s passing a homogeneous floating-point aggregate", ident.Value)
			}
			rec, err := g.recordValueAs(arg, layout)
			if err != nil {
				return 0, err
			}
			if rec.layout != layout {
				return 0, unsupported("a call to %s: a %s where %s is expected", ident.Value, rec.layout.name, layout.name)
			}
			if layout.size > 16 && i >= lastWrite && g.readsInPlace(callee, p) {
				if rec.paramRef {
					push(i, argument{regs: []int{rec.reg}, types: []scalar{scalars["u64"]}, fixed: true})
					continue
				}
				// The callee only reads: the address of the caller's own
				// storage, no copy.
				base, err := g.alloc(scalars["u64"])
				if err != nil {
					return 0, err
				}
				if rec.inReg {
					if err := g.addOffset(base, rec.reg, rec.offset); err != nil {
						return 0, err
					}
				} else {
					g.emit("add", xr(base), sp(), imm(g.slotMem(rec.offset).Offset))
				}
				g.releaseTemps(rec.temps)
				push(i, argument{regs: []int{base}, types: []scalar{scalars["u64"]}})
				continue
			}
			if layout.size > 16 {
				// By reference to a copy the callee owns.
				copied := g.tempRecord(layout)
				if err := g.copyRecord(copied, rec); err != nil {
					return 0, err
				}
				g.releaseTemps(rec.temps)
				base, err := g.alloc(scalars["u64"])
				if err != nil {
					return 0, err
				}
				g.emit("add", xr(base), sp(), imm(g.slotMem(copied.offset).Offset))
				push(i, argument{regs: []int{base}, types: []scalar{scalars["u64"]}})
				continue
			}
			if rec.inReg || g.slotMem(rec.offset).Offset%8 != 0 {
				// A nested record at an unaligned offset, or an array element
				// addressed through a register: its chunks load from an
				// aligned frame copy (whose slots cover the last chunk).
				aligned := g.tempRecord(layout)
				if err := g.copyRecord(aligned, rec); err != nil {
					return 0, err
				}
				g.releaseTemps(rec.temps)
				rec = aligned
			}
			var chunks []int
			var kinds []scalar
			for i := 0; i < layout.chunks(); i++ {
				r, err := g.alloc(scalars["u64"])
				if err != nil {
					return 0, err
				}
				g.emit("ldr", xr(r), g.slotMem(rec.offset+int64(8*i)))
				chunks = append(chunks, r)
				kinds = append(kinds, scalars["u64"])
			}
			push(i, argument{regs: chunks, types: kinds})
			continue
		}
		target, isSpan := g.spanTypeOf(p.Type)
		if !isSpan {
			return 0, unsupported("a call to %s (parameter %s: %s)", ident.Value, p.Name.Value, p.Type.String())
		}
		// A span argument: a named span's pair (a parameter or local, never
		// released), or a fresh pair from view/span(&buf) or subslice.
		value, named, err := g.spanValue(arg, &target, -1, -1)
		if err != nil {
			return 0, unsupported("a call to %s: %v", ident.Value, err)
		}
		push(i, argument{regs: []int{value.baseReg, value.lenReg}, types: []scalar{scalars["u64"], scalars["u32"]}, fixed: named})
	}
	// Variables in caller-saved homes: saved before the argument registers
	// are written (a home may be one of them) and restored after the call.
	var homes []int
	if !tail {
		homes = g.callerHomesLive(e)
	}
	for _, r := range homes {
		g.emit("str", spillReg(r), g.slotMem(g.spillSlot(r)))
	}
	for i, arg := range args {
		place := places[i]
		if tail && !g.hasCalls {
			g.homesUsed[place.Reg] = true
		}
		if arg.stored {
			continue
		}
		if arg.stagedAt != 0 {
			for j, typ := range arg.types {
				r, err := g.alloc(typ)
				if err != nil {
					return 0, err
				}
				operand := reg(r, typ)
				if typ.isVec {
					operand = qreg(r - vecBase)
				}
				delta := int64(8 * j)
				g.emit("ldr", operand, mem(arg.stagedAt+delta))
				g.emit(stackStoreOf(typ, len(arg.types) == 1), operand, mem(place.Offset+delta))
				g.release(r)
			}
			continue
		}
		if arg.isConst {
			typ := arg.types[0]
			if !place.OnStack {
				g.constant(place.Reg, arg.constant, typ)
				continue
			}
			tmp, err := g.alloc(typ)
			if err != nil {
				return 0, err
			}
			g.constant(tmp, arg.constant, typ)
			g.emit(stackStoreOf(typ, true), reg(tmp, typ), mem(place.Offset))
			g.release(tmp)
			continue
		}
		for j, r := range arg.regs {
			typ := arg.types[j]
			switch {
			case typ.isVec && place.OnStack:
				g.emit("str", qreg(r-vecBase), mem(place.Offset))
			case typ.isVec:
				g.vmove(place.Reg, r-vecBase)
			case typ.isFloat && place.OnStack:
				g.emit("str", reg(r, typ), mem(place.Offset))
			case typ.isFloat:
				g.emit("fmov", reg(vecBase+place.Reg, typ), reg(r, typ))
			case !place.OnStack:
				if !registerArgs || place.Reg+j != r {
					g.emit("mov", reg(place.Reg+j, typ), reg(r, typ))
				}
			default:
				g.emit(stackStoreOf(typ, len(arg.regs) == 1), reg(r, typ), mem(place.Offset+int64(8*j)))
			}
			if !arg.fixed {
				g.release(r)
			}
		}
	}
	if recordResult != nil && recordResult.layout.size > 16 {
		// The callee writes its result through x8: into the temp, the
		// local it initializes, or the area this function itself returns.
		g.usedX8 = true
		if recordResult.inReg {
			if err := g.addOffset(8, recordResult.reg, recordResult.offset); err != nil {
				return 0, err
			}
		} else {
			g.emit("add", xr(8), sp(), imm(g.slotMem(recordResult.offset).Offset))
		}
	}
	if tail {
		target := callee.Name.Value
		if g.tailExits == nil {
			g.tailExits = make(map[string]string)
		}
		label := g.tailExits[target]
		if label == "" {
			label = g.newLabel("tail")
			g.tailExits[target] = label
		}
		g.emit("b", asm.Symbol{Name: label})
		return -1, nil
	}
	// Spill the live scratch registers that hold a value: the callee owns
	// x9–x15 and v16–v23 (one allocated for an enclosing expression's
	// result and not yet written holds nothing, and a spill would read it
	// uninitialized — which the checker refuses).
	var spilled []int
	for _, r := range g.live {
		if !g.defined[r] {
			continue
		}
		g.emit("str", spillReg(r), g.slotMem(g.spillSlot(r)))
		spilled = append(spilled, r)
	}
	target := g.calleeName(ident)
	if callee, declared := g.functions[target]; declared {
		// A callee under the vector contract is reached at its native
		// entry; the compiler lowers it natively or drops this caller.
		target = NativeSymbol(callee)
	}
	g.emit("bl", asm.Symbol{Name: target})
	for _, r := range spilled {
		g.emit("ldr", spillReg(r), g.slotMem(g.spill[r]))
	}
	for _, r := range homes {
		g.emit("ldr", spillReg(r), g.slotMem(g.spill[r]))
	}
	if recordResult != nil {
		if recordResult.layout.size <= 16 {
			for i := 0; i < recordResult.layout.chunks(); i++ {
				g.emit("str", xr(i), g.slotMem(recordResult.offset+int64(8*i)))
			}
		}
		return -1, nil
	}
	if resultType == nil {
		return -1, nil
	}
	out, err := g.alloc(*resultType)
	if err != nil {
		return 0, err
	}
	if resultType.isVec {
		g.vmove(out-vecBase, 0)
	} else if resultType.isFloat {
		g.emit("fmov", reg(out, *resultType), reg(vecBase, *resultType))
	} else {
		g.emit("mov", reg(out, *resultType), reg(0, *resultType))
		if !resultType.isBool {
			// AAPCS64 leaves the bits above a narrow result unspecified, as
			// it does above a narrow argument: the caller normalizes, and
			// the verifier's call summary holds it to that (a fresh
			// unknown above the result's width).
			g.normalize(out, *resultType)
		}
	}
	return out, nil
}

// arrayArgument reads a span or view argument: `span(&buf)` for a [*]T
// parameter, `view(&buf)` for a []T one, over an owned array local of the
// parameter's element type.
func (g *generator) arrayArgument(arg ast.Expression, target span) (*arrayLocal, error) {
	call, isCall := arg.(*ast.InvocationExpression)
	if !isCall || len(call.Arguments) != 1 {
		return nil, unsupported("a span argument that is not view(&buf) or span(&buf)")
	}
	ident, isIdent := call.Function.(*ast.Identifier)
	if !isIdent || (ident.Value != "view" && ident.Value != "span") {
		return nil, unsupported("a span argument that is not view(&buf) or span(&buf)")
	}
	if target.writable && ident.Value != "span" {
		return nil, unsupported("a view where a span is expected")
	}
	borrow, isBorrow := call.Arguments[0].(*ast.PrefixExpression)
	if !isBorrow || borrow.Operator != "&" {
		return nil, unsupported("%s of %s (only &buf over an owned array local)", ident.Value, call.Arguments[0].String())
	}
	arr, err := g.arrayOperand(borrow.Right)
	if err != nil {
		return nil, err
	}
	if arr == nil {
		return nil, unsupported("%s of %s (only an owned array local)", ident.Value, borrow.Right.String())
	}
	if arr.elem != target.elem {
		return nil, unsupported("%s over [%d]%s where %s elements are expected", ident.Value, arr.length, arr.elem.name, target.elem.name)
	}
	return arr, nil
}

// forwardedSlot reports the scratch register that the last emitted
// instruction stored to a slot variable's slot: a read of the variable that
// follows its store directly (`t: u32 = f(x); t != NONE`) takes the value
// from the register instead of loading it back. Nothing has written the
// register since — the store is the last instruction.
func (g *generator) forwardedSlot(name string) (int, bool) {
	if v, inReg := g.regs[name]; inReg && v >= 0 {
		return 0, false
	}
	slot, isSlot := g.slots[name]
	if !isSlot || slot < 0 {
		return 0, false
	}
	n := len(g.items)
	if n == 0 {
		return 0, false
	}
	ins, isIns := g.items[n-1].(asm.Instruction)
	if !isIns || ins.Mnemonic != "str" || len(ins.Operands) != 2 {
		return 0, false
	}
	src, isReg := ins.Operands[0].(asm.Register)
	memory, isMem := ins.Operands[1].(asm.Memory)
	if !isReg || !isMem || (src.Class != asm.ClassW && src.Class != asm.ClassX) || src.Num < scratchLow || src.Num > scratchHigh {
		return 0, false
	}
	want := g.slotMem(slot)
	if memory.Base.Class != asm.ClassSP || memory.Offset != want.Offset || memory.Index != nil {
		return 0, false
	}
	return src.Num, true
}

// stackStoreOf is the store that writes a scalar argument to its stack
// slot at the value's own size: a narrow scalar under the packing
// convention shares its 8 bytes with its neighbors, so a u8 is `strb` and a
// u16 `strh`; a word of a span or a record chunk is a whole `str`.
func stackStoreOf(typ scalar, scalarWord bool) string {
	if !scalarWord || typ.isBool || typ.wide() || typ.bits == 32 {
		return "str"
	}
	switch typ.bits {
	case 8:
		return "strb"
	case 16:
		return "strh"
	}
	return "str"
}

// argClassOf is a parameter type's integer-class layout description
// (asm/abi.go): a scalar one register and its natural size, a span two
// registers and sixteen bytes, a record its chunks or one register for a
// reference; false for a type outside the subset (floats and vectors take
// their own registers).
// argClassOfAll is argClassOf with the vector class too: a float or a
// fixed vector, one v register, its natural size and alignment on the
// stack (the AArch64 lane's layout; the RV64 lane places its floats and
// vectors by count, argClassOf).
func (g *generator) argClassOfAll(typ ast.Expression) (asm.ArgClass, bool) {
	if s, ok := scalarOf(typ); ok && (s.isFloat || s.isVec) {
		bytes := int64(16)
		if s.isFloat {
			bytes = int64(s.bits / 8)
		}
		return asm.ArgClass{Words: 1, Bytes: bytes, Align: bytes, Vector: true}, true
	}
	return g.argClassOf(typ)
}

func (g *generator) argClassOf(typ ast.Expression) (asm.ArgClass, bool) {
	if s, ok := scalarOf(typ); ok {
		if s.isFloat || s.isVec {
			return asm.ArgClass{}, false
		}
		size := int64(s.bits / 8)
		if s.isBool {
			size = 4
		}
		return asm.ArgClass{Words: 1, Bytes: size, Align: size}, true
	}
	if layout, isValue, err := g.valueLayoutOf(typ); isValue {
		if err != nil || layout.isHFA() {
			return asm.ArgClass{}, false
		}
		regs := 1
		if layout.size <= 16 {
			regs = layout.chunks()
		}
		return asm.ArgClass{Words: regs, Bytes: int64(regs) * 8, Align: 8}, true
	}
	if _, ok := g.spanTypeOf(typ); ok {
		return asm.ArgClass{Words: 2, Bytes: 16, Align: 8}, true
	}
	return asm.ArgClass{}, false
}

// outgoingArea sizes the stack-argument area this body's calls need: the
// largest over its calls to program functions, from the callees'
// signatures under the same layout the callees read (rounded to 16).
func (g *generator) outgoingArea(body ast.Expression) int64 {
	most := int64(0)
	walk(body, func(n ast.Node) {
		call, isCall := n.(*ast.InvocationExpression)
		if !isCall {
			return
		}
		ident, isIdent := call.Function.(*ast.Identifier)
		if !isIdent {
			return
		}
		callee, known := g.functions[ident.Value]
		if !known {
			return
		}
		var classes []asm.ArgClass
		for _, p := range callee.Parameters {
			if class, ok := g.argClassOfAll(p.Type); ok {
				classes = append(classes, class)
			}
		}
		if _, bytes := asm.LayoutArguments(classes, g.packedStack); bytes > most {
			most = bytes
		}
	})
	return most
}

// callerHomesLive lists the caller-saved homes of the variables in scope,
// in register order: the registers a call would clobber that hold a value
// the body may still read.
func (g *generator) callerHomesLive(call *ast.InvocationExpression) []int {
	at, known := -1, false
	if g.lv != nil {
		at, known = g.lv.calls[call]
	}
	seen := map[int]bool{}
	var out []int
	for name, r := range g.regs {
		if !isCallerHome(r) || seen[r] {
			continue
		}
		if known && !g.lv.liveAfter(name, at) {
			continue // dead after this call: nothing to keep
		}
		seen[r] = true
		out = append(out, r)
	}
	sort.Ints(out)
	return out
}

// isCallerHome reports a register of the caller-saved home pools: the
// integer ones, and the vector ones v16–v31 of Lane.VectorHomes.
func isCallerHome(r int) bool {
	return r == 16 || r == 17 || (r >= 2 && r <= 7) || (r >= scratchLow && r <= scratchHigh) || (r >= vecBase+vecScratchLow && r <= vecBase+vecScratchHigh)
}

// spillSlot is a register's spill slot, allotted on first use: eight
// bytes for an integer register, sixteen aligned bytes for a vector one
// (a q register spills whole; a scratch may hold a vector or a float).
func (g *generator) spillSlot(r int) int64 {
	if _, ok := g.spill[r]; !ok {
		if r >= vecBase {
			if g.nslots%2 != 0 {
				g.nslots++
			}
			g.spill[r] = 8 * g.nslots
			g.nslots += 2
		} else {
			g.spill[r] = 8 * g.nslots
			g.nslots++
		}
	}
	return g.spill[r]
}

// spillReg is the whole-register view a scratch register spills as.
func spillReg(r int) asm.Register {
	if r >= vecBase {
		return qreg(r - vecBase)
	}
	return xr(r)
}

// ---- helpers ------------------------------------------------------------------

// boolConditional recognizes `cond ? a | b`: two arms on the Bool literals,
// or one literal and a trailing wildcard.
// constantArm is the arm a Boolean-literal scrutinee selects — `true ? {
// … }`, a source idiom for a scope, or a `false` that disables a branch —
// so the conditional lowers as that arm alone: no Bool materialized and
// tested, no label, no dead arm (docs/spec/94-assembler.md §9 "Constant
// conditions"). The arm may be nil (a statement conditional without an
// else arm whose literal is false): nothing to lower.
func constantArm(match *ast.MatchExpression) (ast.Expression, bool) {
	lit, isLit := match.Scrutinee.(*ast.Boolean)
	if !isLit {
		return nil, false
	}
	whenTrue, whenFalse, ok := boolConditional(match)
	if !ok {
		whenTrue, whenFalse, ok = statementConditional(match)
	}
	if !ok {
		return nil, false
	}
	if lit.Value {
		return whenTrue, true
	}
	return whenFalse, true
}

func boolConditional(match *ast.MatchExpression) (whenTrue, whenFalse ast.Expression, ok bool) {
	return match.BoolBranches()
}

// statementConditional recognizes `cond ? a` and `cond ? a | b` in
// statement position: the true arm, and the false arm or nil when the
// conditional has none (the parser's sugar leaves the false arm empty).
func statementConditional(match *ast.MatchExpression) (whenTrue, whenFalse ast.Expression, ok bool) {
	if match.Scrutinee == nil || len(match.Arms) == 0 || len(match.Arms) > 2 {
		return nil, nil, false
	}
	for i, arm := range match.Arms {
		switch pattern := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			lit, isBool := pattern.Value.(*ast.Boolean)
			if !isBool {
				return nil, nil, false
			}
			if lit.Value {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		case *ast.WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			whenFalse = arm.Body
		default:
			return nil, nil, false
		}
	}
	return whenTrue, whenFalse, whenTrue != nil
}

// calleeName resolves the function a call names: `is_valid_utf8` is the
// standard library's validator `utf8.valid` when a module build carries it
// (docs/spec/70-strings.md section 8; the C backend makes the same call),
// otherwise the name as spelled. Which function the validator is comes from
// the build (Lane.Utf8Validator) and never from a spelling: a function of
// the program that is spelled like the validator's internal name is the
// program's own. Without a validator the builtin's name is no function of
// the program, so the body that calls it is left to the C backend.
func (g *generator) calleeName(ident *ast.Identifier) string {
	if ident.Value == "is_valid_utf8" && g.utf8Validator != "" {
		if _, has := g.functions[g.utf8Validator]; has {
			return g.utf8Validator
		}
	}
	return ident.Value
}

// mentionsCall reports a body with a call to a program function or assert
// (a conversion `u32(x)` is not a call). functions are the program's: a
// float intrinsic's name is an instruction only where no function of the
// program is declared under it, as the lowering reads it (g.intrinsic).
func mentionsCall(body ast.Node, functions map[string]*ast.FunctionStatement) bool {
	found := false
	walk(body, func(n ast.Node) {
		if call, ok := n.(*ast.InvocationExpression); ok {
			if _, isLibrary := libraryMember(call); isLibrary {
				return // an instruction function is an instruction, not a call
			}
			if _, isSimd := simdCallee(call); isSimd {
				return // a vector operation is an instruction too
			}
			if ident, ok := call.Function.(*ast.Identifier); ok {
				if isConversion(ident.Value) || ident.Value == "assert" || ident.Value == "len" || ident.Value == "view" || ident.Value == "span" || ident.Value == "subslice" {
					return
				}
				if _, declared := functions[ident.Value]; !declared && typechecker.FloatIntrinsicName(ident.Value) {
					return
				}
			}
			found = true
		}
	})
	return found
}

// walk visits the nodes of the subset's shapes.
func walk(n ast.Node, visit func(ast.Node)) {
	if n == nil {
		return
	}
	visit(n)
	switch e := n.(type) {
	case *ast.BlockStatement:
		for _, s := range e.Statements {
			walk(s, visit)
		}
	case *ast.BlockExpression:
		if e.Block != nil {
			walk(e.Block, visit)
		}
	case *ast.ExpressionStatement:
		walk(e.Expression, visit)
	case *ast.VariableDeclaration:
		if e.Value != nil {
			walk(e.Value, visit)
		}
	case *ast.AssignmentStatement:
		walk(e.Value, visit)
	case *ast.IndexAssignmentStatement:
		walk(e.Target, visit)
		walk(e.Value, visit)
	case *ast.IndexExpression:
		walk(e.Left, visit)
		walk(e.Index, visit)
	case *ast.WhileStatement:
		walk(e.Condition, visit)
		walk(e.Body, visit)
	case *ast.IfStatement:
		walk(e.Condition, visit)
		if e.Consequence != nil {
			walk(e.Consequence, visit)
		}
		if e.Alternative != nil {
			walk(e.Alternative, visit)
		}
	case *ast.InfixExpression:
		walk(e.Left, visit)
		walk(e.Right, visit)
	case *ast.PrefixExpression:
		walk(e.Right, visit)
	case *ast.InvocationExpression:
		for _, a := range e.Arguments {
			walk(a, visit)
		}
	case *ast.ArrayLiteral:
		for _, a := range e.Elements {
			walk(a, visit)
		}
	case *ast.RecordLiteral:
		for _, field := range e.FieldOrder {
			if value, given := e.Fields[field.Name]; given {
				walk(value, visit)
			}
		}
	case *ast.VariantExpression:
		if e.Payload != nil {
			walk(e.Payload, visit)
		}
	case *ast.MatchExpression:
		walk(e.Scrutinee, visit)
		for _, arm := range e.Arms {
			walk(arm.Body, visit)
		}
	}
}

func statementLine(stmt ast.Statement) int {
	switch s := stmt.(type) {
	case *ast.VariableDeclaration:
		return s.Token.Line
	case *ast.AssignmentStatement:
		return s.Token.Line
	case *ast.WhileStatement:
		return s.Token.Line
	case *ast.IfStatement:
		return s.Token.Line
	case *ast.ExpressionStatement:
		return s.Token.Line
	case *ast.BreakStatement:
		return s.Token.Line
	case *ast.IndexAssignmentStatement:
		return s.Token.Line
	}
	return 0
}

// ---- spans ------------------------------------------------------------------------

// spanOperand resolves the span or view a `len(v)` / `v[i]` names.
func (g *generator) spanOperand(expr ast.Expression) (span, error) {
	ident, isIdent := expr.(*ast.Identifier)
	if !isIdent {
		return span{}, unsupported("an index into %s (not a span parameter)", expr.String())
	}
	sp, ok := g.spans[ident.Value]
	if !ok {
		return span{}, unsupported("an index into %s (not a span parameter)", ident.Value)
	}
	return sp, nil
}

// guardedIndex evaluates an element index into a 32-bit scratch register
// and emits the checker's guard: `cmp wI, wL; b.hs <trap>` right before the
// access, so an index at or past the length traps and the fall-through
// path carries the fact that wI < len.
func (g *generator) guardedIndex(sp span, index ast.Expression) (int, error) {
	return g.guardedIndexAt(sp, index, nil)
}

// fillBlockAddressAt lowers the four scalar stores made by unrolledFill from
// one address. The first store emits the ordinary four-lane slack idiom and
// derives a 32-byte region; the following stores use immediate offsets inside
// it. This metadata is a lowering hint, never proof authority: asm.Check must
// derive the region from the branches and scaled add before admitting a store.
func (g *generator) fillBlockAddressAt(sp span, index, value ast.Expression, tok token.Token) (asm.Memory, bool, bool, error) {
	info, marked := rewriteFillBlockIndex(tok)
	zero, isZero := constantValue(value)
	valueType, valueErr := g.typeOf(value, nil)
	if !marked || info.width != 4 || info.offset < 0 || info.offset >= info.width || !sp.writable || sp.elem.bits != 64 || sp.lenReg < 0 || !isZero || zero != 0 || valueErr != nil || valueType.name != "u64" {
		return asm.Memory{}, false, false, nil
	}
	if g.fillBlocks == nil {
		g.fillBlocks = map[string]fillBlockState{}
	}
	if info.offset == 0 {
		delete(g.fillBlocks, info.group)
		name, isIdent := index.(*ast.Identifier)
		typ, err := g.typeOf(index, nil)
		if err != nil || !isIdent || typ.name != "u32" {
			return asm.Memory{}, false, false, nil
		}
		idx, hasHome := g.indexHome(index)
		releaseIndex := false
		if !hasHome {
			idx, err = g.indexValue(index)
			if err != nil {
				return asm.Memory{}, false, true, err
			}
			releaseIndex = true
		}
		limit, err := g.alloc(scalars["u32"])
		if err != nil {
			if releaseIndex {
				g.release(idx)
			}
			return asm.Memory{}, false, true, err
		}
		address, err := g.alloc(scalars["u64"])
		if err != nil {
			g.release(limit)
			if releaseIndex {
				g.release(idx)
			}
			return asm.Memory{}, false, true, err
		}
		g.usedTrap = true
		g.emit("cmp", wr(sp.lenReg), imm(info.width))
		g.branch("lo", g.trap)
		g.emit("sub", wr(limit), wr(sp.lenReg), imm(info.width))
		g.emit("cmp", wr(idx), wr(limit))
		g.branch("hi", g.trap)
		g.emit("add", xr(address), xr(sp.baseReg), asm.Extended{Reg: wr(idx), Kind: "uxtw", Amount: int64(log2Bytes(sp.elem.bits / 8))})
		g.release(limit)
		if releaseIndex {
			g.release(idx)
		}
		g.fillBlocks[info.group] = fillBlockState{
			index: name.Value, next: 1, width: info.width,
			baseReg: sp.baseReg, lenReg: sp.lenReg, elementBytes: sp.elem.bits / 8, addressReg: address,
		}
		return asm.Memory{Base: xr(address)}, false, true, nil
	}
	state, active := g.fillBlocks[info.group]
	if !active || info.offset != state.next || info.width != state.width || sp.baseReg != state.baseReg || sp.lenReg != state.lenReg || sp.elem.bits/8 != state.elementBytes {
		if active {
			g.release(state.addressReg)
		}
		delete(g.fillBlocks, info.group)
		return asm.Memory{}, false, false, nil
	}
	add, isAdd := index.(*ast.InfixExpression)
	base, isBase := func() (*ast.Identifier, bool) {
		if !isAdd || add.Operator != "+" {
			return nil, false
		}
		id, ok := add.Left.(*ast.Identifier)
		return id, ok
	}()
	offset, isOffset := int64(0), false
	if isAdd {
		offset, isOffset = constantValue(add.Right)
	}
	if !isBase || base.Value != state.index || !isOffset || offset != info.offset {
		g.release(state.addressReg)
		delete(g.fillBlocks, info.group)
		return asm.Memory{}, false, false, nil
	}
	state.next++
	release := state.next == state.width
	if state.next == state.width {
		delete(g.fillBlocks, info.group)
	} else {
		g.fillBlocks[info.group] = state
	}
	return asm.Memory{Base: xr(state.addressReg), Offset: info.offset * int64(state.elementBytes)}, release, true, nil
}

// The checker's fallback is keyed by the emitted instruction's line.
func (g *generator) spanIndexProven(tok *token.Token) bool {
	return g.elide && tok != nil && g.tc != nil && !g.guardLines[g.line] &&
		(g.tc.IndexProven(*tok) || rewriteProvenIndex(*tok))
}

// guardedIndexAt is guardedIndex for the access at tok: when the checker
// proved the index in range (IndexProven) and the lowering elides, the
// guard is left out and the index is read from the variable's own
// callee-saved register where it has one — the register the loop's exit
// test compared, so the checker's fact from that test admits the access
// without a second compare.
func (g *generator) guardedIndexAt(sp span, index ast.Expression, tok *token.Token) (int, error) {
	if g.spanIndexProven(tok) {
		// A constant index the typechecker proved (`state[0]` under
		// `assert(len(state) == u32(1))`, `src[3]` under `len(src) >= 4`):
		// the constant in a register with no guard; the checker knows the
		// register's value and admits the access from the span's proven
		// minimum (Oak.Assembler.constant_index_bound, exact_length_min).
		if k, isConst := constantValue(index); isConst && k >= 0 && k < 1<<32 {
			r, err := g.indexValueAtBound(index, sp.frameLen)
			if err != nil {
				return 0, err
			}
			g.noteElided(tok)
			return r, nil
		}
		idxType, err := g.typeOf(index, nil)
		if err == nil && !idxType.signed && !idxType.isBool && !idxType.isFloat && !idxType.wide() {
			if ident, isIdent := index.(*ast.Identifier); isIdent {
				if v, inReg := g.regs[ident.Value]; inReg && v >= 0 {
					// The variable's register is the index; the load's
					// destination is a fresh scratch (the caller allocates).
					g.noteElided(tok)
					return -v - 2, nil // encoded: a fixed register, not a scratch
				}
			}
			r, err := g.indexValueAtBound(index, sp.frameLen)
			if err != nil {
				return 0, err
			}
			g.noteElided(tok)
			return r, nil
		}
	}
	if ident, isIdent := index.(*ast.Identifier); isIdent && tok != nil {
		// An index that is a register variable of unsigned 32-bit type:
		// the guard compares the variable's own register and the access
		// indexes by it — no copy (the checker keys its fact on the
		// compared register, whichever it is).
		if v, inReg := g.regs[ident.Value]; inReg && v >= 0 && v < vecBase {
			if t, ok := g.types[ident.Value]; ok && !t.signed && !t.isBool && !t.isFloat && !t.isVec && !t.wide() {
				g.usedTrap = true
				if immediate, ok := g.frameLengthImmediate(sp.frameLen); ok {
					g.emit("cmp", wr(v), immediate)
				} else {
					g.emit("cmp", wr(v), wr(sp.lenReg))
				}
				g.branch("hs", g.trap)
				return -v - 2, nil
			}
		}
	}
	r, err := g.indexValueAtBound(index, sp.frameLen)
	if err != nil {
		return 0, err
	}
	g.guardSpanIndex(sp, r)
	return r, nil
}

func (g *generator) guardSpanIndex(sp span, r int) {
	g.usedTrap = true
	if immediate, ok := g.frameLengthImmediate(sp.frameLen); ok {
		// A span over a frame array: the frame idiom's constant guard, so
		// the checker bounds the access inside the declared frame.
		g.emit("cmp", wr(r), immediate)
	} else {
		g.emit("cmp", wr(r), wr(sp.lenReg))
	}
	g.branch("hs", g.trap)
}

func (g *generator) frameLengthImmediate(length int64) (asm.Immediate, bool) {
	if length <= 0 {
		return asm.Immediate{}, false
	}
	return g.addSubImmediate(uint64(length))
}

// indexValue checks that the index is representable in the memory model's
// unsigned 32-bit element register.
func (g *generator) indexValue(index ast.Expression) (int, error) {
	return g.indexValueAtBound(index, 0)
}

func (g *generator) indexValueAtBound(index ast.Expression, bound int64) (int, error) {
	r, typ, err := g.rawIndexValue(index)
	if err == nil {
		err = g.checkIndexRange(r, typ, bound)
	}
	return r, err
}

// A store consumes the index expression before its value expression. Keep
// the whole index until both have run: a high word is a bounds failure of
// the store, not a failure of evaluating the index itself.
func (g *generator) rawIndexValue(index ast.Expression) (int, scalar, error) {
	if k, isConst := constantValue(index); isConst && k >= 0 && k < 1<<32 {
		// A bare literal index (`cursor[0]`) is the unsigned constant it
		// spells, whatever type inference would default it to.
		r, err := g.alloc(scalars["u32"])
		if err != nil {
			return 0, scalar{}, err
		}
		g.constant(r, uint64(k), scalars["u32"])
		return r, scalars["u32"], nil
	}
	idxType, err := g.typeOf(index, nil)
	if err != nil {
		return 0, scalar{}, err
	}
	if idxType.isBool || idxType.isFloat || (idxType.signed && idxType.bits != 32) {
		return 0, scalar{}, unsupported("an element index of type %s (indices are unsigned or i32)", idxType.name)
	}
	r, err := g.expr(index, &idxType)
	if err != nil {
		return 0, scalar{}, err
	}
	return r, idxType, nil
}

func (g *generator) checkIndexRange(r int, typ scalar, bound int64) error {
	if typ.signed {
		// With a short extent, the unsigned bounds comparison already
		// rejects every negative i32. A longer span can otherwise admit
		// -2 as element 0xfffffffe.
		if bound <= 0 || bound > 1<<31 {
			g.emit("cmp", wr(r), imm(0))
			g.usedTrap = true
			g.branch("lt", g.trap)
		}
		return nil
	}
	if !typ.wide() {
		return nil
	}
	high, err := g.alloc(scalars["u64"])
	if err != nil {
		return err
	}
	g.emit("lsr", xr(high), xr(r), imm(32))
	g.usedTrap = true
	g.emit("cbnz", xr(high), asm.Symbol{Name: g.trap})
	g.release(high)
	return nil
}

// A stable, total scalar index can stay beside the final access. Otherwise
// evaluate it now into a private scratch, preserved across calls in the RHS.
func (g *generator) captureStoreIndex(index, value ast.Expression) (int, scalar, error) {
	if _, literal := constantValue(index); literal || (g.speculable(index) && !operandsMayWrite(value)) {
		return -1, scalar{}, nil
	}
	return g.rawIndexValue(index)
}

func log2Bytes(bytes int) int {
	n := 0
	for 1<<uint(n) < bytes {
		n++
	}
	return n
}

// arrayOperand names an owned array local, or nil.
func (g *generator) arrayOperand(expr ast.Expression) (*arrayLocal, error) {
	p, err := g.placeOf(expr)
	if err != nil {
		return nil, err
	}
	return p.arr, nil
}

// staticArrayOf resolves the array an expression names — an owned array
// local, or an array field through any chain of record fields and record
// elements — without emitting code: the element type and length only. The
// type queries (typeOf, `len`) go through it, so a query never lowers an
// element address; placeOf does that once, when the access is lowered.
func (g *generator) staticArrayOf(expr ast.Expression) (elem scalar, elemLayout *recordLayout, length int64, ok bool) {
	switch e := expr.(type) {
	case *ast.Identifier:
		if arr, isArray := g.arrays[e.Value]; isArray {
			return arr.elem, arr.elemLayout, arr.length, true
		}
		if sa, isScalar := g.scalarArrays[e.Value]; isScalar {
			return sa.elem, nil, sa.length, true
		}
		if gl, isTable := g.tables[e.Value]; isTable {
			return scalars[gl.Elem], nil, gl.Length, true
		}
		if decl, isAggregate := g.aggregates[e.Value]; isAggregate && !g.shadowed(e.Value) {
			if elem, elemLayout, length, err := g.arrayTypeOf(decl.Type); err == nil {
				return elem, elemLayout, length, true
			}
		}
	case *ast.IndexExpression:
		if !e.Dot {
			return scalar{}, nil, 0, false
		}
		base, err := g.recordLayoutOfExpr(e.Left)
		if err != nil {
			return scalar{}, nil, 0, false
		}
		if name, isName := e.Index.(*ast.Identifier); isName {
			if field, has := base.fields[name.Value]; has && field.kind == fieldArray {
				return field.typ, field.layout, field.length, true
			}
		}
	}
	return scalar{}, nil, 0, false
}

func (g *generator) arrayIndexProven(tok *token.Token) bool {
	return g.elide && tok != nil && g.tc != nil && !g.guardLines[tok.Line] && (g.tc.IndexProven(*tok) || rewriteProvenIndex(*tok))
}

// arrayAddress lowers `buf[i]` to a memory operand: a literal index inside
// the array addresses its slot directly through sp; any other index goes
// through the frame address of the array under the constant guard
// `cmp wI, #N; b.hs trap` — the checker's frame-array idiom. The returned
// registers are released by the caller (the index may be spent as the
// load's destination, so it is returned separately).
func (g *generator) arrayAddress(arr *arrayLocal, index ast.Expression, tok *token.Token) (address asm.Memory, indexReg, baseReg int, err error) {
	size := int64(arr.elem.bits / 8)
	elide := g.arrayIndexProven(tok)
	if k, isConst := constantValue(index); isConst && k >= 0 && k < arr.length {
		// A constant element: its place — rebased through a temporary when
		// the offset is past the load's immediate (a field far into a large
		// element, the OS pilot's N8), returned as the base to release.
		mem, temp, err := g.reachable(arr.loc().plus(k*size), size)
		if err != nil {
			return asm.Memory{}, 0, 0, err
		}
		return mem, -1, temp, nil
	}
	if home, isHome := g.indexHome(index); isHome {
		// A 32-bit index in its own register — a local's home or a
		// promoted field's (nativegen/fields.go) — is guarded and read
		// where it lies; no copy, nothing to release (idx is -1).
		base, releaseBase := arr.reg, -1
		if !arr.inReg || arr.offset != 0 {
			base, err = g.alloc(scalars["u64"])
			if err != nil {
				return asm.Memory{}, 0, 0, err
			}
			releaseBase = base
		}
		if arr.inReg && arr.offset != 0 {
			if err := g.addOffset(base, arr.reg, arr.offset); err != nil {
				return asm.Memory{}, 0, 0, err
			}
		} else if !arr.inReg {
			g.emit("add", xr(base), sp(), imm(g.slotMem(arr.offset).Offset))
		}
		if elide {
			g.noteElided(tok)
		} else {
			if err := g.constantGuard(home, arr.length); err != nil {
				return asm.Memory{}, 0, 0, err
			}
		}
		idx := wr(home)
		return asm.Memory{Base: xr(base), Index: &idx, Shift: log2Bytes(int(size)), Extend: "uxtw"}, -1, releaseBase, nil
	}
	r, err := g.indexValueAtBound(index, arr.length)
	if err != nil {
		return asm.Memory{}, 0, 0, err
	}
	// Check elision over an owned array or a constant table (docs/spec/
	// 94-assembler.md §9 "Check elision"): an index the typechecker proved
	// in range — a masked index into a 256-entry table, a constant under
	// a static length — is lowered without its constant guard, and the
	// checker admits the access from the facts on the path (the mask's
	// bound, Oak.Assembler.masked_index_bound) or the compiler keeps this
	// line's guards.
	return g.arrayAddressAt(arr, r, !elide, tok)
}

// indexHome is the register a 32-bit unsigned (or i32) index already lives
// in: a variable's home, or a promoted record field's.
func (g *generator) indexHome(index ast.Expression) (int, bool) {
	var name string
	switch e := index.(type) {
	case *ast.Identifier:
		name = e.Value
	case *ast.IndexExpression:
		hidden, _, isPromoted := g.promotedFieldOf(e)
		if !isPromoted {
			return 0, false
		}
		name = hidden
	default:
		return 0, false
	}
	v, inReg := g.regs[name]
	typ, typed := g.types[name]
	if !inReg || !typed || v < 0 || v >= vecBase || typ.isBool || typ.isFloat || typ.isVec || typ.wide() || (typ.signed && typ.bits != 32) {
		return 0, false
	}
	return v, true
}

// arrayAddressReg is arrayAddress over an index already evaluated into
// the 32-bit scratch register r (an index computed before the place, when
// its expression calls — the call's clobber must precede the place's
// facts, docs/spec/94-assembler.md §9).
func (g *generator) arrayAddressReg(arr *arrayLocal, r int) (address asm.Memory, indexReg, baseReg int, err error) {
	return g.arrayAddressAt(arr, r, true, nil)
}

// arrayAddressAt forms the element address from the index in r, with the
// constant guard unless the access was elided (arrayAddress).
func (g *generator) arrayAddressAt(arr *arrayLocal, r int, guard bool, tok *token.Token) (address asm.Memory, indexReg, baseReg int, err error) {
	size := int64(arr.elem.bits / 8)
	base, releaseBase := arr.reg, -1
	if !arr.inReg || arr.offset != 0 {
		base, err = g.alloc(scalars["u64"])
		if err != nil {
			return asm.Memory{}, 0, 0, err
		}
		releaseBase = base
	}
	if arr.inReg && arr.offset != 0 {
		// An array field inside a computed element: its address is the
		// element's plus the field offset (the checker narrows the region).
		if err := g.addOffset(base, arr.reg, arr.offset); err != nil {
			return asm.Memory{}, 0, 0, err
		}
	} else if !arr.inReg {
		g.emit("add", xr(base), sp(), imm(g.slotMem(arr.offset).Offset))
	}
	if guard {
		if err := g.constantGuard(r, arr.length); err != nil {
			return asm.Memory{}, 0, 0, err
		}
	} else {
		g.noteElided(tok)
	}
	idx := wr(r)
	return asm.Memory{Base: xr(base), Index: &idx, Shift: log2Bytes(int(size)), Extend: "uxtw"}, r, releaseBase, nil
}

// callsProgramFunction reports an expression that calls one of the
// program's functions (a `bl` in the lowering, which clobbers every
// scratch register and, to the checker, every fact about them).
func (g *generator) callsProgramFunction(expr ast.Expression) bool {
	found := false
	walk(expr, func(n ast.Node) {
		if call, isCall := n.(*ast.InvocationExpression); isCall && !found {
			if ident, isIdent := call.Function.(*ast.Identifier); isIdent {
				if _, known := g.functions[ident.Value]; known {
					found = true
				}
			}
		}
	})
	return found
}

// constantGuard emits the constant index guard `cmp wI, #N; b.hs trap`
// over an array of N elements. On AArch64, #N may use the add/sub immediate's
// 12-bit shift; a length outside the target's compare-immediate vocabulary is
// materialized in a scratch register first (`movz wK, #N; cmp wI, wK`). The
// checker reads either spelling as the same constant guard (asm/check.go, a
// compare against a register holding a known constant).
func (g *generator) constantGuard(r int, length int64) error {
	g.usedTrap = true
	if immediate, ok := g.addSubImmediate(uint64(length)); ok {
		g.emit("cmp", wr(r), immediate)
	} else {
		k, err := g.alloc(scalars["u32"])
		if err != nil {
			return err
		}
		g.constant(k, uint64(length), scalars["u32"])
		g.emit("cmp", wr(r), wr(k))
		g.release(k)
	}
	g.branch("hs", g.trap)
	return nil
}

// arrayElement lowers a load from an owned array local.
func (g *generator) arrayElement(arr *arrayLocal, index ast.Expression, tok *token.Token) (int, error) {
	return g.arrayElementReg(arr, index, -1, tok)
}

// arrayElementReg is arrayElement over an index already in register r
// (r < 0: evaluate index here).
func (g *generator) arrayElementReg(arr *arrayLocal, index ast.Expression, r int, tok *token.Token) (int, error) {
	var address asm.Memory
	var idx, base int
	var err error
	if r >= 0 {
		address, idx, base, err = g.arrayAddressReg(arr, r)
	} else {
		address, idx, base, err = g.arrayAddress(arr, index, tok)
	}
	if err != nil {
		return 0, err
	}
	out := idx
	if idx < 0 || arr.elem.isFloat {
		out, err = g.alloc(arr.elem)
		if err != nil {
			return 0, err
		}
	}
	g.emitCheckedIndex(tok, arr.length, loadOf(arr.elem), reg(out, arr.elem), address)
	if base >= 0 {
		g.release(base)
	}
	if idx >= 0 && out != idx {
		g.release(idx)
	}
	g.releaseTemps(arr.temps)
	return out, nil
}

// storeToPlace stores into a resolved place: a scalar field at its width,
// a record (a nested field or an array element) by its exact size.
func (g *generator) storeToPlace(target place, s *ast.IndexAssignmentStatement) error {
	switch {
	case target.sc != nil:
		if target.sc.readOnly {
			return unsupported("a store into %s through a read-only view", s.Target.String())
		}
		value, err := g.expr(s.Value, &target.sc.typ)
		if err != nil {
			return err
		}
		if err := g.fieldStore(target.sc, value); err != nil {
			return err
		}
		g.release(value)
		g.releaseTemps(target.sc.temps)
		return nil
	case target.rec != nil:
		src, err := g.recordValueAs(s.Value, target.rec.layout)
		if err != nil {
			return err
		}
		return g.storeRecordToPlace(target, src, s)
	case target.arr != nil:
		// `r.h = f(r.h)` / `r.h = [8]u32{…}`: a whole owned array of
		// scalars stored as one value.
		if dst, isValue := g.arrayAsRecord(target.arr); isValue {
			src, err := g.recordValueAs(s.Value, dst.layout)
			if err != nil {
				return err
			}
			return g.storeRecordToPlace(place{rec: dst}, src, s)
		}
	}
	return unsupported("a store to the array %s", s.Target.String())
}

// storeRecordToPlace copies an evaluated record value into a record place.
func (g *generator) storeRecordToPlace(target place, src *recordLocal, s *ast.IndexAssignmentStatement) error {
	if target.rec == nil {
		return unsupported("a store to the array %s", s.Target.String())
	}
	if target.rec.readOnly {
		return unsupported("a store into %s through a read-only view", s.Target.String())
	}
	if src.layout != target.rec.layout {
		return unsupported("a %s stored into %s (a %s)", src.layout.name, s.Target.String(), target.rec.layout.name)
	}
	err := g.copyBytes(target.rec.loc(), src.loc(), target.rec.layout.size)
	g.releaseTemps(src.temps)
	g.releaseTemps(target.rec.temps)
	return err
}

// element lowers `v[i]`: a guarded, whole-element load through the bound
// base, zero- or sign-extending as the element type reads in C.
func (g *generator) element(e *ast.IndexExpression) (int, error) {
	if hidden, typ, isPromoted := g.promotedFieldOf(e); isPromoted {
		// A field in its register (nativegen/fields.go): read as a local.
		r, err := g.alloc(typ)
		if err != nil {
			return 0, err
		}
		g.put(g.loadVar(hidden, r))
		return r, nil
	}
	if e.Dot {
		sc, err := g.fieldOperand(e)
		if err != nil {
			return 0, err
		}
		r, err := g.fieldLoad(sc)
		if err != nil {
			return 0, err
		}
		g.releaseTemps(sc.temps)
		return r, nil
	}
	if hidden, elem, isScalar := g.scalarElement(e); isScalar {
		// An element of a scalar-replaced array: its hidden local.
		r, err := g.alloc(elem)
		if err != nil {
			return 0, err
		}
		g.put(g.loadVar(hidden, r))
		return r, nil
	}
	arr, err := g.arrayOperand(e.Left)
	if err != nil {
		return 0, err
	}
	if arr != nil {
		if arr.inReg && g.callsProgramFunction(e.Index) {
			// Check the receiver before a calling subscript. Restore its
			// address provenance from stable inputs after the call.
			if !g.refreshableArray(e.Left, e.Index) {
				return 0, unsupported("a computed array receiver that cannot be restored after its index call")
			}
			g.releaseTemps(arr.temps)
			r, err := g.indexValueAtBound(e.Index, arr.length)
			if err != nil {
				return 0, err
			}
			arr, err = g.arrayOperand(e.Left)
			if err != nil {
				return 0, err
			}
			return g.arrayElementReg(arr, e.Index, r, &e.Token)
		}
		return g.arrayElement(arr, e.Index, &e.Token)
	}
	sp, err := g.spanOperand(e.Left)
	if err != nil {
		return 0, err
	}
	if sp.array != nil && sp.elemLayout == nil {
		// A local view of an owned array: the array's own element idiom.
		return g.arrayElement(sp.array, e.Index, &e.Token)
	}
	r, err := g.guardedIndexAt(sp, e.Index, &e.Token)
	if err != nil {
		return 0, err
	}
	if r < -1 {
		// The index is a variable's own register (an elided guard): the
		// element lands in a fresh scratch register.
		fixed := -r - 2
		index := wr(fixed)
		address := asm.Memory{Base: xr(sp.baseReg), Index: &index, Shift: log2Bytes(sp.elem.bits / 8), Extend: "uxtw"}
		out, err := g.alloc(sp.elem)
		if err != nil {
			return 0, err
		}
		if sp.elem.isFloat {
			g.emitCheckedIndex(&e.Token, sp.frameLen, "ldr", reg(out, sp.elem), address)
			return out, nil
		}
		g.emitCheckedIndex(&e.Token, sp.frameLen, loadOf(sp.elem), reg(out, sp.elem), address)
		return out, nil
	}
	index := wr(r)
	address := asm.Memory{Base: xr(sp.baseReg), Index: &index, Shift: log2Bytes(sp.elem.bits / 8), Extend: "uxtw"}
	if sp.elem.isFloat {
		f, err := g.alloc(sp.elem)
		if err != nil {
			return 0, err
		}
		g.emitCheckedIndex(&e.Token, sp.frameLen, "ldr", reg(f, sp.elem), address)
		g.release(r)
		return f, nil
	}
	var load string
	switch {
	case sp.elem.bits >= 32:
		load = "ldr"
	case sp.elem.bits == 16 && sp.elem.signed:
		load = "ldrsh"
	case sp.elem.bits == 16:
		load = "ldrh"
	case sp.elem.signed:
		load = "ldrsb"
	default:
		load = "ldrb"
	}
	// The element lands in the index register: the index is spent.
	g.emitCheckedIndex(&e.Token, sp.frameLen, load, reg(r, sp.elem), address)
	return r, nil
}

// Evaluate and check the destination before a calling RHS, then reconstruct
// its address after the call from the same root and indices.
func (g *generator) placeStore(s *ast.IndexAssignmentStatement) error {
	if hidden, typ, isPromoted := g.promotedFieldOf(s.Target); isPromoted {
		// A field in its register: assigned as a local (nativegen/fields.go).
		r, err := g.expr(s.Value, &typ)
		if err != nil {
			return err
		}
		g.assignVar(hidden, r)
		g.killLoopFacts(hidden)
		return nil
	}
	if !mentionsCall(s.Value, g.functions) {
		target, err := g.placeOf(s.Target)
		if err != nil {
			return err
		}
		return g.storeToPlace(target, s)
	}
	path, captured, err := g.prepareStoreReceiver(s.Target, s.Value)
	if err != nil {
		return err
	}
	if captured >= 0 {
		defer g.release(captured)
	}
	resolve := func() (place, error) {
		target, err := g.placeWithIndex(path, captured)
		if err == nil && target.arr != nil {
			// A whole owned scalar array is copied like a record of its
			// exact size. Reconstruct its destination after the RHS too.
			target.rec, _ = g.arrayAsRecord(target.arr)
		}
		return target, err
	}
	probe, err := resolve()
	if err != nil {
		return err
	}
	switch {
	case probe.sc != nil:
		g.releaseTemps(probe.sc.temps)
		if probe.sc.readOnly {
			return unsupported("a store into %s through a read-only view", s.Target.String())
		}
		typ := probe.sc.typ
		value, err := g.expr(s.Value, &typ)
		if err != nil {
			return err
		}
		target, err := resolve()
		if err != nil {
			return err
		}
		if target.sc == nil {
			return unsupported("the place %s changed shape", s.Target.String())
		}
		if err := g.fieldStore(target.sc, value); err != nil {
			return err
		}
		g.release(value)
		g.releaseTemps(target.sc.temps)
		return nil
	case probe.rec != nil:
		g.releaseTemps(probe.rec.temps)
		if probe.rec.readOnly {
			return unsupported("a store into %s through a read-only view", s.Target.String())
		}
		layout := probe.rec.layout
		src, err := g.recordValueAs(s.Value, layout)
		if err != nil {
			return err
		}
		if src.layout != layout {
			return unsupported("a %s stored into %s (a %s)", src.layout.name, s.Target.String(), layout.name)
		}
		target, err := resolve()
		if err != nil {
			return err
		}
		if target.rec == nil {
			return unsupported("the place %s changed shape", s.Target.String())
		}
		err = g.copyBytes(target.rec.loc(), src.loc(), layout.size)
		g.releaseTemps(src.temps)
		g.releaseTemps(target.rec.temps)
		return err
	}
	return unsupported("a store to the array %s", s.Target.String())
}

// A call preserves the local span descriptor and scalar used by
// records[i].field, but the checker loses the derived pointer's provenance
// when the scratch register goes through a call spill. Rebuild the address
// from those bindings after the call. Its first bounds check stays before
// both operands. Local assignments in either operand could rebind the names.
func (g *generator) refreshableArray(receiver ast.Expression, operands ...ast.Expression) bool {
	// Every native record field and array element is embedded in its
	// owner. Its location depends on the root binding and the indices,
	// so a call may change the data without changing the location.
	for {
		path, ok := receiver.(*ast.IndexExpression)
		if !ok {
			break
		}
		if !path.Dot && !g.speculable(path.Index) {
			return false
		}
		receiver = path.Left
	}
	if _, named := receiver.(*ast.Identifier); !named {
		return false
	}
	stable := true
	for _, operand := range operands {
		walk(operand, func(n ast.Node) {
			switch n.(type) {
			case *ast.AssignmentStatement, *ast.VariableDeclaration:
				stable = false
			}
		})
	}
	return stable
}

// A receiver whose first index may change or call needs its value
// captured once, before the receiver bounds check and all later operands.
func (g *generator) prepareStoreReceiver(receiver ast.Expression, operands ...ast.Expression) (ast.Expression, int, error) {
	if g.refreshableArray(receiver, operands...) {
		return receiver, -1, nil
	}
	path, index, ok := g.rewriteCapturedIndex(receiver, operands)
	if !ok {
		return nil, -1, unsupported("a store whose receiver %s cannot be reconstructed across a call", receiver.String())
	}
	r, err := g.capturePathIndex(index)
	return path, r, err
}

func (g *generator) placeWithIndex(path ast.Expression, captured int) (place, error) {
	if captured >= 0 {
		defer g.bindCapturedIndex(captured)()
	}
	return g.placeOf(path)
}

// A store may use the architectural zero register for a literal zero or the
// element type's constructor applied to that literal. More complex constant
// expressions retain their normal typed evaluation, including conversions.
func isZeroStoreLiteral(value ast.Expression, elem scalar) bool {
	if elem.isFloat || elem.isVec {
		return false
	}
	if call, ok := value.(*ast.InvocationExpression); ok {
		name, named := call.Function.(*ast.Identifier)
		if !named || name.Value != elem.name || len(call.Arguments) != 1 {
			return false
		}
		value = call.Arguments[0]
	}
	lit, ok := value.(*ast.IntegerLiteral)
	return ok && lit.Value == 0
}

// elementStore lowers `v[i] = e` through a writable span.
func (g *generator) elementStore(s *ast.IndexAssignmentStatement) error {
	if s.Target.Dot {
		return g.placeStore(s)
	}
	if hidden, elem, isScalar := g.scalarElement(s.Target); isScalar {
		// An element of a scalar-replaced array: an assignment to its
		// hidden local, renamed into its home when the value's last
		// instruction allows (assignVar).
		r, err := g.expr(s.Value, &elem)
		if err != nil {
			return err
		}
		g.assignVar(hidden, r)
		g.killLoopFacts(hidden)
		return nil
	}
	if layout := g.recordArrayElementLayout(s.Target.Left); layout != nil {
		// A plain receiver and a stable, total index can commute with the
		// RHS. Form the final address afterwards so no derived pointer is
		// spilled across its call. A checked receiver or an effectful index
		// must run first. Leave those aggregate copies to the C backend.
		var early *recordLocal
		_, _, length, fixed := g.staticArrayOf(s.Target.Left)
		if !fixed {
			length = -1
		}
		if g.callsProgramFunction(s.Value) || ast.AggregateStoreNeedsOrderedCheck(s.Value, s.Target.Index, length, g.speculable) {
			if _, plain := fieldPath(s.Target.Left); !plain || !g.refreshableArray(s.Target, s.Value) {
				return unsupported("a record-valued store whose receiver or final index must precede an observable RHS")
			}
			src, err := g.recordValueAs(s.Value, layout)
			if err != nil {
				return err
			}
			early = src
		}
		target, err := g.placeOf(s.Target)
		if err != nil {
			return err
		}
		if early != nil {
			return g.storeRecordToPlace(target, early, s)
		}
		return g.storeToPlace(target, s)
	}
	// A synthetic local span over a record field also has an underlying
	// array, so the ordinary path below deliberately uses the array idiom.
	// Give a blocked fill its checked 32-byte region first; metadata that
	// does not revalidate simply falls through to that guarded array path.
	if _, marked := rewriteFillBlockIndex(s.Target.Token); marked {
		if sp, spanErr := g.spanOperand(s.Target.Left); spanErr == nil && sp.array == nil {
			if address, release, handled, err := g.fillBlockAddressAt(sp, s.Target.Index, s.Value, s.Target.Token); handled {
				if err != nil {
					return err
				}
				g.emit("str", zeroReg(sp.elem), address)
				if release {
					g.release(address.Base.Num)
				}
				return nil
			}
		}
	}
	receiver := s.Target.Left
	captured := -1
	refresh := false
	if field, ok := receiver.(*ast.IndexExpression); ok && field.Dot {
		if _, _, _, isArray := g.staticArrayOf(field); isArray &&
			(g.callsProgramFunction(s.Target.Index) || g.callsProgramFunction(s.Value)) {
			var err error
			receiver, captured, err = g.prepareStoreReceiver(field, s.Target.Index, s.Value)
			if err != nil {
				return err
			}
			if captured >= 0 {
				defer g.release(captured)
			}
			refresh = true
		}
	}
	target, err := g.placeWithIndex(receiver, captured)
	if err != nil {
		return err
	}
	arr := target.arr
	if arr == nil {
		// A local span over an owned array stores through the array's own
		// idiom (a view refuses below, as any view does).
		if sp, err := g.spanOperand(s.Target.Left); err == nil && sp.array != nil && sp.elemLayout == nil && sp.writable {
			arr = sp.array
		}
	}
	if arr != nil {
		if arr.readOnly {
			return unsupported("a store into %s through a view", s.Target.Left.String())
		}
		refresh = arr.inReg && (refresh || ((g.callsProgramFunction(s.Target.Index) || g.callsProgramFunction(s.Value)) && g.refreshableArray(receiver, s.Target.Index, s.Value)))
		if refresh {
			g.releaseTemps(arr.temps)
		}
		idxReg, idxType, err := g.captureStoreIndex(s.Target.Index, s.Value)
		if err != nil {
			return err
		}
		value := -1
		storeValue := asm.Register{}
		zero, isZero := constantValue(s.Value)
		if isZero && zero == 0 && !arr.elem.isFloat && !arr.elem.isVec {
			storeValue = zeroReg(arr.elem)
		} else {
			v, err := g.expr(s.Value, &arr.elem)
			if err != nil {
				return err
			}
			value = v
		}
		if refresh {
			target, err = g.placeWithIndex(receiver, captured)
			if err != nil {
				return err
			}
			arr = target.arr
		}
		if value >= 0 {
			storeValue = reg(value, arr.elem)
		}
		var address asm.Memory
		var idx, base int
		if idxReg >= 0 {
			if err := g.checkIndexRange(idxReg, idxType, arr.length); err != nil {
				return err
			}
			// A captured unsigned word is the same source index. Keep the
			// machine checker's veto at this line, just as for a direct load.
			elide := !idxType.signed && !idxType.wide() && g.arrayIndexProven(&s.Target.Token)
			address, idx, base, err = g.arrayAddressAt(arr, idxReg, !elide, &s.Target.Token)
		} else {
			address, idx, base, err = g.arrayAddress(arr, s.Target.Index, &s.Target.Token)
		}
		if err != nil {
			return err
		}
		g.emitCheckedIndex(&s.Target.Token, arr.length, storeOf(arr.elem), storeValue, address)
		for _, r := range []int{value, idx, base} {
			if r >= 0 {
				g.release(r)
			}
		}
		g.releaseTemps(arr.temps)
		return nil
	}
	sp, err := g.spanOperand(s.Target.Left)
	if err != nil {
		return err
	}
	if !sp.writable {
		return unsupported("a store through the view %s", s.Target.Left.String())
	}
	r, idxType, err := g.captureStoreIndex(s.Target.Index, s.Value)
	if err != nil {
		return err
	}
	// Only a constant or a speculable index is deferred past the value by
	// captureStoreIndex. The guard reads registers without changing the
	// source home. Store integer zero directly from the zero register.
	value, fixedValue := 31, true
	if !isZeroStoreLiteral(s.Value, sp.elem) {
		value, fixedValue, err = g.operand(s.Value, sp.elem, s.Target.Index)
		if err != nil {
			return err
		}
	}
	if r < 0 {
		r, err = g.guardedIndexAt(sp, s.Target.Index, &s.Target.Token)
		if err != nil {
			return err
		}
	} else {
		if err := g.checkIndexRange(r, idxType, sp.frameLen); err != nil {
			return err
		}
		// Capturing a field's value in a scratch register preserves its
		// source bound. The machine checker must still admit the access.
		if !idxType.signed && !idxType.wide() && g.spanIndexProven(&s.Target.Token) {
			g.noteElided(&s.Target.Token)
		} else {
			g.guardSpanIndex(sp, r)
		}
	}
	fixed := r < -1
	if fixed {
		r = -r - 2
	}
	index := wr(r)
	address := asm.Memory{Base: xr(sp.baseReg), Index: &index, Shift: log2Bytes(sp.elem.bits / 8), Extend: "uxtw"}
	store := "str"
	switch sp.elem.bits {
	case 16:
		store = "strh"
	case 8:
		store = "strb"
	}
	g.emitCheckedIndex(&s.Target.Token, sp.frameLen, store, reg(value, sp.elem), address)
	if !fixed {
		g.release(r)
	}
	if !fixedValue {
		g.release(value)
	}
	return nil
}

// ---- results and tail calls ----------------------------------------------------

// resultExpr places an expression in result position: a tail self-call
// becomes the next iteration (the arguments into the parameter slots, then
// a jump to the header); a Bool conditional keeps its arms in result
// position; anything else evaluates into the result register.
func (g *generator) resultExpr(expr ast.Expression) error {
	switch e := expr.(type) {
	case *ast.InvocationExpression:
		if ident, ok := e.Function.(*ast.Identifier); ok && ident.Value == g.fn.Name.Value && len(g.spans) == 0 {
			return g.tailCall(e)
		}
		if g.siblingTailCall(e) {
			_, err := g.callWith(e, nil, true)
			return err
		}
	case *ast.MatchExpression:
		if g.result != nil && !g.result.isFloat {
			// One compare and one conditional select, no branch and no
			// join (nativegen/value_select.go).
			out, selected, err := g.valueSelectForm(e, *g.result)
			if err != nil {
				return err
			}
			if selected {
				g.moveResult(out, *g.result)
				g.release(out)
				return nil
			}
		}
		if g.result != nil && !g.result.isFloat && g.valueOnly(e) {
			// Every arm yields a value: they meet in one scratch register
			// and the result register is written once, at the join. The
			// checker is linear, so a result written inside an arm would
			// forget the parameters' span and record facts for the arms
			// after it (docs/spec/94-assembler.md §9).
			out, err := g.alloc(*g.result)
			if err != nil {
				return err
			}
			// Defined before the arms: an arm that calls before writing it
			// spills it, and a spill of a never-written register is a read
			// the checker and the verifier refuse.
			g.zeroInit(out, *g.result)
			if err := g.resultInto(e, out); err != nil {
				return err
			}
			g.moveResult(out, *g.result)
			g.release(out)
			return nil
		}
		if arm, isConstant := constantArm(e); isConstant && arm != nil {
			return g.resultExpr(arm)
		}
		if _, _, isBool := boolConditional(e); !isBool {
			return g.lowerMatch(e, g.resultExpr)
		}
		if whenTrue, whenFalse, ok := boolConditional(e); ok {
			// With one arm a tail self-call, the loop shape the verifier
			// recognizes: the exit branch leaves for the value arm, the tail
			// arm falls through to the back edge.
			if g.isTailCall(whenFalse) != g.isTailCall(whenTrue) {
				tail, value, jumpIfFalse := whenTrue, whenFalse, true
				if g.isTailCall(whenFalse) {
					tail, value, jumpIfFalse = whenFalse, whenTrue, false
				}
				exit := g.newLabel("exit")
				if err := g.conditionBranch(e.Scrutinee, exit, jumpIfFalse); err != nil {
					return err
				}
				if err := g.resultExpr(tail); err != nil {
					return err
				}
				g.label(exit)
				return g.resultExpr(value)
			}
			elseLabel, end := g.newLabel("else"), g.newLabel("endif")
			if err := g.condition(e.Scrutinee, elseLabel); err != nil {
				return err
			}
			if err := g.resultExpr(whenTrue); err != nil {
				return err
			}
			g.emit("b", asm.Symbol{Name: end})
			g.label(elseLabel)
			if err := g.resultExpr(whenFalse); err != nil {
				return err
			}
			if g.reachesJoin(end) {
				g.label(end)
			}
			return nil
		}
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) > 0 {
			g.pushScope()
			defer g.popScope()
			stmts := e.Block.Statements
			if err := g.lowerStatementsBefore(stmts[:len(stmts)-1], stmts[len(stmts)-1]); err != nil {
				return err
			}
			if es, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement); ok && !es.Discard {
				return g.resultExpr(es.Expression)
			}
		}
	}
	// A variable in its home register moves to the result register
	// directly; anything else is computed into a scratch first.
	r, fixed, err := g.operand(expr, *g.result)
	if err != nil {
		return err
	}
	g.moveResult(r, *g.result)
	if !fixed {
		g.release(r)
	}
	return nil
}

// valueOnly reports whether a result expression yields its value through
// plain arms alone: no self tail call (the loop shape the verifier
// recognizes keeps its own layout) and no call to a never function,
// anywhere down its conditionals and blocks.
func (g *generator) valueOnly(expr ast.Expression) bool {
	switch e := expr.(type) {
	case *ast.MatchExpression:
		for _, arm := range e.Arms {
			if arm == nil || arm.Body == nil || !g.valueOnly(arm.Body) {
				return false
			}
		}
		return true
	case *ast.BlockExpression:
		if e.Block == nil || len(e.Block.Statements) == 0 {
			return false
		}
		last, ok := e.Block.Statements[len(e.Block.Statements)-1].(*ast.ExpressionStatement)
		return ok && !last.Discard && g.valueOnly(last.Expression)
	case *ast.InvocationExpression:
		if g.isTailCall(e) || g.siblingTailCall(e) {
			return false
		}
		if ident, ok := e.Function.(*ast.Identifier); ok {
			if callee := g.functions[ident.Value]; callee != nil && callee.ReturnType != nil && callee.ReturnType.String() == "never" {
				return false
			}
		}
	}
	return true
}

// zeroInit defines a register as zero at a scalar's kind: the zero
// register moved for an integer, `movi #0` for a fixed vector (the zero
// register has no vector form), `fmov` from the zero register for a float.
func (g *generator) zeroInit(r int, s scalar) {
	switch {
	case s.isVec:
		g.emit("movi", reg(r, s), imm(0))
	case s.isFloat:
		g.emit("fmov", reg(r, s), zeroReg(s))
	default:
		g.emit("mov", reg(r, s), zeroReg(s))
	}
}

// zeroReg spells the zero register at a scalar's width.
func zeroReg(s scalar) asm.Register {
	if s.wide() {
		return xr(31)
	}
	return wr(31)
}

// resultInto lowers a value-only result expression into the register out:
// a conditional's arms each write out and meet at the join; a block runs
// its statements and yields its tail.
func (g *generator) resultInto(expr ast.Expression, out int) error {
	switch e := expr.(type) {
	case *ast.MatchExpression:
		if arm, isConstant := constantArm(e); isConstant && arm != nil {
			return g.resultInto(arm, out)
		}
		if whenTrue, whenFalse, ok := boolConditional(e); ok {
			elseLabel, end := g.newLabel("else"), g.newLabel("endif")
			if err := g.condition(e.Scrutinee, elseLabel); err != nil {
				return err
			}
			if err := g.resultInto(whenTrue, out); err != nil {
				return err
			}
			g.emit("b", asm.Symbol{Name: end})
			g.label(elseLabel)
			if err := g.resultInto(whenFalse, out); err != nil {
				return err
			}
			g.label(end)
			return nil
		}
		return g.lowerMatch(e, func(body ast.Expression) error { return g.resultInto(body, out) })
	case *ast.BlockExpression:
		if e.Block != nil && len(e.Block.Statements) > 0 {
			g.pushScope()
			defer g.popScope()
			stmts := e.Block.Statements
			// The trailing expression still reads the block's locals: its
			// uses count before any register is released (nativegen/liveness.go).
			if err := g.lowerStatementsBefore(stmts[:len(stmts)-1], stmts[len(stmts)-1]); err != nil {
				return err
			}
			if es, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement); ok && !es.Discard {
				return g.resultInto(es.Expression, out)
			}
		}
	}
	r, err := g.expr(expr, g.result)
	if err != nil {
		return err
	}
	if r != out {
		g.emit("mov", reg(out, *g.result), reg(r, *g.result))
		g.release(r)
	}
	return nil
}

// tailCall lowers a self-call in result position as a loop: every argument
// is evaluated before any parameter slot changes.
func (g *generator) tailCall(e *ast.InvocationExpression) error {
	if len(e.Arguments) != len(g.fn.Parameters) {
		return unsupported("a self-call with %d arguments", len(e.Arguments))
	}
	var values []int
	for i, arg := range e.Arguments {
		typ, _ := scalarOf(g.fn.Parameters[i].Type)
		r, err := g.expr(arg, &typ)
		if err != nil {
			return err
		}
		values = append(values, r)
	}
	for i, r := range values {
		g.put(g.storeVar(g.fn.Parameters[i].Name.Value, r))
		g.release(r)
	}
	g.emit("b", asm.Symbol{Name: g.head})
	return nil
}

// isTailCall recognizes a self-call the loop lowering handles.
func (g *generator) isTailCall(expr ast.Expression) bool {
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(g.spans) != 0 || len(g.stackParams) != 0 {
		return false
	}
	ident, ok := call.Function.(*ast.Identifier)
	return ok && ident.Value == g.fn.Name.Value
}

// Describe spells a lowered function as `.oakasm` text (diagnostics, tests).
func Describe(fn *asm.Function) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s = {\n", fn.Name)
	for _, bind := range fn.Bindings {
		if bind.OnStack {
			fmt.Fprintf(&b, "  bind [sp, #%d] = %s\n", bind.Stack, bind.Param)
			continue
		}
		if bind.Length != nil {
			fmt.Fprintf(&b, "  bind %s, %s = %s\n", bind.Register.Text, bind.Length.Text, bind.Param)
			continue
		}
		fmt.Fprintf(&b, "  bind %s = %s\n", bind.Register.Text, bind.Param)
	}
	if len(fn.Clobbers) > 0 {
		names := make([]string, len(fn.Clobbers))
		for i, c := range fn.Clobbers {
			names[i] = c.Text
		}
		fmt.Fprintf(&b, "  clobber %s\n", strings.Join(names, ", "))
	}
	if fn.Frame > 0 {
		fmt.Fprintf(&b, "  frame %d\n", fn.Frame)
	}
	for _, item := range fn.Items {
		switch it := item.(type) {
		case asm.Label:
			fmt.Fprintf(&b, "%s:\n", it.Name)
		case asm.Instruction:
			fmt.Fprintf(&b, "  %s\n", fn.Spell(it))
		}
	}
	b.WriteString("}\n")
	return b.String()
}

// ---- instruction functions --------------------------------------------------

// libraryMember reads `arm64.member(...)`: a call to an instruction function
// of the compiler-known machine library (docs/spec/92-ffi.md §3,
// 95–98-aarch64-*.md). The native backend lowers it to the instruction it
// names, through the assembler's own parser, so the spelling the checker
// and encoder see is the units' — and the seam checker's system capability
// judges every register access as it judges a unit's.
//
// The call is one the checker marked as the library's (ast.CallLibrary): a
// method or a function called through a binding spelled `arm64` is not.
func libraryMember(call *ast.InvocationExpression) (string, bool) {
	return call.LibraryMember("arm64")
}

// scalarInstructions are the one-instruction integer functions of the
// library: the mnemonic and the operand width.
var scalarInstructions = map[string]struct {
	mnemonic string
	typ      string
}{
	"rev32": {"rev", "u32"}, "rev64": {"rev", "u64"},
	"rbit32": {"rbit", "u32"}, "rbit64": {"rbit", "u64"},
	"clz32": {"clz", "u32"}, "clz64": {"clz", "u64"},
	// CNT is the vector instruction: the scalar function is the four-
	// instruction sequence through a vector register (populationCount).
	"cnt32": {"cnt", "u32"}, "cnt64": {"cnt", "u64"},
}

// binaryInstructions are the two-operand integer functions of the library:
// `ror` with a register count is RORV, which takes the count modulo the
// width, and `umulh` is the high word of the unsigned 64-bit product.
var binaryInstructions = map[string]struct {
	mnemonic string
	typ      string
}{
	"rorv32": {"ror", "u32"}, "rorv64": {"ror", "u64"},
	"umulh": {"umulh", "u64"},
}

// instructionFunctionType is the result type of an instruction function in
// value position: a system-register read is a u64, a scalar instruction its
// width; the unit-valued ones (writes, barriers, event control) and the
// never-valued control transfers have no value.
func instructionFunctionType(member string) (scalar, error) {
	if spec, found, write := semir.LookupArm64SysRegMember(member); found && !write {
		_ = spec
		return scalars["u64"], nil
	}
	if op, isScalar := scalarInstructions[member]; isScalar {
		return scalars[op.typ], nil
	}
	if op, isBinary := binaryInstructions[member]; isBinary {
		return scalars[op.typ], nil
	}
	return scalar{}, unsupported("the instruction function arm64.%s in value position", member)
}

// instructionValue lowers an instruction function with a value: `mrs` for a
// system-register read (under the system capability), or the scalar
// instruction over its one operand.
func (g *generator) instructionValue(member string, e *ast.InvocationExpression, typ scalar) (int, error) {
	if spec, found, write := semir.LookupArm64SysRegMember(member); found && !write {
		if len(e.Arguments) != 0 {
			return 0, unsupported("arm64.%s takes no argument", member)
		}
		g.system = true
		r, err := g.alloc(scalars["u64"])
		if err != nil {
			return 0, err
		}
		g.emit("mrs", xr(r), asm.SysReg{Name: strings.ToLower(spec.Asm)})
		return r, nil
	}
	if op, isScalar := scalarInstructions[member]; isScalar {
		if len(e.Arguments) != 1 {
			return 0, unsupported("arm64.%s takes one argument", member)
		}
		operand := scalars[op.typ]
		r, err := g.expr(e.Arguments[0], &operand)
		if err != nil {
			return 0, err
		}
		if op.mnemonic == "cnt" {
			g.scalarCounts++
			if err := g.populationCount(r, operand); err != nil {
				return 0, err
			}
			return r, nil
		}
		g.emit(op.mnemonic, reg(r, operand), reg(r, operand))
		return r, nil
	}
	if op, isBinary := binaryInstructions[member]; isBinary {
		if len(e.Arguments) != 2 {
			return 0, unsupported("arm64.%s takes two arguments", member)
		}
		// Both operands are read where they lie; the result takes the left
		// operand's scratch, or a fresh register when the left is a variable.
		operand := scalars[op.typ]
		l, lfixed, err := g.operand(e.Arguments[0], operand, e.Arguments[1])
		if err != nil {
			return 0, err
		}
		r, rfixed, err := g.operand(e.Arguments[1], operand)
		if err != nil {
			return 0, err
		}
		out := l
		if lfixed {
			if out, err = g.alloc(operand); err != nil {
				return 0, err
			}
		}
		g.emit(op.mnemonic, reg(out, operand), reg(l, operand), reg(r, operand))
		if !rfixed {
			g.release(r)
		}
		return out, nil
	}
	return 0, unsupported("the instruction function arm64.%s", member)
}

// instructionEffect lowers an instruction function in statement position:
// `msr` for a system-register write, the barrier, translation-maintenance, or
// event-control instruction the catalog names, or an exception return with its
// carried registers (`eret_x0(v)`: `mov x0, v` then `eret`, which ends the body
// of a never function).
func (g *generator) instructionEffect(member string, call *ast.InvocationExpression) error {
	emitText := func(text string) error {
		instr, err := asm.ParseInstructionLine(asm.ArchArm64, text, g.line)
		if err != nil {
			return unsupported("arm64.%s: %v", member, err)
		}
		if g.terminated {
			return nil
		}
		g.put(instr)
		return nil
	}
	if spec, found, write := semir.LookupArm64SysRegMember(member); found {
		if !write {
			return unsupported("arm64.%s (a system-register read) as a statement", member)
		}
		if len(call.Arguments) != 1 {
			return unsupported("arm64.%s takes one argument", member)
		}
		u64 := scalars["u64"]
		r, err := g.expr(call.Arguments[0], &u64)
		if err != nil {
			return err
		}
		g.system = true
		g.emit("msr", asm.SysReg{Name: strings.ToLower(spec.Asm)}, xr(r))
		g.release(r)
		return nil
	}
	if spec, isBarrier := semir.LookupArm64Barrier(member); isBarrier {
		if len(call.Arguments) != 0 {
			return unsupported("arm64.%s takes no argument", member)
		}
		switch spec.Operation {
		case semir.BarrierISB:
			return emitText("isb")
		case semir.BarrierDMB:
			return emitText("dmb " + barrierScope(spec.Scope))
		case semir.BarrierDSB:
			return emitText("dsb " + barrierScope(spec.Scope))
		}
		return unsupported("the barrier arm64.%s", member)
	}
	if spec, isTLBI := semir.LookupArm64TLBI(member); isTLBI {
		if len(call.Arguments) != 0 {
			return unsupported("arm64.%s takes no argument", member)
		}
		g.system = true
		return emitText(spec.Instruction)
	}
	if spec, isEvent := semir.LookupArm64EventControl(member); isEvent {
		if len(call.Arguments) != 0 {
			return unsupported("arm64.%s takes no argument", member)
		}
		if strings.HasPrefix(spec.Instruction, "msr") {
			g.system = true
		}
		return emitText(spec.Instruction)
	}
	if spec, isTransfer := semir.LookupArm64ControlTransfer(member); isTransfer {
		if !g.never {
			return unsupported("arm64.%s outside a never function", member)
		}
		if len(call.Arguments) != len(spec.Carries) {
			return unsupported("arm64.%s takes %d arguments", member, len(spec.Carries))
		}
		// The carried values evaluate into scratch registers first, then
		// move to their registers (a later argument may read an earlier
		// one's register otherwise).
		var values []int
		u64 := scalars["u64"]
		for _, arg := range call.Arguments {
			r, err := g.expr(arg, &u64)
			if err != nil {
				return err
			}
			values = append(values, r)
		}
		for i, r := range values {
			var num int
			if _, err := fmt.Sscanf(spec.Carries[i], "x%d", &num); err != nil {
				return unsupported("arm64.%s carries %s", member, spec.Carries[i])
			}
			g.emit("mov", xr(num), xr(r))
			g.release(r)
		}
		g.system = true
		if err := emitText(spec.Instruction); err != nil {
			return err
		}
		g.terminated = true
		return nil
	}
	if _, isScalar := scalarInstructions[member]; isScalar {
		return unsupported("arm64.%s (a value) as a statement", member)
	}
	return unsupported("the instruction function arm64.%s", member)
}

// barrierScope spells a barrier's scope option as the ARM ARM does.
func barrierScope(scope semir.BarrierScope) string {
	switch scope {
	case semir.BarrierScopeISHLD:
		return "ishld"
	case semir.BarrierScopeISH:
		return "ish"
	case semir.BarrierScopeSY:
		return "sy"
	}
	return "sy"
}

// traceSlot prints a frame-slot event under OAK_NATIVE_TRACE_SLOTS (a
// debugging aid): which name took or freed which slot offset, the
// register it holds, the frame's slot count, and the free pool's depth.
func traceSlot(event, name string, offset int64, reg int, nslots int64, free int) {
	if os.Getenv("OAK_NATIVE_TRACE_SLOTS") == "" {
		return
	}
	fmt.Fprintf(os.Stderr, "slot %-13s %-24s offset %4d reg %3d nslots %3d free %d\n", event, name, offset, reg, nslots, free)
}
