package compiler

import (
	"encoding/hex"
	"reflect"
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

const maxWasmViewElements = 1<<32 - 1

type linearField struct {
	name   string
	offset int
	layout *linearLayout
}

type linearLayout struct {
	typ                typechecker.Type
	scalar             optir.Type
	size, align, count int
	elem               *linearLayout
	fields             []linearField
}

func needsLinearStorage(model *SemanticModel) bool {
	for _, st := range model.Tree.Root.Statements {
		fn, ok := st.(*ast.FunctionStatement)
		if !ok || fn.Name == nil {
			continue
		}
		t, _ := model.TypeChecker.Env().GetType(fn.Name.Value)
		sig, ok := t.(*typechecker.FunctionType)
		if !ok {
			continue
		}
		if _, ok := sig.ReturnType.(*typechecker.SimdType); ok {
			return true
		}
		for _, p := range sig.Parameters {
			if _, ok := p.(*typechecker.SimdType); ok {
				return true
			}
			a, ok := p.(*typechecker.ArrayType)
			if ok && (a.IsSpan || a.IsSlice && a.ElementType.String() != "u8") {
				return true
			}
		}
		found := false
		walkSyntax(reflect.ValueOf(fn.Body), func(node any) bool {
			if templateOfBody(node) {
				return false
			}
			if call, ok := node.(*ast.InvocationExpression); ok {
				found = found || model.TypeChecker.Env().CheckedSIMDOperation(call) != ""
				if id, ok := call.Function.(*ast.Identifier); ok && call.CheckedBinding == ast.CallIntrinsic {
					found = found || id.Value == "view" || id.Value == "span" || id.Value == "subslice"
				}
			}
			return !found
		})
		if found {
			return true
		}
	}
	return false
}

func (l *optIRLowerer) storageLayout(t typechecker.Type, tok token.Token, depth int) (*linearLayout, error) {
	if t == nil || depth > 32 {
		return nil, refuseOptIR(tok, "unsupported linear-memory layout")
	}
	x := &linearLayout{typ: t, align: 1}
	if scalar, ok := checkedOptIRType(l.tc, t); ok {
		width, integer := optIRIntegerType(scalar)
		if !integer {
			return nil, refuseOptIR(tok, "unsupported element type %s", t)
		}
		x.size = width / 8
		x.align = x.size
		x.scalar = scalar
		return x, nil
	}
	switch a := t.(type) {
	case *typechecker.ArrayType:
		if a.IsSlice || a.IsSpan || a.Length < 1 {
			break
		}
		elem, err := l.storageLayout(a.ElementType, tok, depth+1)
		if err != nil {
			return nil, err
		}
		if a.Length > 1<<20/int64(elem.size) {
			break
		}
		x.elem = elem
		x.count = int(a.Length)
		x.size = x.count * elem.size
		x.align = elem.align
		return x, nil
	case *typechecker.RecordType:
		if a.Open || len(a.Order) == 0 || len(a.Order) != len(a.Fields) || !l.tc.HasNaturalStructLayout(a.Name) {
			break
		}
		for _, name := range a.Order {
			ft, err := l.storageLayout(a.Fields[name], tok, depth+1)
			if err != nil {
				return nil, err
			}
			x.size = (x.size + ft.align - 1) & -ft.align
			x.fields = append(x.fields, linearField{name, x.size, ft})
			x.size += ft.size
			x.align = max(x.align, ft.align)
			if x.size > 1<<20 {
				return nil, refuseOptIR(tok, "record exceeds linear-memory object size limit")
			}
		}
		x.size = (x.size + x.align - 1) & -x.align
		return x, nil
	}
	return nil, refuseOptIR(tok, "type %s has no supported linear-memory layout", t)
}

func (l *optIRLowerer) linearShape(t typechecker.Type, tok token.Token) (*optIRShape, error) {
	word := &optIRShape{leaf: "u32"}
	if a, ok := t.(*typechecker.ArrayType); ok && (a.IsSpan || a.IsSlice) {
		elem, err := l.storageLayout(a.ElementType, tok, 0)
		if err != nil {
			return nil, err
		}
		return &optIRShape{name: t.String(), element: elem, fields: []optIRShapeField{{"base", word}, {"length", word}}}, nil
	}
	obj, err := l.storageLayout(t, tok, 0)
	if err != nil {
		return nil, err
	}
	return &optIRShape{name: t.String(), object: obj, fields: []optIRShapeField{{"address", word}}}, nil
}

// A sum can outlive the storage that produced its active record. Carry
// its integer fields as values in declaration order, including across calls.
func linearRecordPayloadShape(owned *optIRShape, tok token.Token) (*optIRShape, error) {
	if owned.object == nil || len(owned.object.fields) == 0 {
		return nil, refuseOptIR(tok, "storage-backed sum payload %s is outside the Wasm profile", owned.name)
	}
	payload := &optIRShape{name: owned.name, payloadObject: owned}
	for _, field := range owned.object.fields {
		if field.layout.scalar == "" {
			return nil, refuseOptIR(tok, "sum payload record %s has a non-integer field %s", owned.name, field.name)
		}
		payload.fields = append(payload.fields, optIRShapeField{name: field.name, shape: &optIRShape{leaf: field.layout.scalar}})
	}
	return payload, nil
}

func (l *optIRLowerer) packRecordPayload(e ast.Expression, shape *optIRShape, r *optir.Region, tok token.Token) (optIRValue, error) {
	if literal, ok := e.(*ast.RecordLiteral); ok && literal.Extension == nil && len(literal.FieldOrder) == len(shape.fields) {
		return l.lowerRecordLiteral(literal, shape, r)
	}
	value, err := l.lowerValueAs(e, shape.payloadObject, r)
	if err != nil {
		return optIRValue{}, err
	}
	out := optIRValue{shape: shape}
	for _, field := range shape.payloadObject.object.fields {
		addr := l.offset(r, tok, value.leaves[0], field.offset)
		leaf := l.linearOp(r, optir.OpLinearLoad, field.layout.scalar, tok, []optir.ValueID{addr.ID}, field.layout.size)
		out.leaves = append(out.leaves, leaf)
	}
	return out, nil
}

func (l *optIRLowerer) unpackRecordPayload(v optIRValue, r *optir.Region, tok token.Token) optIRValue {
	owned := v.shape.payloadObject
	addr := l.slot(r, tok, owned.object.size)
	// An owned result exposes its padding to the host. A densely packed
	// record, such as TextScalar, is fully initialized by the stores below.
	fieldBytes := 0
	for _, field := range owned.object.fields {
		fieldBytes += field.layout.size
	}
	if fieldBytes != owned.object.size {
		l.linearOp(r, optir.OpLinearZero, "()", tok, []optir.ValueID{addr.ID}, owned.object.size)
	}
	for i, field := range owned.object.fields {
		dst := l.offset(r, tok, addr, field.offset)
		l.linearOp(r, optir.OpLinearStore, "()", tok, []optir.ValueID{dst.ID, v.leaves[i].ID}, field.layout.size)
	}
	return optIRValue{shape: owned, leaves: []optir.Value{addr}}
}

func linearVectorShape() *optIRShape {
	return &optIRShape{name: "simd.U8x16", vector: true, fields: []optIRShapeField{{"vector", &optIRShape{leaf: "v128"}}}}
}

func (l *optIRLowerer) wordConstant(r *optir.Region, tok token.Token, n int) optir.Value {
	return l.emitPlain(r, optir.OpConstInt, "u32", "extent", tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.Itoa(n)}})
}

func (l *optIRLowerer) linearOp(r *optir.Region, code string, typ optir.Type, tok token.Token, args []optir.ValueID, size int) optir.Value {
	effects := optir.LinearStorageEffects(code, "")
	return l.emitPlain(r, code, typ, code, tok, args, effects, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.Itoa(size)}})
}

func (l *optIRLowerer) offset(r *optir.Region, tok token.Token, addr optir.Value, n int) optir.Value {
	if n == 0 {
		return addr
	}
	k := l.wordConstant(r, tok, n)
	return l.emitPlain(r, optir.OpIntAdd, "u32", "field", tok, []optir.ValueID{addr.ID, k.ID}, nil, nil)
}

func (l *optIRLowerer) slot(r *optir.Region, tok token.Token, n int) optir.Value {
	return l.linearOp(r, optir.OpLinearSlot, "u32", tok, nil, n)
}

func (l *optIRLowerer) linearRead(addr optir.Value, x *linearLayout, tok token.Token, r *optir.Region) (optIRValue, error) {
	if x.scalar != "" {
		return scalarOptIRValue(l.linearOp(r, optir.OpLinearLoad, x.scalar, tok, []optir.ValueID{addr.ID}, x.size)), nil
	}
	s, err := l.linearShape(x.typ, tok)
	return optIRValue{shape: s, leaves: []optir.Value{addr}}, err
}

func (l *optIRLowerer) copyTo(r *optir.Region, tok token.Token, addr optir.Value, value optIRValue, x *linearLayout) error {
	if len(value.leaves) != 1 || x.scalar == "" && (value.shape.object == nil || value.shape.object.typ.String() != x.typ.String()) {
		return refuseOptIR(tok, "unsupported linear-memory value")
	}
	code := optir.OpLinearCopy
	if x.scalar != "" {
		if value.leaves[0].Type != x.scalar {
			return refuseOptIR(tok, "linear store has type %s, expected %s", value.leaves[0].Type, x.scalar)
		}
		code = optir.OpLinearStore
	}
	l.linearOp(r, code, "()", tok, []optir.ValueID{addr.ID, value.leaves[0].ID}, x.size)
	return nil
}

func (l *optIRLowerer) linearPlace(idx *ast.IndexExpression, r *optir.Region) (optir.Value, *linearLayout, error) {
	fail := func(err error) (optir.Value, *linearLayout, error) { return optir.Value{}, nil, err }
	base, err := l.lowerValue(idx.Left, r)
	if err != nil {
		return fail(err)
	}
	if idx.Dot {
		key, ok := optIRMemberName(idx)
		if ok && base.shape.object != nil {
			for _, field := range base.shape.object.fields {
				if field.name == key {
					return l.offset(r, idx.Token, base.leaves[0], field.offset), field.layout, nil
				}
			}
		}
		return fail(refuseOptIR(idx.Token, "unsupported linear-memory field"))
	}
	maxLength := uint64(maxWasmViewElements)
	obj := base.shape.object
	if obj != nil && obj.elem != nil {
		maxLength = uint64(obj.count)
	}
	ix, err := l.arrayIndex(idx, r, maxLength)
	if err != nil {
		return fail(err)
	}
	elem := base.shape.element
	var length optir.Value
	if elem != nil {
		length = base.leaves[1]
	} else if obj != nil && obj.elem != nil {
		elem = obj.elem
		length = l.wordConstant(r, idx.Token, obj.count)
	} else {
		return fail(refuseOptIR(idx.Token, "indexing requires a view or array"))
	}
	addr := l.linearOp(r, optir.OpLinearIndex, "u32", idx.Token, []optir.ValueID{base.leaves[0].ID, length.ID, ix.ID}, elem.size)
	return addr, elem, nil
}

// Long byte initializers can replace their per-word stores with a bulk fill.
// For a declaration, a shared template can also replace the temporary array
// that would otherwise be copied to the local. An expression still needs its
// owned result slot, so keep its nonzero bytes inline to bound reserved memory.
func (l *optIRLowerer) initConstantBytes(r *optir.Region, dst optir.Value, n *ast.ArrayLiteral, obj *linearLayout, allowPool bool) bool {
	if obj.elem == nil || obj.elem.scalar != "u8" || obj.count < 32 || len(n.Elements) != obj.count {
		return false
	}
	var data []byte
	for i, e := range n.Elements {
		b, ok := ast.LiteralByte(e)
		if !ok {
			return false
		}
		if b != 0 && data == nil {
			if !allowPool {
				return false
			}
			data = make([]byte, obj.count)
		}
		if data != nil {
			data[i] = b
		}
	}
	if data == nil {
		l.linearOp(r, optir.OpLinearZero, "()", n.Token, []optir.ValueID{dst.ID}, obj.size)
	} else {
		src := l.linearData(r, n.Token, "bytes", data)
		l.linearOp(r, optir.OpLinearCopy, "()", n.Token, []optir.ValueID{dst.ID, src.ID}, obj.size)
	}
	return true
}

func (l *optIRLowerer) initLocalBytes(r *optir.Region, dst optir.Value, e ast.Expression, s *optIRShape) bool {
	lit, ok := e.(*ast.ArrayLiteral)
	if !ok {
		return false
	}
	t, _, checked := l.checkedAggregateType(lit)
	return checked && t.String() == s.name && l.initConstantBytes(r, dst, lit, s.object, true)
}

func (l *optIRLowerer) linearData(r *optir.Region, tok token.Token, name string, data []byte) optir.Value {
	return l.emitPlain(r, optir.OpLinearData, "u32", name, tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: hex.EncodeToString(data)}})
}

func (l *optIRLowerer) linearAggregate(e ast.Expression, s *optIRShape, r *optir.Region) (optIRValue, bool, error) {
	tok, _ := ast.ExpressionToken(e)
	bad := func(err error) (optIRValue, bool, error) { return optIRValue{}, true, err }
	var addr optir.Value
	switch n := e.(type) {
	case *ast.Identifier:
		if s.object == nil || l.profile.tables[n.Value] == nil {
			return optIRValue{}, false, nil
		}
		if _, local := l.env[n.Value+"#address"]; local {
			return optIRValue{}, false, nil
		}
		t := l.profile.tables[n.Value]
		data := make([]byte, 0, s.object.size)
		for _, c := range t {
			v, err := strconv.ParseUint(c.spelling, 10, 64)
			if err != nil && len(c.spelling) > 0 && c.spelling[0] == '-' {
				var signed int64
				signed, err = strconv.ParseInt(c.spelling, 10, 64)
				v = uint64(signed)
			}
			if err != nil {
				return bad(refuseOptIR(tok, "unsupported linear constant %s", c.spelling))
			}
			for j := 0; j < s.object.elem.size; j++ {
				data = append(data, byte(v))
				v >>= 8
			}
		}
		addr = l.linearData(r, tok, n.Value, data)
	case *ast.ArrayLiteral:
		if s.object == nil {
			return optIRValue{}, false, nil
		}
		if s.object.elem == nil || len(n.Elements) != s.object.count {
			return bad(refuseOptIR(tok, "linear array initializer has wrong length"))
		}
		addr = l.slot(r, tok, s.object.size)
		if l.initConstantBytes(r, addr, n, s.object, false) {
			break
		}
		for i := 0; i < len(n.Elements); {
			if s.object.elem.scalar == "u8" {
				if word, ok := n.PackedByteWord(i); ok {
					v := l.emitPlain(r, optir.OpConstInt, "u64", "bytes", tok, nil, nil,
						[]optir.Attribute{{Name: optir.AttributeValue, Value: strconv.FormatUint(word, 10)}})
					at := l.offset(r, tok, addr, i)
					l.linearOp(r, optir.OpLinearStore, "()", tok, []optir.ValueID{at.ID, v.ID}, 8)
					i += 8
					continue
				}
			}
			v, err := l.lowerValue(n.Elements[i], r)
			if err != nil {
				return bad(err)
			}
			if err := l.copyTo(r, tok, l.offset(r, tok, addr, i*s.object.elem.size), v, s.object.elem); err != nil {
				return bad(err)
			}
			i++
		}
	case *ast.RecordLiteral:
		if s.object == nil {
			return optIRValue{}, false, nil
		}
		addr = l.slot(r, tok, s.object.size)
		l.linearOp(r, optir.OpLinearZero, "()", tok, []optir.ValueID{addr.ID}, s.object.size)
		for _, item := range n.FieldOrder {
			var field *linearField
			for i := range s.object.fields {
				if s.object.fields[i].name == item.Name {
					field = &s.object.fields[i]
					break
				}
			}
			if field == nil {
				return bad(refuseOptIR(tok, "unknown memory record field %s", item.Name))
			}
			v, err := l.lowerValue(n.Fields[item.Name], r)
			if err != nil {
				return bad(err)
			}
			if err := l.copyTo(r, tok, l.offset(r, tok, addr, field.offset), v, field.layout); err != nil {
				return bad(err)
			}
		}
	case *ast.InvocationExpression:
		if v, handled, err := l.linearSIMD(n, r); handled {
			return v, true, err
		}
		id, ok := n.Function.(*ast.Identifier)
		if !ok {
			return optIRValue{}, false, nil
		}
		if (id.Value == "view" || id.Value == "span") && n.CheckedBinding == ast.CallIntrinsic && len(n.Arguments) == 1 && s.element != nil {
			if source := ast.ViewedSpan(n); source != nil {
				span, err := l.lowerValue(source, r)
				if err != nil {
					return bad(err)
				}
				return optIRValue{s, span.leaves}, true, nil
			}
			ptr, ok := n.Arguments[0].(*ast.PrefixExpression)
			if !ok || ptr.Operator != "&" {
				return bad(refuseOptIR(tok, "expected an owned array borrow"))
			}
			arr, err := l.lowerValue(ptr.Right, r)
			if err != nil {
				return bad(err)
			}
			if arr.shape.object == nil || arr.shape.object.elem == nil {
				return bad(refuseOptIR(tok, "view needs an addressable array"))
			}
			return optIRValue{s, []optir.Value{arr.leaves[0], l.wordConstant(r, tok, arr.shape.object.count)}}, true, nil
		}
		if id.Value == "subslice" && n.CheckedBinding == ast.CallIntrinsic && len(n.Arguments) == 3 && s.element != nil {
			view, err := l.lowerValue(n.Arguments[0], r)
			if err != nil {
				return bad(err)
			}
			start, err := l.lowerExpression(n.Arguments[1], r)
			if err != nil {
				return bad(err)
			}
			length, err := l.lowerExpression(n.Arguments[2], r)
			if err != nil {
				return bad(err)
			}
			if view.shape.element == nil || start.Type != "u32" || length.Type != "u32" {
				return bad(refuseOptIR(tok, "unsupported subslice"))
			}
			// start <= len and count <= len-start, including the empty suffix.
			limit := view.leaves[1]
			guard := func(a, b optir.Value) {
				v := l.emitPlain(r, optir.OpLessEqual, "Bool", "slice.bound", tok, []optir.ValueID{a.ID, b.ID}, nil, nil)
				l.emitPlain(r, optir.OpAssert, "()", "slice.guard", tok, []optir.ValueID{v.ID}, []optir.Effect{optir.EffectTrap}, nil)
			}
			guard(start, limit)
			left := l.emitPlain(r, optir.OpIntSub, "u32", "slice.remaining", tok, []optir.ValueID{limit.ID, start.ID}, nil, nil)
			guard(length, left)
			stride := l.wordConstant(r, tok, s.element.size)
			delta := l.emitPlain(r, optir.OpIntMul, "u32", "slice.delta", tok, []optir.ValueID{stride.ID, start.ID}, nil, nil)
			base := l.emitPlain(r, optir.OpIntAdd, "u32", "slice.base", tok, []optir.ValueID{view.leaves[0].ID, delta.ID}, nil, nil)
			return optIRValue{s, []optir.Value{base, length}}, true, nil
		}
		return optIRValue{}, false, nil
	default:
		return optIRValue{}, false, nil
	}
	return optIRValue{s, []optir.Value{addr}}, true, nil
}

func (l *optIRLowerer) linearStatement(st ast.Statement, r *optir.Region) (bool, error) {
	switch n := st.(type) {
	case *ast.VariableDeclaration:
		typ := l.tc.Env().CheckedDeclarationType(n)
		if typ == nil {
			return false, nil
		}
		s, err := l.shapeOf(typ, n.Token)
		if err != nil || s.object == nil {
			return false, nil
		}
		addr := l.slot(r, n.Token, s.object.size)
		if n.Value == nil {
			l.linearOp(r, optir.OpLinearZero, "()", n.Token, []optir.ValueID{addr.ID}, s.object.size)
		} else if !l.initLocalBytes(r, addr, n.Value, s) {
			v, err := l.lowerValueAs(n.Value, s, r)
			if err != nil {
				return true, err
			}
			if err = l.copyTo(r, n.Token, addr, v, s.object); err != nil {
				return true, err
			}
		}
		l.bindAggregate(n.Name.Value, optIRValue{s, []optir.Value{addr}})
		return true, nil
	case *ast.AssignmentStatement:
		addr, ok := l.env[n.Name.Value+"#address"]
		if !ok {
			return false, nil
		}
		v, err := l.lowerValue(n.Value, r)
		if err != nil {
			return true, err
		}
		if v.shape.object == nil {
			return true, refuseOptIR(n.Token, "invalid owned assignment")
		}
		return true, l.copyTo(r, n.Token, addr, v, v.shape.object)
	case *ast.IndexAssignmentStatement:
		t, _, ok := l.checkedAggregateType(n.Target.Left)
		if !ok {
			return false, nil
		}
		s, err := l.shapeOf(t, n.Token)
		if err != nil || s.element == nil && s.object == nil {
			return false, nil
		}
		addr, x, err := l.linearPlace(n.Target, r)
		if err != nil {
			return true, err
		}
		v, err := l.lowerValue(n.Value, r)
		if err != nil {
			return true, err
		}
		return true, l.copyTo(r, n.Token, addr, v, x)
	}
	return false, nil
}

func (l *optIRLowerer) linearScalarCall(c *ast.InvocationExpression, r *optir.Region) (optir.Value, bool, error) {
	id, ok := c.Function.(*ast.Identifier)
	if !ok || c.CheckedBinding != ast.CallIntrinsic || id.Value != "len" || len(c.Arguments) != 1 {
		return optir.Value{}, false, nil
	}
	v, err := l.lowerValue(c.Arguments[0], r)
	if err != nil {
		return optir.Value{}, true, err
	}
	if v.shape.element != nil {
		return v.leaves[1], true, nil
	}
	if v.shape.object != nil && v.shape.object.elem != nil {
		return l.wordConstant(r, c.Token, v.shape.object.count), true, nil
	}
	return optir.Value{}, true, refuseOptIR(c.Token, "unsupported len argument %s", v.shape.describe())
}

func (l *optIRLowerer) linearSIMD(c *ast.InvocationExpression, r *optir.Region) (optIRValue, bool, error) {
	name := l.tc.Env().CheckedSIMDOperation(c)
	if name == "" {
		return optIRValue{}, false, nil
	}
	effects := optir.LinearStorageEffects(optir.OpLinearSIMD, name)
	result := optir.Type("v128")
	switch name {
	case "load_u8x16", "eq_u8x16", "shr_u8x16", "and_u8x16", "or_u8x16", "tbl_u8x16", "splat_u8x16",
		"xor_u8x16", "subs_u8x16", "prev_u8x16":
	case "store_u8x16":
		result = "()"
	case "movemask_u8x16", "ctz_u32", "popcount_u32":
		result = "u32"
	case "any_u8x16":
		result = "Bool"
	default:
		return optIRValue{}, true, refuseOptIR(c.Token, "unsupported simd operation %s", name)
	}
	var args []optir.ValueID
	for _, arg := range c.Arguments {
		v, err := l.lowerValue(arg, r)
		if err != nil {
			return optIRValue{}, true, err
		}
		for _, leaf := range v.leaves {
			args = append(args, leaf.ID)
		}
	}
	v := l.emitPlain(r, optir.OpLinearSIMD, result, name, c.Token, args, effects, []optir.Attribute{{Name: optir.AttributeValue, Value: name}})
	if result == "v128" {
		return optIRValue{linearVectorShape(), []optir.Value{v}}, true, nil
	}
	return scalarOptIRValue(v), true, nil
}

// An owned Oak value can outlive the expression that produced its address.
// Snapshot it before later arguments or calls can reuse the producing slot.
func (l *optIRLowerer) snapshotObject(r *optir.Region, tok token.Token, v optIRValue) optIRValue {
	if v.shape.object == nil {
		return v
	}
	src := v.leaves[0]
	dst := l.slot(r, tok, v.shape.object.size)
	l.linearOp(r, optir.OpLinearCopy, "()", tok, []optir.ValueID{dst.ID, src.ID}, v.shape.object.size)
	return optIRValue{v.shape, []optir.Value{dst}}
}
