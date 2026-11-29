package compiler

import (
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/optir"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// Flattened aggregates (the extended profile's `aggregates` form; Wasm
// W3-lite, docs/spec/91-wasm.md section 2.3). OptIR stays a scalar SSA
// language: a record or sum value is a fixed sequence of scalar leaves, held
// in ordinary SSA values and environment bindings, passed as several
// parameters and returned as several results. No memory, address, layout or
// pointer is introduced, so nothing about Oak's representation policy for
// structs is decided here; a value is only ever observed through its fields,
// its tag and the payload of the variant that tag selects.
//
// Leaf order: a record's fields in declaration order (40-records.md); a sum's
// u32 tag (the variant's declaration index) followed by every variant's
// payload leaves in declaration order. A variant that is not active holds
// zero leaves. Environment names are the binding name followed by '#'-joined
// field and variant names; '#' cannot occur in an Oak identifier.

// optIRMaxLeaves bounds one flattened value; it matches the parameter limit
// of the Wasm profile so every flattened value can cross a call.
const optIRMaxLeaves = 64

// optIRShape is the flattened form of one checked value type.
type optIRShape struct {
	leaf     optir.Type // the scalar type of a leaf shape
	name     string     // the declared aggregate name, for diagnostics
	fields   []optIRShapeField
	variants []optIRShapeVariant
	object   *linearLayout
	element  *linearLayout
	vector   bool
	byteView bool
	sum      bool
}

type optIRShapeField struct {
	name  string
	shape *optIRShape
}

type optIRShapeVariant struct {
	name    string
	payload *optIRShape // nil when the variant has no payload
}

// optIRValue is one lowered value with its shape; a scalar has one leaf.
type optIRValue struct {
	shape  *optIRShape
	leaves []optir.Value
}

func scalarOptIRValue(value optir.Value) optIRValue {
	return optIRValue{shape: &optIRShape{leaf: value.Type}, leaves: []optir.Value{value}}
}

func (shape *optIRShape) visit(prefix string, leaf func(path string, typ optir.Type)) {
	switch {
	case shape.leaf != "":
		leaf(prefix, shape.leaf)
	case shape.sum:
		leaf(prefix+"#tag", "u32")
		for _, variant := range shape.variants {
			if variant.payload != nil {
				variant.payload.visit(prefix+"#"+variant.name, leaf)
			}
		}
	default:
		for _, field := range shape.fields {
			field.shape.visit(prefix+"#"+field.name, leaf)
		}
	}
}

func (shape *optIRShape) leafPaths() []string {
	var paths []string
	shape.visit("", func(path string, _ optir.Type) { paths = append(paths, path) })
	return paths
}

func (shape *optIRShape) leafTypes() []optir.Type {
	var types []optir.Type
	shape.visit("", func(_ string, typ optir.Type) { types = append(types, typ) })
	return types
}

func (shape *optIRShape) count() int { return len(shape.leafTypes()) }

func (shape *optIRShape) describe() string {
	if shape.leaf != "" {
		return string(shape.leaf)
	}
	return shape.name
}

func sameOptIRShape(left, right *optIRShape) bool {
	if left == nil || right == nil || ((left.object != nil || right.object != nil || left.element != nil || right.element != nil) && left.name != right.name) {
		return false
	}
	leftPaths, rightPaths := left.leafPaths(), right.leafPaths()
	leftTypes, rightTypes := left.leafTypes(), right.leafTypes()
	if len(leftPaths) != len(rightPaths) {
		return false
	}
	for i := range leftPaths {
		if leftPaths[i] != rightPaths[i] || leftTypes[i] != rightTypes[i] {
			return false
		}
	}
	return true
}

// shapeOf flattens a checked type. Recursive, open, refined, Unit-carrying
// or indexed (GADT) aggregates refuse, as does any value with more than
// optIRMaxLeaves leaves.
func (lowerer *optIRLowerer) shapeOf(typ typechecker.Type, tok token.Token) (*optIRShape, error) {
	shape, err := lowerer.shapeWithin(typ, tok, map[string]bool{}, 0)
	if err != nil {
		return nil, err
	}
	if count := shape.count(); count > optIRMaxLeaves {
		return nil, refuseOptIR(tok, "aggregate %s flattens to %d scalars, above the profile limit of %d", shape.describe(), count, optIRMaxLeaves)
	}
	return shape, nil
}

func (lowerer *optIRLowerer) shapeWithin(typ typechecker.Type, tok token.Token, visiting map[string]bool, depth int) (*optIRShape, error) {
	if depth > 16 {
		return nil, refuseOptIR(tok, "aggregate nesting exceeds the OptIR profile")
	}
	if scalar, ok := checkedOptIRType(lowerer.tc, typ); ok {
		if scalar == optir.Type("()") {
			return nil, refuseOptIR(tok, "Unit inside an aggregate is outside the OptIR profile")
		}
		return &optIRShape{leaf: scalar}, nil
	}
	if vector, ok := typ.(*typechecker.SimdType); lowerer.profile.linearStorage && ok && vector.Name == "U8x16" {
		return linearVectorShape(), nil
	}
	switch current := typ.(type) {
	case *typechecker.ArrayType:
		if lowerer.profile.linearStorage {
			return lowerer.linearShape(current, tok)
		}
		if current.IsSlice && !current.IsSpan && current.ElementType.String() == "u8" {
			word := &optIRShape{leaf: "u32"}
			return &optIRShape{name: current.String(), byteView: true, fields: []optIRShapeField{{"base", word}, {"length", word}}}, nil
		}
		if current.IsSpan || current.IsSlice {
			break
		}
		if current.Length < 1 || current.Length > optIRMaxLeaves {
			return nil, refuseOptIR(tok, "array %s is outside the fixed-size OptIR profile", current)
		}
		element, err := lowerer.shapeWithin(current.ElementType, tok, visiting, depth+1)
		if err != nil {
			return nil, err
		}
		if int64(element.count())*current.Length > optIRMaxLeaves {
			return nil, refuseOptIR(tok, "array %s exceeds the limit of %d scalar leaves", current, optIRMaxLeaves)
		}
		shape := &optIRShape{name: current.String(), fields: make([]optIRShapeField, current.Length)}
		for i := range shape.fields {
			shape.fields[i] = optIRShapeField{name: strconv.Itoa(i), shape: element}
		}
		return shape, nil
	case *typechecker.RecordType:
		if lowerer.profile.linearStorage {
			return lowerer.linearShape(current, tok)
		}
		if current.Open || len(current.Order) == 0 || len(current.Order) != len(current.Fields) {
			return nil, refuseOptIR(tok, "record %s has no closed declared field order", current.DisplayName())
		}
		key := "record " + current.DisplayName()
		if visiting[key] {
			return nil, refuseOptIR(tok, "recursive record %s needs memory", current.DisplayName())
		}
		visiting[key] = true
		defer delete(visiting, key)
		shape := &optIRShape{name: current.DisplayName()}
		for _, name := range current.Order {
			field, err := lowerer.shapeWithin(current.Fields[name], tok, visiting, depth+1)
			if err != nil {
				return nil, err
			}
			shape.fields = append(shape.fields, optIRShapeField{name: name, shape: field})
		}
		return shape, nil
	case *typechecker.ADTType, *typechecker.GenericType, *typechecker.NarrowedADTVariantType:
		name, variants, indexed, ok := lowerer.tc.ADTVariantsOf(typ)
		if !ok || len(variants) == 0 {
			return nil, refuseOptIR(tok, "sum type %s has no concrete variants", typ)
		}
		if indexed {
			return nil, refuseOptIR(tok, "sum type %s has indexed (GADT) constructor results, outside the OptIR profile", name)
		}
		key := "sum " + name
		if visiting[key] {
			return nil, refuseOptIR(tok, "recursive sum type %s needs memory", name)
		}
		visiting[key] = true
		defer delete(visiting, key)
		shape := &optIRShape{name: typ.String(), sum: true}
		for _, variant := range variants {
			entry := optIRShapeVariant{name: variant.Name}
			if variant.Payload != nil {
				if _, unit := variant.Payload.(*typechecker.UnitType); !unit {
					payload, err := lowerer.shapeWithin(variant.Payload, tok, visiting, depth+1)
					if err != nil {
						return nil, err
					}
					if lowerer.profile.linearStorage && (payload.object != nil || payload.element != nil || payload.vector) {
						return nil, refuseOptIR(tok, "storage-backed sum payloads are outside the Wasm profile")
					}
					entry.payload = payload
				}
			}
			shape.variants = append(shape.variants, entry)
		}
		return shape, nil
	}
	return nil, refuseOptIR(tok, "type %s is outside the scalar and flattened-aggregate OptIR subset", typ)
}

// checkedAggregateType reports the checked type of an expression when it is
// a fixed array, record or sum the profile may flatten.
func (lowerer *optIRLowerer) checkedAggregateType(expression ast.Expression) (typechecker.Type, token.Token, bool) {
	tok, positioned := ast.ExpressionToken(expression)
	if !positioned {
		return nil, tok, false
	}
	typ, checked := lowerer.tc.ExpressionTypeAt(tok)
	if !checked || typ == nil {
		return nil, tok, false
	}
	if _, scalar := checkedOptIRType(lowerer.tc, typ); scalar {
		return nil, tok, false
	}
	if vector, ok := typ.(*typechecker.SimdType); lowerer.profile.linearStorage && ok && vector.Name == "U8x16" {
		return typ, tok, true
	}
	switch typ.(type) {
	case *typechecker.ArrayType, *typechecker.RecordType, *typechecker.ADTType, *typechecker.GenericType, *typechecker.NarrowedADTVariantType:
		return typ, tok, true
	}
	return nil, tok, false
}

// lowerValue lowers an expression of any profile type: scalars through the
// established lowering, records and sums to their flattened leaves.
func (lowerer *optIRLowerer) lowerValue(expression ast.Expression, region *optir.Region) (optIRValue, error) {
	typ, tok, aggregate := lowerer.checkedAggregateType(expression)
	if !aggregate {
		value, err := lowerer.lowerExpression(expression, region)
		if err != nil {
			return optIRValue{}, err
		}
		return scalarOptIRValue(value), nil
	}
	shape, err := lowerer.shapeOf(typ, tok)
	if err != nil {
		return optIRValue{}, err
	}
	return lowerer.lowerAggregate(expression, shape, region)
}

func (lowerer *optIRLowerer) lowerValueAs(expression ast.Expression, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	value, err := lowerer.lowerValue(expression, region)
	if err != nil {
		return optIRValue{}, err
	}
	if !sameOptIRShape(value.shape, shape) {
		tok, _ := ast.ExpressionToken(expression)
		return optIRValue{}, refuseOptIR(tok, "value of shape %s where %s is expected", value.shape.describe(), shape.describe())
	}
	return value, nil
}

// lowerAggregate lowers an expression of fixed array, record or sum type. Evaluation
// order and effects are those of the source; only constants are added.
func (lowerer *optIRLowerer) lowerAggregate(expression ast.Expression, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	if lowerer.profile.linearStorage {
		if value, handled, err := lowerer.linearAggregate(expression, shape, region); handled {
			return value, err
		}
	}
	if lowerer.breakFlag != "" {
		flag := lowerer.breakFlag
		lowerer.breakFlag = ""
		defer func() { lowerer.breakFlag = flag }()
	}
	switch current := expression.(type) {
	case *ast.Identifier:
		if at := lowerer.constantTableReader(current, shape); at != nil {
			value := optIRValue{shape: shape}
			for i := range shape.fields {
				value.leaves = append(value.leaves, at(region, i).leaves...)
			}
			return value, nil
		}
		return lowerer.aggregateBinding(current.Value, shape, current.Token)
	case *ast.ArrayLiteral:
		if len(current.Elements) != len(shape.fields) {
			return optIRValue{}, refuseOptIR(current.Token, "array literal does not match its checked length")
		}
		value := optIRValue{shape: shape}
		for i, element := range current.Elements {
			part, err := lowerer.lowerValueAs(element, shape.fields[i].shape, region)
			if err != nil {
				return optIRValue{}, err
			}
			value.leaves = append(value.leaves, part.leaves...)
		}
		return value, nil
	case *ast.RecordLiteral:
		return lowerer.lowerRecordLiteral(current, shape, region)
	case *ast.VariantExpression:
		return lowerer.lowerVariant(current, shape, region)
	case *ast.IndexExpression:
		value, err := lowerer.lowerMember(current, region)
		if err != nil {
			return optIRValue{}, err
		}
		if !sameOptIRShape(value.shape, shape) {
			return optIRValue{}, refuseOptIR(current.Token, "member of shape %s where %s is expected", value.shape.describe(), shape.describe())
		}
		return value, nil
	case *ast.InvocationExpression:
		return lowerer.lowerAggregateCall(current, shape, region)
	case *ast.MatchExpression:
		return lowerer.lowerMatchValue(current, shape, region)
	case *ast.BlockExpression:
		return lowerer.lowerBlockValue(current.Block, shape, region, true)
	}
	tok, _ := ast.ExpressionToken(expression)
	return optIRValue{}, refuseOptIR(tok, "aggregate expression %T is outside the OptIR profile", expression)
}

func (lowerer *optIRLowerer) aggregateBinding(name string, shape *optIRShape, tok token.Token) (optIRValue, error) {
	value := optIRValue{shape: shape}
	types := shape.leafTypes()
	for i, path := range shape.leafPaths() {
		leaf, exists := lowerer.env[name+path]
		if !exists || leaf.Type != types[i] {
			return optIRValue{}, refuseOptIR(tok, "%s is not a flattened %s binding", name, shape.describe())
		}
		value.leaves = append(value.leaves, leaf)
	}
	return value, nil
}

func (lowerer *optIRLowerer) bindAggregate(name string, value optIRValue) {
	for i, path := range value.shape.leafPaths() {
		lowerer.env[name+path] = value.leaves[i]
	}
}

// zeroLeaves is the initialized zero of a shape: numeric leaves zero, Bool
// false, and therefore every sum at tag 0 with zero payloads, which is the
// zero-initialized storage of docs/spec/30-adts-patterns.md.
func (lowerer *optIRLowerer) zeroLeaves(shape *optIRShape, region *optir.Region, tok token.Token) []optir.Value {
	var leaves []optir.Value
	for _, typ := range shape.leafTypes() {
		if typ == optir.TypeBool {
			leaves = append(leaves, lowerer.emitPlainBool(region, false, tok))
			continue
		}
		leaves = append(leaves, lowerer.emitPlain(region, optir.OpConstInt, typ, "zero", tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: "0"}}))
	}
	return leaves
}

// lowerRecordLiteral evaluates the field initializers in source order, then
// arranges their leaves in declaration order.
func (lowerer *optIRLowerer) lowerRecordLiteral(literal *ast.RecordLiteral, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	if shape.leaf != "" || shape.sum || literal.Extension != nil || len(literal.FieldOrder) != len(shape.fields) {
		return optIRValue{}, refuseOptIR(literal.Token, "record literal does not construct %s", shape.describe())
	}
	byName := map[string]optIRShapeField{}
	for _, field := range shape.fields {
		byName[field.name] = field
	}
	values := map[string]optIRValue{}
	for _, field := range literal.FieldOrder {
		expected, known := byName[field.Name]
		if !known || field.Value == nil {
			return optIRValue{}, refuseOptIR(literal.Token, "record literal field %s is not a field of %s", field.Name, shape.describe())
		}
		if _, duplicate := values[field.Name]; duplicate {
			return optIRValue{}, refuseOptIR(literal.Token, "record literal repeats field %s", field.Name)
		}
		value, err := lowerer.lowerValueAs(field.Value, expected.shape, region)
		if err != nil {
			return optIRValue{}, err
		}
		values[field.Name] = value
	}
	out := optIRValue{shape: shape}
	for _, field := range shape.fields {
		out.leaves = append(out.leaves, values[field.name].leaves...)
	}
	return out, nil
}

func (lowerer *optIRLowerer) lowerVariant(expression *ast.VariantExpression, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	if !shape.sum || expression.Variant == nil {
		return optIRValue{}, refuseOptIR(expression.Token, "variant does not construct %s", shape.describe())
	}
	index := -1
	for i, variant := range shape.variants {
		if variant.name == expression.Variant.Value {
			index = i
		}
	}
	if index < 0 {
		return optIRValue{}, refuseOptIR(expression.Token, "%s is not a variant of %s", expression.Variant.Value, shape.describe())
	}
	chosen := shape.variants[index]
	var payload optIRValue
	switch {
	case chosen.payload != nil && expression.Payload != nil:
		var err error
		payload, err = lowerer.lowerValueAs(expression.Payload, chosen.payload, region)
		if err != nil {
			return optIRValue{}, err
		}
	case chosen.payload != nil || expression.Payload != nil:
		return optIRValue{}, refuseOptIR(expression.Token, "variant %s payload does not match its declaration", chosen.name)
	}
	return lowerer.variantLeaves(shape, index, payload.leaves, region, expression.Token), nil
}

// variantLeaves assembles a sum value: the chosen tag, the chosen payload,
// and zero leaves for every other variant's payload.
func (lowerer *optIRLowerer) variantLeaves(shape *optIRShape, index int, payload []optir.Value, region *optir.Region, tok token.Token) optIRValue {
	out := optIRValue{shape: shape}
	out.leaves = append(out.leaves, lowerer.emitPlain(region, optir.OpConstInt, "u32", "tag", tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.Itoa(index)}}))
	for i, variant := range shape.variants {
		if variant.payload == nil {
			continue
		}
		if i == index {
			out.leaves = append(out.leaves, payload...)
		} else {
			out.leaves = append(out.leaves, lowerer.zeroLeaves(variant.payload, region, tok)...)
		}
	}
	return out
}

// lowerCheckedConversion is {target}_checked_{source} (docs/spec/20-types.md
// section 11.1): Ok(value) when the source value lies in the strictly
// narrower same-signedness target's range, Err(Overflow) otherwise. The
// program's Result[T, E] must have Ok/Err variants and Overflow exactly one
// payload-free variant; any other declaration refuses. The range test runs
// in the source type, and only the Ok arm narrows the value.
func (lowerer *optIRLowerer) lowerCheckedConversion(call *ast.InvocationExpression, target, source string, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	targetWidth, targetInteger := optIRIntegerType(optir.Type(target))
	sourceWidth, sourceInteger := optIRIntegerType(optir.Type(source))
	if !targetInteger || !sourceInteger || targetWidth > 64 || sourceWidth > 64 || target[0] != source[0] || targetWidth >= sourceWidth || len(call.Arguments) != 1 {
		return optIRValue{}, refuseOptIR(call.Token, "conversion %s_checked_%s breaks its pair rule", target, source)
	}
	okIndex, errIndex := -1, -1
	for i, variant := range shape.variants {
		switch variant.name {
		case "Ok":
			if variant.payload != nil && variant.payload.leaf == optir.Type(target) {
				okIndex = i
			}
		case "Err":
			if p := variant.payload; p != nil && p.sum && len(p.variants) == 1 && p.variants[0].name == "Overflow" && p.variants[0].payload == nil {
				errIndex = i
			}
		}
	}
	if !shape.sum || len(shape.variants) != 2 || okIndex < 0 || errIndex < 0 {
		return optIRValue{}, refuseOptIR(call.Token, "conversion %s_checked_%s needs Result[%s, Overflow] with Ok/Err and a one-variant Overflow", target, source, target)
	}
	operand, err := lowerer.lowerExpression(call.Arguments[0], region)
	if err != nil {
		return optIRValue{}, err
	}
	if operand.Type != optir.Type(source) {
		return optIRValue{}, refuseOptIR(call.Token, "conversion %s_checked_%s has operand %s", target, source, operand.Type)
	}
	constant := func(r *optir.Region, value string) optir.Value {
		return lowerer.emitPlain(r, optir.OpConstInt, operand.Type, "bound", call.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: value}})
	}
	signed := target[0] == 'i'
	max := uint64(1)<<targetWidth - 1
	if signed {
		max = uint64(1)<<(targetWidth-1) - 1
	}
	inRange := lowerer.emitPlain(region, optir.OpLessEqual, optir.TypeBool, "checked.below", call.Token, []optir.ValueID{operand.ID, constant(region, strconv.FormatUint(max, 10)).ID}, nil, nil)
	if signed {
		min := lowerer.emitPlain(region, optir.OpGreaterEqual, optir.TypeBool, "checked.above", call.Token, []optir.ValueID{operand.ID, constant(region, strconv.FormatInt(-int64(max)-1, 10)).ID}, nil, nil)
		thenLowerer, elseLowerer := lowerer.clone(), lowerer.clone()
		thenRegion, elseRegion := optir.Region{}, optir.Region{}
		elseValue := elseLowerer.emitPlainBool(&elseRegion, false, call.Token)
		value, err := lowerer.finishConditional(min, inRange, elseValue, thenLowerer, elseLowerer, thenRegion, elseRegion, call.Token, region)
		if err != nil {
			return optIRValue{}, err
		}
		inRange = value
	}
	thenLowerer, elseLowerer := lowerer.clone(), lowerer.clone()
	thenRegion, elseRegion := optir.Region{}, optir.Region{}
	narrowed := thenLowerer.emitPlain(&thenRegion, optir.OpIntTrunc, optir.Type(target), "checked.value", call.Token, []optir.ValueID{operand.ID}, nil, nil)
	okValue := thenLowerer.variantLeaves(shape, okIndex, []optir.Value{narrowed}, &thenRegion, call.Token)
	overflow := elseLowerer.variantLeaves(shape.variants[errIndex].payload, 0, nil, &elseRegion, call.Token)
	errValue := elseLowerer.variantLeaves(shape, errIndex, overflow.leaves, &elseRegion, call.Token)
	return lowerer.finishConditionalLeaves(inRange, okValue, errValue, thenLowerer, elseLowerer, thenRegion, elseRegion, call.Token, region)
}

// A flattened fixed array has one member per checked element. A literal
// index can name that member directly, without evaluating any index code.
func optIRMemberName(target *ast.IndexExpression) (string, bool) {
	if target.Dot {
		name, ok := target.Index.(*ast.Identifier)
		if ok {
			return name.Value, true
		}
	} else if index, ok := target.Index.(*ast.IntegerLiteral); ok && !index.Wide && index.Value >= 0 {
		return strconv.FormatInt(index.Value, 10), true
	}
	return "", false
}

// constantTableReader materializes each folded element in the region that
// needs it. A direct indexed read can skip all other elements. Taking an
// owned copy instead materializes every element in the caller's region.
func (lowerer *optIRLowerer) constantTableReader(expr ast.Expression, shape *optIRShape) func(*optir.Region, int) optIRValue {
	id, ok := expr.(*ast.Identifier)
	if !ok {
		return nil
	}
	table := lowerer.profile.tables[id.Value]
	if len(table) == 0 || len(shape.fields) != len(table) {
		return nil
	}
	for i, c := range table {
		if shape.fields[i].shape.leaf != c.typ {
			return nil
		}
	}
	if _, local := lowerer.env[id.Value+shape.leafPaths()[0]]; local {
		return nil
	}
	return func(r *optir.Region, i int) optIRValue {
		c := table[i]
		code := optir.OpConstInt
		if c.typ == optir.TypeBool {
			code = optir.OpConstBool
		}
		leaf := lowerer.emitPlain(r, code, c.typ, id.Value, id.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: c.spelling}})
		return optIRValue{shape: shape.fields[i].shape, leaves: []optir.Value{leaf}}
	}
}

// lowerMember selects a field or fixed element. Lowering the base once
// preserves the effects of a call that returns an aggregate.
func (lowerer *optIRLowerer) lowerMember(expression *ast.IndexExpression, region *optir.Region) (optIRValue, error) {
	name, named := optIRMemberName(expression)
	baseType, baseToken, aggregate := lowerer.checkedAggregateType(expression.Left)
	if !aggregate || (expression.Dot && !named) {
		return optIRValue{}, refuseOptIR(expression.Token, "member access needs a flattened record field or owned array")
	}
	baseShape, err := lowerer.shapeOf(baseType, baseToken)
	if err != nil {
		return optIRValue{}, err
	}
	if baseShape.object != nil || baseShape.element != nil {
		address, layout, err := lowerer.linearPlace(expression, region)
		if err != nil {
			return optIRValue{}, err
		}
		return lowerer.linearRead(address, layout, expression.Token, region)
	}
	if baseShape.sum || baseShape.leaf != "" {
		return optIRValue{}, refuseOptIR(expression.Token, "field %s of %s is outside the OptIR profile", name, baseShape.describe())
	}
	if !expression.Dot {
		array, ok := baseType.(*typechecker.ArrayType)
		if baseShape.byteView {
			view, err := lowerer.lowerAggregate(expression.Left, baseShape, region)
			if err != nil {
				return optIRValue{}, err
			}
			index, err := lowerer.arrayIndex(expression, region, maxWasmViewElements)
			if err != nil {
				return optIRValue{}, err
			}
			result := lowerer.emitPlain(region, optir.OpViewRead8, "u8", "byte", expression.Token,
				[]optir.ValueID{view.leaves[0].ID, view.leaves[1].ID, index.ID}, []optir.Effect{optir.EffectReadMemory, optir.EffectTrap}, nil)
			return scalarOptIRValue(result), nil
		}
		if !ok || array.IsSlice || array.IsSpan {
			return optIRValue{}, refuseOptIR(expression.Token, "index requires an owned fixed array")
		}
		return lowerer.lowerArrayRead(expression, baseShape, region)
	}
	base, err := lowerer.lowerAggregate(expression.Left, baseShape, region)
	if err != nil {
		return optIRValue{}, err
	}
	offset := 0
	for _, field := range baseShape.fields {
		count := field.shape.count()
		if field.name == name {
			return optIRValue{shape: field.shape, leaves: base.leaves[offset : offset+count]}, nil
		}
		offset += count
	}
	return optIRValue{}, refuseOptIR(expression.Token, "%s has no member %s", baseShape.describe(), name)
}

// lowerArrayRead evaluates the index once. Bounded fixed arrays live in SSA
// locals, so a binary decision tree selects an element in logarithmic depth.
func (lowerer *optIRLowerer) lowerArrayRead(expr *ast.IndexExpression, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	n := len(shape.fields)
	element := shape.fields[0].shape
	at := lowerer.constantTableReader(expr.Left, shape)
	if at == nil {
		array, err := lowerer.lowerAggregate(expr.Left, shape, region)
		if err != nil {
			return optIRValue{}, err
		}
		stride := element.count()
		at = func(_ *optir.Region, i int) optIRValue {
			return optIRValue{shape: element, leaves: array.leaves[i*stride : (i+1)*stride]}
		}
	}
	if literal, ok := expr.Index.(*ast.IntegerLiteral); ok && !literal.Wide && literal.Value >= 0 && literal.Value < int64(n) {
		return at(region, int(literal.Value)), nil
	}
	index, err := lowerer.arrayIndex(expr, region, uint64(n))
	if err != nil {
		return optIRValue{}, err
	}
	lowerer.guardArrayIndex(region, index, n, expr.Token)

	var choose func(*optir.Region, int, int) optIRValue
	choose = func(r *optir.Region, lo, hi int) optIRValue {
		if hi-lo == 1 {
			return at(r, lo)
		}
		mid := lo + (hi-lo)/2
		condition := lowerer.compareArrayIndex(r, index, mid, optir.OpLess, expr.Token)
		var left, right optir.Region
		a, b := choose(&left, lo, mid), choose(&right, mid, hi)
		result := optIRValue{shape: element}
		for i, leaf := range a.leaves {
			left.Yield = append(left.Yield, leaf.ID)
			right.Yield = append(right.Yield, b.leaves[i].ID)
			result.leaves = append(result.leaves, lowerer.ids.value(leaf.Type, "index.element", optIRSource(expr.Token)))
		}
		r.Nodes = append(r.Nodes, optir.Node{If: &optir.If{Condition: condition.ID, Results: result.leaves, Then: left, Else: right}})
		return result
	}
	return choose(region, 0, n), nil
}

// Keep every input bit until the unsigned bounds check, including the sign
// bit of a signed index. This also rejects negative inputs.
func (lowerer *optIRLowerer) arrayIndex(expr *ast.IndexExpression, region *optir.Region, maxLength uint64) (optir.Value, error) {
	index, err := lowerer.lowerExpression(expr.Index, region)
	if err != nil {
		return optir.Value{}, err
	}
	width, integer := optIRIntegerType(index.Type)
	if !integer || width > 64 {
		return optir.Value{}, refuseOptIR(expr.Token, "array index requires an integer of at most 64 bits")
	}
	if index.Type[0] == 'i' {
		// Reinterpreting a signed index at its original width is sufficient
		// only if every negative bit pattern lies beyond the maximum length.
		// Sign extension preserves that property for larger wasm32 views.
		if width < 64 && uint64(1)<<(width-1) < maxLength {
			index = lowerer.emitPlain(region, optir.OpCastInt, "i64", "index.signed", expr.Token, []optir.ValueID{index.ID}, nil, nil)
			width = 64
		}
		unsigned := optir.Type("u" + strconv.Itoa(width))
		index = lowerer.emitPlain(region, optir.OpIntBits, unsigned, "index.bits", expr.Token, []optir.ValueID{index.ID}, nil, nil)
	}
	return index, nil
}

func (lowerer *optIRLowerer) compareArrayIndex(region *optir.Region, index optir.Value, n int, op string, tok token.Token) optir.Value {
	bound := lowerer.emitPlain(region, optir.OpConstInt, index.Type, "index.bound", tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.Itoa(n)}})
	return lowerer.emitPlain(region, op, optir.TypeBool, "index.compare", tok, []optir.ValueID{index.ID, bound.ID}, nil, nil)
}

func (lowerer *optIRLowerer) guardArrayIndex(region *optir.Region, index optir.Value, n int, tok token.Token) {
	valid := lowerer.compareArrayIndex(region, index, n, optir.OpLess, tok)
	lowerer.emitPlain(region, optir.OpAssert, optir.Type("()"), "index.guard", tok, []optir.ValueID{valid.ID}, []optir.Effect{optir.EffectTrap}, nil)
}

func (lowerer *optIRLowerer) lowerMemberScalar(expression *ast.IndexExpression, resultType optir.Type, region *optir.Region) (optir.Value, error) {
	value, err := lowerer.lowerMember(expression, region)
	if err != nil {
		return optir.Value{}, err
	}
	if value.shape.leaf != resultType {
		return optir.Value{}, refuseOptIR(expression.Token, "field has type %s, checked access is %s", value.shape.describe(), resultType)
	}
	return value.leaves[0], nil
}

// lowerAggregateCall is a direct call whose checked result is flattened: one
// OpCall with one result per leaf. It keeps Control.Call and the same checked
// call-effect identity as a scalar call.
func (lowerer *optIRLowerer) lowerAggregateCall(call *ast.InvocationExpression, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	callee, named := call.Function.(*ast.Identifier)
	if !named || call.ResolvedMethod != "" || lowerer.tc.FixedWidthName(callee.Value) != "" {
		return optIRValue{}, refuseOptIR(call.Token, "aggregate-valued call is not a direct call of a program function")
	}
	if target, operation, source, isConversion := typechecker.ConversionParts(callee.Value); isConversion && !lowerer.profile.declared[callee.Value] {
		if operation == "checked" && lowerer.profile.integers {
			return lowerer.lowerCheckedConversion(call, target, source, shape, region)
		}
		return optIRValue{}, refuseOptIR(call.Token, "conversion %s returns an aggregate, outside the OptIR profile", callee.Value)
	}
	operands, err := lowerer.lowerCallOperands(call, region)
	if err != nil {
		return optIRValue{}, err
	}
	callID, err := lowerer.callIdentity(callee.Value, call.Token)
	if err != nil {
		return optIRValue{}, err
	}
	out := optIRValue{shape: shape}
	for _, typ := range shape.leafTypes() {
		out.leaves = append(out.leaves, lowerer.ids.value(typ, "call", optIRSource(call.Token)))
	}
	operation := &optir.Operation{
		Code: optir.OpCall, Results: append([]optir.Value(nil), out.leaves...), Operands: operands,
		Effects:    []optir.Effect{optir.EffectCall},
		Attributes: []optir.Attribute{{Name: optir.AttributeCallee, Value: callee.Value}},
		Source:     optIRSource(call.Token), MemoryCallID: callID,
	}
	region.Nodes = append(region.Nodes, optir.Node{Operation: operation})
	return lowerer.snapshotObject(region, call.Token, out), nil
}

// lowerBlockValue is a block whose final expression statement is its value.
func (lowerer *optIRLowerer) lowerBlockValue(block *ast.BlockStatement, shape *optIRShape, region *optir.Region, scoped bool) (optIRValue, error) {
	if block == nil || len(block.Statements) == 0 || block.DeferredFrom != 0 {
		return optIRValue{}, refuseOptIR(token.Token{}, "aggregate block without a final value is outside the OptIR profile")
	}
	if scoped {
		outer := map[string]bool{}
		for name := range lowerer.env {
			outer[name] = true
		}
		defer func() {
			for name := range lowerer.env {
				if !outer[name] {
					delete(lowerer.env, name)
				}
			}
		}()
	}
	last, isExpression := block.Statements[len(block.Statements)-1].(*ast.ExpressionStatement)
	if !isExpression || last.Discard || last.Expression == nil {
		return optIRValue{}, refuseOptIR(block.Token, "aggregate block must end in its value")
	}
	if _, err := lowerer.lowerStatements(block.Statements[:len(block.Statements)-1], region, false, block.Token); err != nil {
		return optIRValue{}, err
	}
	return lowerer.lowerValueAs(last.Expression, shape, region)
}

// finishConditionalLeaves is finishConditional for a value of any shape:
// one If result per leaf, followed by the merged environment.
func (lowerer *optIRLowerer) finishConditionalLeaves(condition optir.Value, thenValue, elseValue optIRValue, thenLowerer, elseLowerer *optIRLowerer, thenRegion, elseRegion optir.Region, tok token.Token, region *optir.Region) (optIRValue, error) {
	if !sameOptIRShape(thenValue.shape, elseValue.shape) {
		return optIRValue{}, fmt.Errorf("compiler: OptIR conditional arm shapes differ: %s and %s", thenValue.shape.describe(), elseValue.shape.describe())
	}
	out := optIRValue{shape: thenValue.shape}
	for i, leaf := range thenValue.leaves {
		out.leaves = append(out.leaves, lowerer.ids.value(leaf.Type, "if.result", optIRSource(tok)))
		thenRegion.Yield = append(thenRegion.Yield, leaf.ID)
		elseRegion.Yield = append(elseRegion.Yield, elseValue.leaves[i].ID)
	}
	thenEnvironment, elseEnvironment, environmentResults, err := lowerer.mergeEnvironments(thenLowerer, elseLowerer, tok)
	if err != nil {
		return optIRValue{}, err
	}
	thenRegion.Yield = append(thenRegion.Yield, thenEnvironment...)
	elseRegion.Yield = append(elseRegion.Yield, elseEnvironment...)
	results := append(append([]optir.Value(nil), out.leaves...), environmentResults...)
	region.Nodes = append(region.Nodes, optir.Node{If: &optir.If{Condition: condition.ID, Results: results, Then: thenRegion, Else: elseRegion}})
	return out, nil
}

// optIRArm is one planned match arm: test is nil for a default arm; bind
// introduces the arm's pattern variables into a lowerer and returns their
// environment names.
type optIRArm struct {
	test func(*optIRLowerer, *optir.Region) optir.Value
	bind func(*optIRLowerer) []string
	body ast.Expression
}

// lowerMatchValue lowers a match over a Bool, an integer or a sum value
// (docs/spec/30-adts-patterns.md). The scrutinee is evaluated once; arms are
// tested in source order and only the selected arm runs. A sum match must
// cover every variant (an arm for an already covered variant never runs and
// is skipped); an integer match needs a default arm.
func (lowerer *optIRLowerer) lowerMatchValue(match *ast.MatchExpression, shape *optIRShape, region *optir.Region) (optIRValue, error) {
	if _, _, aggregate := lowerer.checkedAggregateType(match.Scrutinee); !aggregate {
		scrutineeType, _ := lowerer.expressionType(match.Scrutinee)
		if scrutineeType == optir.TypeBool {
			condition, err := lowerer.lowerExpression(match.Scrutinee, region)
			if err != nil {
				return optIRValue{}, err
			}
			trueBody, falseBody, err := booleanMatchBodies(match)
			if err != nil {
				return optIRValue{}, err
			}
			thenLowerer, elseLowerer := lowerer.clone(), lowerer.clone()
			thenRegion, elseRegion := optir.Region{}, optir.Region{}
			thenValue, err := thenLowerer.lowerValueAs(trueBody, shape, &thenRegion)
			if err != nil {
				return optIRValue{}, err
			}
			elseValue, err := elseLowerer.lowerValueAs(falseBody, shape, &elseRegion)
			if err != nil {
				return optIRValue{}, err
			}
			return lowerer.finishConditionalLeaves(condition, thenValue, elseValue, thenLowerer, elseLowerer, thenRegion, elseRegion, match.Token, region)
		}
	}
	scrutinee, err := lowerer.lowerValue(match.Scrutinee, region)
	if err != nil {
		return optIRValue{}, err
	}
	var arms []optIRArm
	if scrutinee.shape.sum {
		arms, err = lowerer.planSumArms(match, scrutinee)
	} else if _, integer := optIRIntegerType(scrutinee.shape.leaf); integer {
		arms, err = lowerer.planIntegerArms(match, scrutinee.leaves[0])
	} else {
		err = refuseOptIR(match.Token, "match over %s is outside the OptIR profile", scrutinee.shape.describe())
	}
	if err != nil {
		return optIRValue{}, err
	}
	return lowerer.lowerArmChain(arms, shape, region, match.Token)
}

func (lowerer *optIRLowerer) lowerArmChain(arms []optIRArm, shape *optIRShape, region *optir.Region, tok token.Token) (optIRValue, error) {
	arm := arms[0]
	if arm.test == nil || len(arms) == 1 {
		// The default arm, or the last arm of an exhaustive sum match.
		unbind := lowerer.bindArm(arm)
		value, err := lowerer.lowerValueAs(arm.body, shape, region)
		unbind()
		return value, err
	}
	condition := arm.test(lowerer, region)
	thenLowerer, elseLowerer := lowerer.clone(), lowerer.clone()
	thenRegion, elseRegion := optir.Region{}, optir.Region{}
	unbind := thenLowerer.bindArm(arm)
	thenValue, err := thenLowerer.lowerValueAs(arm.body, shape, &thenRegion)
	unbind()
	if err != nil {
		return optIRValue{}, err
	}
	elseValue, err := elseLowerer.lowerArmChain(arms[1:], shape, &elseRegion, tok)
	if err != nil {
		return optIRValue{}, err
	}
	return lowerer.finishConditionalLeaves(condition, thenValue, elseValue, thenLowerer, elseLowerer, thenRegion, elseRegion, tok, region)
}

// bindArm introduces an arm's pattern variables and returns the function
// that ends them with the arm (docs/spec/10-syntax.md §4c: the arms of a `?`
// are scopes). A variable that shadows an outer name gives the name back to
// the outer value: leaving the binding in place let the merge after the
// match read the payload as the outer variable, and deleting it lost the
// outer variable altogether.
func (lowerer *optIRLowerer) bindArm(arm optIRArm) func() {
	if arm.bind == nil {
		return func() {}
	}
	outer := make(map[string]optir.Value, len(lowerer.env))
	for name, value := range lowerer.env {
		outer[name] = value
	}
	bound := arm.bind(lowerer)
	return func() {
		for _, name := range bound {
			if value, shadowed := outer[name]; shadowed {
				lowerer.env[name] = value
			} else {
				delete(lowerer.env, name)
			}
		}
	}
}

func bindPattern(name string, value optIRValue) func(*optIRLowerer) []string {
	return func(lowerer *optIRLowerer) []string {
		if value.shape.leaf != "" {
			lowerer.env[name] = value.leaves[0]
			return []string{name}
		}
		lowerer.bindAggregate(name, value)
		var names []string
		for _, path := range value.shape.leafPaths() {
			names = append(names, name+path)
		}
		return names
	}
}

func (lowerer *optIRLowerer) planSumArms(match *ast.MatchExpression, scrutinee optIRValue) ([]optIRArm, error) {
	shape := scrutinee.shape
	tag := scrutinee.leaves[0]
	offsets := make([]int, len(shape.variants))
	offset := 1
	for i, variant := range shape.variants {
		offsets[i] = offset
		if variant.payload != nil {
			offset += variant.payload.count()
		}
	}
	covered := map[int]bool{}
	var arms []optIRArm
	for _, arm := range match.Arms {
		if arm == nil || arm.Body == nil {
			return nil, refuseOptIR(match.Token, "match has an empty arm")
		}
		if len(covered) == len(shape.variants) {
			break // every later arm is unreachable
		}
		switch pattern := arm.Pattern.(type) {
		case *ast.WildcardPattern:
			arms = append(arms, optIRArm{body: arm.Body})
			for i := range shape.variants {
				covered[i] = true
			}
		case *ast.BindingPattern:
			if pattern.Name == nil {
				return nil, refuseOptIR(arm.Token, "binding pattern has no name")
			}
			arms = append(arms, optIRArm{body: arm.Body, bind: bindPattern(pattern.Name.Value, scrutinee)})
			for i := range shape.variants {
				covered[i] = true
			}
		case *ast.VariantPattern:
			index := -1
			for i, variant := range shape.variants {
				if pattern.Variant != nil && variant.name == pattern.Variant.Value {
					index = i
				}
			}
			if index < 0 {
				return nil, refuseOptIR(arm.Token, "pattern names no variant of %s", shape.describe())
			}
			if covered[index] {
				continue
			}
			covered[index] = true
			planned := optIRArm{body: arm.Body}
			k := index
			planned.test = func(l *optIRLowerer, region *optir.Region) optir.Value {
				want := l.emitPlain(region, optir.OpConstInt, "u32", "tag", arm.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.Itoa(k)}})
				return l.emitPlain(region, optir.OpEqual, optir.TypeBool, "match.tag", arm.Token, []optir.ValueID{tag.ID, want.ID}, nil, nil)
			}
			variant := shape.variants[index]
			switch payload := pattern.Payload.(type) {
			case nil, *ast.WildcardPattern:
			case *ast.BindingPattern:
				if variant.payload == nil || payload.Name == nil {
					return nil, refuseOptIR(arm.Token, "variant %s has no payload to bind", variant.name)
				}
				value := optIRValue{shape: variant.payload, leaves: scrutinee.leaves[offsets[index] : offsets[index]+variant.payload.count()]}
				planned.bind = bindPattern(payload.Name.Value, value)
			default:
				return nil, refuseOptIR(arm.Token, "nested pattern %T is outside the OptIR profile", pattern.Payload)
			}
			arms = append(arms, planned)
		default:
			return nil, refuseOptIR(arm.Token, "pattern %T over %s is outside the OptIR profile", arm.Pattern, shape.describe())
		}
	}
	if len(covered) != len(shape.variants) || len(arms) == 0 {
		return nil, refuseOptIR(match.Token, "match over %s is not exhaustive", shape.describe())
	}
	return arms, nil
}

func (lowerer *optIRLowerer) planIntegerArms(match *ast.MatchExpression, scrutinee optir.Value) ([]optIRArm, error) {
	var arms []optIRArm
	seen := map[string]bool{}
	for _, arm := range match.Arms {
		if arm == nil || arm.Body == nil {
			return nil, refuseOptIR(match.Token, "match has an empty arm")
		}
		switch pattern := arm.Pattern.(type) {
		case *ast.WildcardPattern:
			return append(arms, optIRArm{body: arm.Body}), nil
		case *ast.BindingPattern:
			if pattern.Name == nil {
				return nil, refuseOptIR(arm.Token, "binding pattern has no name")
			}
			return append(arms, optIRArm{body: arm.Body, bind: bindPattern(pattern.Name.Value, scalarOptIRValue(scrutinee))}), nil
		case *ast.LiteralPattern:
			spelling, ok := integerPatternSpelling(pattern.Value, scrutinee.Type)
			if !ok {
				return nil, refuseOptIR(arm.Token, "literal pattern does not fit %s", scrutinee.Type)
			}
			if seen[spelling] {
				continue // an earlier arm already takes this value
			}
			seen[spelling] = true
			planned := optIRArm{body: arm.Body}
			planned.test = func(l *optIRLowerer, region *optir.Region) optir.Value {
				want := l.emitPlain(region, optir.OpConstInt, scrutinee.Type, "pattern", arm.Token, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: spelling}})
				return l.emitPlain(region, optir.OpEqual, optir.TypeBool, "match.value", arm.Token, []optir.ValueID{scrutinee.ID, want.ID}, nil, nil)
			}
			arms = append(arms, planned)
		default:
			return nil, refuseOptIR(arm.Token, "pattern %T over %s is outside the OptIR profile", arm.Pattern, scrutinee.Type)
		}
	}
	return nil, refuseOptIR(match.Token, "integer match without a default arm is outside the OptIR profile")
}

// integerPatternSpelling is the canonical constant of an integer literal
// pattern in the scrutinee's type, or false when it does not fit.
func integerPatternSpelling(expression ast.Expression, typ optir.Type) (string, bool) {
	width, isInteger := optIRIntegerType(typ)
	if !isInteger || width > 64 {
		return "", false
	}
	negative := false
	if prefix, isPrefix := expression.(*ast.PrefixExpression); isPrefix && prefix.Operator == "-" {
		negative, expression = true, prefix.Right
	}
	literal, isLiteral := expression.(*ast.IntegerLiteral)
	if !isLiteral {
		return "", false
	}
	signed := strings.HasPrefix(string(typ), "i")
	if literal.Wide {
		if negative || signed || width != 64 {
			return "", false
		}
		return strconv.FormatUint(literal.Magnitude(), 10), true
	}
	value := literal.Value
	if negative {
		value = -value
	}
	if signed {
		if width < 64 && (value < -(int64(1)<<(width-1)) || value >= int64(1)<<(width-1)) {
			return "", false
		}
		return strconv.FormatInt(value, 10), true
	}
	if value < 0 || (width < 64 && uint64(value) >= uint64(1)<<width) {
		return "", false
	}
	return strconv.FormatInt(value, 10), true
}

// emitTagGuards asserts that every sum tag reaching the function from outside
// names a declared variant, as the Wasm emitter guards Bool and narrow
// integer arguments: a host cannot inject a value no Oak program constructs.
// Tags of variants that are not active are checked as well.
func (lowerer *optIRLowerer) emitTagGuards(region *optir.Region, name string, shape *optIRShape, tok token.Token) {
	var guard func(prefix string, s *optIRShape)
	guard = func(prefix string, s *optIRShape) {
		switch {
		case s.object != nil:
			key := name + prefix + "#address"
			value := optIRValue{s, []optir.Value{lowerer.env[key]}}
			// memory.copy checks the complete source and destination ranges.
			lowerer.env[key] = lowerer.snapshotObject(region, tok, value).leaves[0]
		case s.element != nil:
			base, length := lowerer.env[name+prefix+"#base"], lowerer.env[name+prefix+"#length"]
			lowerer.linearOp(region, optir.OpViewCheck, "()", tok, []optir.ValueID{base.ID, length.ID}, s.element.size)
		case s.byteView:
			base := lowerer.env[name+prefix+"#base"]
			length := lowerer.env[name+prefix+"#length"]
			lowerer.emitPlain(region, optir.OpViewCheck, "()", "view.guard", tok, []optir.ValueID{base.ID, length.ID}, []optir.Effect{optir.EffectTrap}, nil)
		case s.leaf != "":
		case s.sum:
			tag := lowerer.env[name+prefix+"#tag"]
			limit := lowerer.emitPlain(region, optir.OpConstInt, "u32", "tag.limit", tok, nil, nil, []optir.Attribute{{Name: optir.AttributeValue, Value: strconv.Itoa(len(s.variants))}})
			valid := lowerer.emitPlain(region, optir.OpLess, optir.TypeBool, "tag.valid", tok, []optir.ValueID{tag.ID, limit.ID}, nil, nil)
			lowerer.emitPlain(region, optir.OpAssert, optir.Type("()"), "tag.guard", tok, []optir.ValueID{valid.ID}, []optir.Effect{optir.EffectTrap}, nil)
			for _, variant := range s.variants {
				if variant.payload != nil {
					guard(prefix+"#"+variant.name, variant.payload)
				}
			}
		default:
			for _, field := range s.fields {
				guard(prefix+"#"+field.name, field.shape)
			}
		}
	}
	guard("", shape)
}

// declaredAggregateShape resolves the declared type of a zero-initialized
// local with an owned fixed array, record or non-generic sum type.
func (lowerer *optIRLowerer) declaredAggregateShape(declaration *ast.VariableDeclaration) (*optIRShape, bool, error) {
	if typ, ok := lowerer.tc.Env().CheckedDeclarationType(declaration).(*typechecker.ArrayType); ok {
		shape, err := lowerer.shapeOf(typ, declaration.Token)
		return shape, true, err
	}
	name, named := declaration.Type.(*ast.Identifier)
	if !named {
		return nil, false, nil
	}
	if order, fields, isRecord := lowerer.tc.RecordFields(name.Value); isRecord {
		shape, err := lowerer.shapeOf(&typechecker.RecordType{Name: name.Value, Order: order, Fields: fields}, declaration.Token)
		return shape, true, err
	}
	if _, _, _, isSum := lowerer.tc.ADTVariantsOf(&typechecker.ADTType{Name: name.Value}); isSum {
		shape, err := lowerer.shapeOf(&typechecker.ADTType{Name: name.Value}, declaration.Token)
		return shape, true, err
	}
	return nil, false, nil
}

// lowerAggregateStatement handles declarations, assignments and field
// assignments of flattened values. handled=false leaves scalar statements to
// the established lowering.
func (lowerer *optIRLowerer) lowerAggregateStatement(statement ast.Statement, region *optir.Region) (bool, error) {
	if lowerer.profile.linearStorage {
		if handled, err := lowerer.linearStatement(statement, region); handled {
			return true, err
		}
	}
	switch current := statement.(type) {
	case *ast.VariableDeclaration:
		if current.Name == nil {
			return false, nil
		}
		if current.Value == nil {
			shape, aggregate, err := lowerer.declaredAggregateShape(current)
			if !aggregate || err != nil {
				return aggregate, err
			}
			lowerer.bindAggregate(current.Name.Value, optIRValue{shape: shape, leaves: lowerer.zeroLeaves(shape, region, current.Token)})
			return true, nil
		}
		if _, _, aggregate := lowerer.checkedAggregateType(current.Value); !aggregate {
			return false, nil
		}
		value, err := lowerer.lowerValue(current.Value, region)
		if err != nil {
			return true, err
		}
		lowerer.bindAggregate(current.Name.Value, value)
		return true, nil
	case *ast.AssignmentStatement:
		if current.Name == nil {
			return false, nil
		}
		if _, _, aggregate := lowerer.checkedAggregateType(current.Value); !aggregate {
			return false, nil
		}
		value, err := lowerer.lowerValue(current.Value, region)
		if err != nil {
			return true, err
		}
		if _, err := lowerer.aggregateBinding(current.Name.Value, value.shape, current.Token); err != nil {
			return true, err
		}
		lowerer.bindAggregate(current.Name.Value, value)
		return true, nil
	case *ast.IndexAssignmentStatement:
		if current.Target == nil {
			return false, nil
		}
		return true, lowerer.storeLocalMember(current, region)
	}
	return false, nil
}

// Walk a local lvalue from its root in source evaluation order. Loops use
// the same root to carry all leaves that an indexed store may modify.
func optIRStorePath(expression ast.Expression) (*ast.Identifier, []*ast.IndexExpression) {
	var steps []*ast.IndexExpression
	for {
		switch current := expression.(type) {
		case *ast.Identifier:
			slices.Reverse(steps)
			return current, steps
		case *ast.IndexExpression:
			steps = append(steps, current)
			expression = current.Left
		default:
			return nil, nil
		}
	}
}

type optIRStoreStep struct {
	offset int          // first leaf of a statically named member
	width  int          // leaves per selected member
	index  *optir.Value // dynamic array index, evaluated once
	count  int          // array length for a dynamic index
	token  token.Token
}

func (lowerer *optIRLowerer) storeLocalMember(stmt *ast.IndexAssignmentStatement, region *optir.Region) error {
	root, path := optIRStorePath(stmt.Target)
	if root == nil {
		return refuseOptIR(stmt.Token, "assignment target must be a local field or owned fixed array")
	}
	typ, tok, aggregate := lowerer.checkedAggregateType(root)
	if !aggregate {
		return refuseOptIR(stmt.Token, "assignment target must be a flattened local aggregate")
	}
	rootShape, err := lowerer.shapeOf(typ, tok)
	if err != nil {
		return err
	}
	var steps []optIRStoreStep
	shape := rootShape
	for i, part := range path {
		name, named := optIRMemberName(part)
		step := optIRStoreStep{token: part.Token}
		var member *optIRShape
		if named {
			for _, field := range shape.fields {
				if field.name == name {
					member = field.shape
					break
				}
				step.offset += field.shape.count()
			}
		}
		if member == nil {
			baseType, _, _ := lowerer.checkedAggregateType(part.Left)
			array, ok := baseType.(*typechecker.ArrayType)
			if part.Dot || !ok || array.IsSpan || array.IsSlice || len(shape.fields) == 0 {
				return refuseOptIR(part.Token, "store requires a flattened field or owned fixed array")
			}
			index, err := lowerer.arrayIndex(part, region, uint64(len(shape.fields)))
			if err != nil {
				return err
			}
			step.index, step.count = &index, len(shape.fields)
			member = shape.fields[0].shape
			if i+1 < len(path) {
				lowerer.guardArrayIndex(region, index, step.count, part.Token)
			}
		}
		step.width = member.count()
		steps = append(steps, step)
		shape = member
	}
	value, err := lowerer.lowerValueAs(stmt.Value, shape, region)
	if err != nil {
		return err
	}
	// Oak evaluates the stored value before checking the final element.
	last := steps[len(steps)-1]
	if last.index != nil {
		lowerer.guardArrayIndex(region, *last.index, last.count, last.token)
	}
	base, err := lowerer.aggregateBinding(root.Value, rootShape, root.Token)
	if err != nil {
		return err
	}
	lowerer.replaceLocalLeaves(base.leaves, steps, value.leaves, region)
	lowerer.bindAggregate(root.Value, base)
	return nil
}

// Only branches that change a leaf yield a replacement for it. Each
// candidate member is disjoint, and the bounds check selected exactly one.
func (lowerer *optIRLowerer) replaceLocalLeaves(leaves []optir.Value, steps []optIRStoreStep, value []optir.Value, region *optir.Region) {
	if len(steps) == 0 {
		copy(leaves, value)
		return
	}
	step := steps[0]
	if step.index == nil {
		lowerer.replaceLocalLeaves(leaves[step.offset:step.offset+step.width], steps[1:], value, region)
		return
	}
	for i := 0; i < step.count; i++ {
		current := leaves[i*step.width : (i+1)*step.width]
		next := slices.Clone(current)
		branch := &optir.If{}
		lowerer.replaceLocalLeaves(next, steps[1:], value, &branch.Then)
		for j, old := range current {
			if old.ID == next[j].ID {
				continue
			}
			branch.Then.Yield = append(branch.Then.Yield, next[j].ID)
			branch.Else.Yield = append(branch.Else.Yield, old.ID)
			current[j] = lowerer.ids.value(old.Type, "index.store", optIRSource(step.token))
			branch.Results = append(branch.Results, current[j])
		}
		if len(branch.Results) != 0 {
			branch.Condition = lowerer.compareArrayIndex(region, *step.index, i, optir.OpEqual, step.token).ID
			region.Nodes = append(region.Nodes, optir.Node{If: branch})
		}
	}
}
