package asm

import (
	"fmt"
	"math"
	"sort"
	"strconv"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// The syntax table: a theorem and the functions it calls, serialized for
// the lowering written in Oak (prove/solver/lower.oak), which turns it
// into the decider's terms the way asm/verify.go does. The subset:
// fixed-width integer and Bool scalars, records of them, and fixed arrays,
// as parameters, locals, arguments, and results; integer and Bool
// literals; the prefix operators ! ^ -; the infix arithmetic, bitwise,
// shift, comparison, and Boolean operators, with / and % by an unsigned
// constant power of two; the primitive constructors and the trunc/bits
// conversions; the scalar instruction functions; conditionals in value and
// statement position; typed locals and assignments, field and element
// stores at constant indexes; field and element reads, an element at a
// data-dependent index included; record and array literals; counted while
// loops; calls to program functions, inlined. Everything else — sum
// types, spans, floats, refinements, asserts, recursion — keeps the
// theorem with the Go lowering.
//
// Words: a 16-word header (functions, nodes, list words, largest symbol
// count, theorem function, leaves, types, type leaves, fields, leaf
// indices), the function table (8 words each: parameter start, parameter
// count, result type, body node, symbol count), the parameter table (4
// words each: type, leaf-index start, leaf count), the type table (8
// words each: kind, leaf count, leaf start, field start, field count,
// element type, length), the type leaves (width, signedness), the record
// fields (type, leaf offset), the leaf indices of the theorem's parameter
// leaves in the decider's name order, the nodes (8 words each: kind, a, b,
// c, d, value low, value high, type), and the lists (node ids).
// Parameter rows are packed in function-table order. Each function starts at
// the sum of preceding arities, including when its own arity is zero.

const (
	synIntLit      = 0  // vlo, vhi
	synBoolLit     = 1  // a = 1 or 0
	synSym         = 2  // a = symbol
	synPrefix      = 3  // a = op (0 !, 1 ^, 2 -), b = operand
	synInfix       = 4  // a = op, b = left, c = right
	synCond        = 5  // a = condition, b = then, c = else (value position)
	synCall        = 6  // a = function, b = list start, c = argument count
	synConv        = 7  // a = target width, b = target signedness, c = operand
	synBlock       = 8  // a = list start, b = statement count
	synVarDecl     = 9  // a = symbol, b = type, d = initializer (NONE: the zero)
	synAssign      = 10 // a = symbol, b = value
	synWhile       = 11 // a = condition, b = body block
	synInstr       = 12 // a = operator code, b = member width, c = operand
	synCondStmt    = 13 // a = condition, b = then block, c = else block
	synField       = 14 // a = base, b = field index
	synIndex       = 15 // a = base, b = index node
	synRecordLit   = 16 // a = type, b = list start, c = field count (declaration order)
	synArrayLit    = 17 // a = type, b = list start, c = element count
	synAssignPlace = 18 // a = place (a field/index chain on a symbol), b = value
	synFloatLit    = 19 // a = the f32 bits, vlo/vhi = the f64 bits (the context's width picks)
	synFloatCall   = 20 // a = intrinsic code, b = list start, c = argument count
	synVariantLit  = 21 // a = type, b = variant index, c = payload node (NONE for none)
	synMatch       = 22 // a = scrutinee, b = arms list start, c = arm count (value position)
	synMatchStmt   = 23 // a = scrutinee, b = arms list start, c = arm count (arms are blocks)
	synAssert      = 27 // a = the condition (a statement): reaching it false is a trap
	// A conversion through a floating-point operation term
	// (asm/floats_lowering.go floatConversion): a = target width, b =
	// target signedness, c = operand, d = 1 when the target is a float and
	// 2 for a float truncated to an integer (`trunc`, which traps out of
	// range).
	synFloatConv = 28
	// synQuant is a bounded quantifier over one binder (docs/spec/10-syntax.md
	// section 3e; a quantifier with several binders nests, the first
	// binder outermost): a = the binder's symbol, b = the body, c = 1 for
	// forall and 0 for exists, d = the binder's leaf, vlo = the leaf's
	// width, vhi = the binder's scalar type; the node's type is Bool.
	synQuant = 29
	// synArith is a saturating or trapping operation of the checked
	// arithmetic family (docs/spec/20-types.md section 11.1a; asm/verify.go
	// lowerArithmetic): a = width, b = signedness, c = left, d = right,
	// vlo = the kind (0 add, 1 sub, 2 mul), vhi = 1 for the trapping form.
	synArith = 30
	// synSatConv is the saturating conversion between integers of one
	// signedness, the target narrower (asm/verify.go saturatingConversion):
	// a = target width, b = signedness, c = operand.
	synSatConv = 31
	synView    = 24 // a = the array symbol; the node's type is the view (element, length)
	synLen     = 25 // a = operand (an array or a view of known length); u32
	synBuiltin = 26 // a = builtin code (0 is_valid_utf8), b = operand (a view of u8); Bool

	// An arm in the lists: pattern kind, variant index or literal node,
	// binding symbol (NONE for none), body node.
	synArmWords   = 4
	synPatVariant = 0
	synPatLiteral = 1
	synPatWild    = 2
	synPatBinding = 3
)

// The float intrinsics the lowering knows: the bit operations, and the
// operation terms sqrt, fma, min_num, and max_num (asm/floats_lowering.go),
// and the rounding intrinsics, which only the lowering written in Oak
// applies (prove/solver/lower.oak FI_FLOOR through FI_ROUND_EVEN);
// synFloatArity is each code's argument count.
var synFloatIntrinsics = map[string]uint32{
	"abs": 0, "copysign": 1, "is_nan": 2, "is_finite": 3, "is_infinite": 4, "is_normal": 5, "total_order": 6, "min": 7, "max": 8,
	"sqrt": 9, "fma": 10, "min_num": 11, "max_num": 12,
	"floor": 13, "ceil": 14, "trunc": 15, "round": 16, "round_even": 17,
}

var synFloatArity = map[uint32]int{0: 1, 1: 2, 2: 1, 3: 1, 4: 1, 5: 1, 6: 2, 7: 2, 8: 2, 9: 1, 10: 3, 11: 2, 12: 2, 13: 1, 14: 1, 15: 1, 16: 1, 17: 1}

const (
	synKindScalar = 0
	synKindRecord = 1
	synKindArray  = 2
	synKindSum    = 3
	// A view of elements: no leaves of its own (it aliases an array's),
	// the element type, and the length when known (NONE otherwise).
	synKindView = 4
)

// synVariantRef is a sum type's variant: its tag value, payload type (-1
// for none), and the payload's leaf offset in the value.
type synVariantRef struct {
	name   string
	tag    int
	typ    int
	offset int
}

var synInfixOps = map[string]uint32{
	"+": 0, "-": 1, "*": 2, "&": 3, "|": 4, "^": 5, "<<": 6, ">>": 7, "/": 8, "%": 9,
	"==": 10, "!=": 11, "<": 12, "<=": 13, ">": 14, ">=": 15, "&&": 16, "||": 17,
}

var synInstrOps = map[string]uint32{"rev": 10, "rev16": 11, "rev32": 12, "rbit": 13, "clz": 14, "cnt": 15, "cls": 16}

type synLeaf struct {
	width  int
	signed bool
	name   string // the leaf's path suffix, for the decider's parameter names
}

type synFieldRef struct {
	typ    int
	offset int // in leaves
	name   string
}

type synType struct {
	kind     int
	width    int
	signed   bool
	float    bool
	leaves   []synLeaf
	fields   []synFieldRef
	variants []synVariantRef
	elem     int
	length   int
	key      string
}

type synFunction struct {
	sig      *ast.FunctionStatement
	index    int
	symbols  map[string]int
	symTypes []int
	params   []int // parameter types
	ret      int
	body     uint32
}

type syntaxWriter struct {
	lo        *oakLowering
	functions map[string]*ast.FunctionStatement
	order     []*synFunction
	byName    map[string]*synFunction
	types     []*synType
	typeIndex map[string]int
	nodes     []uint32
	lists     []uint32
	maxSyms   int
	leafIdx   []uint32 // the theorem parameters' leaf indices, per parameter in order
	leafSpans [][2]int // per theorem parameter: start and count in leafIdx
	leaves    int
	leafNames []string // the theorem's leaves in the decider's name order
	// quantifiers counts the binders serialized so far: binder k of the
	// theorem is the leaf `name@qk`, appended after the parameters' leaves
	// (asm/verify.go lowerQuantifier names the Go decider's the same way).
	quantifiers int
	// literalConstants are the constants a name may read (constant).
	literalConstants map[string]bool
}

// ExportSyntax serializes the theorem and its callees for the Oak
// lowering, or says which construct keeps it with the Go lowering.
func ExportSyntax(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, decls Declarations) ([]uint32, []string, string, bool) {
	if sig == nil || sig.Name == nil || sig.Body == nil {
		return nil, nil, "no body", false
	}
	lo := newLowering(sig)
	lo.functions = functions
	lo.records, lo.adts = decls.Records, decls.ADTs
	lo.checkedTypes = decls.CheckedTypes
	lo.constants = decls.Constants
	w := &syntaxWriter{lo: lo, functions: functions, literalConstants: decls.LiteralConstants, byName: map[string]*synFunction{}, typeIndex: map[string]int{}}
	theorem, reason, ok := w.function(sig, true)
	if !ok {
		return nil, nil, reason, false
	}
	var funcs, params, types, typeLeaves, fields, variants []uint32
	for _, f := range w.order {
		funcs = append(funcs, uint32(len(params)/4), uint32(len(f.params)), uint32(f.ret), f.body, uint32(len(f.symTypes)), 0, 0, 0)
		for i, t := range f.params {
			start, count := problemNone, uint32(0)
			if f == theorem {
				start, count = uint32(w.leafSpans[i][0]), uint32(w.leafSpans[i][1])
			}
			params = append(params, uint32(t), start, count, 0)
		}
	}
	for _, t := range w.types {
		isFloat := uint32(0)
		if t.float {
			isFloat = 1
		}
		fieldStart, fieldCount := uint32(len(fields)/2), uint32(len(t.fields))
		if t.kind == synKindSum {
			// A sum type's field words index the variants table instead.
			fieldStart, fieldCount = uint32(len(variants)/3), uint32(len(t.variants))
		}
		types = append(types, uint32(t.kind), uint32(len(t.leaves)), uint32(len(typeLeaves)/2), fieldStart, fieldCount, uint32(t.elem), uint32(t.length), isFloat)
		for _, leaf := range t.leaves {
			s := uint32(0)
			if leaf.signed {
				s = 1
			}
			typeLeaves = append(typeLeaves, uint32(leaf.width), s)
		}
		for _, field := range t.fields {
			fields = append(fields, uint32(field.typ), uint32(field.offset))
		}
		for _, v := range t.variants {
			payload := problemNone
			if v.typ >= 0 {
				payload = uint32(v.typ)
			}
			variants = append(variants, uint32(v.tag), payload, uint32(v.offset))
		}
	}
	header := []uint32{uint32(len(w.order)), uint32(len(w.nodes) / 8), uint32(len(w.lists)), uint32(w.maxSyms), uint32(theorem.index), uint32(w.leaves), uint32(len(w.types)), uint32(len(typeLeaves) / 2), uint32(len(fields) / 2), uint32(len(w.leafIdx)), uint32(len(variants) / 3), 0, 0, 0, 0, 0}
	words := make([]uint32, 0, len(header)+len(funcs)+len(params)+len(types)+len(typeLeaves)+len(fields)+len(variants)+len(w.leafIdx)+len(w.nodes)+len(w.lists))
	words = append(words, header...)
	words = append(words, funcs...)
	words = append(words, params...)
	words = append(words, types...)
	words = append(words, typeLeaves...)
	words = append(words, fields...)
	words = append(words, variants...)
	words = append(words, w.leafIdx...)
	words = append(words, w.nodes...)
	words = append(words, w.lists...)
	return words, w.leafNames, "", true
}

// typeID interns a type of the subset: scalars by width and signedness,
// arrays by element and length, records by name (their fields interned
// in declaration order).
func (w *syntaxWriter) typeID(typ *oakType) (int, string, bool) {
	var key string
	switch typ.kind {
	case oakScalar:
		key = fmt.Sprintf("s%d:%v:%v", typ.width, typ.signed, typ.float)
	case oakArray:
		elem, reason, ok := w.typeID(typ.elem)
		if !ok {
			return 0, reason, false
		}
		key = fmt.Sprintf("a%d:%d", elem, typ.length)
	case oakRecord:
		key = "r:" + typ.name
	case oakADT:
		key = "u:" + typ.name
	default:
		return 0, fmt.Sprintf("the type %s", typ.name), false
	}
	if id, seen := w.typeIndex[key]; seen {
		return id, "", true
	}
	t := &synType{key: key}
	id := len(w.types)
	w.types = append(w.types, t)
	w.typeIndex[key] = id
	switch typ.kind {
	case oakScalar:
		t.kind, t.width, t.signed, t.float = synKindScalar, typ.width, typ.signed, typ.float
		t.leaves = []synLeaf{{width: typ.width, signed: typ.signed}}
	case oakArray:
		elem, _, _ := w.typeID(typ.elem)
		t.kind, t.elem, t.length = synKindArray, elem, int(typ.length)
		for k := 0; k < t.length; k++ {
			for _, leaf := range w.types[elem].leaves {
				t.leaves = append(t.leaves, synLeaf{width: leaf.width, signed: leaf.signed, name: fmt.Sprintf("[%d]%s", k, leaf.name)})
			}
		}
	case oakRecord:
		t.kind = synKindRecord
		for _, f := range typ.fields {
			ft, reason, ok := w.typeID(f.typ)
			if !ok {
				return 0, reason, false
			}
			t.fields = append(t.fields, synFieldRef{typ: ft, offset: len(t.leaves), name: f.name})
			for _, leaf := range w.types[ft].leaves {
				t.leaves = append(t.leaves, synLeaf{width: leaf.width, signed: leaf.signed, name: "." + f.name + leaf.name})
			}
		}
	case oakADT:
		// The tag (32 bits, as the decider carries it) then every
		// variant's payload, in variant order.
		t.kind = synKindSum
		t.leaves = append(t.leaves, synLeaf{width: 32, name: ".tag"})
		for _, v := range typ.variants {
			ref := synVariantRef{name: v.name, tag: int(v.tag), typ: -1, offset: len(t.leaves)}
			if v.payload != nil {
				pt, reason, ok := w.typeID(v.payload)
				if !ok {
					return 0, reason, false
				}
				ref.typ = pt
				for _, leaf := range w.types[pt].leaves {
					t.leaves = append(t.leaves, synLeaf{width: leaf.width, signed: leaf.signed, name: "." + v.name + leaf.name})
				}
			}
			t.variants = append(t.variants, ref)
		}
	}
	return id, "", true
}

// variantIndex finds a variant of a sum type by name.
func (w *syntaxWriter) variantIndex(typ int, name string) (int, bool) {
	for i, v := range w.types[typ].variants {
		if v.name == name {
			return i, true
		}
	}
	return 0, false
}

// viewTypeID interns a view of elements (length -1 when not known).
func (w *syntaxWriter) viewTypeID(elem, length int) int {
	key := fmt.Sprintf("v%d:%d", elem, length)
	if id, seen := w.typeIndex[key]; seen {
		return id
	}
	id := len(w.types)
	w.types = append(w.types, &synType{key: key, kind: synKindView, elem: elem, length: length})
	w.typeIndex[key] = id
	return id
}

// typeOfExpr resolves a type expression of the subset.
func (w *syntaxWriter) typeOfExpr(expr ast.Expression) (int, string, bool) {
	// `[]T`: a view of T (the parser's IndexExpression with an empty index).
	if slice, isIndex := expr.(*ast.IndexExpression); isIndex && !slice.Dot {
		if marker, isIdent := slice.Index.(*ast.Identifier); isIdent && marker.Value == "" {
			elem, reason, ok := w.typeOfExpr(slice.Left)
			if !ok {
				return 0, reason, false
			}
			return w.viewTypeID(elem, -1), "", true
		}
	}
	typ, ok := w.lo.oakTypeOf(expr)
	if !ok {
		return 0, fmt.Sprintf("the type %s", typeText(expr)), false
	}
	switch typeText(expr) {
	case "f32", "f64":
		// A float is its IEEE bit pattern: a scalar with the float flag.
		typ = &oakType{kind: oakScalar, width: typ.width, float: true}
	case "f16", "bf16", "f8":
		return 0, "a narrow float type", false
	}
	return w.typeID(typ)
}

func (w *syntaxWriter) scalarType(width int, signed bool) int {
	id, _, _ := w.typeID(&oakType{kind: oakScalar, width: width, signed: signed})
	return id
}

// isFloatNode reports a node of a float type (a float literal has none of
// its own but is a float).
func (w *syntaxWriter) isFloatNode(id uint32) bool {
	if w.nodes[id*8] == synFloatLit {
		return true
	}
	t := w.nodeType(id)
	return t >= 0 && w.types[t].float
}

func (w *syntaxWriter) function(sig *ast.FunctionStatement, theorem bool) (*synFunction, string, bool) {
	name := sig.Name.Value
	if f, seen := w.byName[name]; seen {
		if f.body == problemNone {
			return nil, fmt.Sprintf("a recursive call to %s", name), false
		}
		return f, "", true
	}
	if sig.Receiver != nil || len(sig.TypeParams) != 0 || sig.Body == nil || sig.ExternSymbol != "" {
		return nil, fmt.Sprintf("a call to %s (a method, generic, foreign, or definition-less function)", name), false
	}
	f := &synFunction{sig: sig, index: len(w.order), symbols: map[string]int{}, body: problemNone}
	w.order = append(w.order, f)
	w.byName[name] = f
	if theorem {
		f.ret = w.scalarType(1, false)
	} else {
		ret, reason, ok := w.typeOfExpr(sig.ReturnType)
		if !ok {
			return nil, fmt.Sprintf("a call to %s returning %s", name, reason), false
		}
		f.ret = ret
	}
	type leafName struct {
		name  string
		param int
		leaf  int
	}
	var leafNames []leafName
	for i, param := range sig.Parameters {
		if param.Variadic {
			return nil, fmt.Sprintf("parameter %s is variadic", param.Name.Value), false
		}
		t, reason, ok := w.typeOfExpr(param.Type)
		if !ok {
			return nil, fmt.Sprintf("parameter %s: %s", param.Name.Value, reason), false
		}
		f.symbols[param.Name.Value] = len(f.params)
		f.symTypes = append(f.symTypes, t)
		f.params = append(f.params, t)
		if theorem {
			for k, leaf := range w.types[t].leaves {
				leafNames = append(leafNames, leafName{name: param.Name.Value + leaf.name, param: i, leaf: k})
			}
		}
	}
	if theorem {
		// The leaves are the decider's parameters in name order (its
		// interleaved variable order sorts the parameter names).
		sort.Slice(leafNames, func(a, b int) bool { return leafNames[a].name < leafNames[b].name })
		position := map[[2]int]int{}
		for idx, ln := range leafNames {
			position[[2]int{ln.param, ln.leaf}] = idx
			w.leafNames = append(w.leafNames, ln.name)
		}
		for i, t := range f.params {
			start := len(w.leafIdx)
			for k := range w.types[t].leaves {
				w.leafIdx = append(w.leafIdx, uint32(position[[2]int{i, k}]))
			}
			w.leafSpans = append(w.leafSpans, [2]int{start, len(w.types[t].leaves)})
		}
		w.leaves = len(leafNames)
	}
	body, reason, ok := w.expr(f, sig.Body)
	if !ok {
		if theorem {
			return nil, reason, false
		}
		return nil, fmt.Sprintf("a call to %s whose body contains %s", name, reason), false
	}
	f.body = body
	if len(f.symTypes) > w.maxSyms {
		w.maxSyms = len(f.symTypes)
	}
	return f, "", true
}

// constantTypes are the declared types a serialized constant may have: the
// Go command's constant scalar types (compiler constantScalarTypes) less
// the floats, which the serializer written in Oak reads alike
// (syntax.oak raw_constant).
var constantTypes = map[string]bool{"u8": true, "u16": true, "u32": true, "u64": true, "i8": true, "i16": true, "i32": true, "i64": true, "byte": true, "Bool": true}

// constant serializes a name that is no parameter or local as the
// program's constant of that name, when its initializer is a literal
// (Declarations.LiteralConstants): its value at the declared type, the
// nodes `T(v)` writes, a negative value as its two's-complement pattern at
// the width; a Bool as its literal. The serializer written in Oak reads
// the same constants alike (syntax.oak sr_constant).
func (w *syntaxWriter) constant(name string) (uint32, bool) {
	c, isConstant := w.lo.constants[name]
	if !isConstant || !w.literalConstants[name] || !constantTypes[c.Type] {
		return 0, false
	}
	width, signed, _ := contractBits(&ast.Identifier{Value: c.Type})
	if width == 1 {
		return w.node(synBoolLit, uint32(c.Value&1), 0, 0, 0, 0, 0, w.scalarType(1, false)), true
	}
	v := c.Value & mask(width)
	literal := w.node(synIntLit, 0, 0, 0, 0, uint32(v), uint32(v>>32), -1)
	signedWord := uint32(0)
	if signed {
		signedWord = 1
	}
	return w.node(synConv, uint32(width), signedWord, literal, 0, 0, 0, w.scalarType(width, signed)), true
}

func (w *syntaxWriter) node(kind, a, b, c, d, vlo, vhi uint32, typ int) uint32 {
	id := uint32(len(w.nodes) / 8)
	t := problemNone
	if typ >= 0 {
		t = uint32(typ)
	}
	w.nodes = append(w.nodes, kind, a, b, c, d, vlo, vhi, t)
	return id
}

func (w *syntaxWriter) nodeType(id uint32) int {
	t := w.nodes[id*8+7]
	if t == problemNone {
		return -1
	}
	return int(t)
}

func (w *syntaxWriter) list(ids []uint32) uint32 {
	start := uint32(len(w.lists))
	w.lists = append(w.lists, ids...)
	return start
}

// expr serializes an expression, failing closed outside the subset. The
// node carries its static type when the subset determines one (a bare
// literal takes the context's).
func (w *syntaxWriter) expr(f *synFunction, e ast.Expression) (uint32, string, bool) {
	id, reason, ok := w.exprNode(f, e)
	if ok && w.lo != nil && w.lo.checkedTypes != nil {
		// A checked block or match has its result type even when its first
		// arm is a context-typed literal or binds a different local.
		switch e.(type) {
		case *ast.BlockExpression, *ast.MatchExpression:
			if typ, known := w.lo.checkedScalar(e); known {
				t, _, _ := w.typeID(&typ)
				w.nodes[id*8+7] = uint32(t)
			}
		}
	}
	return id, reason, ok
}

func (w *syntaxWriter) exprNode(f *synFunction, e ast.Expression) (uint32, string, bool) {
	switch e := e.(type) {
	case *ast.IntegerLiteral:
		v := uint64(e.Value)
		return w.node(synIntLit, 0, 0, 0, 0, uint32(v), uint32(v>>32), -1), "", true
	case *ast.Boolean:
		bit := uint32(0)
		if e.Value {
			bit = 1
		}
		return w.node(synBoolLit, bit, 0, 0, 0, 0, 0, w.scalarType(1, false)), "", true
	case *ast.FloatLiteral:
		value64, ok := typechecker.FloatLiteralValue(e.Text, "f64")
		if !ok {
			return 0, fmt.Sprintf("floating-point literal %q does not fit f64", e.Text), false
		}
		// The context selects one of these independently rounded patterns.
		// Valid f64 text can overflow f32: retain infinity in that unused
		// slot instead of refusing a valid f64 literal. Syntax is checked
		// above, so the only possible ParseFloat error here is ErrRange.
		value32, _ := strconv.ParseFloat(e.Text, 32)
		f64 := math.Float64bits(value64)
		return w.node(synFloatLit, math.Float32bits(float32(value32)), 0, 0, 0, uint32(f64), uint32(f64>>32), -1), "", true
	case *ast.Identifier:
		sym, known := f.symbols[e.Value]
		if !known {
			if node, isConstant := w.constant(e.Value); isConstant {
				return node, "", true
			}
			return 0, fmt.Sprintf("identifier %s (not a parameter or local)", e.Value), false
		}
		return w.node(synSym, uint32(sym), 0, 0, 0, 0, 0, f.symTypes[sym]), "", true
	case *ast.PrefixExpression:
		op := map[string]uint32{"!": 0, "^": 1, "-": 2}
		code, known := op[e.Operator]
		if !known {
			return 0, fmt.Sprintf("prefix operator %s", e.Operator), false
		}
		operand, reason, ok := w.expr(f, e.Right)
		if !ok {
			return 0, reason, false
		}
		typ := w.nodeType(operand)
		if code == 0 {
			typ = w.scalarType(1, false)
		}
		return w.node(synPrefix, code, operand, 0, 0, 0, 0, typ), "", true
	case *ast.InfixExpression:
		code, known := synInfixOps[e.Operator]
		if !known {
			return 0, fmt.Sprintf("operator %s", e.Operator), false
		}
		left, reason, ok := w.expr(f, e.Left)
		if !ok {
			return 0, reason, false
		}
		right, reason, ok := w.expr(f, e.Right)
		if !ok {
			return 0, reason, false
		}
		typ, rt := w.nodeType(left), w.nodeType(right)
		if typ < 0 || (rt >= 0 && code != 6 && code != 7 && w.types[typ].kind == synKindScalar &&
			w.types[rt].kind == synKindScalar && w.types[rt].width > w.types[typ].width) {
			typ = rt
		}
		if (w.isFloatNode(left) || w.isFloatNode(right)) && code < 10 && code != 0 && code != 1 && code != 2 && code != 8 {
			// Float arithmetic (+ - * /) is an operation term; the rest of
			// the integer operators have no float reading.
			return 0, fmt.Sprintf("floating-point %s (not a bit operation)", e.Operator), false
		}
		if code >= 10 {
			typ = w.scalarType(1, false)
		}
		return w.node(synInfix, code, left, right, 0, 0, 0, typ), "", true
	case *ast.BlockExpression:
		return w.block(f, e.Block, true)
	case *ast.QuantifierExpression:
		return w.quantifier(f, e)
	case *ast.VariantExpression:
		if e.TypeName == nil {
			return 0, "a variant without its type name", false
		}
		t, reason, ok := w.typeOfExpr(e.TypeName)
		if !ok {
			return 0, reason, false
		}
		if w.types[t].kind != synKindSum {
			return 0, fmt.Sprintf("a variant of %s (not a sum type)", e.TypeName.Value), false
		}
		vi, known := w.variantIndex(t, e.Variant.Value)
		if !known {
			return 0, fmt.Sprintf("the variant %s of %s", e.Variant.Value, e.TypeName.Value), false
		}
		v := w.types[t].variants[vi]
		if (e.Payload == nil) != (v.typ < 0) {
			return 0, fmt.Sprintf("the variant %s.%s with the wrong payload shape", e.TypeName.Value, e.Variant.Value), false
		}
		payload := problemNone
		if e.Payload != nil {
			id, reason, ok := w.expr(f, e.Payload)
			if !ok {
				return 0, reason, false
			}
			payload = id
		}
		return w.node(synVariantLit, uint32(t), uint32(vi), payload, 0, 0, 0, t), "", true
	case *ast.MatchExpression:
		whenTrue, whenFalse, isBool := boolConditional(e)
		if !isBool {
			return w.match(f, e, true)
		}
		cond, reason, ok := w.expr(f, e.Scrutinee)
		if !ok {
			return 0, reason, false
		}
		then, reason, ok := w.expr(f, whenTrue)
		if !ok {
			return 0, reason, false
		}
		otherwise, reason, ok := w.expr(f, whenFalse)
		if !ok {
			return 0, reason, false
		}
		typ := w.nodeType(then)
		if typ < 0 {
			typ = w.nodeType(otherwise)
		}
		return w.node(synCond, cond, then, otherwise, 0, 0, 0, typ), "", true
	case *ast.IndexExpression:
		base, reason, ok := w.expr(f, e.Left)
		if !ok {
			return 0, reason, false
		}
		bt := w.nodeType(base)
		if bt < 0 {
			return 0, fmt.Sprintf("an access on %s, whose type is not known", e.Left.String()), false
		}
		if e.Dot {
			name, isName := e.Index.(*ast.Identifier)
			if !isName || w.types[bt].kind != synKindRecord {
				return 0, fmt.Sprintf("the field access %s", e.String()), false
			}
			for k, field := range w.types[bt].fields {
				if field.name == name.Value {
					return w.node(synField, base, uint32(k), 0, 0, 0, 0, field.typ), "", true
				}
			}
			return 0, fmt.Sprintf("the field %s", name.Value), false
		}
		if w.types[bt].kind != synKindArray && w.types[bt].kind != synKindView {
			return 0, fmt.Sprintf("an index into %s (not an array or a view)", e.Left.String()), false
		}
		index, reason, ok := w.expr(f, e.Index)
		if !ok {
			return 0, reason, false
		}
		return w.node(synIndex, base, index, 0, 0, 0, 0, w.types[bt].elem), "", true
	case *ast.RecordLiteral:
		if e.TypeName == nil {
			return 0, "a record literal without a type name", false
		}
		t, reason, ok := w.typeOfExpr(e.TypeName)
		if !ok {
			return 0, reason, false
		}
		var values []uint32
		for _, field := range w.types[t].fields {
			value, given := e.Fields[field.name]
			if !given {
				return 0, fmt.Sprintf("a %s literal without the field %s", e.TypeName.Value, field.name), false
			}
			id, reason, ok := w.expr(f, value)
			if !ok {
				return 0, reason, false
			}
			values = append(values, id)
		}
		return w.node(synRecordLit, uint32(t), w.list(values), uint32(len(values)), 0, 0, 0, t), "", true
	case *ast.ArrayLiteral:
		if e.Type == nil {
			return 0, "an array literal without a type", false
		}
		t, reason, ok := w.typeOfExpr(e.Type)
		if !ok {
			return 0, reason, false
		}
		if w.types[t].kind != synKindArray || len(e.Elements) != w.types[t].length {
			return 0, "an array literal of the wrong shape", false
		}
		var values []uint32
		for _, element := range e.Elements {
			id, reason, ok := w.expr(f, element)
			if !ok {
				return 0, reason, false
			}
			values = append(values, id)
		}
		return w.node(synArrayLit, uint32(t), w.list(values), uint32(len(values)), 0, 0, 0, t), "", true
	case *ast.InvocationExpression:
		if member, width, isInstruction := instructionFunction(e); isInstruction {
			code, known := synInstrOps[member]
			if !known || len(e.Arguments) != 1 {
				return 0, fmt.Sprintf("the instruction function %s", member), false
			}
			operand, reason, ok := w.expr(f, e.Arguments[0])
			if !ok {
				return 0, reason, false
			}
			return w.node(synInstr, code, uint32(width), operand, 0, 0, 0, w.scalarType(width, false)), "", true
		}
		ident, isIdent := e.Function.(*ast.Identifier)
		if !isIdent {
			return 0, "a call through a value", false
		}
		if callee, known := w.functions[ident.Value]; known {
			cf, reason, ok := w.function(callee, false)
			if !ok {
				return 0, reason, false
			}
			if len(e.Arguments) != len(cf.params) {
				return 0, fmt.Sprintf("a call to %s with %d arguments", ident.Value, len(e.Arguments)), false
			}
			var args []uint32
			for _, arg := range e.Arguments {
				id, reason, ok := w.expr(f, arg)
				if !ok {
					return 0, reason, false
				}
				args = append(args, id)
			}
			return w.node(synCall, uint32(cf.index), w.list(args), uint32(len(args)), 0, 0, 0, cf.ret), "", true
		}
		if ident.Value == "view" {
			// view(&local): an alias of an array symbol's leaves.
			var name *ast.Identifier
			if len(e.Arguments) == 1 {
				if prefix, isPrefix := e.Arguments[0].(*ast.PrefixExpression); isPrefix && prefix.Operator == "&" {
					name, _ = prefix.Right.(*ast.Identifier)
				}
			}
			if name == nil {
				return 0, "a view of something other than a local array", false
			}
			sym, known := f.symbols[name.Value]
			if !known || w.types[f.symTypes[sym]].kind != synKindArray {
				return 0, fmt.Sprintf("a view of %s, which is not a local array", name.Value), false
			}
			at := w.types[f.symTypes[sym]]
			return w.node(synView, uint32(sym), 0, 0, 0, 0, 0, w.viewTypeID(at.elem, at.length)), "", true
		}
		if ident.Value == "len" {
			if len(e.Arguments) != 1 {
				return 0, "len with more than one argument", false
			}
			operand, reason, ok := w.expr(f, e.Arguments[0])
			if !ok {
				return 0, reason, false
			}
			t := w.nodeType(operand)
			if t < 0 || (w.types[t].kind != synKindArray && w.types[t].kind != synKindView) {
				return 0, "len of something other than an array or a view", false
			}
			return w.node(synLen, operand, 0, 0, 0, 0, 0, w.scalarType(32, false)), "", true
		}
		if ident.Value == "is_valid_utf8" {
			if len(e.Arguments) != 1 {
				return 0, "is_valid_utf8 with more than one argument", false
			}
			operand, reason, ok := w.expr(f, e.Arguments[0])
			if !ok {
				return 0, reason, false
			}
			t := w.nodeType(operand)
			if t < 0 || w.types[t].kind != synKindView {
				return 0, "is_valid_utf8 of something other than a view", false
			}
			elem := w.types[w.types[t].elem]
			if elem.kind != synKindScalar || elem.width != 8 || elem.signed || elem.float {
				return 0, "is_valid_utf8 of a view that is not of u8", false
			}
			return w.node(synBuiltin, 0, operand, 0, 0, 0, 0, w.scalarType(1, false)), "", true
		}
		if code, isFloatIntrinsic := synFloatIntrinsics[ident.Value]; isFloatIntrinsic && typechecker.FloatIntrinsicName(ident.Value) {
			var args []uint32
			floatType := -1
			for _, arg := range e.Arguments {
				id, reason, ok := w.expr(f, arg)
				if !ok {
					return 0, reason, false
				}
				args = append(args, id)
				if t := w.nodeType(id); floatType < 0 && t >= 0 && w.types[t].float {
					floatType = t
				}
			}
			if len(args) != synFloatArity[code] {
				return 0, fmt.Sprintf("the float intrinsic %s with %d arguments", ident.Value, len(args)), false
			}
			typ := floatType
			if typ < 0 {
				// With no typed argument the call is an f64, as the checker
				// types it (docs/spec/20-types.md section 11.3.2).
				typ, _, _ = w.typeID(&oakType{kind: oakScalar, width: 64, float: true})
			}
			if code >= 2 && code <= 6 {
				typ = w.scalarType(1, false)
			}
			return w.node(synFloatCall, code, w.list(args), uint32(len(args)), 0, 0, 0, typ), "", true
		}
		if typechecker.FloatIntrinsicName(ident.Value) {
			return 0, fmt.Sprintf("the float intrinsic %s (not a bit operation)", ident.Value), false
		}
		if prim, op, kind, isArithmetic := typechecker.ArithmeticParts(ident.Value); isArithmetic && op != "checked" && len(e.Arguments) == 2 {
			// Both operands at the named type, then the result's type, as
			// prove/solver/syntax.oak serializes them.
			width, signed, _ := contractBits(&ast.Identifier{Value: prim})
			if kind == "mul" && 2*width > 64 {
				return 0, fmt.Sprintf("%s: whether a %d-bit product overflows (its high half is not modeled at the bit level)", ident.Value, width), false
			}
			operands := [2]uint32{}
			for i, arg := range e.Arguments {
				id, reason, ok := w.expr(f, arg)
				if !ok {
					return 0, reason, false
				}
				operands[i] = id
			}
			signedWord, trapping := uint32(0), uint32(0)
			if signed {
				signedWord = 1
			}
			if op == "trapping" {
				trapping = 1
			}
			code := map[string]uint32{"add": 0, "sub": 1, "mul": 2}[kind]
			return w.node(synArith, uint32(width), signedWord, operands[0], operands[1], code, trapping, w.scalarType(width, signed)), "", true
		}
		if len(e.Arguments) != 1 {
			return 0, fmt.Sprintf("call to %s", ident.Value), false
		}
		// The conversions, as the Go lowering reads them (asm/verify.go):
		// an integer constructor and the trunc and bits rows between
		// integers are contract changes; f32(x), f64(x), an integer
		// constructor over a float, and the trunc, round, and saturating
		// rows with a float source or target are operation terms
		// (floatConversion); a bits row stays a bit move either way.
		target := ""
		floatConv := false
		truncTrap := false    // a float truncated to an integer: it traps out of range
		saturating := false   // an integer clamped to a narrower type of its signedness
		namedSource := ""     // the integer source a conversion's name gives
		floatSourceName := "" // the float source a conversion's name gives
		switch ident.Value {
		case "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64":
			target = ident.Value
		case "f32", "f64":
			target = ident.Value
			floatConv = true
		default:
			if t, op, src, isConv := typechecker.ConversionParts(ident.Value); isConv && !typechecker.IsStorageFloatName(t) && !typechecker.IsStorageFloatName(src) {
				// A conversion of a storage float format (f16, bf16,
				// f8e4m3, f8e5m2) is not of the subset: its `bits` row is
				// not an integer move (asm/verify.go).
				floatSource := src == "f32" || src == "f64"
				floatTarget := t == "f32" || t == "f64"
				switch {
				case op == "bits":
					target = t
				case (floatSource || floatTarget) && (op == "trunc" || op == "round" || op == "saturating"):
					target = t
					floatConv = true
					truncTrap = op == "trunc" && floatSource && !floatTarget
					if !floatSource {
						namedSource = src
					} else {
						floatSourceName = src
					}
				case op == "saturating" && !floatSource && !floatTarget:
					target = t
					saturating = true
					namedSource = src
				case op == "trunc":
					target = t
				}
			}
		}
		if target == "" {
			return 0, fmt.Sprintf("call to %s", ident.Value), false
		}
		width, signed, _ := contractBits(&ast.Identifier{Value: target})
		w.namedSourceType(ident.Value)
		operand, reason, ok := w.expr(f, e.Arguments[0])
		if !ok {
			return 0, reason, false
		}
		if !floatConv && target[0] != 'f' && ident.Value == target && w.isFloatNode(operand) {
			// The integer constructor over a float is the conversion toward zero.
			floatConv = true
		}
		signedWord := uint32(0)
		if signed {
			signedWord = 1
		}
		resultType := w.scalarType(width, signed)
		floatTargetWord := uint32(0)
		if target == "f32" || target == "f64" {
			// A float result: the pattern, typed float.
			resultType, _, _ = w.typeID(&oakType{kind: oakScalar, width: width, float: true})
			floatTargetWord = 1
		}
		if floatConv {
			if truncTrap {
				floatTargetWord = 2 // d = 2: the trapping trunc row (lower.oak step_float_conv)
			}
			// An integer literal a named conversion turns into a float is of
			// the named source type (f64_round_i8(5)), as the checker types
			// it; alone it has no width (lower.oak step_float_conv, reason
			// 47). It is that type's conversion of the literal.
			if namedSource != "" && integerLiteralOperand(e.Arguments[0]) {
				if sw, ss, known := contractBits(&ast.Identifier{Value: namedSource}); known {
					ssWord := uint32(0)
					if ss {
						ssWord = 1
					}
					operand = w.node(synConv, uint32(sw), ssWord, operand, 0, 0, 0, w.scalarType(sw, ss))
				}
			}
			// So is a float literal a named row converts from a float, at
			// the row's source format: f32_round_f64(1.0000000596046448)
			// rounds the literal's f64 pattern, and i16_saturating_f64 of a
			// literal converts an f64. It is the source format's conversion
			// of the literal, whose type namedSourceType allocated.
			if floatSourceName != "" && floatLiteralOperand(e.Arguments[0]) {
				if sw, _, known := contractBits(&ast.Identifier{Value: floatSourceName}); known {
					st, _, _ := w.typeID(&oakType{kind: oakScalar, width: sw, float: true})
					operand = w.node(synFloatConv, uint32(sw), 0, operand, 1, 0, 0, st)
				}
			}
			return w.node(synFloatConv, uint32(width), signedWord, operand, floatTargetWord, 0, 0, resultType), "", true
		}
		if saturating {
			// An integer literal it clamps is of the named source type
			// (i8_saturating_i64(300)), as the checker types it; alone it
			// has no width, and lower.oak step_saturating_conv takes the
			// clamp at the operand's (reason 58). It is that type's
			// conversion of the literal, as syntax.oak writes it.
			if integerLiteralOperand(e.Arguments[0]) {
				if sw, ss, known := contractBits(&ast.Identifier{Value: namedSource}); known {
					ssWord := uint32(0)
					if ss {
						ssWord = 1
					}
					operand = w.node(synConv, uint32(sw), ssWord, operand, 0, 0, 0, w.scalarType(sw, ss))
				}
			}
			return w.node(synSatConv, uint32(width), signedWord, operand, 0, 0, 0, resultType), "", true
		}
		return w.node(synConv, uint32(width), signedWord, operand, 0, 0, 0, resultType), "", true
	}
	return 0, fmt.Sprintf("%T", e), false
}

// block serializes a block: statements, the last an expression (the
// result) in value position; in statement position (a loop body, a
// conditional's arm) every statement is a statement, a conditional among
// them a statement conditional.
// quantifier serializes `forall (x: T, …) { body }` / `exists (…) { body }`
// (docs/spec/10-syntax.md section 3e) as nested synQuant nodes, the
// first binder outermost. Every binder is a scalar of at most 16 bits
// that shadows no symbol, bound as a fresh symbol and a fresh leaf of the
// theorem (the serializer written in Oak, prove/solver/syntax.oak, lays
// the same out); a quantifier inside a callee stays with the Go decider.
func (w *syntaxWriter) quantifier(f *synFunction, e *ast.QuantifierExpression) (uint32, string, bool) {
	if e.Body == nil || e.Body.Block == nil {
		return 0, "a quantifier without a body", false
	}
	if f.index != 0 {
		return 0, "a quantifier inside a callee", false
	}
	type binder struct {
		sym, leaf uint32
		width     int
		typ       int
	}
	var binders []binder
	for _, b := range e.Binders {
		if b == nil || b.Name == nil {
			return 0, "a quantifier binder without a name", false
		}
		t, reason, ok := w.typeOfExpr(b.Type)
		if !ok {
			return 0, fmt.Sprintf("quantifier binder %s: %s", b.Name.Value, reason), false
		}
		typ := w.types[t]
		if typ.kind != synKindScalar || typ.float || len(typ.leaves) != 1 || typ.leaves[0].width > 16 {
			return 0, fmt.Sprintf("quantifier binder %s over %s (the bit level takes Bool and the 8- and 16-bit integers)", b.Name.Value, typeText(b.Type)), false
		}
		if _, shadows := f.symbols[b.Name.Value]; shadows {
			return 0, fmt.Sprintf("quantifier binder %s shadows a name in scope", b.Name.Value), false
		}
		sym := len(f.symTypes)
		f.symbols[b.Name.Value] = sym
		f.symTypes = append(f.symTypes, t)
		w.quantifiers++
		w.leafNames = append(w.leafNames, fmt.Sprintf("%s@q%d", b.Name.Value, w.quantifiers))
		binders = append(binders, binder{sym: uint32(sym), leaf: uint32(w.leaves), width: typ.leaves[0].width, typ: t})
		w.leaves++
	}
	body, reason, ok := w.block(f, e.Body.Block, true)
	if !ok {
		return 0, reason, false
	}
	universal := uint32(0)
	if e.Universal {
		universal = 1
	}
	boolType := w.scalarType(1, false)
	node := body
	for i := len(binders) - 1; i >= 0; i-- {
		node = w.node(synQuant, binders[i].sym, node, universal, binders[i].leaf, uint32(binders[i].width), uint32(binders[i].typ), boolType)
	}
	return node, "", true
}

func (w *syntaxWriter) block(f *synFunction, block *ast.BlockStatement, value bool) (uint32, string, bool) {
	if block == nil {
		return w.node(synBlock, 0, 0, 0, 0, 0, 0, -1), "", true
	}
	var ids []uint32
	resultType := -1
	for i, stmt := range block.Statements {
		last := i == len(block.Statements)-1
		switch s := stmt.(type) {
		case *ast.ExpressionStatement:
			if call, isCall := s.Expression.(*ast.InvocationExpression); isCall && len(call.Arguments) == 1 {
				// assert(c): a trap obligation, not a value.
				if ident, isIdent := call.Function.(*ast.Identifier); isIdent && ident.Value == "assert" {
					if _, shadowed := w.functions["assert"]; !shadowed {
						cond, reason, ok := w.expr(f, call.Arguments[0])
						if !ok {
							return 0, reason, false
						}
						ids = append(ids, w.node(synAssert, cond, 0, 0, 0, 0, 0, -1))
						continue
					}
				}
			}
			if match, isMatch := s.Expression.(*ast.MatchExpression); isMatch && (!last || !value) {
				var id uint32
				var reason string
				var ok bool
				if _, _, isBool := boolConditional(match); isBool {
					id, reason, ok = w.condStmt(f, match)
				} else {
					id, reason, ok = w.match(f, match, false)
				}
				if !ok {
					return 0, reason, false
				}
				ids = append(ids, id)
				continue
			}
			if !last || !value {
				return 0, "an expression statement before the end of a block", false
			}
			id, reason, ok := w.expr(f, s.Expression)
			if !ok {
				return 0, reason, false
			}
			ids = append(ids, id)
			resultType = w.nodeType(id)
		case *ast.VariableDeclaration:
			if s.Type == nil {
				return 0, "a local without a type", false
			}
			t, reason, ok := w.typeOfExpr(s.Type)
			if !ok {
				return 0, fmt.Sprintf("a local of %s", reason), false
			}
			init := problemNone
			if s.Value == nil {
				// The Go lowering zero-fills a value-less array only.
				if w.types[t].kind != synKindArray {
					return 0, fmt.Sprintf("the local %s without an initializer", s.Name.Value), false
				}
			} else {
				id, reason, ok := w.expr(f, s.Value)
				if !ok {
					return 0, reason, false
				}
				init = id
			}
			sym, seen := f.symbols[s.Name.Value]
			if !seen {
				sym = len(f.symTypes)
				f.symbols[s.Name.Value] = sym
				f.symTypes = append(f.symTypes, t)
			}
			ids = append(ids, w.node(synVarDecl, uint32(sym), uint32(t), 0, init, 0, 0, -1))
		case *ast.AssignmentStatement:
			sym, known := f.symbols[s.Name.Value]
			if !known {
				return 0, fmt.Sprintf("an assignment to %s (not a local)", s.Name.Value), false
			}
			value, reason, ok := w.expr(f, s.Value)
			if !ok {
				return 0, reason, false
			}
			ids = append(ids, w.node(synAssign, uint32(sym), value, 0, 0, 0, 0, -1))
		case *ast.IndexAssignmentStatement:
			place, reason, ok := w.expr(f, s.Target)
			if !ok {
				return 0, reason, false
			}
			value, reason, ok := w.expr(f, s.Value)
			if !ok {
				return 0, reason, false
			}
			ids = append(ids, w.node(synAssignPlace, place, value, 0, 0, 0, 0, -1))
		case *ast.WhileStatement:
			cond, reason, ok := w.expr(f, s.Condition)
			if !ok {
				return 0, reason, false
			}
			body, reason, ok := w.block(f, s.Body, false)
			if !ok {
				return 0, reason, false
			}
			ids = append(ids, w.node(synWhile, cond, body, 0, 0, 0, 0, -1))
		default:
			return 0, fmt.Sprintf("%T", stmt), false
		}
	}
	return w.node(synBlock, w.list(ids), uint32(len(ids)), 0, 0, 0, 0, resultType), "", true
}

// match serializes a match over a sum type or a scalar: the arms with
// their patterns (a variant with an optional payload binding or wildcard,
// a literal, a wildcard, a binding of the whole value) and bodies, in
// value position expressions, in statement position blocks.
func (w *syntaxWriter) match(f *synFunction, e *ast.MatchExpression, value bool) (uint32, string, bool) {
	// The symbols bound before the match, counted before the scrutinee as
	// the serializer written in Oak counts them (prove/solver/syntax.oak
	// sr_push_match): an arm's binder spelled like one of them shadows it in
	// the arm alone (sr_bind_arm). It takes a fresh symbol, and the name is
	// the outer symbol's again after the arm; sharing the outer symbol, a
	// binder overwrote the local or parameter it shadows.
	outer := len(f.symTypes)
	scrutinee, reason, ok := w.expr(f, e.Scrutinee)
	if !ok {
		return 0, reason, false
	}
	st := w.nodeType(scrutinee)
	if st < 0 {
		return 0, "a match scrutinee whose type is not known", false
	}
	isSum := w.types[st].kind == synKindSum
	var arms []uint32
	resultType := -1
	shadowedName, shadowed := "", -1
	bind := func(name *ast.Identifier, typ int) uint32 {
		if name == nil || name.Value == "_" {
			return problemNone
		}
		sym, seen := f.symbols[name.Value]
		switch {
		case seen && sym < outer:
			fresh := len(f.symTypes)
			f.symTypes = append(f.symTypes, typ)
			f.symbols[name.Value] = fresh
			shadowedName, shadowed = name.Value, sym
			return uint32(fresh)
		case !seen:
			sym = len(f.symTypes)
			f.symbols[name.Value] = sym
			f.symTypes = append(f.symTypes, typ)
		default:
			f.symTypes[sym] = typ
		}
		return uint32(sym)
	}
	for _, arm := range e.Arms {
		kind, operand, binding := uint32(synPatWild), problemNone, problemNone
		switch pattern := arm.Pattern.(type) {
		case *ast.VariantPattern:
			if !isSum {
				return 0, "a variant pattern over a scalar", false
			}
			vi, known := w.variantIndex(st, pattern.Variant.Value)
			if !known {
				return 0, fmt.Sprintf("the variant %s in a pattern", pattern.Variant.Value), false
			}
			kind, operand = synPatVariant, uint32(vi)
			v := w.types[st].variants[vi]
			switch payload := pattern.Payload.(type) {
			case nil:
			case *ast.WildcardPattern:
			case *ast.BindingPattern:
				if payload.Name != nil && payload.Name.Value != "_" {
					if v.typ < 0 {
						return 0, "a binding on a bare variant", false
					}
					binding = bind(payload.Name, v.typ)
				}
			default:
				return 0, fmt.Sprintf("the payload pattern %s", pattern.Payload.String()), false
			}
		case *ast.LiteralPattern:
			if isSum {
				return 0, "a literal pattern over a sum type", false
			}
			id, reason, ok := w.expr(f, pattern.Value)
			if !ok {
				return 0, reason, false
			}
			kind, operand = synPatLiteral, id
		case *ast.WildcardPattern:
		case *ast.BindingPattern:
			if pattern.Name != nil && pattern.Name.Value != "_" {
				if !isSum {
					return 0, "a binding pattern over a scalar", false
				}
				kind, binding = synPatBinding, bind(pattern.Name, st)
			}
		default:
			return 0, fmt.Sprintf("the pattern %s", arm.Pattern.String()), false
		}
		var body uint32
		if value {
			body, reason, ok = w.expr(f, arm.Body)
		} else {
			block, isBlock := arm.Body.(*ast.BlockExpression)
			if !isBlock {
				return 0, "a match arm in statement position that is not a block", false
			}
			body, reason, ok = w.block(f, block.Block, false)
		}
		if shadowed >= 0 {
			f.symbols[shadowedName] = shadowed
			shadowedName, shadowed = "", -1
		}
		if !ok {
			return 0, reason, false
		}
		if value && resultType < 0 {
			resultType = w.nodeType(body)
		}
		arms = append(arms, kind, operand, binding, body)
	}
	if len(arms) == 0 {
		return 0, "a match without arms", false
	}
	kind := uint32(synMatch)
	if !value {
		kind = synMatchStmt
		resultType = -1
	}
	return w.node(kind, scrutinee, w.list(arms), uint32(len(arms)/synArmWords), 0, 0, 0, resultType), "", true
}

// condStmt serializes `c ? { ... } | { ... }` in statement position: the
// arms are blocks of statements.
func (w *syntaxWriter) condStmt(f *synFunction, match *ast.MatchExpression) (uint32, string, bool) {
	whenTrue, whenFalse, isBool := boolConditional(match)
	if !isBool {
		return 0, "a match statement that is not a Bool conditional", false
	}
	cond, reason, ok := w.expr(f, match.Scrutinee)
	if !ok {
		return 0, reason, false
	}
	arm := func(e ast.Expression) (uint32, string, bool) {
		block, isBlock := e.(*ast.BlockExpression)
		if !isBlock {
			return 0, "a conditional arm in statement position that is not a block", false
		}
		return w.block(f, block.Block, false)
	}
	then, reason, ok := arm(whenTrue)
	if !ok {
		return 0, reason, false
	}
	otherwise, reason, ok := arm(whenFalse)
	if !ok {
		return 0, reason, false
	}
	return w.node(synCondStmt, cond, then, otherwise, 0, 0, 0, -1), "", true
}

// namedSourceType allocates the source type of a named conversion row,
// `{T}_{row}_{S}`, before the operand is serialized. The checker checks
// the argument against S (docs/spec/20-types.md section 11.3.4), and the
// serializer written in Oak hands S to the operand as its context there,
// allocating it first (prove/solver/syntax.oak named_source_type), so a
// conditional under `u16_trunc_u32(-(b ? a | a))` is at u32 in both
// tables, as the checker types it here. A constructor has no source.
func (w *syntaxWriter) namedSourceType(name string) {
	_, _, source, isConv := typechecker.ConversionParts(name)
	if !isConv {
		return
	}
	width, signed, known := contractBits(&ast.Identifier{Value: source})
	if !known || width <= 1 {
		return
	}
	if source == "f32" || source == "f64" {
		w.typeID(&oakType{kind: oakScalar, width: width, float: true})
		return
	}
	w.scalarType(width, signed)
}

// floatLiteralOperand reports a float literal, or one negated.
func floatLiteralOperand(e ast.Expression) bool {
	if prefix, isPrefix := e.(*ast.PrefixExpression); isPrefix && prefix.Operator == "-" {
		e = prefix.Right
	}
	_, isLiteral := e.(*ast.FloatLiteral)
	return isLiteral
}

// integerLiteralOperand reports an integer literal, or one negated.
func integerLiteralOperand(e ast.Expression) bool {
	if prefix, isPrefix := e.(*ast.PrefixExpression); isPrefix && prefix.Operator == "-" {
		e = prefix.Right
	}
	_, isLiteral := e.(*ast.IntegerLiteral)
	return isLiteral
}
