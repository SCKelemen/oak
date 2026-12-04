package prove

import (
	"fmt"
	"math/big"
	"math/bits"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// u128Val is an unsigned 128-bit bit-pattern (Hi*2^64 + Lo), masked to the
// carrier width w in [1, 128] on every operation.
type u128Val struct {
	Hi uint64
	Lo uint64
}

func u128FromUint64(v uint64) u128Val { return u128Val{Lo: v} }

func u128Mask(w int) u128Val {
	switch {
	case w <= 0:
		return u128Val{}
	case w < 64:
		return u128Val{Lo: (uint64(1) << uint(w)) - 1}
	case w == 64:
		return u128Val{Lo: ^uint64(0)}
	case w < 128:
		return u128Val{Hi: (uint64(1) << uint(w-64)) - 1, Lo: ^uint64(0)}
	default:
		return u128Val{Hi: ^uint64(0), Lo: ^uint64(0)}
	}
}

func u128SignBit(w int) u128Val {
	if w <= 0 {
		return u128Val{}
	}
	if w <= 64 {
		return u128Val{Lo: uint64(1) << uint(w-1)}
	}
	return u128Val{Hi: uint64(1) << uint(w-65)}
}

func (v u128Val) mask(w int) u128Val {
	m := u128Mask(w)
	return u128Val{Hi: v.Hi & m.Hi, Lo: v.Lo & m.Lo}
}

func (v u128Val) isZero() bool       { return v.Hi == 0 && v.Lo == 0 }
func (v u128Val) isOne() bool        { return v.Hi == 0 && v.Lo == 1 }
func (v u128Val) eq(o u128Val) bool  { return v.Hi == o.Hi && v.Lo == o.Lo }
func (v u128Val) lt(o u128Val) bool  { return v.Hi < o.Hi || (v.Hi == o.Hi && v.Lo < o.Lo) }
func (v u128Val) ule(o u128Val) bool { return !o.lt(v) }

func (v u128Val) bit(i int) uint64 {
	if i < 0 || i >= 128 {
		return 0
	}
	if i < 64 {
		return (v.Lo >> uint(i)) & 1
	}
	return (v.Hi >> uint(i-64)) & 1
}

func (v u128Val) bitLen() int {
	if v.Hi != 0 {
		return 64 + bits.Len64(v.Hi)
	}
	return bits.Len64(v.Lo)
}

func (v u128Val) pow2Log(w int) (uint, bool) {
	v = v.mask(w)
	if v.Hi == 0 {
		if v.Lo != 0 && v.Lo&(v.Lo-1) == 0 {
			return uint(bits.TrailingZeros64(v.Lo)), true
		}
		return 0, false
	}
	if v.Lo == 0 && v.Hi&(v.Hi-1) == 0 {
		return uint(64 + bits.TrailingZeros64(v.Hi)), true
	}
	return 0, false
}

func (v u128Val) add(o u128Val, w int) u128Val {
	lo, carry := bits.Add64(v.Lo, o.Lo, 0)
	hi, _ := bits.Add64(v.Hi, o.Hi, carry)
	return u128Val{Hi: hi, Lo: lo}.mask(w)
}

func (v u128Val) sub(o u128Val, w int) u128Val {
	lo, borrow := bits.Sub64(v.Lo, o.Lo, 0)
	hi, _ := bits.Sub64(v.Hi, o.Hi, borrow)
	return u128Val{Hi: hi, Lo: lo}.mask(w)
}

func (v u128Val) neg(w int) u128Val { return u128Val{}.sub(v, w) }

func (v u128Val) mul(o u128Val, w int) u128Val {
	hi, lo := bits.Mul64(v.Lo, o.Lo)
	hi += v.Hi*o.Lo + v.Lo*o.Hi
	return u128Val{Hi: hi, Lo: lo}.mask(w)
}

func (v u128Val) not(w int) u128Val { return u128Val{Hi: ^v.Hi, Lo: ^v.Lo}.mask(w) }
func (v u128Val) and(o u128Val, w int) u128Val {
	return u128Val{Hi: v.Hi & o.Hi, Lo: v.Lo & o.Lo}.mask(w)
}
func (v u128Val) or(o u128Val, w int) u128Val {
	return u128Val{Hi: v.Hi | o.Hi, Lo: v.Lo | o.Lo}.mask(w)
}
func (v u128Val) xor(o u128Val, w int) u128Val {
	return u128Val{Hi: v.Hi ^ o.Hi, Lo: v.Lo ^ o.Lo}.mask(w)
}

func (v u128Val) shl(shift uint, w int) u128Val {
	if int(shift) >= w {
		return u128Val{}
	}
	if shift == 0 {
		return v.mask(w)
	}
	if shift < 64 {
		return u128Val{Hi: (v.Hi << shift) | (v.Lo >> (64 - shift)), Lo: v.Lo << shift}.mask(w)
	}
	return u128Val{Hi: v.Lo << (shift - 64), Lo: 0}.mask(w)
}

func (v u128Val) lshr(shift uint, w int) u128Val {
	v = v.mask(w)
	if int(shift) >= w {
		return u128Val{}
	}
	if shift == 0 {
		return v
	}
	if shift < 64 {
		return u128Val{Hi: v.Hi >> shift, Lo: (v.Lo >> shift) | (v.Hi << (64 - shift))}
	}
	return u128Val{Hi: 0, Lo: v.Hi >> (shift - 64)}
}

func (v u128Val) ashr(shift uint, w int) u128Val {
	v = v.mask(w)
	if w <= 0 || w > 64 {
		return v.lshr(shift, w)
	}
	s := v.signedInt64(w)
	if int(shift) >= w {
		if s < 0 {
			return u128Mask(w)
		}
		return u128Val{}
	}
	return u128Val{Lo: uint64(s >> shift)}.mask(w)
}

func (v u128Val) zext(fromW, toW int) u128Val {
	return v.mask(fromW).mask(toW)
}

func (v u128Val) sext(fromW, toW int) u128Val {
	v = v.mask(fromW)
	if toW <= fromW {
		return v.mask(toW)
	}
	if v.bit(fromW-1) == 0 {
		return v.mask(toW)
	}
	// Set bits [fromW, toW-1].
	fill := u128Mask(toW).xor(u128Mask(fromW), toW)
	return v.or(fill, toW)
}

func (v u128Val) signedInt64(w int) int64 {
	if w <= 0 || w >= 64 {
		return int64(v.Lo)
	}
	shift := uint(64 - w)
	return (int64(v.Lo) << shift) >> shift
}

func (v u128Val) slt(o u128Val, w int) bool {
	if w <= 64 {
		return v.signedInt64(w) < o.signedInt64(w)
	}
	sb := u128SignBit(w)
	return v.xor(sb, w).lt(o.xor(sb, w))
}

func (v u128Val) bigInt() *big.Int {
	if v.Hi == 0 {
		return new(big.Int).SetUint64(v.Lo)
	}
	out := new(big.Int).SetUint64(v.Hi)
	out.Lsh(out, 64)
	return out.Or(out, new(big.Int).SetUint64(v.Lo))
}

func u128FromBig(b *big.Int, w int) u128Val {
	if b == nil || b.Sign() == 0 {
		return u128Val{}
	}
	m := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
	n := new(big.Int).And(b, m)
	lo := n.Uint64()
	hi := new(big.Int).Rsh(n, 64).Uint64()
	return u128Val{Hi: hi, Lo: lo}.mask(w)
}

func (v u128Val) udiv(o u128Val, w int) (u128Val, bool) {
	v, o = v.mask(w), o.mask(w)
	if o.isZero() {
		return u128Val{}, false
	}
	if v.Hi == 0 && o.Hi == 0 {
		return u128Val{Lo: v.Lo / o.Lo}, true
	}
	q := new(big.Int).Quo(v.bigInt(), o.bigInt())
	return u128FromBig(q, w), true
}

func (v u128Val) urem(o u128Val, w int) (u128Val, bool) {
	v, o = v.mask(w), o.mask(w)
	if o.isZero() {
		return u128Val{}, false
	}
	if v.Hi == 0 && o.Hi == 0 {
		return u128Val{Lo: v.Lo % o.Lo}, true
	}
	r := new(big.Int).Rem(v.bigInt(), o.bigInt())
	return u128FromBig(r, w), true
}

func (v u128Val) sdiv(o u128Val, w int) (u128Val, bool) {
	if w <= 0 || w > 64 {
		return v.udiv(o, w)
	}
	a, b := v.signedInt64(w), o.signedInt64(w)
	if b == 0 {
		return u128Val{}, false
	}
	if b == -1 {
		// Oak defines MIN / -1 as MIN (two's-complement wrapping, never UB).
		return u128Val{Lo: uint64(-a)}.mask(w), true
	}
	return u128Val{Lo: uint64(a / b)}.mask(w), true
}

func (v u128Val) srem(o u128Val, w int) (u128Val, bool) {
	if w <= 0 || w > 64 {
		return v.urem(o, w)
	}
	a, b := v.signedInt64(w), o.signedInt64(w)
	if b == 0 {
		return u128Val{}, false
	}
	if b == -1 {
		return u128Val{}, true
	}
	return u128Val{Lo: uint64(a % b)}.mask(w), true
}

func (v u128Val) format(w int, signed bool) string {
	v = v.mask(w)
	if w > 64 {
		return v.bigInt().String()
	}
	if signed {
		return asm.FormatLeaf(v.Lo, asm.LeafFormat{Width: w, Signed: true})
	}
	return strconv.FormatUint(v.Lo, 10)
}

// --- 128-bit term IR ------------------------------------------------------

type u128TermKind uint8

const (
	uTermConst u128TermKind = iota
	uTermParam
	uTermUnary
	uTermBinary
	uTermCmp
	uTermIte
)

type u128Term struct {
	kind  u128TermKind
	op    string
	name  string
	val   u128Val
	width int
	cond  *u128Term
	left  *u128Term
	right *u128Term
}

func uConst(v u128Val, w int) *u128Term {
	return &u128Term{kind: uTermConst, val: v.mask(w), width: w}
}

func uConstU64(v uint64, w int) *u128Term {
	return uConst(u128Val{Lo: v}, w)
}

func uBoolConst(b bool) *u128Term {
	if b {
		return uConstU64(1, 1)
	}
	return uConstU64(0, 1)
}

func uParam(name string, w int) *u128Term {
	return &u128Term{kind: uTermParam, name: name, width: w}
}

func uNot(a *u128Term) *u128Term {
	if a.kind == uTermConst {
		return uConst(a.val.not(a.width), a.width)
	}
	if a.kind == uTermUnary && a.op == "not" {
		return a.left
	}
	return &u128Term{kind: uTermUnary, op: "not", left: a, width: a.width}
}

func uNeg(a *u128Term) *u128Term {
	if a.kind == uTermConst {
		return uConst(a.val.neg(a.width), a.width)
	}
	if a.kind == uTermUnary && a.op == "neg" {
		return a.left
	}
	return &u128Term{kind: uTermUnary, op: "neg", left: a, width: a.width}
}

func uZext(a *u128Term, w int) *u128Term {
	if a.width == w {
		return a
	}
	if a.width > w {
		return uTrunc(a, w)
	}
	if a.kind == uTermConst {
		return uConst(a.val.zext(a.width, w), w)
	}
	if a.kind == uTermUnary && a.op == "zext" {
		return &u128Term{kind: uTermUnary, op: "zext", left: a.left, width: w}
	}
	return &u128Term{kind: uTermUnary, op: "zext", left: a, width: w}
}

func uSext(a *u128Term, w int) *u128Term {
	if a.width == w {
		return a
	}
	if a.width > w {
		return uTrunc(a, w)
	}
	if a.kind == uTermConst {
		return uConst(a.val.sext(a.width, w), w)
	}
	if a.kind == uTermUnary && a.op == "sext" {
		return &u128Term{kind: uTermUnary, op: "sext", left: a.left, width: w}
	}
	return &u128Term{kind: uTermUnary, op: "sext", left: a, width: w}
}

func uTrunc(a *u128Term, w int) *u128Term {
	if a.width == w {
		return a
	}
	if a.width < w {
		return uZext(a, w)
	}
	if a.kind == uTermConst {
		return uConst(a.val.mask(w), w)
	}
	if a.kind == uTermUnary && (a.op == "zext" || a.op == "sext") && a.left.width >= w {
		return uTrunc(a.left, w)
	}
	if a.kind == uTermUnary && a.op == "trunc" {
		return &u128Term{kind: uTermUnary, op: "trunc", left: a.left, width: w}
	}
	return &u128Term{kind: uTermUnary, op: "trunc", left: a, width: w}
}

func uExtend(a *u128Term, toW int, signed bool) *u128Term {
	if a.width == toW {
		return a
	}
	if a.width > toW {
		return uTrunc(a, toW)
	}
	if signed {
		return uSext(a, toW)
	}
	return uZext(a, toW)
}

func uBin(op string, l, r *u128Term) *u128Term {
	w := l.width
	if l.kind == uTermConst && r.kind == uTermConst {
		switch op {
		case "add":
			return uConst(l.val.add(r.val, w), w)
		case "sub":
			return uConst(l.val.sub(r.val, w), w)
		case "mul":
			return uConst(l.val.mul(r.val, w), w)
		case "and":
			return uConst(l.val.and(r.val, w), w)
		case "or":
			return uConst(l.val.or(r.val, w), w)
		case "xor":
			return uConst(l.val.xor(r.val, w), w)
		case "shl":
			if r.val.Hi == 0 && r.val.Lo < uint64(w) {
				return uConst(l.val.shl(uint(r.val.Lo), w), w)
			}
		case "lshr":
			if r.val.Hi == 0 && r.val.Lo < uint64(w) {
				return uConst(l.val.lshr(uint(r.val.Lo), w), w)
			}
		case "ashr":
			if r.val.Hi == 0 && r.val.Lo < uint64(w) {
				return uConst(l.val.ashr(uint(r.val.Lo), w), w)
			}
		case "udiv":
			if q, ok := l.val.udiv(r.val, w); ok {
				return uConst(q, w)
			}
		case "urem":
			if rem, ok := l.val.urem(r.val, w); ok {
				return uConst(rem, w)
			}
		case "sdiv":
			if q, ok := l.val.sdiv(r.val, w); ok {
				return uConst(q, w)
			}
		case "srem":
			if rem, ok := l.val.srem(r.val, w); ok {
				return uConst(rem, w)
			}
		}
	}
	switch op {
	case "add":
		if l.kind == uTermConst && l.val.isZero() {
			return r
		}
		if r.kind == uTermConst && r.val.isZero() {
			return l
		}
	case "sub":
		if r.kind == uTermConst && r.val.isZero() {
			return l
		}
		if l == r {
			return uConstU64(0, w)
		}
	case "mul":
		if (l.kind == uTermConst && l.val.isZero()) || (r.kind == uTermConst && r.val.isZero()) {
			return uConstU64(0, w)
		}
		if l.kind == uTermConst && l.val.isOne() {
			return r
		}
		if r.kind == uTermConst && r.val.isOne() {
			return l
		}
	case "and":
		if (l.kind == uTermConst && l.val.isZero()) || (r.kind == uTermConst && r.val.isZero()) {
			return uConstU64(0, w)
		}
		if l.kind == uTermConst && l.val.eq(u128Mask(w)) {
			return r
		}
		if r.kind == uTermConst && r.val.eq(u128Mask(w)) {
			return l
		}
		if l == r {
			return l
		}
	case "or":
		if l.kind == uTermConst && l.val.isZero() {
			return r
		}
		if r.kind == uTermConst && r.val.isZero() {
			return l
		}
		if (l.kind == uTermConst && l.val.eq(u128Mask(w))) || (r.kind == uTermConst && r.val.eq(u128Mask(w))) {
			return uConst(u128Mask(w), w)
		}
		if l == r {
			return l
		}
	case "xor":
		if l.kind == uTermConst && l.val.isZero() {
			return r
		}
		if r.kind == uTermConst && r.val.isZero() {
			return l
		}
		if l == r {
			return uConstU64(0, w)
		}
	case "shl", "lshr", "ashr":
		if r.kind == uTermConst && r.val.isZero() {
			return l
		}
	case "udiv":
		if r.kind == uTermConst {
			if k, isPow2 := r.val.pow2Log(w); isPow2 {
				if k == 0 {
					return l
				}
				return uBin("lshr", l, uConstU64(uint64(k), w))
			}
		}
	case "urem":
		if r.kind == uTermConst {
			if k, isPow2 := r.val.pow2Log(w); isPow2 {
				if k == 0 {
					return uConstU64(0, w)
				}
				return uBin("and", l, uConst(u128Mask(int(k)), w))
			}
		}
	}
	return &u128Term{kind: uTermBinary, op: op, left: l, right: r, width: w}
}

func uCmp(op string, l, r *u128Term) *u128Term {
	w := l.width
	if l.kind == uTermConst && r.kind == uTermConst {
		var res bool
		switch op {
		case "eq":
			res = l.val.eq(r.val)
		case "ne":
			res = !l.val.eq(r.val)
		case "ult":
			res = l.val.lt(r.val)
		case "ule":
			res = l.val.ule(r.val)
		case "ugt":
			res = r.val.lt(l.val)
		case "uge":
			res = r.val.ule(l.val)
		case "slt":
			res = l.val.slt(r.val, w)
		case "sle":
			res = !r.val.slt(l.val, w)
		case "sgt":
			res = r.val.slt(l.val, w)
		case "sge":
			res = !l.val.slt(r.val, w)
		}
		return uBoolConst(res)
	}
	if l == r {
		switch op {
		case "eq", "ule", "uge", "sle", "sge":
			return uBoolConst(true)
		case "ne", "ult", "ugt", "slt", "sgt":
			return uBoolConst(false)
		}
	}
	return &u128Term{kind: uTermCmp, op: op, left: l, right: r, width: 1}
}

func uIte(c, t, e *u128Term) *u128Term {
	if c.kind == uTermConst {
		if c.val.Lo&1 != 0 {
			return t
		}
		return e
	}
	if t == e {
		return t
	}
	if t.width == 1 && t.kind == uTermConst && e.kind == uTermConst {
		if t.val.Lo&1 != 0 && e.val.Lo&1 == 0 {
			return c
		}
		if t.val.Lo&1 == 0 && e.val.Lo&1 != 0 {
			return uNot(c)
		}
	}
	return &u128Term{kind: uTermIte, cond: c, left: t, right: e, width: t.width}
}

// --- Lowered theorem representation ---------------------------------------

type u128ParamInfo struct {
	width  int
	signed bool
}

type u128Lowered struct {
	claim  *u128Term
	traps  []*u128Term
	assume *u128Term
	names  []string
	params map[string]u128ParamInfo
}

// theoremMentionsU128 reports whether sig or any reachable callee/record/guard
// references the u128 type or a u128 conversion/literal.
func theoremMentionsU128(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) bool {
	if sig == nil {
		return false
	}
	found := false
	visitedFn := map[string]bool{}
	visitedRec := map[string]bool{}
	var checkNode func(ast.Node)
	checkNode = func(n ast.Node) {
		if found || n == nil {
			return
		}
		walkAST(n, func(cur ast.Node) {
			if found {
				return
			}
			switch x := cur.(type) {
			case *ast.Identifier:
				if x.Value == "u128" || strings.HasSuffix(x.Value, "_u128") {
					found = true
					return
				}
				if fn := functions[x.Value]; fn != nil && !visitedFn[x.Value] {
					visitedFn[x.Value] = true
					checkNode(fn)
				}
				if rec := decls.Records[x.Value]; rec != nil && !visitedRec[x.Value] {
					visitedRec[x.Value] = true
					checkNode(rec)
				}
				if g, ok := guards[x.Value]; ok {
					checkNode(g.Base)
					checkNode(g.Predicate)
				}
			case *ast.IntegerLiteral:
				if x.CheckedU128 {
					found = true
				}
			}
		})
	}
	visitedFn[sig.Name.Value] = true
	checkNode(sig)
	return found
}

// --- AST-to-term lowering for u128 theorems -------------------------------

type u128SlotKind uint8

const (
	uSlotScalar u128SlotKind = iota
	uSlotResult
	uSlotRecord
)

type u128Slot struct {
	kind     u128SlotKind
	term     *u128Term
	width    int
	signed   bool
	okBit    *u128Term
	typeName string
	fields   map[string]*u128Slot
	order    []string
}

func (s *u128Slot) clone() *u128Slot {
	if s == nil {
		return nil
	}
	out := *s
	if s.kind == uSlotRecord {
		out.fields = make(map[string]*u128Slot, len(s.fields))
		for k, v := range s.fields {
			out.fields[k] = v.clone()
		}
	}
	return &out
}

func u128SlotIte(cond *u128Term, a, b *u128Slot) (*u128Slot, bool) {
	if a == nil || b == nil || a.kind != b.kind {
		return nil, false
	}
	switch a.kind {
	case uSlotScalar:
		if a.width != b.width || a.signed != b.signed {
			return nil, false
		}
		return &u128Slot{
			kind:   uSlotScalar,
			term:   uIte(cond, a.term, b.term),
			width:  a.width,
			signed: a.signed,
		}, true
	case uSlotResult:
		if a.width != b.width || a.signed != b.signed {
			return nil, false
		}
		return &u128Slot{
			kind:   uSlotResult,
			okBit:  uIte(cond, a.okBit, b.okBit),
			term:   uIte(cond, a.term, b.term),
			width:  a.width,
			signed: a.signed,
		}, true
	case uSlotRecord:
		if a.typeName != b.typeName || len(a.order) != len(b.order) {
			return nil, false
		}
		fields := make(map[string]*u128Slot, len(a.fields))
		for _, f := range a.order {
			merged, ok := u128SlotIte(cond, a.fields[f], b.fields[f])
			if !ok {
				return nil, false
			}
			fields[f] = merged
		}
		return &u128Slot{kind: uSlotRecord, typeName: a.typeName, fields: fields, order: a.order}, true
	}
	return nil, false
}

func u128SlotEqual(a, b *u128Slot) (*u128Term, bool) {
	if a == nil || b == nil || a.kind != b.kind {
		return nil, false
	}
	switch a.kind {
	case uSlotScalar:
		if a.signed != b.signed {
			return nil, false
		}
		w := max(a.width, b.width)
		lt := uExtend(a.term, w, a.signed)
		rt := uExtend(b.term, w, b.signed)
		return uCmp("eq", lt, rt), true
	case uSlotResult:
		if a.width != b.width || a.signed != b.signed {
			return nil, false
		}
		bothOk := uBin("and", a.okBit, b.okBit)
		bothErr := uBin("and", uNot(a.okBit), uNot(b.okBit))
		return uBin("or", bothErr, uBin("and", bothOk, uCmp("eq", a.term, b.term))), true
	case uSlotRecord:
		if len(a.order) != len(b.order) {
			return nil, false
		}
		eq := uBoolConst(true)
		for _, f := range a.order {
			feq, ok := u128SlotEqual(a.fields[f], b.fields[f])
			if !ok {
				return nil, false
			}
			eq = uBin("and", eq, feq)
		}
		return eq, true
	}
	return nil, false
}

func u128ScalarInfo(name string) (width int, signed bool, ok bool) {
	switch name {
	case "Bool":
		return 1, false, true
	case "u8", "byte":
		return 8, false, true
	case "u16":
		return 16, false, true
	case "u32", "rune":
		return 32, false, true
	case "u64":
		return 64, false, true
	case "u128":
		return 128, false, true
	case "i8":
		return 8, true, true
	case "i16":
		return 16, true, true
	case "i32":
		return 32, true, true
	case "i64":
		return 64, true, true
	}
	return 0, false, false
}

type u128Lowerer struct {
	functions map[string]*ast.FunctionStatement
	guards    map[string]asm.Guard
	decls     asm.Declarations
	locals    map[string]*u128Slot
	params    map[string]u128ParamInfo
	pathCond  *u128Term
	traps     []*u128Term
	inCall    map[string]bool
	callDepth int
}

const u128MaxCallDepth = 32

func lowerU128Theorem(sig *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) (*u128Lowered, string, bool) {
	if sig == nil || sig.Name == nil || sig.Body == nil {
		return nil, "no body", false
	}
	lo := &u128Lowerer{
		functions: functions,
		guards:    guards,
		decls:     decls,
		locals:    map[string]*u128Slot{},
		params:    map[string]u128ParamInfo{},
		pathCond:  uBoolConst(true),
		inCall:    map[string]bool{sig.Name.Value: true},
	}
	assume := uBoolConst(true)
	for _, p := range sig.Parameters {
		if p == nil || p.Name == nil || p.Type == nil {
			return nil, "malformed parameter", false
		}
		slot, hyp, reason, ok := lo.bindParam(p.Name.Value, p.Type)
		if !ok {
			return nil, fmt.Sprintf("parameter %s: %s", p.Name.Value, reason), false
		}
		lo.locals[p.Name.Value] = slot
		if hyp != nil {
			assume = uBin("and", assume, hyp)
		}
	}
	bodySlot, reason, ok := lo.lowerExpr(sig.Body, 1, false)
	if !ok {
		return nil, reason, false
	}
	if bodySlot.kind != uSlotScalar || bodySlot.width != 1 {
		return nil, "theorem body is not Bool", false
	}
	// Collect parameter names deterministically.
	names := make([]string, 0, len(lo.params))
	for name := range lo.params {
		names = append(names, name)
	}
	sort.Strings(names)
	// Guard claim and traps under assume.
	claim := bodySlot.term
	hasAssume := assume.kind != uTermConst || assume.val.Lo&1 == 0
	if hasAssume {
		claim = uBin("or", uNot(assume), claim)
	}
	traps := make([]*u128Term, 0, len(lo.traps))
	for _, tr := range lo.traps {
		if hasAssume {
			tr = uBin("and", assume, tr)
		}
		if tr.kind == uTermConst && tr.val.isZero() {
			continue
		}
		traps = append(traps, tr)
	}
	return &u128Lowered{
		claim:  claim,
		traps:  traps,
		assume: assume,
		names:  names,
		params: lo.params,
	}, "", true
}

func (lo *u128Lowerer) bindParam(prefix string, typeExpr ast.Expression) (*u128Slot, *u128Term, string, bool) {
	ident, isIdent := typeExpr.(*ast.Identifier)
	if !isIdent {
		return nil, nil, fmt.Sprintf("%s is not a supported scalar or record type", typeExpr.String()), false
	}
	if w, signed, ok := u128ScalarInfo(ident.Value); ok {
		lo.params[prefix] = u128ParamInfo{width: w, signed: signed}
		return &u128Slot{kind: uSlotScalar, term: uParam(prefix, w), width: w, signed: signed}, nil, "", true
	}
	if guard, isGuard := lo.guards[ident.Value]; isGuard && !primitiveTypeSpelling(ident.Value) {
		slot, hyp, reason, ok := lo.bindParam(prefix, guard.Base)
		if !ok {
			return nil, nil, reason, false
		}
		pred, reason, ok := lo.evalGuardPredicate(guard.Predicate, slot)
		if !ok {
			return nil, nil, fmt.Sprintf("refinement %s predicate: %s", ident.Value, reason), false
		}
		if hyp != nil {
			pred = uBin("and", hyp, pred)
		}
		return slot, pred, "", true
	}
	// Nor is a record a program declares under a builtin type's name what
	// an annotation of the name is: written as a type, the name is the
	// builtin (docs/spec/20-types.md section 11.0c).
	if rec, isRec := lo.decls.Records[ident.Value]; isRec && !primitiveTypeSpelling(ident.Value) {
		fields := make(map[string]*u128Slot, len(rec.FieldOrder))
		order := make([]string, 0, len(rec.FieldOrder))
		var hyp *u128Term
		for _, f := range rec.FieldOrder {
			fSlot, fHyp, reason, ok := lo.bindParam(prefix+"."+f.Name, f.Value)
			if !ok {
				return nil, nil, fmt.Sprintf("field %s: %s", f.Name, reason), false
			}
			fields[f.Name] = fSlot
			order = append(order, f.Name)
			if fHyp != nil {
				if hyp == nil {
					hyp = fHyp
				} else {
					hyp = uBin("and", hyp, fHyp)
				}
			}
		}
		return &u128Slot{kind: uSlotRecord, typeName: ident.Value, fields: fields, order: order}, hyp, "", true
	}
	return nil, nil, fmt.Sprintf("%s is not a fixed-width scalar or record type", ident.Value), false
}

func (lo *u128Lowerer) evalGuardPredicate(pred ast.Expression, val *u128Slot) (*u128Term, string, bool) {
	savedLocals := lo.locals
	savedPath := lo.pathCond
	savedTraps := len(lo.traps)
	lo.locals = map[string]*u128Slot{"value": val}
	lo.pathCond = uBoolConst(true)
	slot, reason, ok := lo.lowerExpr(pred, 1, false)
	newTraps := len(lo.traps) > savedTraps
	lo.locals = savedLocals
	lo.pathCond = savedPath
	if !ok {
		return nil, reason, false
	}
	if newTraps {
		return nil, "refinement predicate may trap", false
	}
	if slot.kind != uSlotScalar || slot.width != 1 {
		return nil, "refinement predicate is not Bool", false
	}
	return slot.term, "", true
}

func (lo *u128Lowerer) zeroSlotOfType(typeExpr ast.Expression) (*u128Slot, string, bool) {
	ident, isIdent := typeExpr.(*ast.Identifier)
	if !isIdent {
		return nil, fmt.Sprintf("unsupported local type %s", typeExpr.String()), false
	}
	if w, signed, ok := u128ScalarInfo(ident.Value); ok {
		return &u128Slot{kind: uSlotScalar, term: uConstU64(0, w), width: w, signed: signed}, "", true
	}
	if guard, isGuard := lo.guards[ident.Value]; isGuard && !primitiveTypeSpelling(ident.Value) {
		slot, reason, ok := lo.zeroSlotOfType(guard.Base)
		if !ok {
			return nil, reason, false
		}
		// Zero-initialized refined local must satisfy its predicate or trap.
		pred, reason, ok := lo.evalGuardPredicate(guard.Predicate, slot)
		if !ok {
			return nil, reason, false
		}
		lo.recordTrap(uNot(pred))
		return slot, "", true
	}
	if rec, isRec := lo.decls.Records[ident.Value]; isRec && !primitiveTypeSpelling(ident.Value) {
		fields := make(map[string]*u128Slot, len(rec.FieldOrder))
		order := make([]string, 0, len(rec.FieldOrder))
		for _, f := range rec.FieldOrder {
			fs, reason, ok := lo.zeroSlotOfType(f.Value)
			if !ok {
				return nil, reason, false
			}
			fields[f.Name] = fs
			order = append(order, f.Name)
		}
		return &u128Slot{kind: uSlotRecord, typeName: ident.Value, fields: fields, order: order}, "", true
	}
	return nil, fmt.Sprintf("unsupported local type %s", ident.Value), false
}

func (lo *u128Lowerer) recordTrap(cond *u128Term) {
	guarded := uBin("and", lo.pathCond, cond)
	if guarded.kind == uTermConst && guarded.val.isZero() {
		return
	}
	lo.traps = append(lo.traps, guarded)
}

func (lo *u128Lowerer) snapshotLocals() map[string]*u128Slot {
	snap := make(map[string]*u128Slot, len(lo.locals))
	for k, v := range lo.locals {
		snap[k] = v.clone()
	}
	return snap
}

func (lo *u128Lowerer) mergeLocals(cond *u128Term, thenLocals, elseLocals map[string]*u128Slot) (string, bool) {
	// Merge only bindings present in the enclosing scope (existing keys in both).
	keys := make([]string, 0, len(thenLocals))
	for k := range thenLocals {
		if _, inElse := elseLocals[k]; inElse {
			keys = append(keys, k)
		}
	}
	sort.Strings(keys)
	out := make(map[string]*u128Slot, len(keys))
	for _, k := range keys {
		merged, ok := u128SlotIte(cond, thenLocals[k], elseLocals[k])
		if !ok {
			return fmt.Sprintf("incompatible branch updates to %s", k), false
		}
		out[k] = merged
	}
	lo.locals = out
	return "", true
}

func (lo *u128Lowerer) checkedTypeInfo(expr ast.Expression) (width int, signed bool, isFloat bool, ok bool) {
	if lo.decls.CheckedTypes == nil || expr == nil {
		return 0, false, false, false
	}
	switch typ := lo.decls.CheckedTypes.CheckedExpressionType(expr).(type) {
	case *typechecker.PrimitiveType:
		if typechecker.IsFloatName(typ.Name) || typechecker.IsStorageFloatName(typ.Name) {
			return 0, false, true, false
		}
		w, s, scalar := u128ScalarInfo(typ.Name)
		return w, s, false, scalar
	case *typechecker.BoolType:
		return 1, false, false, true
	}
	return 0, false, false, false
}

func (lo *u128Lowerer) checkedDeclScalarInfo(stmt *ast.VariableDeclaration) (width int, signed bool, ok bool) {
	if stmt.Type != nil {
		if ident, isIdent := stmt.Type.(*ast.Identifier); isIdent {
			if w, s, scalar := u128ScalarInfo(ident.Value); scalar {
				return w, s, true
			}
			if g, isGuard := lo.guards[ident.Value]; isGuard && !primitiveTypeSpelling(ident.Value) {
				if baseIdent, isBase := g.Base.(*ast.Identifier); isBase {
					return u128ScalarInfo(baseIdent.Value)
				}
			}
		}
	}
	if lo.decls.CheckedTypes != nil {
		switch typ := lo.decls.CheckedTypes.CheckedDeclarationType(stmt).(type) {
		case *typechecker.PrimitiveType:
			return u128ScalarInfo(typ.Name)
		case *typechecker.BoolType:
			return 1, false, true
		}
	}
	return 0, false, false
}

func (lo *u128Lowerer) inferScalarInfo(expr ast.Expression) (width int, signed bool, ok bool) {
	if w, s, isFloat, found := lo.checkedTypeInfo(expr); isFloat {
		return 0, false, false
	} else if found {
		return w, s, true
	}
	switch e := expr.(type) {
	case *ast.Boolean:
		return 1, false, true
	case *ast.IntegerLiteral:
		if e.CheckedU128 {
			return 128, false, true
		}
		return 0, false, false
	case *ast.Identifier:
		if slot, exists := lo.locals[e.Value]; exists && slot.kind == uSlotScalar {
			return slot.width, slot.signed, true
		}
		if c, exists := lo.decls.Constants[e.Value]; exists {
			if w, s, scalar := u128ScalarInfo(c.Type); scalar {
				return w, s, true
			}
		}
	case *ast.PrefixExpression:
		if e.Operator == "!" {
			return 1, false, true
		}
		return lo.inferScalarInfo(e.Right)
	case *ast.InfixExpression:
		switch e.Operator {
		case "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return 1, false, true
		}
		lw, ls, lok := lo.inferScalarInfo(e.Left)
		rw, rs, rok := lo.inferScalarInfo(e.Right)
		if lok && rok {
			return max(lw, rw), ls || rs, true
		}
		if lok {
			return lw, ls, true
		}
		if rok {
			return rw, rs, true
		}
	case *ast.InvocationExpression:
		if fnIdent, isIdent := e.Function.(*ast.Identifier); isIdent {
			// A refinement's construction has its base's width, whatever
			// builtin its callee is spelled like (constructedRefinement).
			if guard, constructs, reason := lo.constructedRefinement(e, fnIdent.Value); reason != "" {
				return 0, false, false
			} else if constructs {
				if baseIdent, ok := guard.Base.(*ast.Identifier); ok {
					return u128ScalarInfo(baseIdent.Value)
				}
				return 0, false, false
			}
			if w, s, scalar := u128ScalarInfo(fnIdent.Value); scalar {
				return w, s, true
			}
			if target, op, _, isConv := typechecker.ConversionParts(fnIdent.Value); isConv && op != "checked" {
				return u128ScalarInfo(target)
			}
			if prim, op, _, isArith := typechecker.ArithmeticParts(fnIdent.Value); isArith && op != "checked" {
				return u128ScalarInfo(prim)
			}
			if callee := lo.functions[fnIdent.Value]; callee != nil && callee.ReturnType != nil {
				if retIdent, ok := callee.ReturnType.(*ast.Identifier); ok {
					return u128ScalarInfo(retIdent.Value)
				}
			}
		}
	case *ast.IndexExpression:
		if e.Dot {
			if fieldIdent, isIdent := e.Index.(*ast.Identifier); isIdent {
				if baseIdent, isBase := e.Left.(*ast.Identifier); isBase {
					if slot := lo.locals[baseIdent.Value]; slot != nil && slot.kind == uSlotRecord {
						if f := slot.fields[fieldIdent.Value]; f != nil && f.kind == uSlotScalar {
							return f.width, f.signed, true
						}
					}
				}
			}
		}
	case *ast.BlockExpression:
		if res := e.Result(); res != nil {
			return lo.inferScalarInfo(res)
		}
	}
	return 0, false, false
}

// lowerExpr lowers an expression. expectedW > 0 provides contextual width for
// untyped integer literals (0 means infer from expression).
func (lo *u128Lowerer) lowerExpr(expr ast.Expression, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	if expr == nil {
		return nil, "nil expression", false
	}
	if _, _, isFloat, _ := lo.checkedTypeInfo(expr); isFloat {
		return nil, "floating-point expression", false
	}
	switch e := expr.(type) {
	case *ast.Boolean:
		return &u128Slot{kind: uSlotScalar, term: uBoolConst(e.Value), width: 1, signed: false}, "", true

	case *ast.IntegerLiteral:
		w, signed := expectedW, expectedSigned
		if e.CheckedU128 {
			w, signed = 128, false
		} else if cw, cs, _, ok := lo.checkedTypeInfo(e); ok && cw > 0 {
			w, signed = cw, cs
		}
		if w <= 0 {
			return nil, fmt.Sprintf("untyped integer literal %s", e.String()), false
		}
		var v u128Val
		if signed && !e.Wide && e.Value < 0 {
			v = u128Val{Lo: uint64(e.Value)}.mask(w)
		} else {
			v = u128Val{Lo: e.Magnitude()}.mask(w)
		}
		return &u128Slot{kind: uSlotScalar, term: uConst(v, w), width: w, signed: signed}, "", true

	case *ast.Identifier:
		if slot, exists := lo.locals[e.Value]; exists {
			return slot.clone(), "", true
		}
		if c, exists := lo.decls.Constants[e.Value]; exists {
			w, s, scalar := u128ScalarInfo(c.Type)
			if !scalar {
				return nil, fmt.Sprintf("constant %s outside integer subset", e.Value), false
			}
			return &u128Slot{kind: uSlotScalar, term: uConstU64(c.Value, w), width: w, signed: s}, "", true
		}
		return nil, fmt.Sprintf("unresolved identifier %s", e.Value), false

	case *ast.BlockExpression:
		return lo.lowerBlock(e, expectedW, expectedSigned)

	case *ast.PrefixExpression:
		return lo.lowerPrefix(e, expectedW, expectedSigned)

	case *ast.InfixExpression:
		return lo.lowerInfix(e, expectedW, expectedSigned)

	case *ast.MatchExpression:
		return lo.lowerMatch(e, expectedW, expectedSigned)

	case *ast.InvocationExpression:
		return lo.lowerCall(e, expectedW, expectedSigned)

	case *ast.RecordLiteral:
		return lo.lowerRecordLiteral(e)

	case *ast.IndexExpression:
		if e.Dot {
			fieldIdent, ok := e.Index.(*ast.Identifier)
			if !ok {
				return nil, "non-identifier field access", false
			}
			baseSlot, reason, ok := lo.lowerExpr(e.Left, 0, false)
			if !ok {
				return nil, reason, false
			}
			if baseSlot.kind != uSlotRecord {
				return nil, fmt.Sprintf("field access on non-record %s", e.Left.String()), false
			}
			fSlot, exists := baseSlot.fields[fieldIdent.Value]
			if !exists {
				return nil, fmt.Sprintf("unknown field %s", fieldIdent.Value), false
			}
			return fSlot.clone(), "", true
		}
		return nil, fmt.Sprintf("index expression %s", e.String()), false
	}
	return nil, fmt.Sprintf("unsupported expression %T", expr), false
}

func (lo *u128Lowerer) lowerBlock(be *ast.BlockExpression, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	if be == nil || be.Block == nil || len(be.Block.Statements) == 0 {
		return nil, "empty block", false
	}
	// Track which names existed in the outer scope so block-local declarations
	// don't leak (while mutations to outer locals persist).
	outerKeys := make(map[string]bool, len(lo.locals))
	for k := range lo.locals {
		outerKeys[k] = true
	}
	shadowed := map[string]*u128Slot{}
	restoreScope := func() {
		for k := range lo.locals {
			if !outerKeys[k] {
				delete(lo.locals, k)
			}
		}
		for k, v := range shadowed {
			lo.locals[k] = v
		}
	}
	defer restoreScope()

	stmts := be.Block.Statements
	for i, stmt := range stmts {
		isLast := i == len(stmts)-1
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			if s.Name == nil {
				return nil, "unnamed declaration", false
			}
			var slot *u128Slot
			if s.Value == nil {
				if s.Type == nil {
					return nil, fmt.Sprintf("untyped uninitialized local %s", s.Name.Value), false
				}
				var reason string
				var ok bool
				slot, reason, ok = lo.zeroSlotOfType(s.Type)
				if !ok {
					return nil, reason, false
				}
			} else {
				declW, declSigned, hasDeclScalar := lo.checkedDeclScalarInfo(s)
				var reason string
				var ok bool
				slot, reason, ok = lo.lowerExpr(s.Value, declW, declSigned)
				if !ok {
					return nil, reason, false
				}
				if hasDeclScalar && slot.kind == uSlotScalar && slot.width != declW {
					slot = &u128Slot{
						kind:   uSlotScalar,
						term:   uExtend(slot.term, declW, declSigned),
						width:  declW,
						signed: declSigned,
					}
				}
				if s.Type != nil {
					if typeIdent, isIdent := s.Type.(*ast.Identifier); isIdent && !primitiveTypeSpelling(typeIdent.Value) {
						if guard, isGuard := lo.guards[typeIdent.Value]; isGuard {
							pred, reason, ok := lo.evalGuardPredicate(guard.Predicate, slot)
							if !ok {
								return nil, reason, false
							}
							lo.recordTrap(uNot(pred))
						}
					}
				}
			}
			if outerKeys[s.Name.Value] {
				if _, already := shadowed[s.Name.Value]; !already {
					shadowed[s.Name.Value] = lo.locals[s.Name.Value]
				}
			}
			lo.locals[s.Name.Value] = slot

		case *ast.AssignmentStatement:
			if s.Name == nil {
				return nil, "unnamed assignment", false
			}
			existing, ok := lo.locals[s.Name.Value]
			if !ok {
				return nil, fmt.Sprintf("assignment to non-local %s", s.Name.Value), false
			}
			expW, expS := 0, false
			if existing.kind == uSlotScalar {
				expW, expS = existing.width, existing.signed
			}
			val, reason, ok := lo.lowerExpr(s.Value, expW, expS)
			if !ok {
				return nil, reason, false
			}
			if existing.kind == uSlotScalar && val.kind == uSlotScalar && val.width != existing.width {
				val = &u128Slot{kind: uSlotScalar, term: uExtend(val.term, existing.width, existing.signed), width: existing.width, signed: existing.signed}
			}
			lo.locals[s.Name.Value] = val

		case *ast.IfStatement:
			reason, ok := lo.lowerIfStatement(s)
			if !ok {
				return nil, reason, false
			}

		case *ast.ExpressionStatement:
			if isLast && !s.Discard {
				return lo.lowerExpr(s.Expression, expectedW, expectedSigned)
			}
			if _, reason, ok := lo.lowerStatementExpr(s.Expression); !ok {
				return nil, reason, false
			}

		default:
			return nil, fmt.Sprintf("unsupported statement %T", stmt), false
		}
	}
	return nil, "block without result expression", false
}

func (lo *u128Lowerer) lowerStatementExpr(expr ast.Expression) (*u128Slot, string, bool) {
	if call, isCall := expr.(*ast.InvocationExpression); isCall {
		if fnIdent, isIdent := call.Function.(*ast.Identifier); isIdent {
			switch fnIdent.Value {
			case "assert":
				if len(call.Arguments) != 1 {
					return nil, "assert expects 1 argument", false
				}
				condSlot, reason, ok := lo.lowerExpr(call.Arguments[0], 1, false)
				if !ok {
					return nil, reason, false
				}
				if condSlot.kind != uSlotScalar || condSlot.width != 1 {
					return nil, "assert argument is not Bool", false
				}
				lo.recordTrap(uNot(condSlot.term))
				return nil, "", true
			case "assert_eq":
				if len(call.Arguments) != 2 {
					return nil, "assert_eq expects 2 arguments", false
				}
				eqSlot, reason, ok := lo.lowerComparison("==", call.Arguments[0], call.Arguments[1])
				if !ok {
					return nil, reason, false
				}
				lo.recordTrap(uNot(eqSlot.term))
				return nil, "", true
			}
		}
	}
	return lo.lowerExpr(expr, 0, false)
}

func (lo *u128Lowerer) lowerIfStatement(s *ast.IfStatement) (string, bool) {
	condSlot, reason, ok := lo.lowerExpr(s.Condition, 1, false)
	if !ok {
		return reason, false
	}
	if condSlot.kind != uSlotScalar || condSlot.width != 1 {
		return "if condition is not Bool", false
	}
	cond := condSlot.term
	beforeLocals := lo.snapshotLocals()
	savedPath := lo.pathCond

	// Consequence
	lo.pathCond = uBin("and", savedPath, cond)
	if reason, ok := lo.lowerStatementsOnly(s.Consequence); !ok {
		lo.pathCond = savedPath
		return reason, false
	}
	thenLocals := lo.snapshotLocals()

	// Alternative
	lo.locals = beforeLocals
	lo.pathCond = uBin("and", savedPath, uNot(cond))
	if s.Alternative != nil {
		switch alt := s.Alternative.(type) {
		case *ast.BlockStatement:
			if reason, ok := lo.lowerStatementsOnly(alt); !ok {
				lo.pathCond = savedPath
				return reason, false
			}
		case *ast.IfStatement:
			if reason, ok := lo.lowerIfStatement(alt); !ok {
				lo.pathCond = savedPath
				return reason, false
			}
		default:
			lo.pathCond = savedPath
			return fmt.Sprintf("unsupported else branch %T", s.Alternative), false
		}
	}
	elseLocals := lo.snapshotLocals()
	lo.pathCond = savedPath
	return lo.mergeLocals(cond, thenLocals, elseLocals)
}

func (lo *u128Lowerer) lowerStatementsOnly(block *ast.BlockStatement) (string, bool) {
	if block == nil {
		return "", true
	}
	outerKeys := make(map[string]bool, len(lo.locals))
	for k := range lo.locals {
		outerKeys[k] = true
	}
	shadowed := map[string]*u128Slot{}
	defer func() {
		for k := range lo.locals {
			if !outerKeys[k] {
				delete(lo.locals, k)
			}
		}
		for k, v := range shadowed {
			lo.locals[k] = v
		}
	}()
	for _, stmt := range block.Statements {
		switch s := stmt.(type) {
		case *ast.VariableDeclaration:
			var slot *u128Slot
			var reason string
			var ok bool
			if s.Value == nil {
				slot, reason, ok = lo.zeroSlotOfType(s.Type)
			} else {
				declW, declS, hasDecl := lo.checkedDeclScalarInfo(s)
				slot, reason, ok = lo.lowerExpr(s.Value, declW, declS)
				if ok && hasDecl && slot.kind == uSlotScalar && slot.width != declW {
					slot = &u128Slot{kind: uSlotScalar, term: uExtend(slot.term, declW, declS), width: declW, signed: declS}
				}
			}
			if !ok {
				return reason, false
			}
			if outerKeys[s.Name.Value] {
				if _, already := shadowed[s.Name.Value]; !already {
					shadowed[s.Name.Value] = lo.locals[s.Name.Value]
				}
			}
			lo.locals[s.Name.Value] = slot
		case *ast.AssignmentStatement:
			existing, ok := lo.locals[s.Name.Value]
			if !ok {
				return fmt.Sprintf("assignment to non-local %s", s.Name.Value), false
			}
			expW, expS := 0, false
			if existing.kind == uSlotScalar {
				expW, expS = existing.width, existing.signed
			}
			val, reason, ok := lo.lowerExpr(s.Value, expW, expS)
			if !ok {
				return reason, false
			}
			if existing.kind == uSlotScalar && val.kind == uSlotScalar && val.width != existing.width {
				val = &u128Slot{kind: uSlotScalar, term: uExtend(val.term, existing.width, existing.signed), width: existing.width, signed: existing.signed}
			}
			lo.locals[s.Name.Value] = val
		case *ast.IfStatement:
			if reason, ok := lo.lowerIfStatement(s); !ok {
				return reason, false
			}
		case *ast.ExpressionStatement:
			if _, reason, ok := lo.lowerStatementExpr(s.Expression); !ok {
				return reason, false
			}
		default:
			return fmt.Sprintf("unsupported statement %T", stmt), false
		}
	}
	return "", true
}

func (lo *u128Lowerer) lowerPrefix(e *ast.PrefixExpression, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	switch e.Operator {
	case "!":
		op, reason, ok := lo.lowerExpr(e.Right, 1, false)
		if !ok {
			return nil, reason, false
		}
		if op.kind != uSlotScalar || op.width != 1 {
			return nil, "logical not on non-Bool", false
		}
		return &u128Slot{kind: uSlotScalar, term: uNot(op.term), width: 1, signed: false}, "", true
	case "^", "~":
		w, s := expectedW, expectedSigned
		if cw, cs, _, ok := lo.checkedTypeInfo(e); ok && cw > 0 {
			w, s = cw, cs
		}
		op, reason, ok := lo.lowerExpr(e.Right, w, s)
		if !ok {
			return nil, reason, false
		}
		if op.kind != uSlotScalar || op.width <= 1 {
			return nil, "bitwise not on non-integer", false
		}
		return &u128Slot{kind: uSlotScalar, term: uNot(op.term), width: op.width, signed: op.signed}, "", true
	case "-":
		w, s := expectedW, expectedSigned
		if cw, cs, _, ok := lo.checkedTypeInfo(e); ok && cw > 0 {
			w, s = cw, cs
		}
		op, reason, ok := lo.lowerExpr(e.Right, w, s)
		if !ok {
			return nil, reason, false
		}
		if op.kind != uSlotScalar || op.width <= 1 {
			return nil, "negation on non-integer", false
		}
		return &u128Slot{kind: uSlotScalar, term: uNeg(op.term), width: op.width, signed: op.signed}, "", true
	}
	return nil, fmt.Sprintf("unsupported prefix operator %s", e.Operator), false
}

func (lo *u128Lowerer) lowerInfix(e *ast.InfixExpression, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	switch e.Operator {
	case "&&":
		ls, reason, ok := lo.lowerExpr(e.Left, 1, false)
		if !ok {
			return nil, reason, false
		}
		if ls.kind != uSlotScalar || ls.width != 1 {
			return nil, "&& left operand is not Bool", false
		}
		savedPath := lo.pathCond
		beforeLocals := lo.snapshotLocals()
		lo.pathCond = uBin("and", savedPath, ls.term)
		rs, reason, ok := lo.lowerExpr(e.Right, 1, false)
		afterRight := lo.snapshotLocals()
		lo.pathCond = savedPath
		if !ok {
			return nil, reason, false
		}
		if rs.kind != uSlotScalar || rs.width != 1 {
			return nil, "&& right operand is not Bool", false
		}
		if reason, ok := lo.mergeLocals(ls.term, afterRight, beforeLocals); !ok {
			return nil, reason, false
		}
		return &u128Slot{kind: uSlotScalar, term: uBin("and", ls.term, rs.term), width: 1}, "", true

	case "||":
		ls, reason, ok := lo.lowerExpr(e.Left, 1, false)
		if !ok {
			return nil, reason, false
		}
		if ls.kind != uSlotScalar || ls.width != 1 {
			return nil, "|| left operand is not Bool", false
		}
		savedPath := lo.pathCond
		beforeLocals := lo.snapshotLocals()
		lo.pathCond = uBin("and", savedPath, uNot(ls.term))
		rs, reason, ok := lo.lowerExpr(e.Right, 1, false)
		afterRight := lo.snapshotLocals()
		lo.pathCond = savedPath
		if !ok {
			return nil, reason, false
		}
		if rs.kind != uSlotScalar || rs.width != 1 {
			return nil, "|| right operand is not Bool", false
		}
		if reason, ok := lo.mergeLocals(uNot(ls.term), afterRight, beforeLocals); !ok {
			return nil, reason, false
		}
		return &u128Slot{kind: uSlotScalar, term: uBin("or", ls.term, rs.term), width: 1}, "", true

	case "==", "!=", "<", "<=", ">", ">=":
		return lo.lowerComparison(e.Operator, e.Left, e.Right)
	}

	// Arithmetic and bitwise binary operators.
	opW, opSigned := expectedW, expectedSigned
	if cw, cs, _, ok := lo.checkedTypeInfo(e); ok && cw > 0 {
		opW, opSigned = cw, cs
	} else {
		lw, ls, lok := lo.inferScalarInfo(e.Left)
		rw, rs, rok := lo.inferScalarInfo(e.Right)
		if lok && rok {
			opW, opSigned = max(lw, rw), ls || rs
		} else if lok {
			opW, opSigned = lw, ls
		} else if rok {
			opW, opSigned = rw, rs
		}
	}

	ls, reason, ok := lo.lowerExpr(e.Left, opW, opSigned)
	if !ok {
		return nil, reason, false
	}
	if ls.kind != uSlotScalar || ls.width <= 1 {
		return nil, fmt.Sprintf("operator %s on non-integer", e.Operator), false
	}
	if opW == 0 {
		opW, opSigned = ls.width, ls.signed
	}
	rs, reason, ok := lo.lowerExpr(e.Right, opW, opSigned)
	if !ok {
		return nil, reason, false
	}
	if rs.kind != uSlotScalar || rs.width <= 1 {
		return nil, fmt.Sprintf("operator %s on non-integer", e.Operator), false
	}
	w := max(opW, max(ls.width, rs.width))
	signed := opSigned || ls.signed || rs.signed
	lt := uExtend(ls.term, w, ls.signed)
	rt := uExtend(rs.term, w, rs.signed)

	switch e.Operator {
	case "+":
		return &u128Slot{kind: uSlotScalar, term: uBin("add", lt, rt), width: w, signed: signed}, "", true
	case "-":
		return &u128Slot{kind: uSlotScalar, term: uBin("sub", lt, rt), width: w, signed: signed}, "", true
	case "*":
		return &u128Slot{kind: uSlotScalar, term: uBin("mul", lt, rt), width: w, signed: signed}, "", true
	case "&":
		return &u128Slot{kind: uSlotScalar, term: uBin("and", lt, rt), width: w, signed: signed}, "", true
	case "|":
		return &u128Slot{kind: uSlotScalar, term: uBin("or", lt, rt), width: w, signed: signed}, "", true
	case "^":
		return &u128Slot{kind: uSlotScalar, term: uBin("xor", lt, rt), width: w, signed: signed}, "", true
	case "<<":
		// Strict trap when shift count >= width (unsigned check also catches negative counts).
		lo.recordTrap(uCmp("uge", rt, uConstU64(uint64(w), w)))
		return &u128Slot{kind: uSlotScalar, term: uBin("shl", lt, rt), width: w, signed: signed}, "", true
	case ">>":
		lo.recordTrap(uCmp("uge", rt, uConstU64(uint64(w), w)))
		op := "lshr"
		if signed {
			op = "ashr"
		}
		return &u128Slot{kind: uSlotScalar, term: uBin(op, lt, rt), width: w, signed: signed}, "", true
	case "/":
		lo.recordTrap(uCmp("eq", rt, uConstU64(0, w)))
		if signed {
			return &u128Slot{kind: uSlotScalar, term: uBin("sdiv", lt, rt), width: w, signed: true}, "", true
		}
		return &u128Slot{kind: uSlotScalar, term: uBin("udiv", lt, rt), width: w, signed: false}, "", true
	case "%":
		lo.recordTrap(uCmp("eq", rt, uConstU64(0, w)))
		if signed {
			return &u128Slot{kind: uSlotScalar, term: uBin("srem", lt, rt), width: w, signed: true}, "", true
		}
		return &u128Slot{kind: uSlotScalar, term: uBin("urem", lt, rt), width: w, signed: false}, "", true
	}
	return nil, fmt.Sprintf("unsupported infix operator %s", e.Operator), false
}

func (lo *u128Lowerer) lowerComparison(op string, leftExpr, rightExpr ast.Expression) (*u128Slot, string, bool) {
	lw, ls, lok := lo.inferScalarInfo(leftExpr)
	rw, rs, rok := lo.inferScalarInfo(rightExpr)
	peerW, peerS := 0, false
	if lok && rok {
		peerW, peerS = max(lw, rw), ls || rs
	} else if lok {
		peerW, peerS = lw, ls
	} else if rok {
		peerW, peerS = rw, rs
	}
	leftSlot, reason, ok := lo.lowerExpr(leftExpr, peerW, peerS)
	if !ok {
		return nil, reason, false
	}
	if leftSlot.kind == uSlotScalar && peerW == 0 {
		peerW, peerS = leftSlot.width, leftSlot.signed
	}
	rightSlot, reason, ok := lo.lowerExpr(rightExpr, peerW, peerS)
	if !ok {
		return nil, reason, false
	}
	if op == "==" || op == "!=" {
		eq, ok := u128SlotEqual(leftSlot, rightSlot)
		if !ok {
			return nil, fmt.Sprintf("cannot compare %s and %s", leftExpr.String(), rightExpr.String()), false
		}
		if op == "!=" {
			eq = uNot(eq)
		}
		return &u128Slot{kind: uSlotScalar, term: eq, width: 1}, "", true
	}
	if leftSlot.kind != uSlotScalar || rightSlot.kind != uSlotScalar {
		return nil, fmt.Sprintf("ordering %s on non-scalar", op), false
	}
	if leftSlot.signed != rightSlot.signed && leftSlot.width > 1 && rightSlot.width > 1 {
		return nil, "mixed signedness comparison", false
	}
	w := max(leftSlot.width, rightSlot.width)
	signed := leftSlot.signed || rightSlot.signed
	lt := uExtend(leftSlot.term, w, leftSlot.signed)
	rt := uExtend(rightSlot.term, w, rightSlot.signed)
	var cmpOp string
	switch op {
	case "<":
		cmpOp = "ult"
		if signed {
			cmpOp = "slt"
		}
	case "<=":
		cmpOp = "ule"
		if signed {
			cmpOp = "sle"
		}
	case ">":
		cmpOp = "ugt"
		if signed {
			cmpOp = "sgt"
		}
	case ">=":
		cmpOp = "uge"
		if signed {
			cmpOp = "sge"
		}
	}
	return &u128Slot{kind: uSlotScalar, term: uCmp(cmpOp, lt, rt), width: 1}, "", true
}

func (lo *u128Lowerer) lowerMatch(e *ast.MatchExpression, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	if e.Scrutinee == nil || len(e.Arms) == 0 {
		return nil, "empty match", false
	}
	// Fast path for Bool conditional `cond ? t | f`.
	if whenTrue, whenFalse, isBool := u128BoolConditional(e); isBool {
		condSlot, reason, ok := lo.lowerExpr(e.Scrutinee, 1, false)
		if !ok {
			return nil, reason, false
		}
		if condSlot.kind != uSlotScalar || condSlot.width != 1 {
			return nil, "conditional scrutinee is not Bool", false
		}
		cond := condSlot.term
		beforeLocals := lo.snapshotLocals()
		savedPath := lo.pathCond

		lo.pathCond = uBin("and", savedPath, cond)
		tSlot, reason, ok := lo.lowerExpr(whenTrue, expectedW, expectedSigned)
		if !ok {
			lo.pathCond = savedPath
			return nil, reason, false
		}
		thenLocals := lo.snapshotLocals()

		lo.locals = beforeLocals
		lo.pathCond = uBin("and", savedPath, uNot(cond))
		if expectedW == 0 && tSlot.kind == uSlotScalar {
			expectedW, expectedSigned = tSlot.width, tSlot.signed
		}
		fSlot, reason, ok := lo.lowerExpr(whenFalse, expectedW, expectedSigned)
		if !ok {
			lo.pathCond = savedPath
			return nil, reason, false
		}
		elseLocals := lo.snapshotLocals()
		lo.pathCond = savedPath

		if reason, ok := lo.mergeLocals(cond, thenLocals, elseLocals); !ok {
			return nil, reason, false
		}
		merged, ok := u128SlotIte(cond, tSlot, fSlot)
		if !ok {
			return nil, "conditional arms have incompatible types", false
		}
		return merged, "", true
	}

	scrutSlot, reason, ok := lo.lowerExpr(e.Scrutinee, 0, false)
	if !ok {
		return nil, reason, false
	}

	// Match on Result[T, Overflow] (from *_checked_*)
	if scrutSlot.kind == uSlotResult {
		return lo.lowerResultMatch(scrutSlot, e.Arms, expectedW, expectedSigned)
	}

	// Match on scalar (integer / u128 / Bool) with literal, binding, or wildcard patterns.
	if scrutSlot.kind == uSlotScalar {
		return lo.lowerScalarMatch(scrutSlot, e.Arms, expectedW, expectedSigned)
	}

	return nil, "unsupported match scrutinee", false
}

func u128BoolConditional(m *ast.MatchExpression) (whenTrue, whenFalse ast.Expression, ok bool) {
	if m.Scrutinee == nil || len(m.Arms) != 2 {
		return nil, nil, false
	}
	for i, arm := range m.Arms {
		switch p := arm.Pattern.(type) {
		case *ast.LiteralPattern:
			b, isBool := p.Value.(*ast.Boolean)
			if !isBool {
				return nil, nil, false
			}
			if b.Value {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		case *ast.WildcardPattern:
			if i != 1 {
				return nil, nil, false
			}
			if whenTrue == nil {
				whenTrue = arm.Body
			} else {
				whenFalse = arm.Body
			}
		default:
			return nil, nil, false
		}
	}
	return whenTrue, whenFalse, whenTrue != nil && whenFalse != nil
}

func (lo *u128Lowerer) lowerResultMatch(scrut *u128Slot, arms []*ast.MatchArm, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	beforeLocals := lo.snapshotLocals()
	savedPath := lo.pathCond
	remaining := uBoolConst(true)
	var result *u128Slot
	var mergedLocals map[string]*u128Slot

	for _, arm := range arms {
		var armCond *u128Term
		var bindName string
		var bindVal *u128Slot
		switch pat := arm.Pattern.(type) {
		case *ast.VariantPattern:
			if pat.Variant == nil {
				return nil, "unnamed variant pattern", false
			}
			switch pat.Variant.Value {
			case "Ok":
				armCond = scrut.okBit
				if bp, isBind := pat.Payload.(*ast.BindingPattern); isBind && bp.Name != nil && bp.Name.Value != "_" {
					bindName = bp.Name.Value
					bindVal = &u128Slot{kind: uSlotScalar, term: scrut.term, width: scrut.width, signed: scrut.signed}
				}
			case "Err":
				armCond = uNot(scrut.okBit)
				// Err(Overflow) carries a unit/enum tag; only wildcard or unused binder supported.
				if bp, isBind := pat.Payload.(*ast.BindingPattern); isBind && bp.Name != nil && bp.Name.Value != "_" {
					bindName = bp.Name.Value
					bindVal = &u128Slot{kind: uSlotScalar, term: uConstU64(0, 1), width: 1, signed: false}
				}
			default:
				return nil, fmt.Sprintf("unsupported Result variant .%s", pat.Variant.Value), false
			}
		case *ast.WildcardPattern:
			armCond = uBoolConst(true)
		default:
			return nil, fmt.Sprintf("unsupported Result match pattern %T", arm.Pattern), false
		}
		taken := uBin("and", remaining, armCond)
		remaining = uBin("and", remaining, uNot(armCond))

		lo.locals = make(map[string]*u128Slot, len(beforeLocals))
		for k, v := range beforeLocals {
			lo.locals[k] = v.clone()
		}
		if bindName != "" {
			lo.locals[bindName] = bindVal
		}
		lo.pathCond = uBin("and", savedPath, taken)
		armSlot, reason, ok := lo.lowerExpr(arm.Body, expectedW, expectedSigned)
		if !ok {
			lo.pathCond = savedPath
			return nil, reason, false
		}
		if expectedW == 0 && armSlot.kind == uSlotScalar {
			expectedW, expectedSigned = armSlot.width, armSlot.signed
		}
		if bindName != "" {
			if orig, had := beforeLocals[bindName]; had {
				lo.locals[bindName] = orig.clone()
			} else {
				delete(lo.locals, bindName)
			}
		}
		armLocals := lo.snapshotLocals()
		if result == nil {
			result = armSlot
			mergedLocals = armLocals
		} else {
			var okMerge bool
			result, okMerge = u128SlotIte(taken, armSlot, result)
			if !okMerge {
				lo.pathCond = savedPath
				return nil, "match arms have incompatible types", false
			}
			for k, cur := range mergedLocals {
				if next, has := armLocals[k]; has {
					m, ok := u128SlotIte(taken, next, cur)
					if !ok {
						lo.pathCond = savedPath
						return nil, "incompatible local updates in match", false
					}
					mergedLocals[k] = m
				}
			}
		}
	}
	lo.pathCond = savedPath
	lo.locals = mergedLocals
	if remaining.kind != uTermConst || !remaining.val.isZero() {
		lo.recordTrap(remaining)
	}
	return result, "", true
}

func (lo *u128Lowerer) lowerScalarMatch(scrut *u128Slot, arms []*ast.MatchArm, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	beforeLocals := lo.snapshotLocals()
	savedPath := lo.pathCond
	remaining := uBoolConst(true)
	var result *u128Slot
	var mergedLocals map[string]*u128Slot

	for _, arm := range arms {
		var armCond *u128Term
		var bindName string
		switch pat := arm.Pattern.(type) {
		case *ast.WildcardPattern:
			armCond = uBoolConst(true)
		case *ast.BindingPattern:
			armCond = uBoolConst(true)
			if pat.Name != nil && pat.Name.Value != "_" {
				bindName = pat.Name.Value
			}
		case *ast.LiteralPattern:
			litSlot, reason, ok := lo.lowerExpr(pat.Value, scrut.width, scrut.signed)
			if !ok {
				lo.pathCond = savedPath
				return nil, reason, false
			}
			if litSlot.kind != uSlotScalar {
				lo.pathCond = savedPath
				return nil, "non-scalar literal pattern", false
			}
			armCond = uCmp("eq", scrut.term, uExtend(litSlot.term, scrut.width, scrut.signed))
		default:
			lo.pathCond = savedPath
			return nil, fmt.Sprintf("unsupported match pattern %T", arm.Pattern), false
		}
		taken := uBin("and", remaining, armCond)
		remaining = uBin("and", remaining, uNot(armCond))

		lo.locals = make(map[string]*u128Slot, len(beforeLocals))
		for k, v := range beforeLocals {
			lo.locals[k] = v.clone()
		}
		if bindName != "" {
			lo.locals[bindName] = scrut.clone()
		}
		lo.pathCond = uBin("and", savedPath, taken)
		armSlot, reason, ok := lo.lowerExpr(arm.Body, expectedW, expectedSigned)
		if !ok {
			lo.pathCond = savedPath
			return nil, reason, false
		}
		if expectedW == 0 && armSlot.kind == uSlotScalar {
			expectedW, expectedSigned = armSlot.width, armSlot.signed
		}
		if bindName != "" {
			if orig, had := beforeLocals[bindName]; had {
				lo.locals[bindName] = orig.clone()
			} else {
				delete(lo.locals, bindName)
			}
		}
		armLocals := lo.snapshotLocals()
		if result == nil {
			result = armSlot
			mergedLocals = armLocals
		} else {
			var okMerge bool
			result, okMerge = u128SlotIte(taken, armSlot, result)
			if !okMerge {
				lo.pathCond = savedPath
				return nil, "match arms have incompatible types", false
			}
			for k, cur := range mergedLocals {
				if next, has := armLocals[k]; has {
					m, ok := u128SlotIte(taken, next, cur)
					if !ok {
						lo.pathCond = savedPath
						return nil, "incompatible local updates in match", false
					}
					mergedLocals[k] = m
				}
			}
		}
	}
	lo.pathCond = savedPath
	lo.locals = mergedLocals
	if remaining.kind != uTermConst || !remaining.val.isZero() {
		lo.recordTrap(remaining)
	}
	return result, "", true
}

func (lo *u128Lowerer) lowerRecordLiteral(e *ast.RecordLiteral) (*u128Slot, string, bool) {
	fields := make(map[string]*u128Slot, len(e.FieldOrder))
	order := make([]string, 0, len(e.FieldOrder))
	var declRec *ast.RecordLiteral
	if e.TypeName != nil {
		declRec = lo.decls.Records[e.TypeName.Value]
	}
	fieldType := map[string]ast.Expression{}
	if declRec != nil {
		for _, f := range declRec.FieldOrder {
			fieldType[f.Name] = f.Value
		}
	}
	for _, f := range e.FieldOrder {
		expW, expS := 0, false
		if ft, has := fieldType[f.Name]; has {
			if ident, isIdent := ft.(*ast.Identifier); isIdent {
				if w, s, ok := u128ScalarInfo(ident.Value); ok {
					expW, expS = w, s
				}
			}
		}
		slot, reason, ok := lo.lowerExpr(f.Value, expW, expS)
		if !ok {
			return nil, reason, false
		}
		fields[f.Name] = slot
		order = append(order, f.Name)
	}
	typeName := ""
	if e.TypeName != nil {
		typeName = e.TypeName.Value
	}
	return &u128Slot{kind: uSlotRecord, typeName: typeName, fields: fields, order: order}, "", true
}

// constructedRefinement says whether call constructs one of the program's
// refinements, as the checker resolved the call (ast.CallBinding) and
// never by its callee's spelling. A refinement may take the name of a
// primitive type (compiler/e2e_refinement_globals_test.go), and `u8(x)` is
// then its construction: x where the predicate holds and a trap elsewhere
// (docs/spec/20-types.md section 12), not the builtin conversion. A call
// the checker resolved to anything else, the builtin above all,
// constructs none. In a tree no checker typed, a callee that spells both
// a refinement and a builtin is refused (reason), and one under a name of
// its own is found by that name (lowerCall, step 4).
func (lo *u128Lowerer) constructedRefinement(call *ast.InvocationExpression, name string) (guard asm.Guard, constructs bool, reason string) {
	guard, declared := lo.guards[name]
	switch {
	case call.CheckedBinding == ast.CallRefinement && declared:
		return guard, true, ""
	case call.CheckedBinding == ast.CallRefinement:
		return asm.Guard{}, false, fmt.Sprintf("a construction of the refinement %s, which the decider was not given", name)
	case call.CheckedBinding == ast.CallUnresolved && declared && u128BuiltinCallee(name):
		return asm.Guard{}, false, fmt.Sprintf("a call of %s, which spells both a refinement and a builtin, in a tree no checker typed", name)
	}
	return asm.Guard{}, false, ""
}

// u128BuiltinCallee reports a callee that the builtin steps of lowerCall
// read by its spelling: a primitive constructor, a conversion, or an
// arithmetic form.
func u128BuiltinCallee(name string) bool {
	if _, _, isPrim := u128ScalarInfo(name); isPrim && name != "Bool" {
		return true
	}
	if _, _, _, isConv := typechecker.ConversionParts(name); isConv {
		return true
	}
	_, _, _, isArith := typechecker.ArithmeticParts(name)
	return isArith
}

// primitiveTypeSpelling reports a name that a type position reads as a
// primitive type even where a refinement takes it: the checker resolves a
// primitive's spelling before any declared type (typechecker
// parseTypeExpression, whose names typechecker.ConstructorTypeName lists),
// so `y: u8` under `u8: type = u128 where value > 5` is a byte
// (compiler/e2e_refinement_globals_test.go) and owes the refinement's
// predicate nothing.
func primitiveTypeSpelling(name string) bool {
	return name == "Bool" || typechecker.ConstructorTypeName(name)
}

// lowerRefinementConstruction lowers R(x): x at R's base, with a trap
// where R's predicate fails (docs/spec/20-types.md section 12).
func (lo *u128Lowerer) lowerRefinementConstruction(name string, guard asm.Guard, call *ast.InvocationExpression) (*u128Slot, string, bool) {
	if len(call.Arguments) != 1 {
		return nil, fmt.Sprintf("%s expects 1 argument", name), false
	}
	baseW, baseS := 0, false
	if baseIdent, ok := guard.Base.(*ast.Identifier); ok {
		baseW, baseS, _ = u128ScalarInfo(baseIdent.Value)
	}
	argSlot, reason, ok := lo.lowerExpr(call.Arguments[0], baseW, baseS)
	if !ok {
		return nil, reason, false
	}
	pred, reason, ok := lo.evalGuardPredicate(guard.Predicate, argSlot)
	if !ok {
		return nil, reason, false
	}
	lo.recordTrap(uNot(pred))
	return argSlot, "", true
}

func (lo *u128Lowerer) lowerCall(call *ast.InvocationExpression, expectedW int, expectedSigned bool) (*u128Slot, string, bool) {
	fnIdent, isIdent := call.Function.(*ast.Identifier)
	if !isIdent {
		return nil, fmt.Sprintf("unsupported call target %T", call.Function), false
	}
	name := fnIdent.Value
	if guard, constructs, reason := lo.constructedRefinement(call, name); reason != "" {
		return nil, reason, false
	} else if constructs {
		return lo.lowerRefinementConstruction(name, guard, call)
	}

	// 1. Primitive constructors: u8(x)..u128(x), i8(x)..i64(x).
	if targetW, targetSigned, isPrim := u128ScalarInfo(name); isPrim && name != "Bool" {
		if len(call.Arguments) != 1 {
			return nil, fmt.Sprintf("%s expects 1 argument", name), false
		}
		argSlot, reason, ok := lo.lowerExpr(call.Arguments[0], targetW, targetSigned)
		if !ok {
			return nil, reason, false
		}
		if argSlot.kind != uSlotScalar {
			return nil, fmt.Sprintf("%s expects scalar argument", name), false
		}
		// Widening constructor: zero-extend unsigned sources, sign-extend signed sources.
		t := uExtend(argSlot.term, targetW, argSlot.signed)
		return &u128Slot{kind: uSlotScalar, term: t, width: targetW, signed: targetSigned}, "", true
	}

	// 2. Explicit conversion builtins: {target}_{trunc|saturating|bits|checked}_{source}(x).
	if target, op, source, isConv := typechecker.ConversionParts(name); isConv {
		return lo.lowerConversion(name, target, op, source, call.Arguments)
	}

	// 3. Explicit checked/saturating/trapping arithmetic builtins: {type}_{op}_{kind}(a, b).
	if prim, op, kind, isArith := typechecker.ArithmeticParts(name); isArith {
		return lo.lowerArithmeticBuiltin(name, prim, op, kind, call.Arguments)
	}

	// 4. Refinement constructor R(x) under a name no builtin spells, in a
	// tree no checker typed (constructedRefinement answers for a checked
	// one, before the steps above).
	if guard, isGuard := lo.guards[name]; isGuard {
		return lo.lowerRefinementConstruction(name, guard, call)
	}

	// 5. User / stdlib function inlining.
	callee := lo.functions[name]
	if callee == nil || callee.Body == nil {
		return nil, fmt.Sprintf("call to unknown function %s", name), false
	}
	if lo.inCall[name] {
		return nil, fmt.Sprintf("recursive call to %s", name), false
	}
	if lo.callDepth >= u128MaxCallDepth {
		return nil, fmt.Sprintf("call depth exceeded at %s", name), false
	}
	if len(call.Arguments) != len(callee.Parameters) {
		return nil, fmt.Sprintf("wrong argument count for %s", name), false
	}
	args := make([]*u128Slot, len(call.Arguments))
	for i, argExpr := range call.Arguments {
		pW, pS := 0, false
		if pIdent, ok := callee.Parameters[i].Type.(*ast.Identifier); ok {
			pW, pS, _ = u128ScalarInfo(pIdent.Value)
		}
		slot, reason, ok := lo.lowerExpr(argExpr, pW, pS)
		if !ok {
			return nil, reason, false
		}
		if pW > 0 && slot.kind == uSlotScalar && slot.width != pW {
			slot = &u128Slot{kind: uSlotScalar, term: uExtend(slot.term, pW, pS), width: pW, signed: pS}
		}
		args[i] = slot
	}
	retW, retS := expectedW, expectedSigned
	if callee.ReturnType != nil {
		if retIdent, ok := callee.ReturnType.(*ast.Identifier); ok {
			if w, s, scalar := u128ScalarInfo(retIdent.Value); scalar {
				retW, retS = w, s
			}
		}
	}
	savedLocals := lo.locals
	lo.locals = make(map[string]*u128Slot, len(callee.Parameters))
	for i, p := range callee.Parameters {
		lo.locals[p.Name.Value] = args[i]
	}
	lo.inCall[name] = true
	lo.callDepth++
	res, reason, ok := lo.lowerExpr(callee.Body, retW, retS)
	lo.callDepth--
	delete(lo.inCall, name)
	lo.locals = savedLocals
	if !ok {
		return nil, fmt.Sprintf("call to %s: %s", name, reason), false
	}
	return res, "", true
}

func (lo *u128Lowerer) lowerConversion(name, target, op, source string, args []ast.Expression) (*u128Slot, string, bool) {
	if typechecker.IsFloatName(target) || typechecker.IsFloatName(source) ||
		typechecker.IsStorageFloatName(target) || typechecker.IsStorageFloatName(source) {
		return nil, fmt.Sprintf("float conversion %s", name), false
	}
	if len(args) != 1 {
		return nil, fmt.Sprintf("%s expects 1 argument", name), false
	}
	srcW, srcS, srcOk := u128ScalarInfo(source)
	tgtW, tgtS, tgtOk := u128ScalarInfo(target)
	if !srcOk || !tgtOk {
		return nil, fmt.Sprintf("unsupported conversion %s", name), false
	}
	argSlot, reason, ok := lo.lowerExpr(args[0], srcW, srcS)
	if !ok {
		return nil, reason, false
	}
	if argSlot.kind != uSlotScalar {
		return nil, fmt.Sprintf("%s requires scalar operand", name), false
	}
	val := uExtend(argSlot.term, srcW, srcS)

	switch op {
	case "trunc":
		return &u128Slot{kind: uSlotScalar, term: uTrunc(val, tgtW), width: tgtW, signed: tgtS}, "", true

	case "bits":
		if srcW != tgtW {
			return nil, fmt.Sprintf("bits conversion width mismatch %s", name), false
		}
		return &u128Slot{kind: uSlotScalar, term: val, width: tgtW, signed: tgtS}, "", true

	case "saturating":
		return lo.lowerSaturatingConv(val, srcW, srcS, tgtW, tgtS), "", true

	case "checked":
		inRange := lo.convInRange(val, srcW, srcS, tgtW, tgtS)
		return &u128Slot{
			kind:   uSlotResult,
			okBit:  inRange,
			term:   uTrunc(val, tgtW),
			width:  tgtW,
			signed: tgtS,
		}, "", true
	}
	return nil, fmt.Sprintf("unsupported conversion op %s", name), false
}

func (lo *u128Lowerer) lowerSaturatingConv(val *u128Term, srcW int, srcS bool, tgtW int, tgtS bool) *u128Slot {
	if !srcS && !tgtS {
		// Unsigned -> unsigned.
		if tgtW >= srcW {
			return &u128Slot{kind: uSlotScalar, term: uZext(val, tgtW), width: tgtW, signed: false}
		}
		maxT := u128Mask(tgtW)
		tooHigh := uCmp("ugt", val, uConst(maxT, srcW))
		clamped := uIte(tooHigh, uConst(maxT, tgtW), uTrunc(val, tgtW))
		return &u128Slot{kind: uSlotScalar, term: clamped, width: tgtW, signed: false}
	}
	if srcS && !tgtS {
		// Signed -> unsigned.
		neg := uCmp("slt", val, uConstU64(0, srcW))
		maxT := u128Mask(tgtW)
		if tgtW >= srcW-1 {
			clamped := uIte(neg, uConstU64(0, tgtW), uZext(val, tgtW))
			return &u128Slot{kind: uSlotScalar, term: clamped, width: tgtW, signed: false}
		}
		tooHigh := uCmp("sgt", val, uConst(maxT, srcW))
		clamped := uIte(neg, uConstU64(0, tgtW), uIte(tooHigh, uConst(maxT, tgtW), uTrunc(val, tgtW)))
		return &u128Slot{kind: uSlotScalar, term: clamped, width: tgtW, signed: false}
	}
	if !srcS && tgtS {
		// Unsigned -> signed.
		maxT := u128Mask(tgtW - 1)
		if srcW < tgtW {
			return &u128Slot{kind: uSlotScalar, term: uZext(val, tgtW), width: tgtW, signed: true}
		}
		tooHigh := uCmp("ugt", val, uConst(maxT, srcW))
		clamped := uIte(tooHigh, uConst(maxT, tgtW), uTrunc(val, tgtW))
		return &u128Slot{kind: uSlotScalar, term: clamped, width: tgtW, signed: true}
	}
	// Signed -> signed.
	if tgtW >= srcW {
		return &u128Slot{kind: uSlotScalar, term: uSext(val, tgtW), width: tgtW, signed: true}
	}
	maxT := u128Mask(tgtW - 1)
	minT := u128SignBit(tgtW)
	minInSrc := minT.sext(tgtW, srcW)
	tooHigh := uCmp("sgt", val, uConst(maxT, srcW))
	tooLow := uCmp("slt", val, uConst(minInSrc, srcW))
	clamped := uIte(tooHigh, uConst(maxT, tgtW), uIte(tooLow, uConst(minT, tgtW), uTrunc(val, tgtW)))
	return &u128Slot{kind: uSlotScalar, term: clamped, width: tgtW, signed: true}
}

func (lo *u128Lowerer) convInRange(val *u128Term, srcW int, srcS bool, tgtW int, tgtS bool) *u128Term {
	if !srcS && !tgtS {
		if tgtW >= srcW {
			return uBoolConst(true)
		}
		return uCmp("ule", val, uConst(u128Mask(tgtW), srcW))
	}
	if srcS && !tgtS {
		nonNeg := uCmp("sge", val, uConstU64(0, srcW))
		if tgtW >= srcW-1 {
			return nonNeg
		}
		return uBin("and", nonNeg, uCmp("sle", val, uConst(u128Mask(tgtW), srcW)))
	}
	if !srcS && tgtS {
		if srcW < tgtW {
			return uBoolConst(true)
		}
		return uCmp("ule", val, uConst(u128Mask(tgtW-1), srcW))
	}
	if tgtW >= srcW {
		return uBoolConst(true)
	}
	maxT := u128Mask(tgtW - 1)
	minInSrc := u128SignBit(tgtW).sext(tgtW, srcW)
	return uBin("and", uCmp("sle", val, uConst(maxT, srcW)), uCmp("sge", val, uConst(minInSrc, srcW)))
}

func (lo *u128Lowerer) lowerArithmeticBuiltin(name, prim, op, kind string, args []ast.Expression) (*u128Slot, string, bool) {
	if len(args) != 2 {
		return nil, fmt.Sprintf("%s expects 2 arguments", name), false
	}
	w, signed, ok := u128ScalarInfo(prim)
	if !ok || w > 64 {
		return nil, fmt.Sprintf("unsupported arithmetic builtin %s", name), false
	}
	aSlot, reason, ok := lo.lowerExpr(args[0], w, signed)
	if !ok {
		return nil, reason, false
	}
	bSlot, reason, ok := lo.lowerExpr(args[1], w, signed)
	if !ok {
		return nil, reason, false
	}
	if aSlot.kind != uSlotScalar || bSlot.kind != uSlotScalar {
		return nil, fmt.Sprintf("%s requires scalar operands", name), false
	}
	a := uExtend(aSlot.term, w, signed)
	b := uExtend(bSlot.term, w, signed)

	// Compute exact result in wide width (w+1 for add/sub, 2*w for mul; both <= 128!).
	wideW := min(128, w*2)
	if wideW < w+1 {
		wideW = w + 1
	}
	wa := uExtend(a, wideW, signed)
	wb := uExtend(b, wideW, signed)
	var wideRes *u128Term
	switch kind {
	case "add":
		wideRes = uBin("add", wa, wb)
	case "sub":
		wideRes = uBin("sub", wa, wb)
	case "mul":
		wideRes = uBin("mul", wa, wb)
	default:
		return nil, fmt.Sprintf("unsupported arithmetic kind %s", kind), false
	}
	wrapped := uTrunc(wideRes, w)

	var overflow, underflow *u128Term
	if !signed {
		// Unsigned overflow check.
		switch kind {
		case "add":
			// Exact sum > max(w)
			overflow = uCmp("ugt", wideRes, uConst(u128Mask(w), wideW))
			underflow = uBoolConst(false)
		case "sub":
			// Underflow iff a < b
			overflow = uBoolConst(false)
			underflow = uCmp("ult", a, b)
		case "mul":
			overflow = uCmp("ugt", wideRes, uConst(u128Mask(w), wideW))
			underflow = uBoolConst(false)
		}
	} else {
		maxT := u128Mask(w - 1)
		minT := u128SignBit(w).sext(w, wideW)
		if kind == "add" || kind == "sub" {
			// For w == 64, wideW == 128 has room for signed exact add/sub!
			overflow = uCmp("sgt", wideRes, uConst(maxT, wideW))
			underflow = uCmp("slt", wideRes, uConst(minT, wideW))
		} else {
			// Signed mul: wideW == 2*w (for w=64, 128-bit signed exact product fits in 128 bits!).
			overflow = uCmp("sgt", wideRes, uConst(maxT, wideW))
			underflow = uCmp("slt", wideRes, uConst(minT, wideW))
		}
	}
	oob := uBin("or", overflow, underflow)

	switch op {
	case "trapping":
		lo.recordTrap(oob)
		return &u128Slot{kind: uSlotScalar, term: wrapped, width: w, signed: signed}, "", true
	case "saturating":
		var clamped *u128Term
		if !signed {
			clamped = uIte(overflow, uConst(u128Mask(w), w), uIte(underflow, uConstU64(0, w), wrapped))
		} else {
			clamped = uIte(overflow, uConst(u128Mask(w-1), w), uIte(underflow, uConst(u128SignBit(w), w), wrapped))
		}
		return &u128Slot{kind: uSlotScalar, term: clamped, width: w, signed: signed}, "", true
	case "checked":
		return &u128Slot{kind: uSlotResult, okBit: uNot(oob), term: wrapped, width: w, signed: signed}, "", true
	}
	return nil, fmt.Sprintf("unsupported arithmetic op %s", op), false
}

// --- Concrete evaluation & deterministic witness refutation ---------------

func evalU128Term(t *u128Term, env map[string]u128Val, memo map[*u128Term]u128Val) u128Val {
	if v, ok := memo[t]; ok {
		return v
	}
	var out u128Val
	switch t.kind {
	case uTermConst:
		out = t.val
	case uTermParam:
		out = env[t.name].mask(t.width)
	case uTermUnary:
		a := evalU128Term(t.left, env, memo)
		switch t.op {
		case "not":
			out = a.not(t.width)
		case "neg":
			out = a.neg(t.width)
		case "zext":
			out = a.zext(t.left.width, t.width)
		case "sext":
			out = a.sext(t.left.width, t.width)
		case "trunc":
			out = a.mask(t.width)
		}
	case uTermBinary:
		// Short-circuit 1-bit Boolean connectives so dead branches with division
		// by zero do not affect evaluation (traps are checked separately).
		if t.width == 1 && t.op == "and" {
			l := evalU128Term(t.left, env, memo)
			if l.Lo&1 == 0 {
				out = u128Val{}
				break
			}
			out = evalU128Term(t.right, env, memo)
			break
		}
		if t.width == 1 && t.op == "or" {
			l := evalU128Term(t.left, env, memo)
			if l.Lo&1 != 0 {
				out = u128Val{Lo: 1}
				break
			}
			out = evalU128Term(t.right, env, memo)
			break
		}
		l := evalU128Term(t.left, env, memo)
		r := evalU128Term(t.right, env, memo)
		switch t.op {
		case "add":
			out = l.add(r, t.width)
		case "sub":
			out = l.sub(r, t.width)
		case "mul":
			out = l.mul(r, t.width)
		case "and":
			out = l.and(r, t.width)
		case "or":
			out = l.or(r, t.width)
		case "xor":
			out = l.xor(r, t.width)
		case "shl":
			if r.Hi == 0 && r.Lo < uint64(t.width) {
				out = l.shl(uint(r.Lo), t.width)
			}
		case "lshr":
			if r.Hi == 0 && r.Lo < uint64(t.width) {
				out = l.lshr(uint(r.Lo), t.width)
			}
		case "ashr":
			if r.Hi == 0 && r.Lo < uint64(t.width) {
				out = l.ashr(uint(r.Lo), t.width)
			}
		case "udiv":
			out, _ = l.udiv(r, t.width)
		case "urem":
			out, _ = l.urem(r, t.width)
		case "sdiv":
			out, _ = l.sdiv(r, t.width)
		case "srem":
			out, _ = l.srem(r, t.width)
		}
	case uTermCmp:
		l := evalU128Term(t.left, env, memo)
		r := evalU128Term(t.right, env, memo)
		w := t.left.width
		var b bool
		switch t.op {
		case "eq":
			b = l.eq(r)
		case "ne":
			b = !l.eq(r)
		case "ult":
			b = l.lt(r)
		case "ule":
			b = l.ule(r)
		case "ugt":
			b = r.lt(l)
		case "uge":
			b = r.ule(l)
		case "slt":
			b = l.slt(r, w)
		case "sle":
			b = !r.slt(l, w)
		case "sgt":
			b = r.slt(l, w)
		case "sge":
			b = !l.slt(r, w)
		}
		if b {
			out = u128Val{Lo: 1}
		}
	case uTermIte:
		c := evalU128Term(t.cond, env, memo)
		if c.Lo&1 != 0 {
			out = evalU128Term(t.left, env, memo)
		} else {
			out = evalU128Term(t.right, env, memo)
		}
	}
	memo[t] = out
	return out
}

func (l *u128Lowered) describeEnv(env map[string]u128Val) string {
	parts := make([]string, 0, len(l.names))
	for _, name := range l.names {
		info := l.params[name]
		parts = append(parts, name+"="+env[name].format(info.width, info.signed))
	}
	return strings.Join(parts, ", ")
}

func (l *u128Lowered) checkConcrete(env map[string]u128Val) (refuted bool, trapped bool) {
	memo := map[*u128Term]u128Val{}
	if l.assume != nil && evalU128Term(l.assume, env, memo).Lo&1 == 0 {
		return false, false
	}
	for _, tr := range l.traps {
		if evalU128Term(tr, env, memo).Lo&1 != 0 {
			return true, true
		}
	}
	if evalU128Term(l.claim, env, memo).Lo&1 == 0 {
		return true, false
	}
	return false, false
}

func u128BoundaryValues(w int) []u128Val {
	m := u128Mask(w)
	sb := u128SignBit(w)
	raw := []u128Val{
		{Lo: 0}, {Lo: 1}, {Lo: 2}, {Lo: 3},
		{Lo: 7}, {Lo: 8}, {Lo: 15}, {Lo: 16},
		{Lo: 31}, {Lo: 32}, {Lo: 63}, {Lo: 64}, {Lo: 65},
		{Lo: 127}, {Lo: 128}, {Lo: 129}, {Lo: 255}, {Lo: 256},
		{Lo: ^uint64(0) - 1}, {Lo: ^uint64(0)},
		{Hi: 1, Lo: 0}, {Hi: 1, Lo: 1},
		sb.sub(u128Val{Lo: 1}, w), sb,
		m.sub(u128Val{Lo: 1}, w), m,
	}
	seen := make(map[u128Val]bool, len(raw))
	out := make([]u128Val, 0, len(raw))
	for _, v := range raw {
		v = v.mask(w)
		if !seen[v] {
			seen[v] = true
			out = append(out, v)
		}
	}
	return out
}

func (l *u128Lowered) witnessRefutation() (asm.Decision, bool) {
	tryEnv := func(env map[string]u128Val) (asm.Decision, bool) {
		refuted, trapped := l.checkConcrete(env)
		if !refuted {
			return asm.Decision{}, false
		}
		if trapped {
			return asm.Decision{Kind: asm.DecisionRefuted, Message: asm.TrapRefutation(l.describeEnv(env))}, true
		}
		return asm.Decision{Kind: asm.DecisionRefuted, Message: "counterexample " + l.describeEnv(env)}, true
	}

	if len(l.names) == 0 {
		return tryEnv(map[string]u128Val{})
	}

	env := make(map[string]u128Val, len(l.names))

	// 1. All-equal boundary sweep.
	allBounds := u128BoundaryValues(128)
	for _, b := range allBounds {
		for _, name := range l.names {
			env[name] = b.mask(l.params[name].width)
		}
		if d, ok := tryEnv(env); ok {
			return d, true
		}
	}

	// 2. Single-parameter sweeps with other parameters fixed to 0, 1, or max.
	for _, base := range []u128Val{{Lo: 0}, {Lo: 1}, {Hi: ^uint64(0), Lo: ^uint64(0)}} {
		for _, target := range l.names {
			for _, name := range l.names {
				env[name] = base.mask(l.params[name].width)
			}
			for _, v := range u128BoundaryValues(l.params[target].width) {
				env[target] = v
				if d, ok := tryEnv(env); ok {
					return d, true
				}
			}
		}
	}

	// 3. Pairwise boundary grid for up to 2 parameters (fast & catches edge pairs).
	if len(l.names) == 2 {
		n0, n1 := l.names[0], l.names[1]
		b0 := u128BoundaryValues(l.params[n0].width)
		b1 := u128BoundaryValues(l.params[n1].width)
		for _, v0 := range b0 {
			env[n0] = v0
			for _, v1 := range b1 {
				env[n1] = v1
				if d, ok := tryEnv(env); ok {
					return d, true
				}
			}
		}
	}

	// 4. Seeded deterministic pseudo-random 128-bit probes (SplitMix64).
	state := uint64(0x9e3779b97f4a7c15)
	next64 := func() uint64 {
		state += 0x9e3779b97f4a7c15
		z := state
		z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
		z = (z ^ (z >> 27)) * 0x94d049bb133111eb
		return z ^ (z >> 31)
	}
	for range 128 {
		for _, name := range l.names {
			w := l.params[name].width
			v := u128Val{Hi: next64(), Lo: next64()}.mask(w)
			env[name] = v
		}
		if d, ok := tryEnv(env); ok {
			return d, true
		}
	}

	return asm.Decision{}, false
}
