package codegen

import (
	"fmt"
	"math"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

type bytePack struct {
	width  string
	lanes  int
	view   *ast.Identifier
	first  ast.Expression
	proven bool
}

// matchBytePack recognizes a complete little-endian byte pack over one u8
// view and a side-effect-free offset, `src[o + K] .. src[o + K + L - 1]`
// for a literal base `K`. One range check subsumes the original per-byte
// checks, and when the checker proved every byte in range
// (typechecker/extents.go) the `_proven` twin carries none. Byte accesses
// retain portable alignment and alias semantics; the native compiler can
// combine them into an unaligned word load.
func (cg *CodeGenerator) matchBytePack(expr *ast.InfixExpression, tc *typechecker.TypeChecker) (bytePack, bool) {
	if expr.Operator != "|" {
		return bytePack{}, false
	}
	var terms [8]ast.Expression
	lanes := 0
	var collect func(ast.Expression, int) bool
	collect = func(e ast.Expression, depth int) bool {
		if lanes == len(terms) || depth == len(terms) {
			return false
		}
		if op, ok := e.(*ast.InfixExpression); ok && op.Operator == "|" {
			return collect(op.Left, depth+1) && collect(op.Right, depth+1)
		}
		terms[lanes] = e
		lanes++
		return true
	}
	if !collect(expr, 0) || lanes != 4 && lanes != 8 {
		return bytePack{}, false
	}
	width := fmt.Sprintf("u%d", lanes*8)
	var view, offset *ast.Identifier
	base := int64(0)
	proven := tc != nil
	var first ast.Expression
	for lane, term := range terms[:lanes] {
		// Lane 0 is `uW(src[o]) << uW(0)`, or — the identity shift removed by
		// the post-specialization canonicalizer (compiler/canonical_integer.go)
		// — the cast alone.
		packed := term
		if shift, isShift := term.(*ast.InfixExpression); isShift && shift.Operator == "<<" {
			if !bytePackConstant(shift.Right, width, int64(lane*8)) {
				return bytePack{}, false
			}
			packed = shift.Left
		} else if lane != 0 {
			return bytePack{}, false
		}
		cast, ok := packed.(*ast.InvocationExpression)
		if !ok || len(cast.Arguments) != 1 || !bytePackName(cast.Function, width) {
			return bytePack{}, false
		}
		var container, index ast.Expression
		var token token.Token
		switch access := cast.Arguments[0].(type) {
		case *ast.IndexExpression:
			if access.Dot {
				return bytePack{}, false
			}
			container, index, token = access.Left, access.Index, access.Token
		case *ast.InvocationExpression:
			if !isCoreIndex(access) {
				return bytePack{}, false
			}
			container, index, token = access.Arguments[0], access.Arguments[1], access.Token
		default:
			return bytePack{}, false
		}
		if lane == 0 {
			first = index
		}
		v, ok := container.(*ast.Identifier)
		if !ok {
			return bytePack{}, false
		}
		info := cg.localContainerOf(v)
		if info.kind != containerView || info.element != "u8" {
			return bytePack{}, false
		}
		// Lane 0's index is `o + u32(K)`, or the bare offset `o` once the
		// canonicalizer removed `+ u32(0)` (K = 0).
		if o, bare := index.(*ast.Identifier); bare && lane == 0 {
			view, offset, base = v, o, 0
			if proven && !tc.IndexProven(token) {
				proven = false
			}
			continue
		}
		add, ok := index.(*ast.InfixExpression)
		if !ok || add.Operator != "+" {
			return bytePack{}, false
		}
		if tc != nil {
			if addWidth, hasWidth := tc.ArithmeticType(add.Token); hasWidth && addWidth != "u32" && addWidth != "u64" {
				return bytePack{}, false
			}
		}
		if lane == 0 {
			k, isConst := bytePackLiteral(add.Right, "u32")
			if !isConst || k < 0 || k > math.MaxUint32-int64(lanes-1) {
				return bytePack{}, false
			}
			base = k
		} else if !bytePackConstant(add.Right, "u32", base+int64(lane)) {
			return bytePack{}, false
		}
		if proven && !tc.IndexProven(token) {
			proven = false
		}
		o, ok := add.Left.(*ast.Identifier)
		if !ok || (lane != 0 && (v.Value != view.Value || o.Value != offset.Value)) {
			return bytePack{}, false
		}
		view, offset = v, o
	}
	return bytePack{width: width, lanes: lanes, view: view, first: first, proven: proven}, true
}

func (cg *CodeGenerator) emitBytePack(expr *ast.InfixExpression, tc *typechecker.TypeChecker) bool {
	pack, ok := cg.matchBytePack(expr, tc)
	if !ok {
		return false
	}
	width := pack.width
	name := "oak_byte_pack_le_" + width
	if pack.proven {
		name += "_proven"
	}
	var body strings.Builder
	fmt.Fprintf(&body, "static inline %s %s(oak_view_u8 src, u64 off) {\n", width, name)
	if pack.proven {
		body.WriteString("  /* every byte proven in range by the checker (Oak.Extents): no check */\n")
	} else {
		fmt.Fprintf(&body, "  if (off > (u64)src.len || %du > (u64)src.len - off) { __builtin_trap(); }\n", pack.lanes)
	}
	body.WriteString("  const u8 *p = src.base + off;\n  return ")
	for lane := range pack.lanes {
		if lane != 0 {
			body.WriteString(" | ")
		}
		fmt.Fprintf(&body, "((%s)p[%d] << %d)", width, lane, lane*8)
	}
	body.WriteString(";\n}\n\n")
	cg.sliceHelpers[name] = body.String()
	cg.output.WriteString(name + "( ")
	cg.emitExpressionFragment(pack.view, tc)
	cg.output.WriteString(", ")
	// The source can wrap its first index back into the view. Widen for
	// the helper argument only after evaluating that index at its Oak width.
	cg.emitExpressionFragment(pack.first, tc)
	cg.output.WriteString(" )")
	return true
}

// bytePackLiteral reads a width-typed literal constructor `u32(K)`.
func bytePackLiteral(expr ast.Expression, width string) (int64, bool) {
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 || !bytePackName(call.Function, width) {
		return 0, false
	}
	literal, ok := call.Arguments[0].(*ast.IntegerLiteral)
	if !ok {
		return 0, false
	}
	return literal.Value, true
}

func bytePackName(expr ast.Expression, name string) bool {
	id, ok := expr.(*ast.Identifier)
	return ok && id.Value == name
}

func bytePackConstant(expr ast.Expression, width string, value int64) bool {
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || len(call.Arguments) != 1 || !bytePackName(call.Function, width) {
		return false
	}
	literal, ok := call.Arguments[0].(*ast.IntegerLiteral)
	return ok && literal.Value == value
}
