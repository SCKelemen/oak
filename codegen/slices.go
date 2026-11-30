package codegen

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Only lowering marks these calls intrinsic. Source functions and callbacks
// may use either name.
func isCoreIndex(call *ast.InvocationExpression) bool {
	id, ok := call.Function.(*ast.Identifier)
	return ok && call.CheckedBinding == ast.CallIntrinsic && id.Value == "core_index" && len(call.Arguments) == 2
}

func isCoreSlice(call *ast.InvocationExpression) bool {
	id, ok := call.Function.(*ast.Identifier)
	return ok && call.CheckedBinding == ast.CallIntrinsic && id.Value == "core_slice" && (len(call.Arguments) == 2 || len(call.Arguments) == 3)
}

// emitBorrowedSlice handles view/span subslicing with one evaluation per operand.
// Helper definitions are inserted after typedefs and before function prototypes.
func (cg *CodeGenerator) emitBorrowedSlice(call *ast.InvocationExpression, tc *typechecker.TypeChecker) bool {
	info := cg.localContainerOf(call.Arguments[0])
	if info.kind == containerOwnedArray {
		return cg.emitOwnedArraySlice(call, info, tc)
	}
	kind := "view"
	if info.kind == containerSpan {
		kind = "span"
	} else if info.kind != containerView {
		return false
	}
	// The view/span typedef is named by the mangled element (elementIdent),
	// which differs from the element's own C name for a record of a library
	// package (`oak_sync__Once` is the record, `oak_span_oak_sync_Once` its
	// span).
	ctype := fmt.Sprintf("oak_%s_%s", kind, cg.elementIdent(info.element))
	name := fmt.Sprintf("oak_%s_slice_%s", kind, cg.elementIdent(info.element))
	signature := "u64 low, u64 high"
	bindHigh := ""
	if len(call.Arguments) == 2 {
		name = fmt.Sprintf("oak_%s_suffix_%s", kind, cg.elementIdent(info.element))
		signature = "u64 low"
		bindHigh = "  u64 high = value.len;\n"
	}
	cg.sliceHelpers[name] = fmt.Sprintf(`static inline %s %s(%s value, %s) {
%s  if (low > high || high > (u64)value.len) { __builtin_trap(); }
  %s result = { low == 0 ? value.base : value.base + low, (u32)(high - low) };
  return result;
}

`, ctype, name, ctype, signature, bindHigh, ctype)
	cg.output.WriteString(name + "( ")
	cg.emitExpressionFragment(call.Arguments[0], tc)
	for _, bound := range call.Arguments[1:] {
		cg.output.WriteString(", (u64)( ")
		cg.emitExpressionFragment(bound, tc)
		cg.output.WriteString(" )")
	}
	cg.output.WriteString(" )")
	return true
}

// emitOwnedArraySlice lowers arr[lo:hi] over an owned array to a view over
// the wrapper's storage: a compound literal, so the slice is a value in any
// expression position (an argument, not only a declaration initializer).
// The bounds are checked against the static length before the pointer is
// formed; out of range traps, never a dangling or oversized view.
func (cg *CodeGenerator) emitOwnedArraySlice(call *ast.InvocationExpression, info localContainer, tc *typechecker.TypeChecker) bool {
	// The view typedef must already be placed (a slice flows into a []T
	// position, which the type pre-pass emitted); a body is no place for a
	// typedef, so an unplaced view type fails closed.
	viewType := fmt.Sprintf("oak_view_%s", cg.elementIdent(info.element))
	if !cg.types[viewType] {
		cg.output.WriteString("OAK_UNSUPPORTED_SLICE_VIEW_TYPE")
		return true
	}
	// One call checks the bounds and forms the view, so each bound is
	// evaluated once (docs/spec/10-syntax.md section 3d). Spelled twice,
	// once for the check and once for the length, an effectful bound ran
	// twice: `a[u32(0):next()]` checked 4 and took 4096 elements of 4.
	name := fmt.Sprintf("oak_arr_slice_%s", cg.elementIdent(info.element))
	cg.sliceHelpers[name] = fmt.Sprintf(`static inline %s %s(%s *base, u64 low, u64 high, u64 len) {
  if (low > high || high > len) { __builtin_trap(); }
  %s result = { base + low, (u32)(high - low) };
  return result;
}

`, viewType, name, info.element, viewType)
	cg.output.WriteString(name + "( ( ")
	cg.emitExpressionFragment(call.Arguments[0], tc)
	cg.output.WriteString(" ).v, (u64)( ")
	cg.emitExpressionFragment(call.Arguments[1], tc)
	cg.output.WriteString(" ), (u64)( ")
	if len(call.Arguments) == 3 {
		cg.emitExpressionFragment(call.Arguments[2], tc)
	} else {
		cg.output.WriteString(fmt.Sprint(info.length))
	}
	cg.output.WriteString(fmt.Sprintf(" ), %d )", info.length))
	return true
}

// Refined scalars have the carrier's layout, but their view and span
// descriptors use the declared C typedef in the descriptor name.
func (cg *CodeGenerator) scalarCastElement(cast typechecker.Reinterpretation) string {
	return cg.parseTypeExpression(&ast.Identifier{Value: cast.Element})
}

// The checker has verified the record's stride, field offsets and alignment.
// Pass the entire descriptor to a typed helper so its base and length come
// from the same evaluation, including when computing the base has effects.
// No borrow the checker admits has a base misaligned for its elements: an
// owned array that a packed record leaves unaligned is not borrowed
// (docs/spec/50-borrowing.md section 2a). A descriptor built outside the
// checker's reach can have one. Check it before converting the pointer.
func (cg *CodeGenerator) emitScalarCast(kind string, call *ast.InvocationExpression, tc *typechecker.TypeChecker) {
	cast, known := tc.ReinterpretationAt(call.Token)
	if !known {
		cg.output.WriteString("OAK_UNSUPPORTED_REINTERPRET")
		return
	}
	record := cg.cTypeName(cast.Record)
	element := cg.scalarCastElement(cast)
	var source, result, pointer string
	if kind == "view_as" {
		source, result = cg.emitViewType(record), cg.emitViewType(element)
		pointer = readOnlyElementType(element)
	} else {
		source, result = cg.emitSpanType(record), cg.emitSpanType(element)
		pointer = element
	}
	name := "oak_0" + kind + "_" + cg.elementIdent(record) + "_" + element
	cg.sliceHelpers[name] = fmt.Sprintf(`static inline %s %s(%s rows) {
  if (rows.len > UINT32_MAX / %du) { __builtin_trap(); }
  if ((uintptr_t)rows.base %% _Alignof(%s) != 0) {
    if (rows.len != 0) { __builtin_trap(); }
    return (%s){ NULL, 0 };
  }
  return (%s){ (%s *)rows.base, rows.len * %du };
}

`, result, name, source, cast.Factor, element, result, result, pointer, cast.Factor)
	cg.output.WriteString(name + "( ")
	cg.emitExpressionFragment(call.Arguments[0], tc)
	cg.output.WriteString(" )")
}
