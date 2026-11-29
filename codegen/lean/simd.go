package lean

import (
	"fmt"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// Parentheses keep nested types such as Array (Vector UInt8 16) well formed.
const leanByteVector = "(Vector UInt8 16)"

var byteVectorOps = map[string]struct {
	name   string
	params []string
}{
	"load_u8x16":     {"Bytes16.load", []string{"Array UInt8", "UInt32"}},
	"splat_u8x16":    {"Bytes16.splat", []string{"UInt8"}},
	"eq_u8x16":       {"Bytes16.eqMask", []string{leanByteVector, leanByteVector}},
	"and_u8x16":      {"Bytes16.andMask", []string{leanByteVector, leanByteVector}},
	"or_u8x16":       {"Bytes16.orMask", []string{leanByteVector, leanByteVector}},
	"xor_u8x16":      {"Bytes16.xorMask", []string{leanByteVector, leanByteVector}},
	"subs_u8x16":     {"Bytes16.subSat", []string{leanByteVector, leanByteVector}},
	"tbl_u8x16":      {"Bytes16.tbl", []string{leanByteVector, leanByteVector}},
	"shr_u8x16":      {"Bytes16.shr", []string{leanByteVector, "UInt32"}},
	"prev_u8x16":     {"Bytes16.prev", []string{leanByteVector, leanByteVector, "UInt32"}},
	"movemask_u8x16": {"Bytes16.mask", []string{leanByteVector}},
	"ctz_u32":        {"ctz32", []string{"UInt32"}},
	"popcount_u32":   {"popcount32", []string{"UInt32"}},
	"any_u8x16":      {"Bytes16.any", []string{leanByteVector}},
}

// These operations trap when their dynamic shift count is out of range.
func checkedByteShift(op string) bool {
	return op == "shr_u8x16" || op == "prev_u8x16"
}

func (em *emitter) byteVectorCall(op string, call *ast.InvocationExpression) (string, error) {
	row, ok := byteVectorOps[op]
	if !ok || len(call.Arguments) != len(row.params) {
		return "", fmt.Errorf("simd.%s is outside the extracted subset", op)
	}
	em.usesByteSIMD = true
	var args []string
	captured := 0
	for i, arg := range call.Arguments {
		var before int
		if em.hoisted != nil {
			before = len(*em.hoisted)
		}
		term, err := em.expr(arg, row.params[i])
		if err != nil {
			return "", err
		}
		// Capture earlier operands before this operand can rebind their state.
		if em.hoisted != nil && len(*em.hoisted) > before && captured < i {
			var binds []string
			for ; captured < i; captured++ {
				saved := em.freshTemp()
				binds = append(binds, fmt.Sprintf("%slet %s := %s", em.indent, saved, args[captured]))
				args[captured] = saved
			}
			*em.hoisted = slices.Insert(*em.hoisted, before, binds...)
		}
		args = append(args, term)
	}
	term := "(Oak.Simd." + row.name + " " + strings.Join(args, " ") + ")"
	if checkedByteShift(op) {
		if em.hoisted == nil {
			return "", fmt.Errorf("simd.%s in a position that cannot bind its result", op)
		}
		value := em.freshTemp()
		*em.hoisted = append(*em.hoisted, fmt.Sprintf("%slet %s ← %s", em.indent, value, term))
		return value, nil
	}
	return term, nil
}
