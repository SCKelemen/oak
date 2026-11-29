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
	"load_u8x16":  {"load", []string{"Array UInt8", "UInt32"}},
	"splat_u8x16": {"splat", []string{"UInt8"}},
	"eq_u8x16":    {"eqMask", []string{leanByteVector, leanByteVector}},
	"and_u8x16":   {"andMask", []string{leanByteVector, leanByteVector}},
	"or_u8x16":    {"orMask", []string{leanByteVector, leanByteVector}},
	"any_u8x16":   {"any", []string{leanByteVector}},
}

func (em *emitter) byteVectorCall(op string, call *ast.InvocationExpression) (string, error) {
	row, ok := byteVectorOps[op]
	if !ok || len(call.Arguments) != len(row.params) {
		return "", fmt.Errorf("simd.%s is outside the extracted subset", op)
	}
	em.usesByteSIMD = true
	var args []string
	for i, arg := range call.Arguments {
		var before int
		if em.hoisted != nil {
			before = len(*em.hoisted)
		}
		term, err := em.expr(arg, row.params[i])
		if err != nil {
			return "", err
		}
		// Capture the left operand before a call in the right operand can
		// rebind a global or a span on which that left operand depends.
		if i == 1 && em.hoisted != nil && len(*em.hoisted) > before {
			saved := em.freshTemp()
			bind := fmt.Sprintf("%slet %s := %s", em.indent, saved, args[0])
			*em.hoisted = slices.Insert(*em.hoisted, before, bind)
			args[0] = saved
		}
		args = append(args, term)
	}
	return "(Oak.Simd.Bytes16." + row.name + " " + strings.Join(args, " ") + ")", nil
}
