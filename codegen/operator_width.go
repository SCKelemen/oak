package codegen

// An operator over machine integers is applied at the type the checker
// recorded for it, and never at the type C gives its operand as the operand
// is written (docs/spec/90-backend.md section 7).
//
// The two types can differ. A conditional that is checked against an
// expected type has each arm checked against that type
// (docs/spec/20-types.md section 3.1), and the checker passes the type a
// position expects of a prefix, an arithmetic or a bitwise operator down to
// the operator's operands. So `^(c ? n | m)` with n, m: u32, where a u64 is
// expected, is the complement of a u64 to the checker, to the interpreter
// and to the provers: 2^64 - 1 - n. The conditional is written as C's `?:`
// between two u32, which C types u32, and C's `~` of that complemented 32
// bits and widened the result with zeros: the built program held
// 2^32 - 1 - n, and the provers decided the theorem that it is the other.
//
// How each operator is written, and why it is at the recorded type:
//
//   - `+`, `-`, `*`, `/`, `%`, the shifts and the minus are calls of the
//     total helper of the recorded type (oak_add_u64, oak_shl_u64,
//     oak_neg_i32). C converts each argument to the helper's parameter
//     type, and that conversion is the language's widening: zeros above an
//     unsigned value, the sign above a signed one
//     (docs/spec/20-types.md section 11.1).
//   - The complement has no helper. Its operand is converted to the
//     recorded type and its result narrowed to it (emitComplement).
//   - `&`, `|` and `^` between two operands are C's own operators at the
//     types C gives the operands. Both operands are unsigned and of one
//     type to the checker (docs/spec/10-syntax.md section 3b), so every bit
//     above the narrower C type is zero in both, and the three operators
//     give zero there too: the value at C's type is the value at the
//     recorded type. Whatever reads the value at a width converts it first:
//     a helper's parameter, a declarator, a return, the complement.
//   - The comparisons are C's own operators. An operand narrower than the
//     type the comparison is recorded at is converted to it where the
//     conversion keeps every value (emitComparisonOperand), and a
//     comparison's value does not depend on a width that holds both
//     operands.
//
// `!`, `&&` and `||` take Bool operands, and float arithmetic keeps C's
// operators (docs/spec/20-types.md section 11.3.8).

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// emitComplement writes `^x` as `((T)~((T)( x )))`, where T is the type the
// checker recorded for the complement (typechecker.recordNegation).
//
// The inner conversion is what applies C's `~` at T: without it the
// operator complements the operand at the type C gives it, which is
// narrower than T for a conditional of narrower arms where T is expected
// and for a bitwise operator over such conditionals. The outer conversion
// narrows the result back where C promoted the operand: a u8 or a u16 is an
// int to `~`, whose result is negative, and a literal is an int or a long
// whatever type the checker gave it.
//
// The checker records a type for every complement it accepts. Where there
// is none the emitter does not guess one from the operand, which is the
// reading this function replaces: it writes a name the generated C never
// declares, as it does for a shift without a recorded width (refusals.go).
func (cg *CodeGenerator) emitComplement(e *ast.PrefixExpression, tc *typechecker.TypeChecker) {
	recorded, known := "", false
	if tc != nil {
		recorded, known = tc.ArithmeticType(e.Token)
	}
	if !known {
		cg.output.WriteString("OAK_UNSUPPORTED_COMPLEMENT")
		return
	}
	cg.output.WriteString(fmt.Sprintf("((%s)~((%s)( ", recorded, recorded))
	cg.emitExpressionFragment(e.Right, tc)
	cg.output.WriteString(" )))")
}
