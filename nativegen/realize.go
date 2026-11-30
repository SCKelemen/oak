package nativegen

import (
	"fmt"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/typechecker"
)

// Instruction realizations (docs/spec/94-assembler.md §9 "Instruction
// realizations"). A straight-line function over fixed-width unsigned
// integers may compute what one machine instruction computes: the SWAR
// population count is CNT, the bit-reversal network RBIT, the masked shift
// pair RORV, the product by 32-bit halves UMULH. The lane does not match
// the body's shape. It proposes, from the signature alone, the few
// expressions over the arm64 instruction functions that such a function
// could be (RealizationTemplates), and the compiler keeps one only when
// the verifier proves it equal to the Oak body for every operand
// (compiler/native_realize.go). A body with one constant wrong is simply
// not equal to any of them.

// RealizationCandidate reports a function the realization search
// considers: fixed-width unsigned parameters, an unsigned or two-word
// record result, and a pure straight-line body — no loop, no element
// access, no effect, calls only to functions of the same kind. The gate
// bounds the search's cost; it is not what makes a realization sound.
func RealizationCandidate(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	if fn == nil || fn.Name == nil || fn.Name.Value == "main" || len(fn.Parameters) == 0 || len(fn.Parameters) > 2 {
		return false
	}
	return straightLineUnsigned(fn, functions, map[string]bool{}, true)
}

// realizationCallDepth bounds the chain of calls under a candidate.
const realizationCallDepth = 6

func straightLineUnsigned(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, active map[string]bool, root bool) bool {
	if fn == nil || fn.Body == nil || fn.Name == nil || fn.Receiver != nil || len(fn.TypeParams) > 0 || fn.ExternSymbol != "" || fn.AsmBacked || len(fn.Dispatch) > 0 || len(fn.Effects) > 0 || fn.EffectsDeclared || len(fn.Forbids) > 0 || fn.Kernel || fn.Theorem {
		return false
	}
	if active[fn.Name.Value] || len(active) >= realizationCallDepth {
		return false
	}
	for _, p := range fn.Parameters {
		if p == nil || p.Variadic || p.Name == nil || !unsignedSyntax(p.Type) {
			return false
		}
	}
	if fn.ReturnType == nil {
		return false
	}
	if !unsignedSyntax(fn.ReturnType) {
		// A record result is the root's alone (the two words of a product).
		if _, isName := fn.ReturnType.(*ast.Identifier); !root || !isName {
			return false
		}
	}
	active[fn.Name.Value] = true
	defer delete(active, fn.Name.Value)
	ok := true
	walk(fn.Body, func(n ast.Node) {
		if !ok {
			return
		}
		switch x := n.(type) {
		case *ast.WhileStatement, *ast.FunctionLiteral, *ast.IndexAssignmentStatement, *ast.MatchExpression:
			ok = false
		case *ast.IndexExpression:
			if !x.Dot {
				ok = false // an element access
			}
		case *ast.InvocationExpression:
			if _, isLibrary := libraryMember(x); isLibrary {
				return
			}
			ident, isIdent := x.Function.(*ast.Identifier)
			if !isIdent {
				ok = false
				return
			}
			if callee, declared := functions[ident.Value]; declared {
				ok = straightLineUnsigned(callee, functions, active, false)
				return
			}
			if unsignedNames[ident.Value] {
				return
			}
			if _, op, _, isConversion := typechecker.ConversionParts(ident.Value); !isConversion || op != "trunc" {
				ok = false
			}
		}
	})
	return ok
}

// RealizationTemplates are the instruction expressions a candidate's
// signature admits, as Oak source over the function's own parameter names
// and the arm64 instruction functions (docs/spec/92-ffi.md §3.2), most
// specific first. fields names the two u64 fields of a record result, when
// the function returns one.
//
// One operand: the population count, the leading and trailing zero counts,
// the bit reversal, and the byte reversal, each on the operand widened to
// the instruction's width and corrected for a narrow one — a narrow
// leading-zero count loses the widening's zeros, a narrow reversal shifts
// back down, a narrow trailing-zero count plants a sentinel bit at the
// operand's width. Two operands: the rotation right and left by a count
// taken modulo the width, and the high word of the 64-bit product; with a
// two-word record result, the product's two words in either field order.
func RealizationTemplates(fn *ast.FunctionStatement, fields []string) []string {
	bits := func(typ ast.Expression) int {
		if !unsignedSyntax(typ) {
			return 0
		}
		return map[string]int{"u8": 8, "u16": 16, "u32": 32, "u64": 64}[typ.String()]
	}
	switch len(fn.Parameters) {
	case 1:
		n, r := bits(fn.Parameters[0].Type), bits(fn.ReturnType)
		if n == 0 || r == 0 {
			return nil
		}
		x := fn.Parameters[0].Name.Value
		w, wide := 32, x
		if n == 64 {
			w = 64
		} else if n < 32 {
			wide = "u32(" + x + ")"
		}
		result := func(e string) string {
			switch {
			case r < w:
				return fmt.Sprintf("u%d_trunc_u%d(%s)", r, w, e)
			case r > w:
				return "u64(" + e + ")"
			}
			return e
		}
		var out []string
		out = append(out, result(fmt.Sprintf("arm64.cnt%d(%s)", w, wide)))
		if n == w {
			out = append(out,
				result(fmt.Sprintf("arm64.clz%d(%s)", w, x)),
				result(fmt.Sprintf("arm64.clz%d(arm64.rbit%d(%s))", w, w, x)),
				result(fmt.Sprintf("arm64.rbit%d(%s)", w, x)),
				result(fmt.Sprintf("arm64.rev%d(%s)", w, x)))
			return out
		}
		out = append(out,
			result(fmt.Sprintf("arm64.clz32(%s) - u32(%d)", wide, 32-n)),
			result(fmt.Sprintf("arm64.clz32(arm64.rbit32(%s | u32(%d)))", wide, uint64(1)<<n)),
			result(fmt.Sprintf("arm64.rbit32(%s) >> %d", wide, 32-n)))
		if n == 16 {
			out = append(out, result(fmt.Sprintf("arm64.rev32(%s) >> 16", wide)))
		}
		return out
	case 2:
		a, b := fn.Parameters[0].Name.Value, fn.Parameters[1].Name.Value
		n, c := bits(fn.Parameters[0].Type), bits(fn.Parameters[1].Type)
		if (n == 8 || n == 16) && c == 32 && bits(fn.ReturnType) == n {
			// A narrow rotation: the operand repeated across a 32-bit word
			// has the operand's width as its period, so the word rotated
			// by the count — whose remainder modulo the narrow width
			// survives the reduction modulo 32 — carries the rotated
			// operand in its low bits.
			repeated := fmt.Sprintf("u32(%s) | (u32(%s) << 16)", a, a)
			if n == 8 {
				repeated = fmt.Sprintf("u32(%s) | (u32(%s) << 8) | (u32(%s) << 16) | (u32(%s) << 24)", a, a, a, a)
			}
			return []string{
				fmt.Sprintf("u%d_trunc_u32(arm64.rorv32(%s, %s))", n, repeated, b),
				fmt.Sprintf("u%d_trunc_u32(arm64.rorv32(%s, u32(0) - %s))", n, repeated, b),
			}
		}
		if n < 32 || c < 32 {
			return nil
		}
		if len(fields) == 2 {
			if n != 64 || c != 64 {
				return nil
			}
			// The verifier spells a by-parts high word with its operands in
			// the body's roles (asm/high_product.go), so both orders are
			// offered.
			name, low := fn.ReturnType.String(), fmt.Sprintf("%s * %s", a, b)
			var out []string
			for _, high := range []string{fmt.Sprintf("arm64.umulh(%s, %s)", a, b), fmt.Sprintf("arm64.umulh(%s, %s)", b, a)} {
				out = append(out,
					fmt.Sprintf("%s { %s: %s, %s: %s }", name, fields[0], high, fields[1], low),
					fmt.Sprintf("%s { %s: %s, %s: %s }", name, fields[0], low, fields[1], high))
			}
			return out
		}
		if bits(fn.ReturnType) != n {
			return nil
		}
		// The count at the operand's width: RORV reads its low bits, and
		// both widths divide 2^32, so a count's conversion keeps the
		// rotation.
		count := func(e string) string {
			switch {
			case c < n:
				return "u64(" + e + ")"
			case c > n:
				return "u32_trunc_u64(" + e + ")"
			}
			return e
		}
		out := []string{
			fmt.Sprintf("arm64.rorv%d(%s, %s)", n, a, count(b)),
			fmt.Sprintf("arm64.rorv%d(%s, %s)", n, a, count(fmt.Sprintf("u%d(0) - %s", c, b))),
		}
		if n == 64 && c == 64 {
			out = append(out, fmt.Sprintf("arm64.umulh(%s, %s)", a, b), fmt.Sprintf("arm64.umulh(%s, %s)", b, a))
		}
		return out
	}
	return nil
}

// CallsInstructionHelper reports a body with a call the lane would expand
// as an instruction helper (inline.go).
func CallsInstructionHelper(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	if fn == nil || fn.Body == nil {
		return false
	}
	found := false
	walk(fn.Body, func(n ast.Node) {
		if call, ok := n.(*ast.InvocationExpression); ok && !found {
			if ident, isIdent := call.Function.(*ast.Identifier); isIdent {
				found = instructionHelper(functions[ident.Value], functions)
			}
		}
	})
	return found
}

// KeepInstructionCalls is the function map under which the lane leaves a
// call to an instruction helper a call: each helper's one-expression body
// stands inside a block, which is the same function and no longer the
// shape the lane expands. A caller the verifier cannot follow with the
// helper's instructions in it is lowered again under this map
// (compiler/native_bodies.go): the call is then summarized at the helper's
// body on both sides, as any call is, and the caller's verdict is what it
// was before the helper was expanded.
func KeepInstructionCalls(functions map[string]*ast.FunctionStatement) map[string]*ast.FunctionStatement {
	kept := make(map[string]*ast.FunctionStatement, len(functions))
	for name, fn := range functions {
		kept[name] = fn
	}
	for name, fn := range functions {
		if !instructionHelper(fn, functions) {
			continue
		}
		call := *fn
		tok := fn.Token
		call.Body = &ast.BlockExpression{Token: tok, Block: &ast.BlockStatement{Token: tok, Statements: []ast.Statement{
			&ast.ExpressionStatement{Token: tok, Expression: fn.Body},
		}}}
		kept[name] = &call
	}
	return kept
}

// RealizationSource is the Oak source of a function with fn's signature
// and the template as its body, for the compiler to parse.
func RealizationSource(fn *ast.FunctionStatement, template string) string {
	var params []string
	for _, p := range fn.Parameters {
		params = append(params, p.Name.Value+": "+p.Type.String())
	}
	return fmt.Sprintf("%s: (%s): %s = %s\n", fn.Name.Value, strings.Join(params, ", "), fn.ReturnType.String(), template)
}
