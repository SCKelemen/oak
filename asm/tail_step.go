package asm

import (
	"fmt"

	"github.com/SCKelemen/oak/ast"
)

// A scalar tail step either returns a value or enters one named peer with
// new arguments. Equality of this choice and its payload at every entry is
// compositional, including for cycles that never return. The verified profile
// must close the resulting verdict over the peer's own implementation.
func verifyScalarTailStep(fn *Function, sig *ast.FunctionStatement, body ast.Expression) (Verdict, bool) {
	if fn.Arch == ArchRV64 || fn.Frame != 0 || len(fn.Callees) == 0 || sig == nil {
		return Verdict{}, false
	}
	if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil && len(block.Block.Statements) == 1 {
		body = block.Result()
	}
	transfer, value := body, ast.Expression(nil)
	var guard ast.Expression
	whenTrue := true
	if match, ok := body.(*ast.MatchExpression); ok {
		yes, no, ok := boolConditional(match)
		if !ok {
			return Verdict{}, false
		}
		guard = match.Scrutinee
		transfer, value = yes, no
		if _, ok := tailStepCallee(fn, yes); !ok {
			transfer, value, whenTrue = no, yes, false
		}
	}
	peer, ok := tailStepCallee(fn, transfer)
	if !ok || !tailStepSignature(sig) || !tailStepSignature(peer) || typeText(sig.ReturnType) != typeText(peer.ReturnType) {
		return Verdict{}, false
	}
	name := peer.Name.Value
	labels, ok := tailStepLabels(fn, name)
	if !ok {
		return Verdict{}, false
	}

	lo := newLowering(sig)
	state := &symbolicState{arch: ArchArm64, regs: map[int]*term{}, notes: &pathNotes{}}
	for i, p := range sig.Parameters {
		key := p.Name.Value
		width := lo.params[key]
		v := paramTerm(key, width)
		if width < 64 {
			// Bool occupies a canonical 32-bit word. The upper half of
			// every W argument register is unspecified at entry.
			hi := key + "#upper32"
			lo.fresh[hi] = 32
			v = binaryTerm("or", zeroExtend(v, 64), binaryTerm("shl", zeroExtend(paramTerm(hi, 32), 64), constTerm(32, 64)))
		}
		state.regs[i] = v
	}
	taken := constTerm(1, 1)
	if guard != nil {
		if !tailStepPure(guard, lo.params) {
			return Verdict{}, false
		}
		taken, _, ok = lo.lowerCondition(guard)
		if !ok {
			return Verdict{}, false
		}
		if !whenTrue {
			taken = notTerm(taken)
		}
	}
	var returned *term
	if value != nil {
		returned, ok = tailStepWord(lo, sig.ReturnType, value)
		if !ok {
			return Verdict{}, false
		}
	}
	call := transfer.(*ast.InvocationExpression)
	args := make([]*term, len(call.Arguments))
	for i, a := range call.Arguments {
		args[i], ok = tailStepWord(lo, peer.Parameters[i].Type, a)
		if !ok {
			return Verdict{}, false
		}
	}

	// Park each jump at the executor's existing join stop. An ordinary
	// return still delivers its ABI result into ends. No paths merge or
	// unroll: all local branches have already been checked to go forward.
	n := len(fn.Items)
	stop := n + 1
	// Falling off the original body must never count as a transfer.
	items := append(fn.Items[:n:n], Instruction{Mnemonic: "brk"}, Label{Name: name})
	labels[name] = stop
	resultClass, _ := contractClass(sig.ReturnType)
	exec := pathExecutor{arch: ArchArm64, fn: fn, items: items, labels: labels, stops: []int{stop},
		hasResult: true, resultClass: resultClass, resultReg: Register{Class: resultClass}}
	if _, _, _, ok := exec.run(0, state); !ok || len(exec.joined) == 0 {
		return Verdict{}, false
	}
	equalOn := func(path, a, b *term) bool {
		w := b.width
		a = truncate(a, w)
		if equalTerms(a, b) {
			return true
		}
		if path != nil {
			zero := constTerm(0, w)
			a, b = iteTerm(path, a, zero), iteTerm(path, b, zero)
		}
		return decideEqual(fn, lo, a, b, w, "").Kind == VerdictProven
	}
	for _, end := range exec.ends {
		path := end.path.condition()
		if end.result == trapPath || !equalOn(path, taken, constTerm(0, 1)) || returned == nil || !equalOn(path, end.result, returned) {
			return Verdict{}, false
		}
	}
	for _, entry := range exec.joined {
		path := entry.pathCondition()
		if !equalOn(path, taken, constTerm(1, 1)) {
			return Verdict{}, false
		}
		for i, want := range args {
			got, ok := entry.regs[i]
			if !ok || !equalOn(path, got, want) {
				return Verdict{}, false
			}
		}
	}
	return Verdict{Kind: VerdictProven, Callees: []string{name},
		Message: fmt.Sprintf("asm unit %s: proven equal at every scalar return or tail transfer to %s (relative to %s)", fn.Name, name, name)}, true
}

func tailStepCallee(fn *Function, expr ast.Expression) (*ast.FunctionStatement, bool) {
	call, ok := expr.(*ast.InvocationExpression)
	if !ok || call.ResolvedMethod != "" {
		return nil, false
	}
	id, ok := call.Function.(*ast.Identifier)
	if !ok || id.Value == fn.Name {
		return nil, false
	}
	peer, ok := ResolveNativeCallee(ArchArm64, id.Value, fn.Callees)
	return peer, ok && len(peer.Parameters) == len(call.Arguments)
}

func tailStepSignature(sig *ast.FunctionStatement) bool {
	if sig.Name == nil || len(sig.Parameters) > 8 || len(sig.Dispatch) != 0 || len(sig.Effects) != 0 || !tailStepType(sig.ReturnType) {
		return false
	}
	for _, p := range sig.Parameters {
		if p == nil || p.Name == nil || p.Variadic || !tailStepType(p.Type) {
			return false
		}
	}
	return true
}

func tailStepType(t ast.Expression) bool {
	switch typeText(t) {
	case "Bool", "u32", "i32", "u64", "i64":
		return true
	}
	return false
}

// Exclude traps, effects and nested calls. Every accepted expression is
// total on its typed inputs, so computing all exit terms eagerly is sound.
func tailStepPure(expr ast.Expression, params map[string]int) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.Identifier:
		return params[e.Value] != 0
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return tailStepPure(e.Left, params) && tailStepPure(e.Right, params)
		}
	case *ast.PrefixExpression:
		return e.Operator == "!" && tailStepPure(e.Right, params)
	case *ast.InvocationExpression:
		id, ok := e.Function.(*ast.Identifier)
		if !ok || e.ResolvedMethod != "" || len(e.Arguments) != 1 || !tailStepType(id) || id.Value == "Bool" {
			return false
		}
		_, literal := e.Arguments[0].(*ast.IntegerLiteral)
		return literal
	}
	return false
}

func tailStepWord(lo *oakLowering, typ, expr ast.Expression) (*term, bool) {
	if !tailStepPure(expr, lo.params) {
		return nil, false
	}
	bits, _, _ := contractBits(typ)
	v, _, ok := lo.lower(expr, bits)
	if !ok {
		return nil, false
	}
	return zeroExtend(truncate(v, bits), max(bits, 32)), true
}

func tailStepLabels(fn *Function, peer string) (map[string]int, bool) {
	labels := map[string]int{}
	for pc, item := range fn.Items {
		if l, ok := item.(Label); ok {
			if _, duplicate := labels[l.Name]; duplicate || l.Name == peer {
				return nil, false
			}
			labels[l.Name] = pc
		}
	}
	hasTransfer := false
	for pc, item := range fn.Items {
		if _, ok := item.(Label); ok {
			continue
		}
		ins, ok := item.(Instruction)
		if !ok {
			return nil, false
		}
		switch ins.Mnemonic {
		case "b", "b.", "cbz", "cbnz", "tbz", "tbnz":
			if len(ins.Operands) == 0 {
				return nil, false
			}
			target, ok := ins.Operands[len(ins.Operands)-1].(Symbol)
			if !ok {
				return nil, false
			}
			if target.Name == peer && ins.Mnemonic == "b" {
				hasTransfer = true
			} else if to, ok := labels[target.Name]; !ok || to <= pc {
				return nil, false
			}
		case "ret":
			if len(ins.Operands) != 0 {
				return nil, false
			}
		case "mov", "movz", "movn", "movk", "add", "sub", "mul", "and", "orr", "eor", "cmp", "cset", "csel":
		default:
			return nil, false
		}
		for _, op := range ins.Operands {
			if r, reg := operandRegister(op); reg && ((r.Class != ClassX && r.Class != ClassW) || (r.Num > 17 && !r.ZeroRegister())) {
				return nil, false
			}
		}
	}
	return labels, hasTransfer
}
