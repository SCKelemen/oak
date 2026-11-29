package asm

import (
	"fmt"
	"maps"
	"strings"

	"github.com/SCKelemen/oak/ast"
)

// A scalar tail step either returns a value or enters one named peer with
// new arguments. Equality of this choice and its payload at every entry is
// compositional, including for cycles that never return. The verified profile
// must close the resulting verdict over the peer's own implementation.
func verifyScalarTailStep(fn *Function, sig *ast.FunctionStatement, body ast.Expression) (Verdict, bool) {
	if fn.Arch == ArchRV64 || len(fn.Callees) == 0 || sig == nil {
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
	helpers := map[string]*ast.FunctionStatement{}
	labels, ok := tailStepLabels(fn, name, helpers)
	if !ok {
		return Verdict{}, false
	}

	lo := newLowering(sig)
	lo.functions = helpers
	state := &symbolicState{arch: ArchArm64, regs: map[int]*term{}, notes: &pathNotes{}}
	for i, p := range sig.Parameters {
		key := p.Name.Value
		width := lo.params[key]
		v := paramTerm(key, width)
		if width < 64 {
			v = arm64EntryWord(key, v, lo.fresh, paramTerm)
		}
		state.regs[i] = v
	}
	taken := constTerm(1, 1)
	if guard != nil {
		if !tailStepPure(guard, lo.params, helpers) {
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
		declared: map[string]int{}, checkTailFrame: fn.Frame != 0,
		hasResult: true, resultClass: resultClass, resultReg: Register{Class: resultClass}}
	if _, _, _, ok := exec.run(0, state); !ok || len(exec.joined) == 0 {
		return Verdict{}, false
	}
	maps.Copy(lo.fresh, exec.freshSyms)
	if exec.checkTailFrame {
		for r := 19; r <= 30; r++ {
			lo.fresh[fmt.Sprintf("entry.x%d", r)] = 64
		}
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
		if (exec.checkTailFrame && !tailFrameRestored(entry)) || !equalOn(path, taken, constTerm(1, 1)) {
			return Verdict{}, false
		}
		for i, want := range args {
			got, ok := entry.regs[i]
			if !ok || !equalOn(path, got, want) {
				return Verdict{}, false
			}
		}
	}
	v := verdictWithCallees(Verdict{Kind: VerdictProven}, []string{name}, exec.summarized)
	v.Message = fmt.Sprintf("asm unit %s: proven equal at every scalar return or tail transfer to %s (relative to %s)", fn.Name, name, strings.Join(v.Callees, ", "))
	return v, true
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

// Only total expressions can be evaluated eagerly on both sides of a branch.
// Each allowed helper was itself checked with an empty helper set.
func tailStepPure(expr ast.Expression, params map[string]int, helpers map[string]*ast.FunctionStatement) bool {
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.Identifier:
		return params[e.Value] != 0
	case *ast.InfixExpression:
		switch e.Operator {
		case "+", "-", "*", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&", "||":
			return tailStepPure(e.Left, params, helpers) && tailStepPure(e.Right, params, helpers)
		}
	case *ast.PrefixExpression:
		return e.Operator == "!" && tailStepPure(e.Right, params, helpers)
	case *ast.InvocationExpression:
		id, ok := e.Function.(*ast.Identifier)
		if !ok || e.ResolvedMethod != "" {
			return false
		}
		if helper := helpers[id.Value]; helper != nil {
			if len(helper.Parameters) != len(e.Arguments) {
				return false
			}
			for _, arg := range e.Arguments {
				if !tailStepPure(arg, params, helpers) {
					return false
				}
			}
			return true
		}
		if len(e.Arguments) != 1 || !tailStepType(id) || id.Value == "Bool" {
			return false
		}
		_, literal := e.Arguments[0].(*ast.IntegerLiteral)
		return literal
	}
	return false
}

func tailStepWord(lo *oakLowering, typ, expr ast.Expression) (*term, bool) {
	if !tailStepPure(expr, lo.params, lo.functions) {
		return nil, false
	}
	bits, _, _ := contractBits(typ)
	v, _, ok := lo.lower(expr, bits)
	if !ok {
		return nil, false
	}
	return zeroExtend(truncate(v, bits), max(bits, 32)), true
}

func tailStepLabels(fn *Function, peer string, helpers map[string]*ast.FunctionStatement) (map[string]int, bool) {
	labels := map[string]int{}
	for pc, item := range fn.Items {
		if l, ok := item.(Label); ok {
			if _, duplicate := labels[l.Name]; duplicate || l.Name == peer {
				return nil, false
			}
			labels[l.Name] = pc
		}
	}
	if fn.Frame != 0 && (fn.Frame < 0 || fn.Frame > 4080 || fn.Frame%16 != 0 || len(fn.Items) == 0 || !tailFrameAdjust(fn.Items[0], "sub", fn.Frame)) {
		return nil, false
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
		if fn.Frame != 0 {
			switch {
			case pc == 0:
				continue // the sole allocation, already checked above
			case tailFrameAdjust(ins, "add", fn.Frame):
				// No intervening label: no path can fall through a release
				// to a call or a memory access outside the allocated frame.
				if pc+1 >= len(fn.Items) || !tailFrameExit(fn.Items[pc+1], peer) {
					return nil, false
				}
				continue
			}
		}
		switch ins.Mnemonic {
		case "bl":
			if fn.Frame == 0 || len(ins.Operands) != 1 {
				return nil, false
			}
			target, ok := ins.Operands[0].(Symbol)
			if !ok || target.Name == peer || target.Name == fn.Name {
				return nil, false
			}
			if _, local := labels[target.Name]; local {
				return nil, false
			}
			if helpers[target.Name] == nil {
				helper, ok := ResolveNativeCallee(ArchArm64, target.Name, fn.Callees)
				if !ok || !tailStepHelper(helper) {
					return nil, false
				}
				helpers[target.Name] = helper
			}
		case "ldr", "str", "ldp", "stp":
			if !tailFrameMemory(ins, fn.Frame) {
				return nil, false
			}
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
		default:
			if !arm64RegisterArithmetic(ins.Mnemonic) {
				return nil, false
			}
		}
		for _, op := range ins.Operands {
			r, reg := operandRegister(op)
			if !reg {
				continue
			}
			if (r.Class != ClassX && r.Class != ClassW) || r.Num == 18 || (fn.Frame == 0 && r.Num > 17 && !r.ZeroRegister()) {
				return nil, false
			}
		}
	}
	return labels, hasTransfer
}

// BL summaries truncate arguments to their declared width. Use integer words
// here, for which every possible register payload is a valid argument.
func tailStepHelper(helper *ast.FunctionStatement) bool {
	if !tailStepSignature(helper) || typeText(helper.ReturnType) == "Bool" {
		return false
	}
	for _, p := range helper.Parameters {
		if typeText(p.Type) == "Bool" {
			return false
		}
	}
	body := helper.Body
	if block, ok := body.(*ast.BlockExpression); ok && block.Block != nil && len(block.Block.Statements) == 1 {
		body = block.Result()
	}
	return tailStepPure(body, newLowering(helper).params, nil)
}

func tailFrameAdjust(item Item, mnemonic string, size int64) bool {
	ins, ok := item.(Instruction)
	if !ok || ins.Mnemonic != mnemonic || len(ins.Operands) != 3 {
		return false
	}
	dst, d := ins.Operands[0].(Register)
	src, s := ins.Operands[1].(Register)
	imm, i := ins.Operands[2].(Immediate)
	return d && s && i && dst.Class == ClassSP && src.Class == ClassSP && imm == (Immediate{Value: size})
}

func tailFrameExit(item Item, peer string) bool {
	ins, ok := item.(Instruction)
	if !ok {
		return false
	}
	if ins.Mnemonic == "b" && len(ins.Operands) == 1 {
		target, ok := ins.Operands[0].(Symbol)
		return ok && target.Name == peer
	}
	return ins.Mnemonic == "ret" && len(ins.Operands) == 0
}

func tailFrameMemory(ins Instruction, size int64) bool {
	count := 1
	if ins.Mnemonic == "ldp" || ins.Mnemonic == "stp" {
		count = 2
	}
	if len(ins.Operands) != count+1 {
		return false
	}
	mem, ok := ins.Operands[count].(Memory)
	if !ok || mem.Base.Class != ClassSP || mem.Mode != MemOffset || mem.Index != nil || mem.MulVL {
		return false
	}
	first, ok := ins.Operands[0].(Register)
	if !ok || (first.Class != ClassX && first.Class != ClassW) {
		return false
	}
	if count == 2 {
		second, ok := ins.Operands[1].(Register)
		if !ok || second.Class != first.Class || (ins.Mnemonic == "ldp" && first.Num == second.Num) {
			return false
		}
	}
	bytes := memorySize(ins.Mnemonic, first.Class)
	return mem.Offset >= 0 && mem.Offset <= size-bytes && mem.Offset%(bytes/int64(count)) == 0
}

// A tail transfer inherits the caller's return address and preserved GPRs
// exactly as a return would. Check all 64 bits on each reachable exit.
func tailFrameRestored(state *symbolicState) bool {
	if state.disp != 0 {
		return false
	}
	for r := 19; r <= 30; r++ {
		value, ok := state.read(Register{Class: ClassX, Num: r})
		if !ok || !equalTerms(value, paramTerm(fmt.Sprintf("entry.x%d", r), 64)) {
			return false
		}
	}
	return true
}
