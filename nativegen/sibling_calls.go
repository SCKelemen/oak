package nativegen

import (
	"slices"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/discipline"
)

// The compiler supplies its existing program-wide call graph. Standalone
// lowering APIs can also operate on a single function and its declarations.
func standaloneSiblingTargets(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) []string {
	if len(functions) < 2 || fn.Name == nil {
		return nil
	}
	return BuildCallGraph(functions).SiblingTargets()[fn.Name.Value]
}

// Honor the discipline's constant-stack guarantee if this candidate still
// uses a framed call within a group the portable backend can trampoline.
func checkSiblingCalls(fn *asm.Function, group []string, functions map[string]*ast.FunctionStatement) error {
	if len(group) < 2 {
		return nil
	}
	for _, item := range fn.Items {
		ins, ok := item.(asm.Instruction)
		if !ok || ins.Mnemonic != "bl" {
			continue
		}
		target := ins.Operands[0].(asm.Symbol).Name
		for _, member := range group {
			if peer := functions[member]; peer != nil && NativeSymbol(peer) == target {
				if discipline.TrampolineLowerable(group, functions) {
					return unsupported("mutual tail recursion requires the C trampoline for this calling convention or body")
				}
				return nil
			}
		}
	}
	return nil
}

// onlySiblingJumps reports whether the function tail-calls a peer without
// issuing an ordinary call anywhere in its lowered body.
func onlySiblingJumps(fn *asm.Function) bool {
	return factsOf(fn).siblingJumps && !slices.ContainsFunc(fn.Items, func(item asm.Item) bool {
		ins, ok := item.(asm.Instruction)
		return ok && (ins.Mnemonic == "bl" || ins.Mnemonic == "blr")
	})
}

// A scalar result can pass directly from a sibling to our caller. Accept
// only register arguments with no frame-backed borrows or indirect copies.
func (g *generator) siblingTailCall(call *ast.InvocationExpression) bool {
	if len(g.recursiveGroup) == 0 || g.result == nil {
		return false
	}
	id, ok := call.Function.(*ast.Identifier)
	if !ok {
		return false
	}
	name := g.calleeName(id)
	if name == g.fn.Name.Value || !slices.Contains(g.recursiveGroup, name) {
		return false
	}
	callee := g.functions[name]
	if callee == nil || callee.AsmBacked || len(callee.Dispatch) != 0 || len(callee.Parameters) > 8 {
		return false
	}
	result, ok := scalarOf(callee.ReturnType)
	if !ok || result != *g.result || result.isVec || result.isFloat {
		return false
	}
	for _, param := range callee.Parameters {
		s, ok := scalarOf(param.Type)
		if !ok || param.Variadic || s.isVec || s.isFloat {
			return false
		}
	}
	return true
}

// registerSiblingArgs reports whether every actual is a read of a GPR home.
// Outgoing registers are written in increasing order. A home below the
// destination must be captured before those writes (including in a cycle).
func (g *generator) registerSiblingArgs(args []ast.Expression) bool {
	for _, arg := range args {
		id, ok := arg.(*ast.Identifier)
		if !ok {
			return false
		}
		r, ok := g.regs[id.Value]
		if !ok || r < 0 || r >= vecBase {
			return false
		}
	}
	return true
}

// If every incoming arm jumped to another function, the join has no
// entry state. A forward branch to the join records its state in definedAt.
func (g *generator) reachesJoin(label string) bool {
	_, hasBranch := g.definedAt[label]
	return !g.terminated || hasBranch || len(g.tailExits) == 0
}

// Emit one restoring exit per target once the final frame layout is known.
// A frameless leaf can transfer directly from each site.
func (g *generator) emitSiblingExits() {
	if len(g.tailExits) == 0 {
		return
	}
	if g.frameSize() == 0 {
		targets := make(map[string]string, len(g.tailExits))
		for target, label := range g.tailExits {
			targets[label] = target
		}
		for _, item := range g.items {
			if ins, ok := item.(asm.Instruction); ok && ins.Mnemonic == "b" {
				sym := ins.Operands[0].(asm.Symbol)
				if target := targets[sym.Name]; target != "" {
					ins.Operands[0] = asm.Symbol{Name: target}
				}
			}
		}
		return
	}
	for _, target := range g.recursiveGroup {
		if label := g.tailExits[target]; label != "" {
			g.label(label)
			g.releaseFrame()
			g.emit("b", asm.Symbol{Name: target})
		}
	}
}
