package nativegen

import (
	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/machine"
	"github.com/SCKelemen/oak/typechecker"
)

// CompileSession reuses source rewrites and deterministic allocation
// proposals across one checked function's candidate search. Its zero value is ready to use. It is scoped
// to that search, not shared globally or safe for concurrent use; it retains
// no verdicts or checked-source authority. Every candidate is still lowered
// independently and must pass the caller's usual admission and verification.
type CompileSession struct {
	allocations machine.ReallocationCache
	rewrites    rewriteCache
}

// ReallocationStats reports proposal reuse, not proof-cache activity.
func (session *CompileSession) ReallocationStats() machine.ReallocationCacheStats {
	if session == nil {
		return machine.ReallocationCacheStats{}
	}
	return session.allocations.Stats()
}

func (session *CompileSession) reallocate(out *asm.Function, evictLeafCalleeSaves bool) error {
	var cache *machine.ReallocationCache
	if session != nil {
		cache = &session.allocations
	}
	re, summary, err := cache.ApplyWithOptions(out, FrameObjects(out), machine.AllocationOptions{EvictLeafCalleeSaves: evictLeafCalleeSaves})
	if err != nil {
		return unsupported("%v", err)
	}
	// Keep the fresh candidate's source, signature, maps, and pointer-keyed
	// lowering metadata. Only this deterministic stage's payload is reused.
	out.Items, out.Clobbers = re.Items, re.Clobbers
	facts := editFacts(out)
	facts.reallocated, facts.promotedSlots = summary.Sites, summary.Promoted
	facts.evictedLeafCalleeSaves = summary.LeafEvicted
	facts.retainedCalleeSaveCarriers = summary.LeafRetained
	return nil
}

// Checked syntax is immutable within a search. Replacing a callee or a
// body changes its identity even when the root and checker stay the same.
// Keep only the declarations reachable from this root, including names
// currently absent, since adding a declaration can enable expansion.
type rewriteReference struct {
	name string
	decl *ast.FunctionStatement
	body ast.Expression
}

type rewriteCache struct {
	fn         *ast.FunctionStatement
	body       ast.Expression
	checker    *typechecker.TypeChecker
	references []rewriteReference
	constants  string
	stages     map[stageKey][]rewriteStage
}

func (cache *rewriteCache) matches(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, tc *typechecker.TypeChecker) bool {
	if cache.fn != fn || cache.body != fn.Body || cache.checker != tc {
		return false
	}
	for _, ref := range cache.references {
		decl := functions[ref.name]
		if decl != ref.decl || decl != nil && decl.Body != ref.body {
			return false
		}
	}
	return true
}

func captureRewriteInputs(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, tc *typechecker.TypeChecker) rewriteCache {
	cache := rewriteCache{fn: fn, body: fn.Body, checker: tc, stages: map[stageKey][]rewriteStage{}}
	seen := map[string]bool{}
	queue := []*ast.FunctionStatement{fn}
	observe := func(name string) {
		if seen[name] {
			return
		}
		seen[name] = true
		decl := functions[name]
		ref := rewriteReference{name: name, decl: decl}
		if decl != nil {
			ref.body = decl.Body
			if decl != fn && decl.Body != nil {
				queue = append(queue, decl)
			}
		}
		cache.references = append(cache.references, ref)
	}
	observe(fn.Name.Value)
	for i := 0; i < len(queue); i++ {
		walk(queue[i].Body, func(node ast.Node) {
			if call, ok := node.(*ast.InvocationExpression); ok {
				if id, named := call.Function.(*ast.Identifier); named {
					observe(id.Value)
				}
			}
		})
	}
	return cache
}
