package wasm

import (
	"slices"

	"github.com/SCKelemen/oak/internal/callgraph"
	"github.com/SCKelemen/oak/optir"
)

// Only cycles need a newer Wasm instruction to bound their stack use. The
// structured function is already bound to the emitted CFG by exact projection.
// Operation result IDs identify the same call in either emission plan.
func planTailCalls(functions []*function) bool {
	type site struct {
		callee string
		result optir.ValueID
	}
	sites := make(map[string][]site)
	var callers []string
	for _, f := range functions {
		if f.structured == nil {
			continue
		}
		name := f.cfg.Name
		findTailCalls(f.structured.Body, f.structured.Body.Yield, func(op optir.Operation) {
			sites[name] = append(sites[name], site{callee: op.Attributes[0].Value, result: op.Results[0].ID})
		})
		if len(sites[name]) > 0 {
			callers = append(callers, name)
		}
	}
	if len(callers) == 0 {
		return false
	}
	// An edge closes a tail-call cycle exactly when both ends belong to the
	// same component of the graph of tail sites. Ordinary calls have
	// continuations and must not supply a return path in this graph.
	group := make(map[string]int, len(functions))
	for id, members := range callgraph.Components(callers, func(name string) []site { return sites[name] },
		func(s site) string { return s.callee }) {
		for _, member := range members {
			group[member] = id
		}
	}
	used := false
	for _, f := range functions {
		name := f.cfg.Name
		callerGroup, ok := group[name]
		if !ok {
			continue
		}
		for _, s := range sites[name] {
			if calleeGroup, ok := group[s.callee]; ok && callerGroup == calleeGroup {
				if f.tailCalls == nil {
					f.tailCalls = make(map[optir.ValueID]bool)
				}
				f.tailCalls[s.result] = true
				used = true
			}
		}
	}
	return used
}

// Trace exactly the returned leaves, in order, through copies and final
// conditionals. Any other work after a call keeps the caller's continuation.
func findTailCalls(region optir.Region, returned []optir.ValueID, record func(optir.Operation)) {
	values := slices.Clone(returned)
	for i := len(region.Nodes) - 1; i >= 0; i-- {
		node := region.Nodes[i]
		if branch := node.If; branch != nil {
			left := make([]optir.ValueID, len(values))
			right := make([]optir.ValueID, len(values))
			for j, value := range values {
				k := slices.IndexFunc(branch.Results, func(r optir.Value) bool { return r.ID == value })
				if k < 0 {
					return
				}
				left[j], right[j] = branch.Then.Yield[k], branch.Else.Yield[k]
			}
			findTailCalls(branch.Then, left, record)
			findTailCalls(branch.Else, right, record)
			return
		}
		op := node.Operation
		if op == nil {
			return
		}
		switch op.Code {
		case optir.OpCopy:
			for j, id := range values {
				if id == op.Results[0].ID {
					values[j] = op.Operands[0]
				}
			}
		case optir.OpCall:
			if len(op.Results) != len(values) {
				return
			}
			for j, r := range op.Results {
				if r.ID != values[j] {
					return
				}
			}
			record(*op)
			return
		default:
			return
		}
	}
}
