package wasm

import (
	"slices"

	"github.com/SCKelemen/oak/optir"
)

// Only cycles need a newer Wasm instruction to bound their stack use. The
// structured function is already bound to the emitted CFG by exact projection.
// Operation result IDs identify the same call in either emission plan.
func planTailCalls(functions []*function) bool {
	sites := make(map[string][]optir.Operation)
	callers := make(map[string][]string)
	for _, f := range functions {
		if f.structured == nil {
			continue
		}
		name := f.cfg.Name
		findTailCalls(f.structured.Body, f.structured.Body.Yield, func(op optir.Operation) {
			callee := op.Attributes[0].Value
			sites[name] = append(sites[name], op)
			callers[callee] = append(callers[callee], name)
		})
	}
	used := false
	for _, f := range functions {
		if len(sites[f.cfg.Name]) == 0 {
			continue
		}
		// A tail edge closes a cycle if its target can tail-call back to us.
		seen := map[string]bool{f.cfg.Name: true}
		work := []string{f.cfg.Name}
		for len(work) != 0 {
			name := work[len(work)-1]
			work = work[:len(work)-1]
			for _, parent := range callers[name] {
				if !seen[parent] {
					seen[parent] = true
					work = append(work, parent)
				}
			}
		}
		for _, op := range sites[f.cfg.Name] {
			if seen[op.Attributes[0].Value] {
				if f.tailCalls == nil {
					f.tailCalls = make(map[optir.ValueID]bool)
				}
				f.tailCalls[op.Results[0].ID] = true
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
