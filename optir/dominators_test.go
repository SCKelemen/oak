package optir

import "testing"

// A dominates B iff deleting A makes B unreachable from the entry. Check the
// tree against that definition for every reachable four-block graph with at
// most two distinct successors per block, including irreducible cycles.
func TestDominatorsAgainstReachability(t *testing.T) {
	ids := [...]BlockID{91, 0, 2048, 7}
	successors := [][]int{nil}
	for i := range ids {
		for j := i; j < len(ids); j++ {
			// Include conditional branches with identical arms.
			successors = append(successors, []int{i, j})
		}
	}
	count := len(successors)
	for graph := range count * count * count * count {
		var edges [4][]int
		blocks := map[BlockID]*Block{}
		predecessors := map[BlockID][]BlockID{}
		code := graph
		for i, id := range ids {
			edges[i] = successors[code%count]
			code /= count
			term := Terminator{Kind: TerminatorReturn}
			if len(edges[i]) != 0 {
				term = Terminator{Kind: TerminatorCondBranch,
					True: Edge{Target: ids[edges[i][0]]}, False: Edge{Target: ids[edges[i][1]]}}
			}
			blocks[id] = &Block{ID: id, Terminator: term}
			for _, target := range edges[i] {
				predecessors[ids[target]] = append(predecessors[ids[target]], id)
			}
		}
		if reachableWithout(edges, -1) != [4]bool{true, true, true, true} {
			continue // Verify rejects CFGs with unreachable blocks.
		}
		tree := computeDominators(loopReversePostOrder(ids[0], blocks), predecessors)
		var depth [4]int
		for a := range ids {
			available := reachableWithout(edges, a)
			for b := range ids {
				if got := tree.dominates(ids[a], ids[b]); got != !available[b] {
					t.Fatalf("graph %v: %d dominates %d = %v", edges, a, b, got)
				}
				if a != b && !available[b] {
					depth[b]++
				}
			}
		}
		for i, id := range ids {
			node := tree[id]
			if node.Depth != depth[i] || node.HasImmediate != (i != 0) {
				t.Fatalf("graph %v: block %d has incorrect dominator %+v", edges, i, node)
			}
			if i != 0 && (!tree.dominates(node.Immediate, id) || tree[node.Immediate].Depth != depth[i]-1) {
				t.Fatalf("graph %v: block %d has incorrect parent %d", edges, i, node.Immediate)
			}
		}
	}
}

func reachableWithout(edges [4][]int, removed int) [4]bool {
	var reached [4]bool
	var visit func(int)
	visit = func(i int) {
		if i == removed || reached[i] {
			return
		}
		reached[i] = true
		for _, next := range edges[i] {
			visit(next)
		}
	}
	visit(0)
	return reached
}
