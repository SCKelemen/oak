package optir

import "github.com/SCKelemen/oak/internal/dominance"

type dominatorNode struct {
	Dominator
	first, end int // half-open preorder interval of the dominator subtree
}

type dominatorTree map[BlockID]dominatorNode

// order is the reverse postorder of the entire reachable, edge-checked CFG.
func computeDominators(order []BlockID, predecessors map[BlockID][]BlockID) dominatorTree {
	rank := make(map[BlockID]int, len(order))
	for i, id := range order {
		rank[id] = i
	}
	parents := dominance.Immediate(len(order),
		func(i int) []BlockID { return predecessors[order[i]] },
		func(id BlockID) int { return rank[id] },
	)

	return indexDominatorTree(order, parents)
}

func indexDominatorTree(order []BlockID, parents []int) dominatorTree {
	// Parents precede children in reverse postorder. Count descendants from
	// the leaves up, then partition each parent's interval among its children.
	size := make([]int, len(order))
	for i := len(order) - 1; i >= 0; i-- {
		size[i]++
		if p := parents[i]; p >= 0 {
			size[p] += size[i]
		}
	}
	tree := make(dominatorTree, len(order))
	nextChild := make([]int, len(order))
	for i, id := range order {
		node := dominatorNode{Dominator: Dominator{Block: id}}
		if p := parents[i]; p >= 0 {
			node.Immediate, node.HasImmediate = order[p], true
			node.Depth = tree[order[p]].Depth + 1
			node.first = nextChild[p]
			nextChild[p] += size[i]
		}
		nextChild[i] = node.first + 1
		node.end = node.first + size[i]
		tree[id] = node
	}
	return tree
}

func (tree dominatorTree) dominates(definition, use BlockID) bool {
	a, hasDefinition := tree[definition]
	b, hasUse := tree[use]
	return hasDefinition && hasUse && a.first <= b.first && b.first < a.end
}
