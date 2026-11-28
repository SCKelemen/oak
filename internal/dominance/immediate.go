// Package dominance computes immediate dominators from a CFG's reverse postorder.
package dominance

// Immediate uses the Cooper-Harvey-Kennedy algorithm. The caller numbers
// reachable blocks in reverse postorder starting at the entry (0). rank maps a
// predecessor to its number, or -1 for an unreachable predecessor. The result
// contains parent ranks, with -1 for the entry.
func Immediate[P any](count int, predecessors func(int) []P, rank func(P) int) []int {
	parent := make([]int, count)
	if count == 0 {
		return parent
	}
	// Root points to itself while solving. Ignore backedges until their
	// predecessors have been visited. Each known parent precedes its child.
	for i := 1; i < count; i++ {
		parent[i] = -1
	}
	for changed := true; changed; {
		changed = false
		for block := 1; block < count; block++ {
			common := -1
			for _, predecessor := range predecessors(block) {
				p := rank(predecessor)
				if p < 0 || parent[p] < 0 {
					continue
				}
				if common < 0 {
					common = p
					continue
				}
				for p != common {
					if p > common {
						p = parent[p]
					} else {
						common = parent[common]
					}
				}
			}
			if common != parent[block] {
				parent[block] = common
				changed = true
			}
		}
	}
	parent[0] = -1
	return parent
}
