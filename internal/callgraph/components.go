// Package callgraph provides algorithms shared by Oak's call-graph analyses.
package callgraph

// Components returns strongly connected components in callee-first order.
// Names and outgoing edges are visited in the order supplied. Each name and
// each edge reachable from names is visited once.
func Components[E any](names []string, outgoing func(string) []E, target func(E) string) [][]string {
	// Tarjan's active stack contains discovered functions that have not yet
	// been assigned to a component. low records the oldest active index
	// reachable through a DFS subtree and a back edge.
	index := make(map[string]int, len(names))
	active := make(map[string]bool, len(names))
	stack := make([]string, 0, len(names))
	var components [][]string
	var visit func(string) int
	visit = func(name string) int {
		id := len(index)
		index[name] = id
		low := id
		stack = append(stack, name)
		active[name] = true
		for _, edge := range outgoing(name) {
			callee := target(edge)
			if idx, seen := index[callee]; !seen {
				low = min(low, visit(callee))
			} else if active[callee] {
				low = min(low, idx)
			}
		}
		if low == id {
			var members []string
			for {
				n := len(stack) - 1
				member := stack[n]
				stack = stack[:n]
				active[member] = false
				members = append(members, member)
				if member == name {
					break
				}
			}
			components = append(components, members)
		}
		return low
	}
	for _, name := range names {
		if _, seen := index[name]; !seen {
			visit(name)
		}
	}
	return components
}
