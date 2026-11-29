package callgraph

import "testing"

// The stack-discipline certificate uses component order as well as membership.
// Check both against transitive reachability for every three-function graph.
func TestComponentsAgainstReachability(t *testing.T) {
	names := []string{"a", "b", "c"}
	for mask := range 1 << 9 {
		edges := make(map[string][]string)
		var reach [3][3]bool
		for i, name := range names {
			reach[i][i] = true
			for j, target := range names {
				if mask&(1<<(3*i+j)) != 0 {
					edges[name] = append(edges[name], target)
					reach[i][j] = true
				}
			}
		}
		for k := range names {
			for i := range names {
				for j := range names {
					reach[i][j] = reach[i][j] || reach[i][k] && reach[k][j]
				}
			}
		}
		ranks := map[string]int{}
		groups := Components(names, func(name string) []string { return edges[name] }, func(target string) string { return target })
		for rank, members := range groups {
			for _, name := range members {
				if _, duplicate := ranks[name]; duplicate {
					t.Fatalf("graph %09b contains %s twice: %v", mask, name, groups)
				}
				ranks[name] = rank
			}
		}
		for i, from := range names {
			if _, present := ranks[from]; !present {
				t.Fatalf("graph %09b omitted %s: %v", mask, from, groups)
			}
			for j, to := range names {
				mutual := reach[i][j] && reach[j][i]
				if (ranks[from] == ranks[to]) != mutual || reach[i][j] && ranks[from] < ranks[to] {
					t.Fatalf("graph %09b has incorrect ranks for %s and %s: %v", mask, from, to, groups)
				}
			}
		}
	}
}
