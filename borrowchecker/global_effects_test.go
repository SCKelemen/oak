package borrowchecker

import (
	"maps"
	"testing"
)

// Compare propagation with the definition of a summary: join the direct
// accesses of every reachable body. Include every three-node call graph,
// hence self recursion, mutual recursion, fan-in and disconnected bodies.
func TestGlobalAccessesMatchReachableBodies(t *testing.T) {
	names := []string{"reader", "forward", "writer"}
	direct := map[string]map[string]bool{
		"reader": {"a": false}, "forward": {"b": false}, "writer": {"a": true},
	}
	for edges := 0; edges < 1<<9; edges++ {
		bc := New()
		bc.globalAccesses = make(map[string]map[string]bool)
		calls := make(map[string]map[string]bool)
		for i, caller := range names {
			bc.globalAccesses[caller] = maps.Clone(direct[caller])
			calls[caller] = make(map[string]bool)
			for j, callee := range names {
				if edges&(1<<(3*i+j)) != 0 {
					calls[caller][callee] = true
				}
			}
		}
		bc.propagateGlobalAccesses(calls)
		for _, start := range names {
			visited := make(map[string]bool)
			var visit func(string)
			visit = func(name string) {
				if visited[name] {
					return
				}
				visited[name] = true
				for next := range calls[name] {
					visit(next)
				}
			}
			visit(start)
			want := make(map[string]bool)
			if visited["reader"] || visited["writer"] {
				want["a"] = visited["writer"]
			}
			if visited["forward"] {
				want["b"] = false
			}
			if !maps.Equal(bc.globalAccesses[start], want) {
				t.Fatalf("edges %09b, start %s: got %v, want %v", edges, start, bc.globalAccesses[start], want)
			}
		}
	}
}
