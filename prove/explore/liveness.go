package explore

import (
	"fmt"
	"sort"
)

// graphEdge represents one concrete transition in the explored state graph.
type graphEdge struct {
	From       int
	To         int
	ActionRank int
	VariantIdx int
}

// StateGraph holds the explicit transition graph exported by the compiled
// explorer when liveness checking is requested.
type StateGraph struct {
	NumStates int
	Parents   []int
	Actions   []int
	Edges     [][]graphEdge
}

// fairCondition is a compiled weak or strong fairness constraint operating
// either on an entire step variant (existential over payload) or on one
// concrete action rank (per-payload fairness, MC-17).
type fairCondition struct {
	Label      string
	Strong     bool
	PerPayload bool
	VariantIdx int
	ActionRank int
}

func (fc fairCondition) matches(e graphEdge) bool {
	if e.From == e.To {
		return false // stuttering edges do not satisfy fairness (TLA+ / Oak semantics)
	}
	if fc.PerPayload {
		return e.ActionRank == fc.ActionRank
	}
	return e.VariantIdx == fc.VariantIdx
}

// lassoWitness is the graph-level counterexample produced by Tarjan SCC +
// Emerson-Lei fair-cycle search.
type lassoWitness struct {
	StartState int     // state satisfying `from` (0 for `eventually T`)
	LoopEntry  int     // entry node of the fair cycle inside the trap SCC
	FromIndex  int     // index in Stem states where StartState sits
	StemRanks  []int64 // action ranks from initial state 0 -> StartState -> LoopEntry
	CycleRanks []int64 // action ranks closing LoopEntry -> ... -> LoopEntry
	Stutter    bool    // true if the fair trap is a singleton stutter state
	TrapStates []int   // sorted state indices of the fair SCC
}

// compileFairConditions expands FairnessRules into concrete fairConditions.
func compileFairConditions(spec *protocolSpec, rules []FairnessRule) ([]fairCondition, error) {
	variantByName := make(map[string]int, len(spec.StepVariants))
	for _, sv := range spec.StepVariants {
		variantByName[sv.StepName] = sv.Index
		variantByName[sv.VariantName] = sv.Index
	}
	var out []fairCondition
	for _, r := range rules {
		vi, ok := variantByName[r.StepName]
		if !ok {
			vi, ok = variantByName[stepVariantName(r.StepName)]
		}
		if !ok {
			return nil, fmt.Errorf("explore: fairness references unknown step %q in protocol %s", r.StepName, spec.Name)
		}
		if !r.PerPayload {
			out = append(out, fairCondition{
				Label:      r.Describe(),
				Strong:     r.Strong,
				PerPayload: false,
				VariantIdx: vi,
				ActionRank: -1,
			})
		} else {
			sv := spec.StepVariants[vi]
			for rank := sv.StartRank; rank < sv.StartRank+sv.Count; rank++ {
				out = append(out, fairCondition{
					Label:      fmt.Sprintf("%s[rank=%d]", r.Describe(), rank),
					Strong:     r.Strong,
					PerPayload: true,
					VariantIdx: vi,
					ActionRank: rank,
				})
			}
		}
	}
	return out, nil
}

// findFairLasso searches the state graph for a counterexample to `eventually T`
// (when from == nil) or `eventually P -> T` (when from != nil) under the given
// weak and strong fairness conditions. Returns nil if the property holds.
func (g *StateGraph) findFairLasso(from, target []bool, conds []fairCondition) *lassoWitness {
	if g.NumStates == 0 {
		return nil
	}
	var starts []int
	if from == nil {
		if !target[0] {
			starts = []int{0}
		}
	} else {
		for s := 0; s < g.NumStates; s++ {
			if from[s] && !target[s] {
				starts = append(starts, s)
			}
		}
	}
	if len(starts) == 0 {
		return nil
	}

	// Fast BFS scratch buffers reused across start states.
	reachParent := make([]int, g.NumStates)
	reachAction := make([]int, g.NumStates)
	seenStamp := make([]int, g.NumStates)
	stamp := 0

	for _, start := range starts {
		stamp++
		seenStamp[start] = stamp
		reachParent[start] = -1
		reachAction[start] = -1
		queue := []int{start}
		for head := 0; head < len(queue); head++ {
			u := queue[head]
			for _, e := range g.Edges[u] {
				if !target[e.To] && seenStamp[e.To] != stamp {
					seenStamp[e.To] = stamp
					reachParent[e.To] = u
					reachAction[e.To] = e.ActionRank
					queue = append(queue, e.To)
				}
			}
		}

		// Build subgraph node set = queue (every node reachable from start avoiding target).
		trap := g.findFairComponent(queue, conds)
		if trap == nil {
			continue
		}

		// Pick the trap node closest to start (first one encountered in BFS order `queue`).
		inTrap := make(map[int]bool, len(trap))
		for _, u := range trap {
			inTrap[u] = true
		}
		entry := trap[0]
		for _, u := range queue {
			if inTrap[u] {
				entry = u
				break
			}
		}

		// Reconstruct stem: 0 -> ... -> start (via BFS tree Parents) + start -> ... -> entry (avoiding target).
		prefixRanks := g.pathFromInitial(start)
		fromIndex := len(prefixRanks)

		var suffixRanks []int64
		for cur := entry; cur != start; cur = reachParent[cur] {
			suffixRanks = append(suffixRanks, int64(reachAction[cur]))
		}
		reverseInt64s(suffixRanks)

		stemRanks := make([]int64, 0, len(prefixRanks)+len(suffixRanks))
		stemRanks = append(stemRanks, prefixRanks...)
		stemRanks = append(stemRanks, suffixRanks...)

		cycleRanks, stutter := g.reconstructFairCycle(trap, inTrap, entry, conds)
		sortedTrap := append([]int(nil), trap...)
		sort.Ints(sortedTrap)

		return &lassoWitness{
			StartState: start,
			LoopEntry:  entry,
			FromIndex:  fromIndex,
			StemRanks:  stemRanks,
			CycleRanks: cycleRanks,
			Stutter:    stutter,
			TrapStates: sortedTrap,
		}
	}
	return nil
}

func (g *StateGraph) pathFromInitial(state int) []int64 {
	var ranks []int64
	for cur := state; cur != 0 && cur >= 0; cur = g.Parents[cur] {
		ranks = append(ranks, int64(g.Actions[cur]))
	}
	reverseInt64s(ranks)
	return ranks
}

// findFairComponent runs iterative Tarjan SCC + Emerson-Lei refinement on
// `nodes` to find a fair strongly connected trap (including singleton stutter
// traps when no fairness rule forbids stuttering there).
func (g *StateGraph) findFairComponent(nodes []int, conds []fairCondition) []int {
	if len(nodes) == 0 {
		return nil
	}
	// Iterative worklist of node sets to refine (avoids recursion depth issues).
	worklist := [][]int{nodes}
	for len(worklist) > 0 {
		set := worklist[len(worklist)-1]
		worklist = worklist[:len(worklist)-1]

		sccs := g.tarjanSCCs(set)
		for _, comp := range sccs {
			inside := make(map[int]bool, len(comp))
			for _, u := range comp {
				inside[u] = true
			}

			enabledAt := func(u int, fc fairCondition) bool {
				for _, e := range g.Edges[u] {
					if fc.matches(e) {
						return true
					}
				}
				return false
			}
			takenInside := func(fc fairCondition) bool {
				for _, u := range comp {
					for _, e := range g.Edges[u] {
						if inside[e.To] && fc.matches(e) {
							return true
						}
					}
				}
				return false
			}

			// Weak fairness check: if any weakly fair condition is enabled at
			// EVERY state of comp and never taken inside comp, no subset of
			// comp can satisfy it.
			weakDead := false
			for _, fc := range conds {
				if fc.Strong {
					continue
				}
				allEnabled := true
				for _, u := range comp {
					if !enabledAt(u, fc) {
						allEnabled = false
						break
					}
				}
				if allEnabled && !takenInside(fc) {
					weakDead = true
					break
				}
			}
			if weakDead {
				continue
			}

			// Strong fairness check: collect all strongly fair conditions that
			// are enabled somewhere in comp but never taken inside comp.
			var failingStrong []fairCondition
			for _, fc := range conds {
				if !fc.Strong {
					continue
				}
				anyEnabled := false
				for _, u := range comp {
					if enabledAt(u, fc) {
						anyEnabled = true
						break
					}
				}
				if anyEnabled && !takenInside(fc) {
					failingStrong = append(failingStrong, fc)
				}
			}
			if len(failingStrong) == 0 {
				sort.Ints(comp)
				return comp
			}

			// Emerson-Lei refinement: any fair subset of comp must avoid every
			// state where a failing strongly fair condition is enabled.
			var smaller []int
			for _, u := range comp {
				keep := true
				for _, fc := range failingStrong {
					if enabledAt(u, fc) {
						keep = false
						break
					}
				}
				if keep {
					smaller = append(smaller, u)
				}
			}
			if len(smaller) > 0 && len(smaller) < len(comp) {
				worklist = append(worklist, smaller)
			}
		}
	}
	return nil
}

// tarjanSCCs computes all strongly connected components of the induced
// subgraph on `nodes` using an iterative (non-recursive) Tarjan algorithm.
// Singletons are included because TLA+/Oak semantics allow implicit stuttering.
func (g *StateGraph) tarjanSCCs(nodes []int) [][]int {
	sorted := append([]int(nil), nodes...)
	sort.Ints(sorted)
	inSet := make(map[int]bool, len(sorted))
	for _, u := range sorted {
		inSet[u] = true
	}

	index := make(map[int]int, len(sorted))
	low := make(map[int]int, len(sorted))
	onStack := make(map[int]bool, len(sorted))
	var tarjanStack []int
	var out [][]int
	nextIdx := 0

	type frame struct {
		u       int
		edgeIdx int
	}
	var callStack []frame

	for _, root := range sorted {
		if _, seen := index[root]; seen {
			continue
		}
		index[root] = nextIdx
		low[root] = nextIdx
		nextIdx++
		tarjanStack = append(tarjanStack, root)
		onStack[root] = true
		callStack = append(callStack, frame{u: root, edgeIdx: 0})

		for len(callStack) > 0 {
			top := &callStack[len(callStack)-1]
			u := top.u
			edges := g.Edges[u]
			advanced := false
			for top.edgeIdx < len(edges) {
				e := edges[top.edgeIdx]
				top.edgeIdx++
				v := e.To
				if !inSet[v] {
					continue
				}
				if _, seen := index[v]; !seen {
					index[v] = nextIdx
					low[v] = nextIdx
					nextIdx++
					tarjanStack = append(tarjanStack, v)
					onStack[v] = true
					callStack = append(callStack, frame{u: v, edgeIdx: 0})
					advanced = true
					break
				} else if onStack[v] && index[v] < low[u] {
					low[u] = index[v]
				}
			}
			if advanced {
				continue
			}
			// Finished exploring all outgoing edges of u.
			callStack = callStack[:len(callStack)-1]
			if low[u] == index[u] {
				var comp []int
				for {
					w := tarjanStack[len(tarjanStack)-1]
					tarjanStack = tarjanStack[:len(tarjanStack)-1]
					onStack[w] = false
					comp = append(comp, w)
					if w == u {
						break
					}
				}
				out = append(out, comp)
			}
			if len(callStack) > 0 {
				parent := callStack[len(callStack)-1].u
				if low[u] < low[parent] {
					low[parent] = low[u]
				}
			}
		}
	}
	return out
}

// reconstructFairCycle builds a closed walk inside the fair SCC `comp`
// starting and ending at `entry` that witnesses every weak and strong fairness
// condition in `conds`.
func (g *StateGraph) reconstructFairCycle(comp []int, inComp map[int]bool, entry int, conds []fairCondition) ([]int64, bool) {
	if len(comp) == 1 {
		// Singleton stutter trap: use a self-loop edge if one exists; otherwise
		// implicit TLA+ stuttering (empty cycle with stutter=true).
		for _, e := range g.Edges[entry] {
			if e.To == entry {
				return []int64{int64(e.ActionRank)}, true
			}
		}
		return nil, true
	}

	// Collect required edges and required disabled-states inside comp so that
	// repeating the constructed closed walk satisfies every fairness condition.
	var mustEdges []graphEdge
	var mustStates []int
	seenStateReq := make(map[int]bool)

	for _, fc := range conds {
		if fc.Strong {
			// If enabled anywhere in comp, pick one changing edge of fc inside comp.
			anyEnabled := false
			for _, u := range comp {
				for _, e := range g.Edges[u] {
					if fc.matches(e) {
						anyEnabled = true
						break
					}
				}
				if anyEnabled {
					break
				}
			}
			if !anyEnabled {
				continue
			}
			if edge, found := g.findMatchingEdgeInComp(comp, inComp, fc); found {
				mustEdges = append(mustEdges, edge)
			}
		} else {
			// Weak fairness: prefer a state where fc is disabled (cheaper), else
			// pick a changing edge of fc inside comp.
			disabledNode := -1
			for _, u := range comp {
				enabled := false
				for _, e := range g.Edges[u] {
					if fc.matches(e) {
						enabled = true
						break
					}
				}
				if !enabled {
					disabledNode = u
					if u == entry {
						break
					}
				}
			}
			if disabledNode >= 0 {
				if !seenStateReq[disabledNode] {
					seenStateReq[disabledNode] = true
					mustStates = append(mustStates, disabledNode)
				}
			} else if edge, found := g.findMatchingEdgeInComp(comp, inComp, fc); found {
				mustEdges = append(mustEdges, edge)
			}
		}
	}

	var cycleRanks []int64
	visited := map[int]bool{entry: true}
	cur := entry

	appendPath := func(dst int) {
		if cur == dst {
			return
		}
		pathEdges := g.shortestPathInComp(cur, dst, inComp)
		for _, e := range pathEdges {
			cycleRanks = append(cycleRanks, int64(e.ActionRank))
			visited[e.To] = true
			cur = e.To
		}
	}

	for _, e := range mustEdges {
		appendPath(e.From)
		cycleRanks = append(cycleRanks, int64(e.ActionRank))
		visited[e.To] = true
		cur = e.To
	}
	for _, s := range mustStates {
		if !visited[s] {
			appendPath(s)
		}
	}
	if len(cycleRanks) == 0 {
		// Ensure a non-trivial cycle inside comp (since |comp| > 1 and comp is strongly connected).
		for _, e := range g.Edges[entry] {
			if inComp[e.To] && e.To != entry {
				cycleRanks = append(cycleRanks, int64(e.ActionRank))
				cur = e.To
				break
			}
		}
	}
	appendPath(entry)
	return cycleRanks, false
}

func (g *StateGraph) findMatchingEdgeInComp(comp []int, inComp map[int]bool, fc fairCondition) (graphEdge, bool) {
	for _, u := range comp {
		for _, e := range g.Edges[u] {
			if inComp[e.To] && fc.matches(e) {
				return e, true
			}
		}
	}
	return graphEdge{}, false
}

func (g *StateGraph) shortestPathInComp(src, dst int, inComp map[int]bool) []graphEdge {
	if src == dst {
		return nil
	}
	prevEdge := make(map[int]graphEdge, len(inComp))
	seen := map[int]bool{src: true}
	queue := []int{src}
	for head := 0; head < len(queue); head++ {
		u := queue[head]
		for _, e := range g.Edges[u] {
			if !inComp[e.To] || seen[e.To] {
				continue
			}
			seen[e.To] = true
			prevEdge[e.To] = e
			if e.To == dst {
				var path []graphEdge
				for cur := dst; cur != src; {
					pe := prevEdge[cur]
					path = append(path, pe)
					cur = pe.From
				}
				for i, j := 0, len(path)-1; i < j; i, j = i+1, j-1 {
					path[i], path[j] = path[j], path[i]
				}
				return path
			}
			queue = append(queue, e.To)
		}
	}
	return nil
}

func reverseInt64s(s []int64) {
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
}
