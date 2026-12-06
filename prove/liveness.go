package prove

import (
	"encoding/binary"
	"fmt"
	"math"
	"slices"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// Protocol liveness (docs/spec/125-verification.md section 2b). A
// protocol's `eventually` entries are checked over the reachable states of
// its projection: the interpreter runs name_initial, name_legal, and
// name_next over every step value (payloads enumerated like a theorem's
// parameters), the graph is labeled by step and by whether the step changed
// the state, and each entry is a fair-trap search — `<>T` fails when a fair
// behavior avoiding T exists from the initial state, `P ~> T` when one
// exists from a reachable P-state. A behavior may stutter forever, so every
// state is a candidate trap; a strongly connected set is fair when every
// weakly fair step is disabled somewhere in it or taken inside it, and
// every strongly fair step is disabled everywhere in it or taken inside it
// (refining by removing the states where a failing strongly fair step is
// enabled, as Emerson and Lei do). The verdict is about the projection —
// the first line whose guard holds — which is the executable meaning; the
// TLA+ module states the same entries over the declaration's every-line
// reading for TLC.

type liveState struct {
	state          object.Object
	data           object.Object // nil for a machine without data
	parent, action int           // BFS predecessor and concrete step rank
}

type liveEdge struct {
	step    string // the step's variant name
	to      int
	changes bool // the step changed the state or the data
}

type liveGraph struct {
	states   []liveState
	edges    [][]liveEdge
	index    map[string]int
	keyBuf   []byte
	namesBuf []string
	// nans is the exploration's record of the NaNs its operations yield:
	// every call of the interpreter that builds or labels the graph runs
	// under it (tracked below).
	nans *object.NaNs
}

// The explorer rests every verdict on the interpreter, whose NaN for an
// operation is one choice of the many the language allows (docs/spec/
// 20-types.md section 11.3.3). So each call it makes — the initial state
// and data, a step's guard, a step's effect, an invariant or a liveness
// predicate on a reachable state — runs with those NaNs tracked
// (evaluator/nan_observation.go) under the exploration's own record. A
// NaN an effect stores in the data stays some NaN in the explored state
// and in every later call that reads it; the allowlisted uses (arithmetic,
// the IEEE comparisons, is_nan) count nothing, and the graph is then the
// same for every NaN. One use that reads which NaN it is — its bits, its
// sign through copysign, a derived package global — and the reachable
// states, or the predicate's value on them, are the interpreter's: the
// exploration stops there with no verdict, and the row says which element
// of the protocol read it.

// observedIn is the reason an exploration gives up: element read which
// NaN an operation yielded. global is the derived package global it read,
// when that is what it read.
func observedIn(element, global string) string {
	if global != "" {
		global = modules.DemangleText(global)
		return fmt.Sprintf("%s reads %s, computed at load from which NaN an operation yielded: its sign, quiet bit, and payload are the implementation's (docs/spec/20-types.md section 11.3.3)", element, global)
	}
	return fmt.Sprintf("%s reads which NaN an operation yields: its sign, quiet bit, and payload are the implementation's (docs/spec/20-types.md section 11.3.3)", element)
}

// tracked runs a part of an exploration whose interpreter calls run under
// nans, guarded like a tracked case of the exhaustive rung
// (evaluator.GuardSomeNaN): a use of an operation's NaN that nobody
// classified stops the interpreter, which is an observation in element().
func tracked(nans *object.NaNs, element func() string, part func() string) string {
	var reason string
	_, stopped := evaluator.GuardSomeNaN(nans, func() object.Object {
		reason = part()
		return nil
	})
	if stopped {
		return observedIn(element(), nans.TakeGlobal())
	}
	return reason
}

// protocolLiveness reports one row per `eventually` entry of every
// protocol that declares one.
func protocolLiveness(model *compiler.SemanticModel, env *object.Environment, cases int) []Result {
	var results []Result
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl.Name == nil || len(decl.Liveness) == 0 {
			continue
		}
		results = append(results, checkProtocolLiveness(model.TypeChecker, env, decl, cases)...)
	}
	return results
}

func entryText(entry *ast.ProtocolLiveness) string {
	if entry.From != nil {
		return fmt.Sprintf("eventually %s -> %s", entry.From.String(), entry.Target.String())
	}
	return "eventually " + entry.Target.String()
}

func checkProtocolLiveness(tc *typechecker.TypeChecker, env *object.Environment, decl *ast.ProtocolDeclaration, cases int) []Result {
	name := decl.Name.Value
	prefix := compiler.ProtocolPrefix(name)
	rows := func(status Status, detail string) []Result {
		results := make([]Result, 0, len(decl.Liveness))
		for k, entry := range decl.Liveness {
			results = append(results, Result{Name: fmt.Sprintf("%s_live%d", prefix, k+1), Status: status,
				Detail: entryText(entry) + ": " + detail})
		}
		return results
	}
	graph, reason := exploreProtocol(tc, env, decl, cases)
	if reason != "" {
		return rows(Open, reason)
	}
	weak, strong := map[string]bool{}, map[string]bool{}
	var fairness []string
	for _, f := range decl.Fairness {
		variant := stepVariant(f.Step.Value)
		if f.Strong {
			strong[variant] = true
			fairness = append(fairness, "strongly fair "+f.Step.Value)
		} else {
			weak[variant] = true
			fairness = append(fairness, "fair "+f.Step.Value)
		}
	}
	under := "with no fairness declared"
	if len(fairness) > 0 {
		under = "under " + strings.Join(fairness, ", ")
	}
	var results []Result
	for k, entry := range decl.Liveness {
		rowName := fmt.Sprintf("%s_live%d", prefix, k+1)
		text := entryText(entry)
		target, reason := graph.evaluate(env, compiler.ProtocolLivenessName(name, k+1, "to"))
		if reason != "" {
			results = append(results, Result{Name: rowName, Status: Open, Detail: text + ": " + reason})
			continue
		}
		var starts []int
		if entry.From == nil {
			if !target[0] {
				starts = []int{0}
			}
		} else {
			from, reason := graph.evaluate(env, compiler.ProtocolLivenessName(name, k+1, "from"))
			if reason != "" {
				results = append(results, Result{Name: rowName, Status: Open, Detail: text + ": " + reason})
				continue
			}
			for i := range graph.states {
				if from[i] && !target[i] {
					starts = append(starts, i)
				}
			}
		}
		if entry, trap := graph.fairTrap(starts, target, weak, strong); trap != nil {
			results = append(results, Result{Name: rowName, Status: Refuted,
				Detail: fmt.Sprintf("%s: counterexample %s: from %s a fair behavior never reaches the target, staying within %s",
					text, under, graph.describe(entry), graph.describeSet(trap))})
			continue
		}
		results = append(results, Result{Name: rowName, Status: Decided,
			Detail: fmt.Sprintf("%s: holds on all %d reachable states %s", text, len(graph.states), under)})
	}
	return results
}

// stepVariant spells a step name as its NameStep variant: tick -> Tick.
func stepVariant(step string) string {
	if step == "" {
		return step
	}
	return strings.ToUpper(step[:1]) + step[1:]
}

// exploreProtocol enumerates the reachable states of the projection, at
// most cases of them.
func exploreProtocol(tc *typechecker.TypeChecker, env *object.Environment, decl *ast.ProtocolDeclaration, cases int) (*liveGraph, string) {
	// One record for the exploration, and for the predicates evaluated on
	// its graph afterwards: explorations that run together share nothing.
	nans := &object.NaNs{}
	element := "the initial state"
	var graph *liveGraph
	reason := tracked(nans, func() string { return element }, func() string {
		var reason string
		graph, reason = exploreTracked(tc, env, decl, cases, nans, &element)
		return reason
	})
	// Only the state-count bound returns a partial graph. It may supply a path.
	return graph, reason
}

// exploreTracked is the exploration under nans. element is kept naming
// the element of the protocol whose evaluation is under way.
// triesPerCase bounds an exploration's (state, step) tries at this many
// times --cases: 1,048,576 at the default, a few seconds in the
// interpreter, where the largest exploration of the corpus tries 65,537
// (docs/spec/125-verification.md section 2b).
const triesPerCase = 16

func exploreTracked(tc *typechecker.TypeChecker, env *object.Environment, decl *ast.ProtocolDeclaration, cases int, nans *object.NaNs, element *string) (*liveGraph, string) {
	name := decl.Name.Value
	prefix := compiler.ProtocolPrefix(name)
	lookup := func(fn string) (object.Object, string) {
		value, found := env.Get(fn)
		if !found {
			return nil, fmt.Sprintf("the projection %s is not loaded", fn)
		}
		return value, ""
	}
	initialFn, reason := lookup(prefix + "_initial")
	if reason != "" {
		return nil, reason
	}
	legalFn, reason := lookup(prefix + "_legal")
	if reason != "" {
		return nil, reason
	}
	nextFn, reason := lookup(prefix + "_next")
	if reason != "" {
		return nil, reason
	}
	withData := decl.Data != nil
	var initialDataFn object.Object
	if withData {
		if initialDataFn, reason = lookup(prefix + "_initial_data"); reason != "" {
			return nil, reason
		}
	}
	stepType := tc.ParseTypeExpression(&ast.Identifier{Value: name + "Step"})
	if stepType == nil {
		return nil, "the step type does not resolve"
	}
	// The step values are enumerated once and tried at every reachable
	// state, so their number is bounded by cases before they are built: a
	// payload record of two u8 fields alone is 65536 steps.
	space := newFiniteDomains(tc, env)
	size, sizeReason := space.size(stepType)
	if sizeReason != "" {
		return nil, "steps: " + sizeReason
	}
	if size > int64(cases) {
		return nil, fmt.Sprintf("steps: %d step values exceed %d cases (refine the payload types, or raise --cases)", size, cases)
	}
	steps, reason := space.values(stepType)
	if reason != "" {
		return nil, "steps: " + reason
	}
	stepVariants := make([]string, len(steps))
	for i, step := range steps {
		if adt, isADT := step.(*object.ADTValue); isADT {
			stepVariants[i] = adt.Variant
		}
	}
	// Pre-filter candidate step indices by source control state using the
	// protocol's transition table so impossible (state, step) pairs never invoke
	// the interpreter, while preserving the exact original step order.
	var allowedByState map[string][]int
	if len(decl.Transitions) > 0 {
		allowedVariants := make(map[string]map[string]bool)
		for _, t := range decl.Transitions {
			if t.From == nil || t.Name == nil {
				continue
			}
			from := t.From.Value
			if allowedVariants[from] == nil {
				allowedVariants[from] = make(map[string]bool)
			}
			allowedVariants[from][stepVariant(t.Name.Value)] = true
		}
		allowedByState = make(map[string][]int, len(allowedVariants))
		for from, variants := range allowedVariants {
			var list []int
			for i, v := range stepVariants {
				if variants[strings.TrimPrefix(v, ".")] {
					list = append(list, i)
				}
			}
			allowedByState[from] = list
		}
	}
	// The element a call belongs to, named once per step: the loop below
	// only stores the string.
	guardOf, effectOf := make([]string, len(steps)), make([]string, len(steps))
	for i, variant := range stepVariants {
		guardOf[i] = "the guard of step " + strings.TrimPrefix(variant, ".")
		effectOf[i] = "the effect of step " + strings.TrimPrefix(variant, ".")
	}
	allStepIndices := make([]int, len(steps))
	for i := range steps {
		allStepIndices[i] = i
	}
	// Every call counts in nans; one that observed ends the exploration.
	observed := func() string {
		if nans.Observed() == 0 {
			return ""
		}
		return observedIn(*element, nans.TakeGlobal())
	}
	settle := func(outcome object.Object) (object.Object, string) {
		if reason := observed(); reason != "" {
			return nil, reason
		}
		if e, isErr := outcome.(*object.Error); isErr {
			return nil, "evaluation failed: " + e.Message
		}
		return outcome, ""
	}
	call := func(fn object.Object, args []object.Object) (object.Object, string) {
		return settle(evaluator.ApplyTrackingNaNs(fn, args, nans))
	}
	callNoCopy := func(fn object.Object, args []object.Object) (object.Object, string) {
		return settle(evaluator.ApplyNoCopyTrackingNaNs(fn, args, nans))
	}
	// legalFn reads data and step by value without mutating them; verify
	// statically once so disabled steps skip both deepCopy and copyValue.
	legalReadOnly := !functionMutatesParam(legalFn, 0) && !functionMutatesParam(legalFn, 1) && (!withData || !functionMutatesParam(legalFn, 2))
	// Because exploreProtocol invokes nextFn only after legalFn returned true
	// for the exact same (state, data, step), skip the redundant leading
	// assert(prefix_legal(...)) inside the projected nextFn, and when nextFn
	// has the standard `oak_record = data[0]; ...; data[0] = oak_record; oak_result`
	// shape, capture `oak_record` directly instead of making a second write-back copy.
	fastNextFn, capturedLocal := prepareFastNextFn(nextFn, prefix+"_legal", withData)
	nextMutatesInPlace := withData && capturedLocal == "" && nextFnMutatesSpanElement(fastNextFn, 1)
	nextStepReadOnly := !functionMutatesParam(fastNextFn, 0) && ((withData && !functionMutatesParam(fastNextFn, 2)) || (!withData && !functionMutatesParam(fastNextFn, 1)))

	graph := &liveGraph{
		index:  make(map[string]int, 64),
		keyBuf: make([]byte, 0, 128),
		nans:   nans,
	}
	s0, reason := call(initialFn, nil)
	if reason != "" {
		return nil, reason
	}
	var d0 object.Object
	if withData {
		*element = "the initial data"
		if d0, reason = call(initialDataFn, nil); reason != "" {
			return nil, reason
		}
	}
	graph.add(s0, d0)

	args2 := make([]object.Object, 2)
	args3 := make([]object.Object, 3)
	buffer := &object.Array{Elements: make([]object.Object, 1)}
	span := &object.View{Array: buffer, Start: 0, Len: 1, Writable: true}

	// Every step value is tried at every reachable state, so the two
	// bounds above still admit cases² tries: a u16 field set by a u16
	// payload asked for 65536 × 65536 legal calls and an edge for each, and
	// the exploration neither ended nor stopped growing. The tries are
	// bounded too, and past the bound the exploration stops like one past
	// its states: no entry is decided on what it reached.
	maxTries := int64(cases) * triesPerCase
	tries := int64(0)
	for at := 0; at < len(graph.states); at++ {
		current := graph.states[at]
		candidateSteps := allStepIndices
		if allowedByState != nil {
			if adt, isADT := current.state.(*object.ADTValue); isADT {
				candidateSteps = allowedByState[strings.TrimPrefix(adt.Variant, ".")]
			}
		}
		for _, si := range candidateSteps {
			if tries++; tries > maxTries {
				return graph, fmt.Sprintf("more than %d steps to try over the reachable states (raise --cases)", maxTries)
			}
			step := steps[si]
			*element = guardOf[si]
			var legal object.Object
			if withData {
				args3[0] = current.state
				args3[2] = step
				if legalReadOnly {
					args3[1] = current.data
					legal, reason = callNoCopy(legalFn, args3)
				} else {
					args3[1] = deepCopy(current.data)
					legal, reason = call(legalFn, args3)
				}
			} else {
				args2[0] = current.state
				args2[1] = step
				if legalReadOnly {
					legal, reason = callNoCopy(legalFn, args2)
				} else {
					legal, reason = call(legalFn, args2)
				}
			}
			if reason != "" {
				return nil, reason
			}
			if flag, isBool := legal.(*object.Boolean); !isBool || !flag.Value {
				continue
			}
			*element = effectOf[si]
			var next, nextData object.Object
			if withData {
				if capturedLocal != "" && nextStepReadOnly {
					buffer.Elements[0] = current.data
					args3[0] = current.state
					args3[1] = span
					args3[2] = step
					next, nextData = evaluator.ApplyNoCopyCaptureTrackingNaNs(fastNextFn, args3, capturedLocal, nans)
					if reason := observed(); reason != "" {
						return nil, reason
					}
					if e, isErr := next.(*object.Error); isErr {
						return nil, "evaluation failed: " + e.Message
					}
					if nextData == nil {
						return nil, "evaluation failed: missing captured protocol data"
					}
				} else {
					if nextMutatesInPlace {
						buffer.Elements[0] = deepCopy(current.data)
					} else {
						buffer.Elements[0] = current.data
					}
					args3[0] = current.state
					args3[1] = span
					args3[2] = step
					if nextStepReadOnly {
						next, reason = callNoCopy(fastNextFn, args3)
					} else {
						next, reason = call(fastNextFn, args3)
					}
					if reason != "" {
						return nil, reason
					}
					nextData = buffer.Elements[0]
				}
			} else {
				args2[0] = current.state
				args2[1] = step
				if nextStepReadOnly {
					next, reason = callNoCopy(fastNextFn, args2)
				} else {
					next, reason = call(fastNextFn, args2)
				}
				if reason != "" {
					return nil, reason
				}
			}
			prior := len(graph.states)
			to := graph.add(next, nextData)
			if to == prior {
				graph.states[to].parent, graph.states[to].action = at, si
			}
			if len(graph.states) > cases {
				return graph, fmt.Sprintf("more than %d reachable states (raise --cases)", cases)
			}
			graph.edges[at] = append(graph.edges[at], liveEdge{step: stepVariants[si], to: to, changes: to != at})
		}
	}
	return graph, ""
}

func (g *liveGraph) add(state, data object.Object) int {
	g.keyBuf = encodeCanonicalKey(g.keyBuf[:0], state, &g.namesBuf)
	if data != nil {
		g.keyBuf = append(g.keyBuf, '|')
		g.keyBuf = encodeCanonicalKey(g.keyBuf, data, &g.namesBuf)
	}
	if at, seen := g.index[string(g.keyBuf)]; seen {
		return at
	}
	g.index[string(g.keyBuf)] = len(g.states)
	g.states = append(g.states, liveState{state: state, data: data})
	g.edges = append(g.edges, nil)
	return len(g.states) - 1
}

// evaluate applies a projected predicate to every reachable state.
func (g *liveGraph) evaluate(env *object.Environment, predicate string) ([]bool, string) {
	element := func() string { return "the predicate " + predicate }
	var out []bool
	// The graph's record has counted nothing while the graph was built,
	// but an earlier predicate may have observed: this one starts here.
	before := g.nans.Observed()
	reason := tracked(g.nans, element, func() string {
		var reason string
		out, reason = g.evaluateTracked(env, predicate, before)
		if reason == "" && g.nans.Observed() != before {
			return observedIn(element(), g.nans.TakeGlobal())
		}
		return reason
	})
	if reason != "" {
		return nil, reason
	}
	return out, ""
}

func (g *liveGraph) evaluateTracked(env *object.Environment, predicate string, before uint64) ([]bool, string) {
	fn, found := env.Get(predicate)
	if !found {
		return nil, fmt.Sprintf("the projection %s is not loaded", predicate)
	}
	out := make([]bool, len(g.states))
	readOnly := !functionMutatesParam(fn, 1)
	args1 := make([]object.Object, 1)
	args2 := make([]object.Object, 2)
	for i, st := range g.states {
		var res object.Object
		if st.data != nil {
			args2[0] = st.state
			if readOnly {
				args2[1] = st.data
				res = evaluator.ApplyNoCopyTrackingNaNs(fn, args2, g.nans)
			} else {
				args2[1] = deepCopy(st.data)
				res = evaluator.ApplyTrackingNaNs(fn, args2, g.nans)
			}
		} else {
			args1[0] = st.state
			res = evaluator.ApplyNoCopyTrackingNaNs(fn, args1, g.nans)
		}
		if g.nans.Observed() != before {
			// The predicate's value here is the interpreter's choice.
			return nil, ""
		}
		switch v := res.(type) {
		case *object.Boolean:
			out[i] = v.Value
		case *object.Error:
			return nil, "evaluation failed: " + v.Message
		default:
			return nil, "the predicate did not evaluate to a Bool"
		}
	}
	return out, ""
}

// fairTrap searches, from the start states and within the states that do
// not satisfy target, for a fair strongly connected set; it returns the
// start state that reaches it and the set.
func (g *liveGraph) fairTrap(starts []int, target []bool, weak, strong map[string]bool) (int, []int) {
	for _, start := range starts {
		// The states reachable from start without passing through the target.
		reach := map[int]bool{start: true}
		queue := []int{start}
		for len(queue) > 0 {
			at := queue[0]
			queue = queue[1:]
			for _, edge := range g.edges[at] {
				if !target[edge.to] && !reach[edge.to] {
					reach[edge.to] = true
					queue = append(queue, edge.to)
				}
			}
		}
		if trap := g.fairComponent(reach, weak, strong); trap != nil {
			return start, trap
		}
	}
	return -1, nil
}

// fairComponent finds a fair strongly connected set inside the given set
// of states, or nil.
func (g *liveGraph) fairComponent(set map[int]bool, weak, strong map[string]bool) []int {
	for _, component := range g.components(set) {
		inside := map[int]bool{}
		for _, at := range component {
			inside[at] = true
		}
		enabledIn := func(at int, step string) bool {
			for _, edge := range g.edges[at] {
				if edge.step == step && edge.changes {
					return true
				}
			}
			return false
		}
		takenInside := func(step string) bool {
			for _, at := range component {
				for _, edge := range g.edges[at] {
					if edge.step == step && edge.changes && inside[edge.to] {
						return true
					}
				}
			}
			return false
		}
		dead := false
		for step := range weak {
			everywhere := true
			for _, at := range component {
				if !enabledIn(at, step) {
					everywhere = false
					break
				}
			}
			if everywhere && !takenInside(step) {
				dead = true // no sub-cycle can escape a step that is enabled throughout
				break
			}
		}
		if dead {
			continue
		}
		var failing []string
		for step := range strong {
			somewhere := false
			for _, at := range component {
				if enabledIn(at, step) {
					somewhere = true
					break
				}
			}
			if somewhere && !takenInside(step) {
				failing = append(failing, step)
			}
		}
		if len(failing) == 0 {
			sort.Ints(component)
			return component
		}
		// A strongly fair step enabled somewhere but never taken: a smaller
		// trap may avoid the states where it is enabled.
		smaller := map[int]bool{}
		for _, at := range component {
			keep := true
			for _, step := range failing {
				if enabledIn(at, step) {
					keep = false
				}
			}
			if keep {
				smaller[at] = true
			}
		}
		if len(smaller) > 0 && len(smaller) < len(component) {
			if trap := g.fairComponent(smaller, weak, strong); trap != nil {
				return trap
			}
		}
	}
	return nil
}

// components lists the strongly connected components of the subgraph on
// set (Tarjan), singletons included.
func (g *liveGraph) components(set map[int]bool) [][]int {
	index := map[int]int{}
	low := map[int]int{}
	onStack := map[int]bool{}
	var stack []int
	var out [][]int
	counter := 0
	var visit func(at int)
	visit = func(at int) {
		index[at] = counter
		low[at] = counter
		counter++
		stack = append(stack, at)
		onStack[at] = true
		for _, edge := range g.edges[at] {
			if !set[edge.to] {
				continue
			}
			if _, seen := index[edge.to]; !seen {
				visit(edge.to)
				if low[edge.to] < low[at] {
					low[at] = low[edge.to]
				}
			} else if onStack[edge.to] && index[edge.to] < low[at] {
				low[at] = index[edge.to]
			}
		}
		if low[at] == index[at] {
			var component []int
			for {
				top := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[top] = false
				component = append(component, top)
				if top == at {
					break
				}
			}
			out = append(out, component)
		}
	}
	nodes := make([]int, 0, len(set))
	for at := range set {
		nodes = append(nodes, at)
	}
	sort.Ints(nodes)
	for _, at := range nodes {
		if _, seen := index[at]; !seen {
			visit(at)
		}
	}
	return out
}

func (g *liveGraph) trace(at int) ProtocolTrace {
	trace := ProtocolTrace{Actions: []int64{}}
	for at != 0 {
		trace.Actions = append(trace.Actions, int64(g.states[at].action))
		at = g.states[at].parent
	}
	slices.Reverse(trace.Actions)
	return trace
}

func (g *liveGraph) describe(at int) string {
	return g.states[at].describe()
}

func (st liveState) describe() string {
	if st.data == nil {
		return canonicalKey(st.state)
	}
	return canonicalKey(st.state) + " with " + canonicalKey(st.data)
}

func (g *liveGraph) describeSet(set []int) string {
	parts := make([]string, 0, len(set))
	for i, at := range set {
		if i == 4 {
			parts = append(parts, fmt.Sprintf("... (%d states)", len(set)))
			break
		}
		parts = append(parts, g.describe(at))
	}
	return "{" + strings.Join(parts, "; ") + "}"
}

// encodeCanonicalKey appends an unambiguous, deterministic binary encoding
// of value to dst, reusing namesBuf for sorted record field names so state
// lookups allocate nothing.
func encodeCanonicalKey(dst []byte, value object.Object, namesBuf *[]string) []byte {
	switch v := value.(type) {
	case nil:
		return append(dst, 'N')
	case *object.Boolean:
		if v.Value {
			return append(dst, 'T')
		}
		return append(dst, 'F')
	case *object.Integer:
		dst = append(dst, 'I')
		return binary.LittleEndian.AppendUint64(dst, uint64(v.Value))
	case *object.U128:
		dst = append(dst, 'U')
		dst = binary.LittleEndian.AppendUint64(dst, v.Hi)
		return binary.LittleEndian.AppendUint64(dst, v.Lo)
	case *object.Float:
		dst = append(dst, 'D')
		dst = binary.LittleEndian.AppendUint64(dst, math.Float64bits(v.Value))
		return append(dst, byte(v.Bits))
	case object.SomeNaN:
		// An operation's NaN is one value whichever NaN it is: two states
		// that differ only in the pattern the interpreter chose are one
		// state. It is no pattern a program wrote ('D' above), which is
		// kept bit for bit.
		dst = append(dst, 'Q')
		return append(dst, byte(v.Bits()))
	case *object.String:
		dst = append(dst, 'S')
		dst = binary.LittleEndian.AppendUint32(dst, uint32(len(v.Value)))
		return append(dst, v.Value...)
	case *object.ADTValue:
		if v.Value == nil {
			dst = append(dst, 'v')
			dst = binary.LittleEndian.AppendUint32(dst, uint32(len(v.Variant)))
			return append(dst, v.Variant...)
		}
		dst = append(dst, 'V')
		dst = binary.LittleEndian.AppendUint32(dst, uint32(len(v.Variant)))
		dst = append(dst, v.Variant...)
		return encodeCanonicalKey(dst, v.Value, namesBuf)
	case *object.Array:
		dst = append(dst, '[')
		dst = binary.LittleEndian.AppendUint32(dst, uint32(len(v.Elements)))
		for _, element := range v.Elements {
			dst = encodeCanonicalKey(dst, element, namesBuf)
		}
		return dst
	case *object.Record:
		dst = append(dst, '{')
		dst = binary.LittleEndian.AppendUint32(dst, uint32(len(v.Fields)))
		base := len(*namesBuf)
		usedOrder := false
		if len(v.Order) == len(v.Fields) {
			usedOrder = true
			for _, name := range v.Order {
				if _, ok := v.Fields[name]; !ok {
					usedOrder = false
					*namesBuf = (*namesBuf)[:base]
					break
				}
				*namesBuf = append(*namesBuf, name)
			}
			if usedOrder {
				names := (*namesBuf)[base:]
				sortStringsSmall(names)
				for i := 1; i < len(names); i++ {
					if names[i] == names[i-1] {
						usedOrder = false
						*namesBuf = (*namesBuf)[:base]
						break
					}
				}
			}
		}
		if !usedOrder {
			for name := range v.Fields {
				*namesBuf = append(*namesBuf, name)
			}
			sortStringsSmall((*namesBuf)[base:])
		}
		names := (*namesBuf)[base:]
		for _, name := range names {
			dst = binary.LittleEndian.AppendUint32(dst, uint32(len(name)))
			dst = append(dst, name...)
			dst = encodeCanonicalKey(dst, v.Fields[name], namesBuf)
		}
		*namesBuf = (*namesBuf)[:base]
		return dst
	}
	s := value.Inspect()
	dst = append(dst, '?')
	dst = binary.LittleEndian.AppendUint32(dst, uint32(len(s)))
	return append(dst, s...)
}

func sortStringsSmall(s []string) {
	if len(s) <= 16 {
		for i := 1; i < len(s); i++ {
			v := s[i]
			j := i - 1
			for j >= 0 && s[j] > v {
				s[j+1] = s[j]
				j--
			}
			s[j+1] = v
		}
		return
	}
	sort.Strings(s)
}

// functionMutatesParam conservatively reports whether fn may mutate its
// parameter at paramIdx in place (through field/index assignment or span).
// Calls to other functions snapshot arguments in evalExpressions, and variable
// bindings / pattern bindings copy values, so only direct mutations or span
// borrows of paramName can reach caller storage.
func functionMutatesParam(fnObj object.Object, paramIdx int) bool {
	fn, ok := fnObj.(*object.Function)
	if !ok || fn.Body == nil || fn.Variadic || len(fn.Dispatch) > 0 {
		return true
	}
	if paramIdx < 0 || paramIdx >= len(fn.Parameters) || fn.Parameters[paramIdx] == nil {
		return false
	}
	return blockMutatesName(fn.Body, fn.Parameters[paramIdx].Value, false)
}

// nextFnMutatesSpanElement reports whether nextFn mutates an element through
// its span parameter in place (e.g. data[0].x = v) rather than only replacing
// the whole slot (data[0] = local_copy).
func nextFnMutatesSpanElement(fnObj object.Object, paramIdx int) bool {
	fn, ok := fnObj.(*object.Function)
	if !ok || fn.Body == nil || fn.Variadic || len(fn.Dispatch) > 0 {
		return true
	}
	if paramIdx < 0 || paramIdx >= len(fn.Parameters) || fn.Parameters[paramIdx] == nil {
		return true
	}
	return blockMutatesName(fn.Body, fn.Parameters[paramIdx].Value, true)
}

func rootIdentName(expr ast.Expression) string {
	for {
		switch e := expr.(type) {
		case *ast.Identifier:
			return e.Value
		case *ast.IndexExpression:
			expr = e.Left
		case *ast.PrefixExpression:
			expr = e.Right
		default:
			return ""
		}
	}
}

// isDirectSlotAssign reports whether target is `name[idx]` directly (replacing
// the whole element in the span rather than mutating a nested field/array).
func isDirectSlotAssign(target *ast.IndexExpression, name string) bool {
	if target == nil || target.Dot {
		return false
	}
	id, ok := target.Left.(*ast.Identifier)
	return ok && id.Value == name
}

func blockMutatesName(block *ast.BlockStatement, name string, allowSlotReplace bool) bool {
	if block == nil {
		return false
	}
	for _, stmt := range block.Statements {
		if stmtMutatesName(stmt, name, allowSlotReplace) {
			return true
		}
	}
	return false
}

func stmtMutatesName(stmt ast.Statement, name string, allowSlotReplace bool) bool {
	if stmt == nil {
		return false
	}
	switch s := stmt.(type) {
	case *ast.ExpressionStatement:
		return exprMutatesName(s.Expression, name, allowSlotReplace)
	case *ast.VariableDeclaration:
		return exprMutatesName(s.Value, name, allowSlotReplace)
	case *ast.AssignmentStatement:
		if s.Name != nil && s.Name.Value == name {
			return true
		}
		return exprMutatesName(s.Value, name, allowSlotReplace)
	case *ast.IndexAssignmentStatement:
		if s.Target != nil && rootIdentName(s.Target) == name {
			if !(allowSlotReplace && isDirectSlotAssign(s.Target, name)) {
				return true
			}
		}
		return exprMutatesName(s.Target, name, allowSlotReplace) || exprMutatesName(s.Value, name, allowSlotReplace)
	case *ast.WhileStatement:
		return exprMutatesName(s.Condition, name, allowSlotReplace) || blockMutatesName(s.Body, name, allowSlotReplace)
	case *ast.IfStatement:
		return exprMutatesName(s.Condition, name, allowSlotReplace) ||
			blockMutatesName(s.Consequence, name, allowSlotReplace) ||
			stmtMutatesName(s.Alternative, name, allowSlotReplace)
	case *ast.BlockStatement:
		return blockMutatesName(s, name, allowSlotReplace)
	case *ast.BreakStatement:
		return false
	case *ast.ReturnStatement:
		return exprMutatesName(s.Value, name, allowSlotReplace)
	case *ast.UnsafeBlock:
		return blockMutatesName(s.Body, name, allowSlotReplace)
	default:
		return true
	}
}

func exprMutatesName(expr ast.Expression, name string, allowSlotReplace bool) bool {
	if expr == nil {
		return false
	}
	switch e := expr.(type) {
	case *ast.IntegerLiteral, *ast.FloatLiteral, *ast.StringLiteral, *ast.Boolean, *ast.Identifier, *ast.FieldAccessorExpression:
		return false
	case *ast.PrefixExpression:
		return exprMutatesName(e.Right, name, allowSlotReplace)
	case *ast.InfixExpression:
		return exprMutatesName(e.Left, name, allowSlotReplace) || exprMutatesName(e.Right, name, allowSlotReplace)
	case *ast.IndexExpression:
		return exprMutatesName(e.Left, name, allowSlotReplace) || exprMutatesName(e.Index, name, allowSlotReplace)
	case *ast.SliceExpression:
		return exprMutatesName(e.Seq, name, allowSlotReplace) || exprMutatesName(e.Low, name, allowSlotReplace) || exprMutatesName(e.High, name, allowSlotReplace)
	case *ast.VariantExpression:
		return exprMutatesName(e.Payload, name, allowSlotReplace)
	case *ast.ArrayLiteral:
		for _, el := range e.Elements {
			if exprMutatesName(el, name, allowSlotReplace) {
				return true
			}
		}
		return false
	case *ast.RecordLiteral:
		for _, v := range e.Fields {
			if exprMutatesName(v, name, allowSlotReplace) {
				return true
			}
		}
		return false
	case *ast.BlockExpression:
		return blockMutatesName(e.Block, name, allowSlotReplace)
	case *ast.MatchExpression:
		if exprMutatesName(e.Scrutinee, name, allowSlotReplace) {
			return true
		}
		for _, arm := range e.Arms {
			if exprMutatesName(arm.Body, name, allowSlotReplace) {
				return true
			}
		}
		return false
	case *ast.QuantifierExpression:
		return exprMutatesName(e.Body, name, allowSlotReplace)
	case *ast.InvocationExpression:
		if id, isIdent := e.Function.(*ast.Identifier); isIdent {
			if id.Value == "span" || id.Value == "span_as" || id.Value == "volatile_zero" {
				for _, arg := range e.Arguments {
					if rootIdentName(arg) == name {
						return true
					}
				}
			}
		}
		if exprMutatesName(e.Function, name, allowSlotReplace) {
			return true
		}
		for _, arg := range e.Arguments {
			if exprMutatesName(arg, name, allowSlotReplace) {
				return true
			}
		}
		return false
	default:
		return true
	}
}

// prepareFastNextFn returns a shallow copy of nextFn without its leading
// `assert(<legalName>(...))` statement when present. When withData is true
// and the trailing write-back is the compiler-synthesized
// `data[0] = oak_record; oak_result` (where oak_record is a fresh local copy
// not mutated through data), it also drops the redundant write-back statement
// and returns "oak_record" so exploreProtocol can capture that local directly
// via evaluator.ApplyNoCopyCapture with one copy instead of two.
func prepareFastNextFn(nextFn object.Object, legalName string, withData bool) (object.Object, string) {
	fn, ok := nextFn.(*object.Function)
	if !ok || fn.Body == nil || fn.Variadic || len(fn.Dispatch) > 0 {
		return nextFn, ""
	}
	isLegalAssert := func(stmt ast.Statement) bool {
		es, ok := stmt.(*ast.ExpressionStatement)
		if !ok {
			return false
		}
		assertCall, ok := es.Expression.(*ast.InvocationExpression)
		if !ok || len(assertCall.Arguments) != 1 {
			return false
		}
		assertId, ok := assertCall.Function.(*ast.Identifier)
		if !ok || assertId.Value != "assert" {
			return false
		}
		legalCall, ok := assertCall.Arguments[0].(*ast.InvocationExpression)
		if !ok {
			return false
		}
		legalId, ok := legalCall.Function.(*ast.Identifier)
		return ok && legalId.Value == legalName
	}
	var stmts []ast.Statement
	bodyTok := fn.Body.Token
	if len(fn.Body.Statements) >= 2 && isLegalAssert(fn.Body.Statements[0]) {
		stmts = fn.Body.Statements[1:]
	} else if len(fn.Body.Statements) == 1 {
		if es, ok := fn.Body.Statements[0].(*ast.ExpressionStatement); ok {
			if be, ok := es.Expression.(*ast.BlockExpression); ok && be.Block != nil && len(be.Block.Statements) >= 2 && isLegalAssert(be.Block.Statements[0]) {
				stmts = be.Block.Statements[1:]
				bodyTok = be.Block.Token
			}
		}
	}
	if stmts == nil {
		return nextFn, ""
	}
	// Check for the compiler-projected data write-back pattern:
	//   stmts[0]: oak_record: T = data[0]
	//   ...
	//   stmts[n-2]: data[0] = oak_record
	//   stmts[n-1]: <result expr> (not referencing data)
	if withData && len(stmts) >= 4 && len(fn.Parameters) == 3 && fn.Parameters[1] != nil {
		dataParam := fn.Parameters[1].Value
		if vd, ok := stmts[0].(*ast.VariableDeclaration); ok && vd.Name != nil && vd.Value != nil {
			localName := vd.Name.Value
			if ia, ok := stmts[len(stmts)-2].(*ast.IndexAssignmentStatement); ok && isDirectSlotAssign(ia.Target, dataParam) {
				if valId, ok := ia.Value.(*ast.Identifier); ok && valId.Value == localName {
					if tail, ok := stmts[len(stmts)-1].(*ast.ExpressionStatement); ok && !exprMutatesName(tail.Expression, dataParam, false) {
						trimmed := make([]ast.Statement, 0, len(stmts)-1)
						trimmed = append(trimmed, stmts[:len(stmts)-2]...)
						trimmed = append(trimmed, stmts[len(stmts)-1])
						inner := &ast.BlockStatement{Token: bodyTok, Statements: trimmed}
						if !blockMutatesName(inner, dataParam, false) {
							fast := *fn
							fast.Body = inner
							return &fast, localName
						}
					}
				}
			}
		}
	}
	fast := *fn
	fast.Body = &ast.BlockStatement{
		Token:      bodyTok,
		Statements: stmts,
	}
	return &fast, ""
}

// canonicalKey renders a value deterministically (record fields sorted),
// as the identity of a state.
func canonicalKey(value object.Object) string {
	switch v := value.(type) {
	case *object.Record:
		names := make([]string, 0, len(v.Fields))
		for name := range v.Fields {
			names = append(names, name)
		}
		sort.Strings(names)
		parts := make([]string, len(names))
		for i, name := range names {
			parts[i] = name + ": " + canonicalKey(v.Fields[name])
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case *object.Array:
		parts := make([]string, len(v.Elements))
		for i, element := range v.Elements {
			parts[i] = canonicalKey(element)
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case *object.ADTValue:
		if v.Value != nil {
			return v.Variant + "(" + canonicalKey(v.Value) + ")"
		}
		return v.Variant
	case nil:
		return "()"
	}
	return value.Inspect()
}

// deepCopy duplicates the mutable structure of a value, so a projection
// that writes through its span never reaches an explored state.
func deepCopy(value object.Object) object.Object {
	switch v := value.(type) {
	case *object.Record:
		fields := make(map[string]object.Object, len(v.Fields))
		for name, field := range v.Fields {
			fields[name] = deepCopy(field)
		}
		return &object.Record{Fields: fields}
	case *object.Array:
		elements := make([]object.Object, len(v.Elements))
		for i, element := range v.Elements {
			elements[i] = deepCopy(element)
		}
		return &object.Array{Elements: elements}
	case *object.ADTValue:
		if v.Value == nil {
			return v
		}
		return &object.ADTValue{TypeName: v.TypeName, Variant: v.Variant, Value: deepCopy(v.Value)}
	}
	return value
}

// exploreInvariants gives an invariant candidate the inductive check left
// short of `decided` — a data domain too large to enumerate, or an
// inductive step that fails only at a state no run reaches — a verdict
// over the reachable states themselves: the candidate is evaluated on
// every state the projection reaches (prove/liveness.go's exploration,
// bounded by cases). The reachable graph of a machine over a u32 budget
// is small even though the domain is not, so the row is decided or
// refuted with a reachable counterexample; a graph beyond the bound keeps
// the inductive summary.
func exploreInvariants(results []Result, model *compiler.SemanticModel, env *object.Environment, cases int, candidates map[string]*ast.ProtocolDeclaration, functions map[string]*ast.FunctionStatement) []Result {
	if len(candidates) == 0 {
		return results
	}
	graphs := map[string]*liveGraph{}
	reasons := map[string]string{}
	superseded := map[string]bool{}
	for i, r := range results {
		decl, isCandidate := candidates[r.Name]
		if !isCandidate || r.Status == Decided {
			continue
		}
		name := decl.Name.Value
		graph, explored := graphs[name]
		if !explored {
			graph, reasons[name] = exploreProtocol(model.TypeChecker, env, decl, cases)
			graphs[name] = graph
		}
		if why := reasons[name]; why != "" {
			results[i].Detail += " (reachable states: " + why + ")"
		}
		// The empty path is checkable even if the action domain exceeds the budget.
		if graph == nil {
			trace := ProtocolTrace{Actions: []int64{}}
			if state, err := replayProtocolTrace(model, env, decl, r.Name, trace); err == nil {
				results[i] = traceResult(r, trace, state)
				superseded[r.Name] = true
			}
			continue
		}
		holds, reason := graph.evaluate(env, r.Name)
		if reason != "" {
			results[i].Detail += " (reachable states: " + reason + ")"
			continue
		}
		failing := -1
		for at, ok := range holds {
			if !ok {
				failing = at
				break
			}
		}
		if failing >= 0 {
			trace := graph.trace(failing)
			state, err := replayProtocolTrace(model, env, decl, r.Name, trace)
			if err != nil {
				results[i].Detail += fmt.Sprintf(" (counterexample replay: %v)", err)
				continue
			}
			results[i] = traceResult(r, trace, state)
		} else if reasons[name] != "" {
			continue // Only a closed graph establishes an invariant.
		} else {
			results[i] = Result{Name: r.Name, Status: Decided,
				Detail: fmt.Sprintf("invariant: holds on all %d reachable states (%s)", len(graph.states), r.Detail)}
		}
		superseded[r.Name] = true
	}
	if len(superseded) == 0 {
		return results
	}
	// The reachable verdict stands for the candidate: its obligation rows,
	// summarized in the candidate's detail, no longer count on their own.
	kept := results[:0]
	for _, r := range results {
		fn := functions[r.Name]
		if fn == nil || fn.ProtocolProof == nil || !superseded[fn.ProtocolProof.Invariant] {
			kept = append(kept, r)
		}
	}
	return kept
}
