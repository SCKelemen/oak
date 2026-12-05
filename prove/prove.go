// Package prove discharges a checked program's theorems
// (docs/spec/125-verification.md). A theorem is a Bool-valued function whose
// parameters are universally quantified; this package runs the ladder the
// spec states — the compiler's own deciders first, the Lean projection for
// the rest — and reports one status per theorem. Nothing here is trusted
// beyond what it computes: a `decided` theorem was evaluated on every
// element of its finite domain by the interpreter that the differential
// witnesses hold to the compiled program, and an `open` theorem carries the
// reason it is open.
package prove

import (
	"context"
	"fmt"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
	"reflect"
	"runtime"
	"sync"
	"sync/atomic"
)

// Status is where a theorem stands on the ladder.
type Status string

const (
	// Decided: the compiler evaluated the statement on every element of its
	// finite parameter domain and every case held.
	Decided Status = "decided"
	// Refuted: the compiler found a counterexample; the theorem is false.
	Refuted Status = "refuted"
	// Open: no decider applies; the Lean projection carries the statement.
	Open Status = "open"
	// Pending marks a theorem whose bit-level decision is deferred to the
	// Oak solver (TheoremsWith with deferred set): the result carries its
	// problems and ResolvePending settles it.
	Pending Status = "pending"
)

// Result is one theorem's outcome.
type Result struct {
	Name   string
	Status Status
	// Advisory rows report a finding about the program rather than a claim
	// it makes — guard exclusivity, where a refutation says the two
	// readings of a protocol differ, not that the program is wrong — and
	// do not decide `oak prove`'s exit status.
	Advisory bool
	// Invariant rows quantify over reachable protocol states.
	Invariant bool
	// Trace contains the concrete action ranks from initialization to a violation.
	Trace *ProtocolTrace
	// Detail says how the status was reached: the number of cases decided,
	// the counterexample, or why the deciders do not apply.
	Detail string
	// Order and Nodes are set for a theorem decided at the bit level: the
	// variable order that proved it and the diagram's size, which the Oak
	// solver replays (ProblemFor).
	Order string
	Nodes int
	// Problems are a pending theorem's serializations, one per variable
	// order, for the Oak solver; fallback is what stands when the solver
	// cannot decide (enumeration, or the open result with its reason).
	Problems []asm.Problem
	fallback func() Result
	// Exhaustive says which evaluation an exhaustive-rung row rests on
	// (enumerate), "" for a row of another rung. A family of tests that
	// exists to exercise one of them asserts it, so a change that moves
	// the family to another path fails the test instead of passing on it.
	Exhaustive ExhaustivePath
	// EvidenceClass classifies the proof evidence behind Status.
	EvidenceClass EvidenceClass `json:"evidence_class,omitempty"`
	// Certified reports whether a standalone certificate was independently
	// verified by VerifyCertificate for this row.
	Certified bool `json:"certified,omitempty"`
	// Source location of the theorem or property declaration (1-based line and UTF-16 column).
	File      string `json:"file,omitempty"`
	Line      int    `json:"line,omitempty"`
	Column    int    `json:"column,omitempty"`
	EndLine   int    `json:"end_line,omitempty"`
	EndColumn int    `json:"end_column,omitempty"`
}

// ExhaustivePath is the evaluation the exhaustive rung rested a row on.
type ExhaustivePath string

const (
	// ExhaustiveInterpreter: the lowering takes the theorem and its claim
	// reads no operation's NaN; the interpreter's evaluation stands.
	ExhaustiveInterpreter ExhaustivePath = "the interpreter"
	// ExhaustiveLowered: the lowering takes the theorem and its claim
	// reads an operation's NaN; every case is settled on the lowered
	// claim, beside a tracked evaluation.
	ExhaustiveLowered ExhaustivePath = "the lowered claim"
	// ExhaustiveTracked: the lowering does not take the theorem; the
	// verdict rests on the interpreter with NaNs tracked, alone.
	ExhaustiveTracked ExhaustivePath = "the tracked interpreter"
)

// SolverVerdict is what the Oak solver reports for one theorem: the
// status (0 proven, 1 refuted, 2 budget exceeded, 3 unsupported, 4 a
// witness input trapped), which variant (variable order) decided, its
// node count, and, for a refuted theorem, the variables set on a path to
// the failing root (or the witness input's set bits).
// OakSkeletonProven is the status the solver written in Oak reports when
// the Oak lowering's problem exceeded its node budget and the problem's
// control skeleton proved it (prove/solver/driver.oak skeleton_in_oak, the
// twin of asm/skeleton.go): decided, at the skeleton's node count.
const OakSkeletonProven = 10

type SolverVerdict struct {
	Status int
	Winner int
	Nodes  int
	Vars   []uint32
	// Lowered is set when the Oak lowering produced the terms (the
	// interleaved order), not the Go lowering's serialized problem.
	Lowered bool
	// LeafNames are the theorem's leaves as the Oak serializer sorted
	// them, the names a refutation's variables read through.
	LeafNames []string
}

// DefaultCases bounds the exhaustive decider: the product of the parameter
// domains a theorem is evaluated over.
const DefaultCases = 1 << 16

// Theorems discharges every theorem of the checked model, in source order.
// cases bounds the exhaustive decider (DefaultCases when zero).
func Theorems(model *compiler.SemanticModel, cases int) ([]Result, error) {
	return TheoremsWith(model, cases, false)
}

// TheoremsWith is Theorems with the bit-level rung deferred when asked:
// a theorem the exhaustive decider does not reach is returned Pending
// with its problems (asm.ExportProblems) for the Oak solver, after the
// Go decider's witness pass has had its say, and ResolvePending settles it
// from the solver's verdict.
func TheoremsWith(model *compiler.SemanticModel, cases int, deferred bool) ([]Result, error) {
	ice.Enter(ice.Prove)
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return nil, fmt.Errorf("prove: no checked program")
	}
	if cases <= 0 {
		cases = DefaultCases
	}
	theorems := typechecker.Theorems(model.Tree.Root)
	liveness := 0
	for _, decl := range compiler.Protocols(model.Tree) {
		liveness += len(decl.Liveness)
	}
	if len(theorems) == 0 && liveness == 0 {
		return nil, nil
	}
	env, err := proofEnvironment(model)
	if err != nil {
		return nil, fmt.Errorf("prove: loading the program in the interpreter: %w", err)
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return nil, err
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	// Each theorem is prepared in order (its domains through the checker
	// and the interpreter), then decided — the enumeration or the bit-level
	// rung — on a worker per CPU, since deciding reads shared state only.
	// A proof reads immutable globals. Access to unquantified package state fails closed.
	space := newFiniteDomains(model.TypeChecker, env)
	preps := make([]prepared, len(theorems))
	for i, theorem := range theorems {
		preps[i] = prepare(space, functions, theorem, cases, deferred)
	}
	results := make([]Result, len(theorems))
	workers := runtime.GOMAXPROCS(0)
	if workers > len(theorems) {
		workers = len(theorems)
	}
	if workers < 2 {
		for i := range preps {
			results[i] = preps[i].run(model.TypeChecker, decls, functions)
		}
	} else {
		var next atomic.Int64
		var wg sync.WaitGroup
		// A worker's panic continues on this goroutine once the workers are
		// done, where a command reports it (internal/ice).
		var crash ice.Relay
		for w := 0; w < workers; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				defer crash.Catch(nil)
				for {
					i := int(next.Add(1)) - 1
					if i >= len(preps) {
						return
					}
					results[i] = preps[i].run(model.TypeChecker, decls, functions)
				}
			}()
		}
		wg.Wait()
		crash.Rethrow()
	}
	// A protocol's `eventually` entries are decided over its reachable
	// states (prove/liveness.go), after the theorems.
	candidates := invariantCandidates(model.Tree)
	results = summarizeInvariants(results, functions, candidates)
	results = summarizeExclusivity(results, functions)
	results = exploreInvariants(results, model, env, cases, candidates, functions)
	for i := range results {
		results[i].Invariant = candidates[results[i].Name] != nil
	}
	results = append(results, protocolLiveness(model, env, cases)...)
	PopulateEvidenceClasses(results)
	attachLocations(results, model, functions)
	return results, nil
}

// summarizeExclusivity folds the guard-exclusivity theorems of one
// (step, state) group into one row named `<prefix> guards <step> from
// <state>`: decided when every pair is disjoint — the first-line and the
// every-line reading coincide — and refuted with the first overlapping
// pair's counterexample otherwise. An open pair leaves the row open.
func summarizeExclusivity(results []Result, functions map[string]*ast.FunctionStatement) []Result {
	type group struct {
		row     Result
		pairs   int
		settled bool
	}
	groups := map[string]*group{}
	var order []string
	var kept []Result
	for _, r := range results {
		fn := functions[r.Name]
		if fn == nil || fn.ProtocolProof == nil || fn.ProtocolProof.Protocol == "" {
			kept = append(kept, r)
			continue
		}
		pair := fn.ProtocolProof
		first, second := pair.First, pair.Second
		key := fmt.Sprintf("%s: guards of %s from %s", pair.Protocol, pair.Step, pair.State)
		g, seen := groups[key]
		if !seen {
			g = &group{row: Result{Name: key, Status: Decided, Advisory: true}}
			groups[key] = g
			order = append(order, key)
		}
		g.pairs++
		switch {
		case r.Status == Refuted && !g.settled:
			g.row = Result{Name: key, Status: Refuted, Advisory: true, Detail: fmt.Sprintf("lines %d and %d can both fire (%s): Oak takes line %d, the model checker explores both — the readings differ there", first, second, r.Detail, first)}
			g.settled = true
		case r.Status != Decided && r.Status != Proved && r.Status != Refuted && !g.settled && g.row.Status != Refuted:
			g.row = Result{Name: key, Status: r.Status, Advisory: true, Detail: fmt.Sprintf("exclusivity of lines %d and %d undecided: %s", first, second, r.Detail)}
		}
	}
	for _, key := range order {
		g := groups[key]
		if g.row.Status == Decided && g.row.Detail == "" {
			g.row.Detail = fmt.Sprintf("pairwise exclusive (%d pairs): the first-line reading and the model checker's every-line reading coincide", g.pairs)
		}
		kept = append(kept, g.row)
	}
	return kept
}

// summarizeInvariants folds the generated obligations of an invariant
// candidate into the candidate's own row: an invariant is a claim about
// the reachable states, not every state, so the candidate is reported by
// its base and step obligations rather than as a universal statement.
// NotInductive starts the detail of an invariant candidate whose step
// obligation is refuted: the candidate is open until the reachable states
// decide it. The Oak prover spells the same words (prove/solver/explore.oak,
// fold_invariants).
const NotInductive = "invariant is not inductive, and the step's failing state may be unreachable: "

func summarizeInvariants(results []Result, functions map[string]*ast.FunctionStatement, candidates map[string]*ast.ProtocolDeclaration) []Result {
	obligations := make(map[string]Result)
	for _, r := range results {
		fn := functions[r.Name]
		if fn != nil && fn.ProtocolProof != nil && fn.ProtocolProof.Invariant != "" {
			obligations[r.Name] = r
		}
	}
	for i, r := range results {
		base, hasBase := obligations[r.Name+BaseSuffix]
		step, hasStep := obligations[r.Name+StepSuffix]
		if candidates[r.Name] == nil {
			continue
		}
		switch {
		case !hasBase || !hasStep:
			results[i] = Result{Name: r.Name, Status: Open, Detail: "missing invariant obligations"}
		case base.Status == Decided && step.Status == Decided:
			results[i] = Result{Name: r.Name, Status: Decided,
				Detail: fmt.Sprintf("invariant: base %s, step %s", base.Detail, step.Detail)}
		case base.Status == Refuted:
			results[i] = Result{Name: r.Name, Status: Open, Detail: "induction base failed: " + base.Detail}
		case step.Status == Refuted:
			// A counterexample to induction need not be a state any run
			// reaches, so it refutes nothing: the candidate stays open
			// until the reachable states decide it (exploreInvariants),
			// refuted only at a reachable state that violates it
			// (125-verification.md section 2a).
			results[i] = Result{Name: r.Name, Status: Open, Detail: NotInductive + step.Detail}
		default:
			results[i] = Result{Name: r.Name, Status: Open,
				Detail: fmt.Sprintf("invariant: base %s (%s), step %s (%s)", base.Status, base.Detail, step.Status, step.Detail)}
		}
	}
	return results
}

// decide runs the exhaustive decider on one theorem.
// Preparing a theorem computes its domains through the
// checker and the interpreter's loaded program before the case enumeration
// or the bit-level rung. Preparation runs in declaration order; run, which
// reads shared state only, runs on a worker (TheoremsWith).
type prepared struct {
	theorem  *ast.FunctionStatement
	name     string
	deferred bool
	ctx      context.Context
	settled  *Result // decided during preparation
	open     *Result // the domain was refused: the bit-level rung with this reason
	fn       object.Object
	domains  []domain
	total    int
	heavy    bool
}

func prepare(space *finiteDomains, functions map[string]*ast.FunctionStatement, theorem *ast.FunctionStatement, cases int, deferred bool) prepared {
	name := theorem.Name.Value
	// A protocol obligation's row is folded into its invariant's before the
	// deferred verdicts land (exploreInvariants), so it stays with the Go
	// decider.
	deferred = deferred && !strings.Contains(name, "__")
	p := prepared{theorem: theorem, name: name, deferred: deferred, total: 1}
	fn, found := space.env.Get(name)
	if !found {
		p.settled = &Result{Name: name, Status: Open, Detail: "the interpreter did not load the theorem"}
		return p
	}
	p.fn = fn
	types := make([]typechecker.Type, 0, len(theorem.Parameters))
	for _, param := range theorem.Parameters {
		typ := space.tc.ParseTypeExpression(param.Type)
		if typ == nil {
			p.open = &Result{Name: name, Status: Open, Detail: fmt.Sprintf("parameter %s: %s does not resolve to a type; stated for Lean", param.Name.Value, param.Type.String())}
			return p
		}
		size, reason := space.size(typ)
		// An empty factor makes the Cartesian product empty even when a
		// preceding parameter is too wide to enumerate.
		if reason == "" && size == 0 {
			p.open = nil
			p.settled = &Result{Name: name, Status: Decided, Detail: "all 0 cases"}
			return p
		}
		if p.open != nil {
			continue
		}
		switch {
		case reason != "":
			p.open = &Result{Name: name, Status: Open, Detail: fmt.Sprintf("parameter %s: %s; stated for Lean", param.Name.Value, reason)}
		case size > int64(cases/p.total):
			p.open = &Result{Name: name, Status: Open, Detail: fmt.Sprintf("the domain exceeds %d cases; stated for Lean", cases)}
		default:
			p.total *= int(size)
			types = append(types, typ)
		}
	}
	if p.open != nil {
		return p
	}
	for i, typ := range types {
		values, reason := space.values(typ)
		if reason != "" {
			p.open = &Result{Name: name, Status: Open, Detail: fmt.Sprintf("parameter %s: %s; stated for Lean", theorem.Parameters[i].Name.Value, reason)}
			return p
		}
		p.domains = append(p.domains, domain{name: theorem.Parameters[i].Name.Value, values: values})
	}
	p.heavy = loopHeavy(theorem, functions)
	return p
}

// run applies the bit-level rung when the domain was
// refused or the body loops, otherwise the enumeration.
func (p prepared) run(tc *typechecker.TypeChecker, decls asm.Declarations, functions map[string]*ast.FunctionStatement) Result {
	if p.settled != nil {
		return *p.settled
	}
	if p.open != nil {
		return bitLevel(p.deferred, tc, decls, p.theorem, functions, *p.open, p.fn)
	}
	// Deferred to the Oak solver: it runs the exhaustive rung itself when
	// the theorem is in its subset, and the Go interpreter's enumeration
	// stands when it declines.
	if p.deferred && !p.heavy {
		return Result{Name: p.name, Status: Pending, fallback: func() Result { return p.exhaust(tc, decls, functions) }}
	}
	// A body with a counted loop goes to the bit-level decider first: the
	// unrolled loop is one term there and the interpreter's costly case
	// (a 64-step product evaluated 65536 times). Enumeration remains the
	// answer when the bit level does not apply.
	if p.heavy {
		r := bitLevel(p.deferred, tc, decls, p.theorem, functions, Result{Name: p.name, Status: Open}, p.fn)
		if r.Status == Pending {
			// Enumeration stands when the solver cannot decide.
			name, fn, domains, total := p.name, p.fn, p.domains, p.total
			theorem := p.theorem
			r.fallback = func() Result {
				r, _ := enumerate(name, fn, domains, total, nanRungFor(tc, decls, theorem, functions))
				return r
			}
			return r
		}
		if r.Status != Open {
			return r
		}
		r, _ = enumerateWithContext(p.ctx, p.name, p.fn, p.domains, p.total, nanRungFor(tc, decls, p.theorem, functions))
		return r
	}
	return p.exhaust(tc, decls, functions)
}

// exhaust runs the exhaustive rung, and the bit-level rung after it when
// the body's evaluation fails at some input. The interpreter reports a trap
// as a failure like any other; the bit level records each trap condition
// as an obligation, so a theorem whose body traps is refuted at the
// trapping input (125-verification.md section 3), and a failure the bit
// level cannot explain keeps the open row with its reason.
func (p prepared) exhaust(tc *typechecker.TypeChecker, decls asm.Declarations, functions map[string]*ast.FunctionStatement) Result {
	r, failed := enumerateWithContext(p.ctx, p.name, p.fn, p.domains, p.total, nanRungFor(tc, decls, p.theorem, functions))
	if !failed {
		return r
	}
	if p.ctx != nil && p.ctx.Err() != nil {
		return Result{Name: p.name, Status: Open, Detail: cancelDetail(p.ctx.Err())}
	}
	return blastOr(tc, decls, p.theorem, functions, r, p.fn)
}

// walkAST visits every node under root in depth-first order, by reflection
// over the node structs' exported fields (pointers, interfaces and slices
// of nodes, and maps of them in key order); tokens and trivia are not nodes
// and are skipped.
func walkAST(root ast.Node, visit func(ast.Node)) {
	if root == nil {
		return
	}
	walkValue(reflect.ValueOf(root), visit)
}

var tokenType = reflect.TypeOf(token.Token{})

func walkValue(v reflect.Value, visit func(ast.Node)) {
	switch v.Kind() {
	case reflect.Interface, reflect.Ptr:
		if v.IsNil() {
			return
		}
		if v.CanInterface() {
			if n, ok := v.Interface().(ast.Node); ok {
				visit(n)
			}
		}
		walkValue(v.Elem(), visit)
	case reflect.Struct:
		if v.Type() == tokenType {
			return
		}
		for i := 0; i < v.NumField(); i++ {
			if !v.Type().Field(i).IsExported() {
				continue
			}
			walkValue(v.Field(i), visit)
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			walkValue(v.Index(i), visit)
		}
	case reflect.Map:
		// In key order, never the map's: a record literal's fields are such
		// a map (ast.RecordLiteral.Fields), and a visitor that keeps its
		// first or its last find — the operation a Lean row names
		// (projectionRequiresTotality), the reserved name synthesis refuses
		// — must report the same one on every run.
		keys := v.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return fmt.Sprint(keys[i]) < fmt.Sprint(keys[j]) })
		for _, key := range keys {
			walkValue(v.MapIndex(key), visit)
		}
	}
}

// The exhaustive rung and the NaN of an operation (docs/spec/20-types.md
// section 11.3.3). The rung evaluates the theorem with the interpreter,
// whose NaN is one of those the language allows an operation to yield: a
// case in which an operation yields a NaN is that case under one choice.
// So the rung asks the bit-level lowering first (asm.LowerCases). Where
// the lowered claim reads no operation's NaN, the interpreter's evaluation
// is the language's and stands. Where it does, every case is settled on
// the lowered claim with the NaN left open (asm.Cases.At): true for every
// NaN, false for every NaN — a counterexample — or dependent on which, and
// one dependent case leaves the theorem open. A claim that only asks
// whether a result is a NaN is settled; one that reads the sign, the quiet
// bit, or the payload of an operation's NaN is not, unless an operand
// decides it (a NaN is signaling only if an operand is). Where the body is
// outside the lowering's subset, the interpreter holds each NaN an
// operation yields as some NaN and counts the uses that depend on which:
// a case with one leaves the theorem open (evaluator/nan_observation.go).

// nanRung is how enumerate answers for the NaN of an operation.
type nanRung struct {
	// cases is the theorem lowered, nil when the lowering refuses it.
	cases *asm.Cases
}

// nanRungFor lowers the theorem for the rung.
func nanRungFor(tc *typechecker.TypeChecker, decls asm.Declarations, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) nanRung {
	stated, callees, guards, reason := forDecider(tc, theorem, functions, decls)
	if reason != "" {
		return nanRung{}
	}
	cases, ok := asm.LowerCases(stated, callees, guards, decls)
	if !ok {
		return nanRung{}
	}
	return nanRung{cases: cases}
}

// nanOpen is the open result for a case that depends on an operation's NaN.
// global names the derived package global the case read, when it read one.
func nanOpen(name, at, global string) Result {
	if global != "" {
		global = modules.DemangleText(global)
		return Result{Name: name, Status: Open, Detail: fmt.Sprintf("at %s the claim reads %s, computed at load from which NaN an operation yielded: its sign, quiet bit, and payload are the implementation's (docs/spec/20-types.md section 11.3.3)", at, global)}
	}
	return Result{Name: name, Status: Open, Detail: fmt.Sprintf("at %s an operation yields a NaN and the claim depends on which: its sign, quiet bit, and payload are the implementation's (docs/spec/20-types.md section 11.3.3)", at)}
}

// scalarCase is the assignment of a case over scalar parameters, false
// when a value is not an integer or a Bool.
func scalarCase(domains []domain, args []object.Object) (map[string]uint64, bool) {
	env := make(map[string]uint64, len(domains))
	for i, d := range domains {
		switch v := args[i].(type) {
		case *object.Integer:
			env[d.name] = uint64(v.Value)
		case *object.Boolean:
			if v.Value {
				env[d.name] = 1
			} else {
				env[d.name] = 0
			}
		default:
			return nil, false
		}
	}
	return env, true
}

// enumerate runs the theorem on every element of its parameter domains;
// failed reports that the body's evaluation failed at the result's input.
func enumerate(name string, fn object.Object, domains []domain, total int, nan nanRung) (r Result, failed bool) {
	return enumerateWithContext(nil, name, fn, domains, total, nan)
}

func enumerateWithContext(ctx context.Context, name string, fn object.Object, domains []domain, total int, nan nanRung) (r Result, failed bool) {
	lowered := nan.cases != nil
	if lowered && nan.cases.SomeNaN() {
		if len(domains) > 0 {
			first := make([]object.Object, len(domains))
			for i, d := range domains {
				first[i] = d.values[0]
			}
			if _, scalar := scalarCase(domains, first); !scalar {
				lowered = false
			}
		}
	}
	// A body the lowering does not take is evaluated with its operations'
	// NaNs tracked. The record is this enumeration's own, carried by the
	// evaluation's scopes, so enumerations that run together do not see
	// each other's NaNs. So is any body when a package global's
	// initializer yielded a NaN: the lowering reads a global as the value
	// the interpreter computed, which is one choice of that NaN. And so is
	// a body whose lowered claim reads an operation's NaN: where the claim
	// leaves a case to which NaN it is, an evaluation that read nothing
	// of it settles the case (enumerateCases).
	r, failed = enumerateCases(ctx, name, fn, domains, total, nan, lowered, !lowered || loadedSomeNaN(fn) || nan.cases.SomeNaN())
	switch {
	case !lowered:
		r.Exhaustive = ExhaustiveTracked
	case nan.cases.SomeNaN():
		r.Exhaustive = ExhaustiveLowered
	default:
		r.Exhaustive = ExhaustiveInterpreter
	}
	return r, failed
}

// loadedSomeNaN reports whether the package fn belongs to loaded with an
// initializer's operation yielding a NaN, or with a global derived from
// one (proofEnvironment).
func loadedSomeNaN(fn object.Object) bool {
	function, ok := fn.(*object.Function)
	return ok && (function.Env.NaNs() != nil || function.Env.AnyDerivedGlobal())
}

// applyTracked evaluates one case with the NaNs of its operations held as
// some NaN (object.SomeNaN): nans counts every use that depends on which
// NaN one is. Code that compares one by identity or asserts it to be a
// Float panics, by the representation; that is a use nobody classified,
// counted as an observation, and the case's evaluation has failed.
func applyTracked(fn object.Object, args []object.Object, nans *object.NaNs) object.Object {
	outcome, _ := evaluator.GuardSomeNaN(nans, func() object.Object {
		return evaluator.ApplyTrackingNaNs(fn, args, nans)
	})
	return outcome
}

// enumerateCases is one pass over the cases. With lowered set the theorem
// is in the bit-level subset: the interpreter stands where the claim reads
// no operation's NaN, and otherwise every case is settled on the lowered
// claim, which the interpreter must agree with where the case does not
// depend on the NaN. With tracked set the interpreter holds each NaN an
// operation yields as some NaN and counts the uses that depend on which
// (evaluator/nan_observation.go): a case with one leaves the theorem open,
// and a case without one holds or fails for every NaN. failed reports that
// the body's evaluation failed at the result's input: the bit-level rung
// then settles the trap, for every NaN (prepared.exhaust).
func enumerateCases(ctx context.Context, name string, fn object.Object, domains []domain, total int, nan nanRung, lowered, tracked bool) (r Result, failed bool) {
	args := make([]object.Object, len(domains))
	indices := make([]int, len(domains))
	settle := lowered && nan.cases.SomeNaN()
	globalsLoaded := loadedSomeNaN(fn)
	var nans *object.NaNs
	if tracked {
		nans = &object.NaNs{}
	}
	var open *Result
	step := 0
	for {
		if ctx != nil && step&0xff == 0 && ctx.Err() != nil {
			return Result{Name: name, Status: Open, Detail: cancelDetail(ctx.Err())}, false
		}
		step++
		for i, d := range domains {
			args[i] = d.values[indices[i]]
		}
		var outcome object.Object
		depends := false
		global := ""
		if tracked {
			before := nans.Observed()
			outcome = applyTracked(fn, args, nans)
			depends = nans.Observed() != before
			global = nans.TakeGlobal()
		} else {
			outcome = evaluator.Apply(fn, args)
		}
		verdict := asm.CaseHolds
		if settle {
			env, _ := scalarCase(domains, args)
			verdict = nan.cases.At(env)
			truth, isBool := outcome.(*object.Boolean)
			switch {
			case verdict != asm.CaseDepends:
				// The lowered claim settles the case for every NaN: what
				// the interpreter read of its own NaN does not matter,
				// except where the package loaded one (loadedSomeNaN),
				// which is held to both as before.
				depends = depends && globalsLoaded
			case tracked && !depends && isBool:
				// The lowered claim with the NaN unknown leaves the case
				// to which NaN it is, and the claim's evaluation read
				// nothing of which: its outcome is the language's for
				// every NaN (a NaN carried through a record or an array,
				// which the lowered evaluation does not follow, among
				// them).
				verdict = asm.CaseFails
				if truth.Value {
					verdict = asm.CaseHolds
				}
			default:
				depends = true
			}
		}
		switch v := outcome.(type) {
		case *object.Boolean:
			switch {
			case depends:
				if open == nil {
					dependent := nanOpen(name, assignment(domains, args), global)
					open = &dependent
				}
			case settle && (verdict == asm.CaseTraps || (verdict == asm.CaseHolds) != v.Value):
				return Result{Name: name, Status: Open, Detail: fmt.Sprintf("the interpreter and the bit-level lowering disagree at %s", assignment(domains, args))}, false
			case !v.Value:
				return Result{Name: name, Status: Refuted, Detail: "counterexample " + assignment(domains, args)}, false
			}
		case *object.Error:
			return Result{Name: name, Status: Open, Detail: fmt.Sprintf("evaluation failed at %s: %s", assignment(domains, args), v.Message)}, true
		default:
			if depends {
				// The value is an operation's NaN, or holds one: printing
				// it would be the interpreter's choice.
				return Result{Name: name, Status: Open, Detail: "the statement did not evaluate to a Bool"}, false
			}
			return Result{Name: name, Status: Open, Detail: fmt.Sprintf("the statement evaluated to %s, not a Bool", outcome.Inspect())}, false
		}
		// Advance the odometer.
		i := len(indices) - 1
		for ; i >= 0; i-- {
			indices[i]++
			if indices[i] < len(domains[i].values) {
				break
			}
			indices[i] = 0
		}
		if i < 0 {
			break
		}
	}
	if open != nil {
		return *open, false
	}
	return Result{Name: name, Status: Decided, Detail: fmt.Sprintf("all %d cases", total)}, false
}

// loopHeavy reports whether a theorem's body, or the body of a program
// function it names, contains a `while`.
func loopHeavy(theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement) bool {
	if theorem.Body == nil {
		return false
	}
	body := theorem.Body.String()
	if strings.Contains(body, "while") {
		return true
	}
	seen := map[string]bool{}
	pending := []string{body}
	for len(pending) > 0 {
		text := pending[0]
		pending = pending[1:]
		for name, fn := range functions {
			if seen[name] || fn.Body == nil || !strings.Contains(text, name) {
				continue
			}
			seen[name] = true
			callee := fn.Body.String()
			if strings.Contains(callee, "while") {
				return true
			}
			pending = append(pending, callee)
		}
	}
	return false
}

// bitLevel is the bit-level rung: the Go decider (blastOr), or, when
// deferred, the witness pass now and the Oak solver later — a Pending
// result carrying the problems and, as fallback, the open result. fn is
// the theorem in the interpreter, which a refutation is held to
// (holdGoRefutation).
func bitLevel(deferred bool, tc *typechecker.TypeChecker, decls asm.Declarations, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, open Result, fn object.Object) Result {
	if !deferred {
		return blastOr(tc, decls, theorem, functions, open, fn)
	}
	stated, callees, guards, reason := forDecider(tc, theorem, functions, decls)
	if reason != "" {
		return Result{Name: open.Name, Status: Open, Detail: open.Detail + " (bit-level: " + reason + ")"}
	}
	// A claim whose sides reduce to one normal form, with no trap
	// obligation, is decided here (asm/wordlevel.go): the solver processes
	// would only spend their node budgets on it. `x * y == x * y` over u64
	// exceeded every one.
	if decision, ok := asm.WordLevelDecision(stated, callees, guards, decls); ok {
		return Result{Name: open.Name, Status: Decided, Detail: decision.Message, EvidenceClass: EvidenceWordNormalForm}
	}
	if decision, ok := wordLevelU128Decision(stated, callees, guards, decls); ok {
		return Result{Name: open.Name, Status: Decided, Detail: decision.Message, EvidenceClass: EvidenceWordNormalForm}
	}
	// The source goes to the parser, serializer, and lowering written in
	// Oak, which run the witness pass themselves; the Go decider's witness
	// pass runs (ResolvePending) only for a theorem the Oak side declines.
	// A theorem the Go lowering refuses still goes: the Oak lowering may
	// take it, and what stands when it declines is the open result with
	// the Go lowering's reason.
	problems, reason, ok := asm.ExportProblems(stated, callees, guards, decls, asm.NodeBudget)
	fallback := Result{Name: open.Name, Status: Open, Detail: open.Detail}
	if !ok {
		if decision, handled := decideU128Theorem(stated, callees, guards, decls); handled {
			switch decision.Kind {
			case asm.DecisionProven:
				return Result{Name: open.Name, Status: Decided, Detail: decision.Message, Order: decision.Order, Nodes: decision.Nodes}
			case asm.DecisionRefuted:
				// Returned here, not pending: neither the Oak side nor
				// --cross go sees it, so the interpreter holds it.
				return holdGoRefutation(Result{Name: open.Name, Status: Refuted, Detail: decision.Message}, decision, func(input map[string]uint64) (Result, bool) {
					return heldAt(tc, decls, theorem, functions, fn, input)
				})
			}
		}
		problems = nil
		fallback.Detail = open.Detail + " (bit-level: " + reason + ")"
	}
	return Result{Name: open.Name, Status: Pending, Problems: problems, fallback: func() Result { return fallback }}
}

// ResolvePending settles the pending results from the Oak solver's
// verdicts (by theorem name): proven becomes decided at the bit level with
// the winning order and node count, refuted carries the counterexample
// read through the problem's owner map, and a budget exceeded or an
// unsupported term falls back — to the Go decider under every order for
// the unsupported (goDecider), else to the pending result's fallback.
func ResolvePending(results []Result, verdicts map[string]SolverVerdict, goDecider func(name string) (Result, bool), goWitness func(name string) (Result, bool)) []Result {
	for i, r := range results {
		if r.Status != Pending {
			continue
		}
		v, has := verdicts[r.Name]
		if has && !v.Lowered && goWitness != nil {
			// A theorem the Oak lowering declined keeps the Go decider's
			// witness pass: a refuting input among the fixed ones is its
			// counterexample, whatever the diagrams said.
			if refuted, ok := goWitness(r.Name); ok {
				refuted.copyLocationFrom(r)
				results[i] = refuted
				continue
			}
		}
		settled := Result{Name: r.Name}
		switch {
		case has && v.Lowered && v.Status == 0:
			order := []string{"interleaved", "blocks", "control"}[v.Winner%3]
			label := ""
			if order != "interleaved" {
				label = ", " + map[string]string{"blocks": "parameters in blocks", "control": "control bits first"}[order]
			}
			settled = Result{Name: r.Name, Status: Decided, Detail: fmt.Sprintf("at the bit level (%d BDD nodes%s; lowered and decided in Oak)", v.Nodes, label), Order: order, Nodes: v.Nodes}
		case has && v.Lowered && v.Status == OakSkeletonProven:
			settled = Result{Name: r.Name, Status: Decided, Detail: fmt.Sprintf("at the bit level over the control skeleton (%d BDD nodes; lowered and decided in Oak)", v.Nodes), Nodes: v.Nodes}
		case has && v.Lowered && v.Status == 1:
			settled = Result{Name: r.Name, Status: Refuted, Detail: "counterexample " + leafCounterexample(v.LeafNames, v.Vars) + " (lowered and decided in Oak)"}
		case has && v.Lowered && v.Status == 4:
			settled = Result{Name: r.Name, Status: Refuted, Detail: asm.TrapRefutation(leafCounterexample(v.LeafNames, v.Vars)) + " (lowered and decided in Oak)"}
		case has && v.Lowered && v.Status == 5:
			settled = Result{Name: r.Name, Status: Decided, Detail: fmt.Sprintf("all %d cases; enumerated in Oak", v.Nodes)}
		case has && v.Lowered && v.Status == 7:
			settled = Result{Name: r.Name, Status: Refuted, Detail: "counterexample " + strings.ReplaceAll(leafCounterexample(v.LeafNames, v.Vars), "=", " = ") + " (enumerated in Oak)"}
		case has && v.Status == 6:
			// The evaluation trapped: the Go interpreter names the failure.
			settled = r.fallback()
		case has && (v.Status == 2 || v.Status == 3) && len(r.Problems) == 0:
			// The Oak side declined a theorem of the exhaustive rung: the
			// Go interpreter's enumeration.
			settled = r.fallback()
		case has && v.Status == 0 && v.Winner >= 0 && v.Winner < len(r.Problems):
			order := r.Problems[v.Winner].Order
			label := ""
			if order != "interleaved" {
				label = ", " + map[string]string{"blocks": "parameters in blocks", "control": "control bits first"}[order]
			}
			settled = Result{Name: r.Name, Status: Decided, Detail: fmt.Sprintf("at the bit level (%d BDD nodes%s; the Oak solver)", v.Nodes, label), Order: order, Nodes: v.Nodes}
		case has && v.Status == 1 && v.Winner >= 0 && v.Winner < len(r.Problems) && !r.Problems[v.Winner].Confirms(v.Vars):
			// The path falsifies the problem's abstraction of an
			// uninterpreted operation, not the claim: no counterexample,
			// and the bit level is undecided.
			settled = r.fallback()
			settled.Detail += " (bit-level: the Oak solver's path falsifies only the abstraction of an uninterpreted operation, or the claim there depends on which NaN an operation yields; it is not a counterexample)"
		case has && v.Status == 1 && v.Winner >= 0 && v.Winner < len(r.Problems):
			settled = Result{Name: r.Name, Status: Refuted, Detail: "counterexample " + r.Problems[v.Winner].Counterexample(v.Vars) + " (the Oak solver)"}
		case has && v.Status == 3 && goDecider != nil:
			if fromGo, ok := goDecider(r.Name); ok {
				settled = fromGo
			} else {
				settled = r.fallback()
			}
		default:
			settled = r.fallback()
			if settled.Status == Open {
				settled.Detail += " (bit-level: the Oak solver exceeded its node budget)"
			}
		}
		settled.copyLocationFrom(r)
		settled.EvidenceClass = ClassifyEvidence(settled)
		results[i] = settled
	}
	PopulateEvidenceClasses(results)
	return results
}

// leafCounterexample renders the Oak lowering's witness — the leaf bits set
// on a path to the failing root, each as leaf * 64 + bit — over the
// theorem's leaves, every unset bit zero.
func leafCounterexample(leafNames []string, setBits []uint32) string {
	values := make([]uint64, len(leafNames))
	var mentioned map[int]bool
	formats := map[int]asm.LeafFormat{}
	for _, lb := range setBits {
		switch {
		case lb&leafMentioned != 0:
			// The Oak solver names the leaves the theorem reads: the
			// counterexample lists those, as the Go decider lists the
			// parameters the claim mentions.
			if mentioned == nil {
				mentioned = map[int]bool{}
			}
			mentioned[int(lb&^leafMentioned)] = true
			continue
		case lb&leafSigned != 0:
			// A signed leaf prints as the interpreter would, from its width.
			mark := lb &^ leafSigned
			formats[int(mark/64)] = asm.LeafFormat{Width: int(mark%64) + 1, Signed: true}
			continue
		case lb&leafFloat != 0:
			// A floating-point leaf prints as an IEEE value.
			mark := lb &^ leafFloat
			formats[int(mark/64)] = asm.LeafFormat{Width: int(mark%64) + 1, Float: true}
			continue
		}
		leaf, bit := int(lb/64), lb%64
		if leaf < len(values) {
			values[leaf] |= uint64(1) << bit
		}
	}
	parts := make([]string, 0, len(leafNames))
	for i, name := range leafNames {
		if mentioned != nil && !mentioned[i] {
			continue
		}
		if strings.Contains(name, "@q") {
			// A quantifier's binder (`x@q1`): the body ranged over every
			// value of it, so it is no part of the counterexample, which
			// names the theorem's parameters only (asm describeTyped).
			continue
		}
		parts = append(parts, name+"="+asm.FormatLeaf(values[i], formats[i]))
	}
	// Leaves past the parameters are the fresh symbols a NaN min or max
	// yields, which no law may pin down.
	for _, lb := range setBits {
		if lb&(leafMentioned|leafSigned|leafFloat) != 0 {
			continue
		}
		if leaf := int(lb / 64); leaf >= len(leafNames) {
			parts = append(parts, fmt.Sprintf("fresh#%d set", leaf-len(leafNames)))
			break
		}
	}
	return strings.Join(parts, ", ")
}

// leafMentioned marks, in the Oak solver's variable list, a leaf the
// theorem's terms read rather than a set bit; leafSigned and leafFloat
// mark a signed or a floating-point leaf with its width (leaf * 64 +
// width - 1, so a 64-bit leaf stays in its own slot; prove/solver/
// driver.oak, signed_marks).
const (
	leafMentioned = uint32(1) << 31
	leafSigned    = uint32(1) << 30
	leafFloat     = uint32(1) << 29
)

// CrossCheck runs the Go side's checks of the Oak solver's verdicts over one
// checked program: the decider, its witness pass, and the interpreter's
// enumeration (GoDecision, GoWitness, GoEnumeration). The program's
// function map, declarations, interpreter environment, and finite domains
// are built at the first check that needs them and shared by every theorem
// after, as the ladder shares them (Theorems). Built per theorem, the
// default path's cross-check of a file of n theorems cost n times the file:
// 2,000 closed theorems took 41 s, where --solver go took 0.25 s.
type CrossCheck struct {
	model *compiler.SemanticModel

	shared    sync.Once
	functions map[string]*ast.FunctionStatement
	decls     asm.Declarations
	err       error

	loaded sync.Once
	space  *finiteDomains
	envErr error
}

// NewCrossCheck prepares the checks of one checked program.
func NewCrossCheck(model *compiler.SemanticModel) *CrossCheck {
	return &CrossCheck{model: model}
}

func (c *CrossCheck) checked() bool {
	return c != nil && c.model != nil && c.model.Tree != nil && c.model.Tree.Root != nil && c.model.TypeChecker != nil
}

// program is the function map and declarations, built once.
func (c *CrossCheck) program() (map[string]*ast.FunctionStatement, asm.Declarations, error) {
	c.shared.Do(func() {
		c.functions, c.err = proofFunctions(c.model.Tree.Root)
		if c.err == nil {
			c.decls = declarationsOf(c.model.Tree.Root, c.model.TypeChecker)
		}
	})
	return c.functions, c.decls, c.err
}

// domains is the finite domains over the interpreter's environment, built
// once.
func (c *CrossCheck) domains() (*finiteDomains, error) {
	c.loaded.Do(func() {
		env, err := proofEnvironment(c.model)
		if err != nil {
			c.envErr = err
			return
		}
		c.space = newFiniteDomains(c.model.TypeChecker, env)
	})
	return c.space, c.envErr
}

// inputs restates the named theorem for the decider (deciderInputs) over
// the shared program.
func (c *CrossCheck) inputs(name string) (*ast.FunctionStatement, map[string]*ast.FunctionStatement, map[string]asm.Guard, asm.Declarations, string, error) {
	if !c.checked() {
		return nil, nil, nil, asm.Declarations{}, "", fmt.Errorf("prove: no checked program")
	}
	functions, decls, err := c.program()
	if err != nil {
		return nil, nil, nil, asm.Declarations{}, "", err
	}
	theorem := functions[name]
	if theorem == nil || !theorem.Theorem {
		return nil, nil, nil, asm.Declarations{}, "", fmt.Errorf("prove: no theorem %s", name)
	}
	stated, callees, guards, reason := forDecider(c.model.TypeChecker, theorem, functions, decls)
	return stated, callees, guards, decls, reason, nil
}

// Decision runs the Go decider on the named theorem: the cross-check of
// the Oak solver, under one order when given (the node counts must match)
// or under every order.
func (c *CrossCheck) Decision(name, order string) (Result, bool) {
	r, _, ok := c.decide(name, order)
	return r, ok
}

// HeldDecision is Decision under every order with a refutation held to the
// interpreter at its input (holdGoRefutation): the row the default mode
// takes from the Go decider where the Oak solver does not take a term
// (ResolvePending). The comparisons with the Oak solver's verdicts read
// Decision itself.
func (c *CrossCheck) HeldDecision(name string) (Result, bool) {
	r, decision, ok := c.decide(name, "")
	if !ok {
		return r, false
	}
	return holdGoRefutation(r, decision, func(input map[string]uint64) (Result, bool) { return c.atInput(name, input) }), true
}

// decide is Decision with the decision its result reads.
func (c *CrossCheck) decide(name, order string) (Result, asm.Decision, bool) {
	stated, callees, guards, decls, reason, err := c.inputs(name)
	if err != nil || reason != "" {
		return Result{}, asm.Decision{}, false
	}
	var decision asm.Decision
	if order != "" {
		decision = asm.DecideWithOrder(stated, callees, guards, decls, order)
	} else {
		decision = decideAsmDeterministic(stated, callees, guards, decls)
	}
	switch decision.Kind {
	case asm.DecisionProven:
		return Result{Name: name, Status: Decided, Detail: decision.Message, Order: decision.Order, Nodes: decision.Nodes}, decision, true
	case asm.DecisionRefuted:
		return Result{Name: name, Status: Refuted, Detail: decision.Message}, decision, true
	}
	if u128Decision, handled := decideU128Theorem(stated, callees, guards, decls); handled {
		switch u128Decision.Kind {
		case asm.DecisionProven:
			return Result{Name: name, Status: Decided, Detail: u128Decision.Message, Order: u128Decision.Order, Nodes: u128Decision.Nodes}, u128Decision, true
		case asm.DecisionRefuted:
			return Result{Name: name, Status: Refuted, Detail: u128Decision.Message}, u128Decision, true
		}
	}
	return Result{Name: name, Status: Open, Detail: decision.Message}, decision, true
}

// Witness runs the Go decider's witness pass on the named theorem: the
// refutation when one of the fixed inputs falsifies the claim or fires a
// trap obligation. The pass reads the Go lowering's terms, and the default
// mode takes its refutation where the Oak lowering declines a theorem
// (ResolvePending), with no other check. So where the interpreter can
// evaluate the theorem at the refuting input (atInput), the refutation is
// held to it: an evaluation that finds the claim true there makes the
// theorem open, with both readings, as an Oak verdict the Go interpreter
// disagrees with is (prove_cmd.go). A binder that shared the symbol of the
// local it shadows gave the Go lowering such a refutation.
func (c *CrossCheck) Witness(name string) (Result, bool) {
	stated, callees, guards, decls, reason, err := c.inputs(name)
	if err != nil || reason != "" {
		return Result{}, false
	}
	decision, settled := asm.WitnessRefutation(stated, callees, guards, decls)
	if !settled || decision.Kind != asm.DecisionRefuted {
		if u128Decision, u128Refuted := witnessU128Theorem(stated, callees, guards, decls); u128Refuted && u128Decision.Kind == asm.DecisionRefuted {
			return holdGoRefutation(Result{Name: name, Status: Refuted, Detail: u128Decision.Message}, u128Decision, func(input map[string]uint64) (Result, bool) { return c.atInput(name, input) }), true
		}
		return Result{}, false
	}
	if held, evaluated := c.atInput(name, decision.Witness); evaluated && held.Status == Decided {
		return Result{Name: name, Status: Open, Detail: fmt.Sprintf("the Go interpreter disagrees with the Go witness pass: the Go lowering gives %s, and the interpreter finds the claim true there", decision.Message)}, true
	}
	return Result{Name: name, Status: Refuted, Detail: decision.Message}, true
}

// atInput evaluates the named theorem with the interpreter at one input,
// by parameter name as a witness pass reports it (asm.Decision.Witness),
// every NaN considered as the exhaustive rung considers it: false when a
// parameter is not an integer or a Bool, the input does not name it, or
// the evaluation fails.
func (c *CrossCheck) atInput(name string, input map[string]uint64) (Result, bool) {
	if !c.checked() {
		return Result{}, false
	}
	space, err := c.domains()
	if err != nil {
		return Result{}, false
	}
	functions, decls, err := c.program()
	if err != nil {
		return Result{}, false
	}
	theorem := functions[name]
	if theorem == nil || !theorem.Theorem {
		return Result{}, false
	}
	fn, found := space.env.Get(name)
	if !found {
		return Result{}, false
	}
	return heldAt(c.model.TypeChecker, decls, theorem, functions, fn, input)
}

// heldAt is atInput's evaluation, for a caller that holds the theorem's
// function in the interpreter (fn) and the checker: the theorem at the one
// input, every NaN considered as the exhaustive rung considers it.
func heldAt(tc *typechecker.TypeChecker, decls asm.Declarations, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, fn object.Object, input map[string]uint64) (Result, bool) {
	if fn == nil || input == nil {
		return Result{}, false
	}
	domains := make([]domain, 0, len(theorem.Parameters))
	for _, param := range theorem.Parameters {
		bits, named := input[param.Name.Value]
		if !named {
			return Result{}, false
		}
		value, scalar := scalarObject(tc.ParseTypeExpression(param.Type), bits)
		if !scalar {
			return Result{}, false
		}
		domains = append(domains, domain{name: param.Name.Value, values: []object.Object{value}})
	}
	r, failed := enumerate(theorem.Name.Value, fn, domains, 1, nanRungFor(tc, decls, theorem, functions))
	if failed {
		return Result{}, false
	}
	return r, true
}

// holdGoRefutation holds a refutation of the Go deciders to the
// interpreter at the input it names (asm.Decision.Witness), as the witness
// pass's are held (CrossCheck.Witness): the decision reads the Go
// lowering's terms, which read the source apart from the interpreter, and
// a reading unlike the checker's refuted claims at inputs where they hold
// (a callee's parameter restated under a builtin's name as the
// refinement, `take(300)` refuted at u8). Where the claim holds there, the
// theorem is open with the decider's reading; a decision with no input, or
// one the interpreter cannot evaluate, stands.
func holdGoRefutation(r Result, decision asm.Decision, eval func(map[string]uint64) (Result, bool)) Result {
	if r.Status != Refuted || decision.Witness == nil || eval == nil {
		return r
	}
	held, evaluated := eval(decision.Witness)
	if !evaluated || held.Status != Decided {
		return r
	}
	reading := strings.TrimSpace(decision.Message)
	if reading == "counterexample" {
		// The u128 decider's refutation of a closed theorem names no input.
		reading = "counterexample (no parameters)"
	}
	return Result{Name: r.Name, Status: Open, Detail: fmt.Sprintf("the Go interpreter disagrees with the Go decider: the Go lowering gives %s, and the interpreter finds the claim true there", reading)}
}

// HoldsAtOakInput reports whether the interpreter finds the named
// theorem's claim true at the input the Oak solver's refutation names
// (oakInput): such a refutation names no counterexample. Agreeing
// verdicts do not check the input. The Oak side reads the source with a
// parser and serializer of its own, and a reading unlike the checker's
// refuted `x <= 5 || u8(x) < 256`, beside a refinement declared as u8, at
// x = 6, where the claim holds, while the interpreter refuted it at 256.
// Over a domain the Go decider does not take and the interpreter cannot
// enumerate, nothing else checks the refutation: a true claim over a u32
// was refuted at x = 0 there, the Oak side reading a method of a binding
// named arm64 as the instruction. False where the interpreter cannot
// evaluate the theorem at the input (atInput): a trap or an evaluation
// that depends on which NaN an operation yields leaves the refutation as
// it stands.
func (c *CrossCheck) HoldsAtOakInput(name string, v SolverVerdict, problems []asm.Problem) bool {
	input, named := oakInput(v, problems)
	if !named {
		return false
	}
	held, evaluated := c.atInput(name, input)
	return evaluated && held.Status == Decided
}

// oakInput is the input an Oak solver's refutation names, by parameter
// name as atInput takes one, every unset bit zero. A refutation the Oak
// lowering produced or enumerated (SolverVerdict.Lowered) names it by its
// leaves, as leafCounterexample prints them; a quantifier's binder and a
// fresh symbol name no parameter. One over a problem the Go lowering
// exported names it by that problem's parameters (asm.Problem.Params).
func oakInput(v SolverVerdict, problems []asm.Problem) (map[string]uint64, bool) {
	if !v.Lowered {
		if v.Winner < 0 || v.Winner >= len(problems) {
			return nil, false
		}
		return problems[v.Winner].Params(v.Vars), true
	}
	input := make(map[string]uint64, len(v.LeafNames))
	for _, name := range v.LeafNames {
		if !strings.Contains(name, "@q") {
			input[name] = 0
		}
	}
	for _, lb := range v.Vars {
		if lb&(leafMentioned|leafSigned|leafFloat) != 0 {
			continue
		}
		leaf, bit := int(lb/64), lb%64
		if leaf < len(v.LeafNames) && !strings.Contains(v.LeafNames[leaf], "@q") {
			input[v.LeafNames[leaf]] |= uint64(1) << bit
		}
	}
	return input, true
}

// scalarObject is the interpreter's value of a parameter's bits, as
// scalarCase reads one back: an integer of its type, a signed one
// sign-extended, or a Bool. A refined type's membership is the domain's
// to decide, and is not taken here.
func scalarObject(typ typechecker.Type, bits uint64) (object.Object, bool) {
	switch t := typ.(type) {
	case *typechecker.BoolType:
		return evaluator.Bool(bits&1 == 1), true
	case *typechecker.PrimitiveType:
		if t.Refinement != "" {
			return nil, false
		}
		width, signed := 0, false
		switch t.Name {
		case "u8", "byte":
			width = 8
		case "u16":
			width = 16
		case "u32":
			width = 32
		case "u64":
			width = 64
		case "i8":
			width, signed = 8, true
		case "i16":
			width, signed = 16, true
		case "i32":
			width, signed = 32, true
		case "i64":
			width, signed = 64, true
		default:
			return nil, false
		}
		shift := uint(64 - width)
		if signed {
			return &object.Integer{Value: int64(bits<<shift) >> shift}, true
		}
		return &object.Integer{Value: int64(bits << shift >> shift)}, true
	}
	return nil, false
}

// Enumeration runs the Go interpreter's exhaustive rung on the named
// theorem: the cross-check of the enumeration in Oak.
func (c *CrossCheck) Enumeration(name string, cases int) (Result, bool) {
	if !c.checked() {
		return Result{}, false
	}
	if cases <= 0 {
		cases = DefaultCases
	}
	space, err := c.domains()
	if err != nil {
		return Result{}, false
	}
	functions, decls, err := c.program()
	if err != nil {
		return Result{}, false
	}
	theorem := functions[name]
	if theorem == nil || !theorem.Theorem {
		return Result{}, false
	}
	p := prepare(space, functions, theorem, cases, false)
	if p.settled != nil {
		return *p.settled, p.settled.Status == Decided
	}
	if p.open != nil {
		return Result{}, false
	}
	r, _ := enumerate(p.name, p.fn, p.domains, p.total, nanRungFor(c.model.TypeChecker, decls, theorem, functions))
	return r, true
}

// GoDecision is NewCrossCheck(model).Decision(name, order): one check, its
// own setup. A caller checking many theorems keeps one CrossCheck.
func GoDecision(model *compiler.SemanticModel, name, order string) (Result, bool) {
	return NewCrossCheck(model).Decision(name, order)
}

// GoWitness is NewCrossCheck(model).Witness(name).
func GoWitness(model *compiler.SemanticModel, name string) (Result, bool) {
	return NewCrossCheck(model).Witness(name)
}

// GoEnumeration is NewCrossCheck(model).Enumeration(name, cases).
func GoEnumeration(model *compiler.SemanticModel, name string, cases int) (Result, bool) {
	return NewCrossCheck(model).Enumeration(name, cases)
}

// GoSyntax serializes the named theorem with the Go serializer
// (asm.ExportSyntax): the cross-check of the serializer written in Oak.
func GoSyntax(model *compiler.SemanticModel, name string) ([]uint32, bool) {
	stated, callees, _, decls, reason, err := deciderInputs(model, name)
	if err != nil || reason != "" {
		return nil, false
	}
	words, _, _, ok := asm.ExportSyntax(stated, callees, decls)
	return words, ok
}

// decideAsmDeterministic decides a theorem via the asm bit-level decider
// with deterministic variable-order selection (interleaved, then blocks, then
// control) so repeated runs always produce identical verdicts, orders,
// counterexamples, and BDD node counts.
func decideAsmDeterministic(stated *ast.FunctionStatement, callees map[string]*ast.FunctionStatement, guards map[string]asm.Guard, decls asm.Declarations) asm.Decision {
	if d, settled := asm.WitnessRefutation(stated, callees, guards, decls); settled {
		return d
	}
	if d, ok := asm.WordLevelDecision(stated, callees, guards, decls); ok {
		return d
	}
	for _, order := range []string{"interleaved", "blocks", "control"} {
		d := asm.DecideWithOrder(stated, callees, guards, decls, order)
		if d.Kind == asm.DecisionProven || d.Kind == asm.DecisionRefuted {
			return d
		}
	}
	return asm.DecideTheoremWith(stated, callees, guards, decls)
}

// blastOr runs the bit-level decider (asm.DecideTheorem) on a theorem the
// exhaustive decider does not reach, and keeps the given open result when
// the decider does not apply either. A refutation is held to the
// interpreter at its input, through fn (holdGoRefutation).
func blastOr(tc *typechecker.TypeChecker, decls asm.Declarations, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, open Result, fn object.Object) Result {
	stated, callees, guards, reason := forDecider(tc, theorem, functions, decls)
	if reason != "" {
		return Result{Name: open.Name, Status: Open, Detail: open.Detail + " (bit-level: " + reason + ")"}
	}
	eval := func(input map[string]uint64) (Result, bool) {
		return heldAt(tc, decls, theorem, functions, fn, input)
	}
	decision := decideAsmDeterministic(stated, callees, guards, decls)
	switch decision.Kind {
	case asm.DecisionProven:
		return Result{Name: open.Name, Status: Decided, Detail: decision.Message, Order: decision.Order, Nodes: decision.Nodes}
	case asm.DecisionRefuted:
		return holdGoRefutation(Result{Name: open.Name, Status: Refuted, Detail: decision.Message}, decision, eval)
	}
	if u128Decision, handled := decideU128Theorem(stated, callees, guards, decls); handled {
		switch u128Decision.Kind {
		case asm.DecisionProven:
			return Result{Name: open.Name, Status: Decided, Detail: u128Decision.Message, Order: u128Decision.Order, Nodes: u128Decision.Nodes}
		case asm.DecisionRefuted:
			return holdGoRefutation(Result{Name: open.Name, Status: Refuted, Detail: u128Decision.Message}, u128Decision, eval)
		}
	}
	return Result{Name: open.Name, Status: Open, Detail: open.Detail + " (bit-level: " + decision.Message + ")"}
}

// forDecider restates a theorem and the program's functions for the
// bit-level decider, which knows fixed-width scalars and nothing of
// refinements (docs/spec/20-types.md section 12): a refined parameter is
// its base with the predicate as a hypothesis (`!pred || body`, so the
// claim is about the values the construction admits), a refined
// parameter or return type of a callee is its base, and each refinement
// is handed over as a guard so a construction in a body is a trap
// obligation. reason is set when a predicate cannot be restated.
func forDecider(tc *typechecker.TypeChecker, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, decls asm.Declarations) (*ast.FunctionStatement, map[string]*ast.FunctionStatement, map[string]asm.Guard, string) {
	refinements := tc.Refinements()
	if len(refinements) == 0 {
		// With no refinement annotations, the original checked declarations
		// already have the representation used by all read-only lowerings.
		return theorem, functions, nil, ""
	}
	baseOf := func(typ ast.Expression) (ast.Expression, string, bool) {
		ident, isIdent := typ.(*ast.Identifier)
		if !isIdent {
			return typ, "", false
		}
		base, _, isRefinement := tc.Refinement(ident.Value)
		if !isRefinement {
			return typ, "", false
		}
		return &ast.Identifier{Token: ident.Token, Value: base}, ident.Value, true
	}
	retype := func(fn *ast.FunctionStatement) (*ast.FunctionStatement, []string) {
		var refined []string
		changed := false
		params := make([]*ast.FunctionParameter, len(fn.Parameters))
		for i, p := range fn.Parameters {
			params[i] = p
			if p == nil || p.Type == nil {
				refined = append(refined, "")
				continue
			}
			base, name, isRefined := baseOf(p.Type)
			refined = append(refined, name)
			if isRefined {
				clone := *p
				clone.Type = base
				params[i] = &clone
				changed = true
			}
		}
		out := fn
		ret := fn.ReturnType
		if fn.ReturnType != nil {
			if base, _, isRefined := baseOf(fn.ReturnType); isRefined {
				ret = base
				changed = true
			}
		}
		if changed {
			clone := *fn
			clone.Parameters = params
			clone.ReturnType = ret
			out = &clone
		}
		return out, refined
	}
	callees := make(map[string]*ast.FunctionStatement, len(functions))
	for name, fn := range functions {
		callees[name], _ = retype(fn)
	}
	guards := map[string]asm.Guard{}
	for _, name := range refinements {
		base, predicate, _ := tc.Refinement(name)
		guards[name] = asm.Guard{Base: &ast.Identifier{Value: base}, Predicate: predicate}
	}
	stated, refined := retype(theorem)
	body := stated.Body
	for i := len(refined) - 1; i >= 0; i-- {
		if refined[i] == "" {
			continue
		}
		param := theorem.Parameters[i]
		hypothesis, ok := tc.RefinementPredicateOver(refined[i], param.Name.Value)
		if !ok {
			return nil, nil, nil, fmt.Sprintf("the predicate of %s cannot be stated over %s", refined[i], param.Name.Value)
		}
		membership := *stated
		membership.Parameters = []*ast.FunctionParameter{stated.Parameters[i]}
		membership.Body = hypothesis
		if !asm.TotalPredicate(&membership, callees, guards, decls) && !u128TotalPredicate(&membership, callees, guards, decls) {
			return nil, nil, nil, fmt.Sprintf("the bit-level decider cannot establish total membership for %s", refined[i])
		}
		body = underHypothesis(theorem.Token, hypothesis, body)
	}
	if body != stated.Body {
		if stated == theorem {
			clone := *theorem
			stated = &clone
		}
		stated.Body = body
	}
	return stated, callees, guards, ""
}

// declarationsOf collects the checked program's record and sum-type
// declarations for the decider, which binds parameters of those types as
// aggregates of scalar leaves.
func declarationsOf(program *ast.Program, tc *typechecker.TypeChecker) asm.Declarations {
	decls := asm.Declarations{Records: map[string]*ast.RecordLiteral{}, ADTs: map[string]*ast.ADTType{}, Constants: map[string]asm.Constant{}}
	if program == nil {
		return decls
	}
	if tc != nil {
		// Without the globals derived from which NaN an operation
		// yielded: the bit-level and word-level rungs read a constant
		// as its value, and that value is one implementation's.
		decls.Constants = compiler.ProofConstantGlobals(program, tc)
		decls.CheckedTypes = tc.Env()
	}
	decls.Tables = compiler.ProofConstantTables(program)
	// The constants with a literal initializer, the ones the serializer
	// written in Oak reads (asm.Declarations.LiteralConstants).
	decls.LiteralConstants = map[string]bool{}
	for _, stmt := range program.Statements {
		decl, isDecl := stmt.(*ast.VariableDeclaration)
		if !isDecl || decl.Name == nil {
			continue
		}
		if _, isConstant := decls.Constants[decl.Name.Value]; isConstant && literalInitializer(decl.Value) {
			decls.LiteralConstants[decl.Name.Value] = true
		}
	}
	declare := func(adt *ast.ADTType) {
		if len(adt.Variants) == 1 && adt.Variants[0].Literal != nil {
			if literal, isRecord := adt.Variants[0].Literal.(*ast.RecordLiteral); isRecord {
				decls.Records[adt.Name.Value] = literal
				return
			}
		}
		decls.ADTs[adt.Name.Value] = adt
	}
	for _, stmt := range program.Statements {
		adt, isADT := stmt.(*ast.ADTType)
		if !isADT || adt.Name == nil || len(adt.TypeParams) != 0 || adt.Refinement != nil {
			continue
		}
		declare(adt)
	}
	// Each instantiation of a generic type under the name the checker gave
	// it (Option_u32), the template's variants at the argument types; a
	// declared type keeps a name it owns.
	for _, specialized := range compiler.ProofSpecializations(program, tc) {
		name := specialized.Name.Value
		_, isRecord := decls.Records[name]
		_, isADT := decls.ADTs[name]
		if !isRecord && !isADT {
			declare(specialized)
		}
	}
	return decls
}

// literalInitializer reports an initializer that is a literal: an
// integer, a negated integer, true or false.
func literalInitializer(value ast.Expression) bool {
	switch v := value.(type) {
	case *ast.IntegerLiteral, *ast.Boolean:
		return true
	case *ast.PrefixExpression:
		_, isInteger := v.Right.(*ast.IntegerLiteral)
		return v.Operator == "-" && isInteger
	}
	return false
}

// The hypothesis short-circuits the entire body, including its local
// initializers and assertions on values outside the parameter's domain.
func underHypothesis(tok token.Token, hypothesis, body ast.Expression) ast.Expression {
	return &ast.InfixExpression{Token: tok, Operator: "||",
		Left:  &ast.PrefixExpression{Token: tok, Operator: "!", Right: hypothesis},
		Right: body}
}

// assignment renders one argument tuple as `x = 3, y = Red`.
func assignment(domains []domain, args []object.Object) string {
	if len(domains) == 0 {
		return "(no parameters)"
	}
	parts := make([]string, len(domains))
	for i, d := range domains {
		parts[i] = d.name + " = " + args[i].Inspect()
	}
	return strings.Join(parts, ", ")
}

// Names lists theorem names in source order; the roots the Lean projection
// extracts.
func Names(model *compiler.SemanticModel) []string {
	var names []string
	for _, theorem := range typechecker.Theorems(model.Tree.Root) {
		names = append(names, theorem.Name.Value)
	}
	return names
}

// Summary counts the statuses, for the command's last line.
func Summary(results []Result) string {
	counts := map[Status]int{}
	for _, r := range results {
		counts[r.Status]++
	}
	var keys []string
	for status := range counts {
		keys = append(keys, string(status))
	}
	sort.Strings(keys)
	var parts []string
	for _, key := range keys {
		parts = append(parts, fmt.Sprintf("%d %s", counts[Status(key)], key))
	}
	return strings.Join(parts, ", ")
}
