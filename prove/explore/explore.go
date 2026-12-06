package explore

import (
	"bytes"
	"context"
	"encoding/binary"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

const (
	// DefaultMaxStates is the default deterministic upper bound on reachable
	// states (kept separate from prove.DefaultCases).
	DefaultMaxStates = 1_000_000

	// DefaultMaxStepDomain bounds the total number of concrete step action
	// ranks enumerated per state.
	DefaultMaxStepDomain = 1 << 16

	wireMagic   = uint32(0x584B414F) // "OAKX"
	wireVersion = uint32(1)
	wireNone    = uint32(0xFFFFFFFF)
)

// Verdict reports the verification outcome of one checked property.
type Verdict string

const (
	VerdictDecided Verdict = "decided"
	VerdictRefuted Verdict = "refuted"
	VerdictOpen    Verdict = "open"
)

// PropertyKind identifies the class of protocol property checked.
type PropertyKind string

const (
	PropertySafety       PropertyKind = "safety"
	PropertyDeadlock     PropertyKind = "deadlock"
	PropertyReachability PropertyKind = "reachability"
	PropertyLiveness     PropertyKind = "liveness"
)

// ReachabilitySpec requests checking whether a target control state or a
// Bool-valued predicate function/theorem over (NameState[, NameData]) is
// reachable from the initial state.
type ReachabilitySpec struct {
	Name          string
	StateName     string
	PredicateName string
}

// LivenessSpec requests checking `eventually Target` or `eventually From -> Target`
// under the specified fairness rules (defaulting to the protocol's declared fairness).
type LivenessSpec struct {
	Name          string
	FromState     string
	FromPredicate string
	ToState       string
	ToPredicate   string
	Fairness      []FairnessRule
}

// Options configures a compiled protocol exploration run.
type Options struct {
	// Protocol selects which protocol declaration to explore when a model
	// declares more than one. Empty selects the first protocol.
	Protocol string

	// MaxStates is the deterministic reachable-state budget limit. Exceeding it
	// fails closed: Truncated=true and unsettled properties report VerdictOpen.
	// Defaults to DefaultMaxStates when <= 0.
	MaxStates int

	// MaxStepDomain bounds concrete step action ranks. Defaults to
	// DefaultMaxStepDomain when <= 0.
	MaxStepDomain int

	// Invariants restricts safety checking to the named theorems/functions.
	// When nil, all invariant candidate theorems targeting this protocol are
	// checked automatically. Pass a non-nil empty slice []string{} to disable
	// invariant checking (e.g. pure state-space benchmarks).
	Invariants []string

	// CheckDeadlock enables deadlock detection (reachable non-terminal states
	// with zero enabled transitions).
	CheckDeadlock bool

	// TerminalStates names control states explicitly exempted from deadlock.
	TerminalStates []string

	// TerminalPredicate names an optional Bool function/theorem over
	// (NameState[, NameData]) marking terminal states exempted from deadlock.
	TerminalPredicate string

	// Reachability lists target states or predicates to witness or prove unreachable.
	Reachability []ReachabilitySpec

	// DisableLiveness skips liveness checking even when the protocol declares
	// `eventually` entries (useful for pure safety/throughput runs).
	DisableLiveness bool

	// LivenessSpecs adds custom liveness properties beyond declared `eventually` entries.
	LivenessSpecs []LivenessSpec

	// ExtraFairness appends additional fairness rules (e.g. PerPayload fairness)
	// to the protocol's declared `eventually` checks.
	ExtraFairness []FairnessRule

	// OverrideFairness, when non-nil, replaces the protocol's declared fairness
	// for its declared `eventually` checks.
	OverrideFairness []FairnessRule

	// StopOnFirstSafetyViolation halts BFS immediately upon witnessing the first
	// invariant violation (shortest trace guaranteed by BFS level order).
	StopOnFirstSafetyViolation bool

	// VerifyTraces controls whether VerifyTrace is automatically executed on
	// every emitted counterexample and reachability witness. Defaults to true
	// when nil.
	VerifyTraces *bool

	// OptimizationLevel sets the host C compiler optimization flag (default "-O2").
	OptimizationLevel string

	// WorkDir optionally retains generated Oak, C, and binary artifacts inside
	// the specified directory instead of using a temporary directory.
	WorkDir string
}

// BoolPtr returns a pointer to b (convenience helper for Options.VerifyTraces).
func BoolPtr(b bool) *bool { return &b }

// PropertyResult summarizes the verdict and optional trace for one property.
type PropertyResult struct {
	Name         string        `json:"name"`
	Kind         PropertyKind  `json:"kind"`
	Verdict      Verdict       `json:"verdict"`
	Reachability string        `json:"reachability,omitempty"` // "reachable", "unreachable", "open"
	Detail       string        `json:"detail"`
	Trace        *ExploreTrace `json:"trace,omitempty"`
}

// Result holds the complete output of one compiled protocol exploration run.
type Result struct {
	Protocol        string           `json:"protocol"`
	States          uint64           `json:"states"`
	Transitions     uint64           `json:"transitions"`
	MaxDepth        uint32           `json:"max_depth"`
	Truncated       bool             `json:"truncated"`
	StateDigest     string           `json:"state_digest"`
	WordsPerState   uint32           `json:"words_per_state"`
	CompileDuration time.Duration    `json:"compile_duration_ns"`
	ExploreDuration time.Duration    `json:"explore_duration_ns"`
	BFSDuration     time.Duration    `json:"bfs_duration_ns"`
	StatesPerSec    float64          `json:"states_per_sec"`
	BFSStatesPerSec float64          `json:"bfs_states_per_sec"`
	Safety          []PropertyResult `json:"safety,omitempty"`
	Deadlock        *PropertyResult  `json:"deadlock,omitempty"`
	Reachability    []PropertyResult `json:"reachability,omitempty"`
	Liveness        []PropertyResult `json:"liveness,omitempty"`
	Graph           *StateGraph      `json:"-"`
}

// SafetyByName looks up one safety property result by name.
func (r *Result) SafetyByName(name string) (PropertyResult, bool) {
	for _, p := range r.Safety {
		if p.Name == name {
			return p, true
		}
	}
	return PropertyResult{}, false
}

// ReachabilityByName looks up one reachability property result by name.
func (r *Result) ReachabilityByName(name string) (PropertyResult, bool) {
	for _, p := range r.Reachability {
		if p.Name == name {
			return p, true
		}
	}
	return PropertyResult{}, false
}

// LivenessByName looks up one liveness property result by name.
func (r *Result) LivenessByName(name string) (PropertyResult, bool) {
	for _, p := range r.Liveness {
		if p.Name == name {
			return p, true
		}
	}
	return PropertyResult{}, false
}

// CompiledExplorer holds a compiled native protocol explorer binary ready for
// repeated fast executions (e.g. benchmarking or multi-run checks).
type CompiledExplorer struct {
	model           *compiler.SemanticModel
	env             *object.Environment
	evalMu          sync.Mutex
	plan            *explorerPlan
	opts            Options
	oakSource       string
	cSource         string
	workDir         string
	ownWorkDir      bool
	removeScratch   func()
	binPath         string
	compileDuration time.Duration
}

// OakSource returns the generated Oak explorer driver source appended to the
// protocol, as it was written: a name of the program in it is spelled as
// compiler.DriverName spells it, and compiler.ParseDriver reads it.
func (ce *CompiledExplorer) OakSource() string { return ce.oakSource }

// CSource returns the C code emitted by Oak's compiler for the explorer binary.
func (ce *CompiledExplorer) CSource() string { return ce.cSource }

// CompileDuration returns how long Oak->C->native compilation took.
func (ce *CompiledExplorer) CompileDuration() time.Duration { return ce.compileDuration }

// Close removes any temporary build directory owned by the compiled explorer.
func (ce *CompiledExplorer) Close() error {
	if ce == nil || !ce.ownWorkDir || ce.workDir == "" {
		return nil
	}
	dir := ce.workDir
	ce.workDir = ""
	if ce.removeScratch != nil {
		ce.removeScratch()
		ce.removeScratch = nil
		return nil
	}
	return os.RemoveAll(dir)
}

// ExploreSource parses, checks, compiles, and explores an Oak protocol source.
func ExploreSource(filename, source string, opts Options) (*Result, error) {
	model, err := compiler.New().WithSource(filename, source).Check().Get()
	if err != nil {
		return nil, fmt.Errorf("explore: check %s: %w", filename, err)
	}
	return Explore(model, opts)
}

// Explore compiles and executes the packed-state Oak explorer on model.
func Explore(model *compiler.SemanticModel, opts Options) (*Result, error) {
	ce, err := Compile(model, opts)
	if err != nil {
		return nil, err
	}
	defer ce.Close()
	return ce.Run(context.Background())
}

// Compile generates, type-checks, emits C, and compiles a native protocol
// explorer binary for model under opts.
func Compile(model *compiler.SemanticModel, opts Options) (*CompiledExplorer, error) {
	start := time.Now()
	decl, err := selectProtocol(model, opts.Protocol)
	if err != nil {
		return nil, err
	}
	env, err := loadModelEnvironment(model)
	if err != nil {
		return nil, err
	}
	spec, err := analyzeProtocolSpec(model, env, decl, opts.MaxStepDomain)
	if err != nil {
		return nil, err
	}
	plan, err := buildExplorerPlan(model, spec, decl, opts)
	if err != nil {
		return nil, err
	}
	oakSrc := generateOakExplorer(plan)

	rewrite := func(tree *compiler.SyntaxTree) error {
		// The driver stands in the program's package: its binders take
		// the compiler's spelling, and the program's names it writes are
		// the program's (compiler.ParseDriver).
		prog, errs := compiler.ParseDriver(oakSrc)
		if len(errs) != 0 {
			return fmt.Errorf("explore: parse generated oak explorer: %s", strings.Join(errs, "; "))
		}
		tree.AppendEntry(plan.EntryName, prog)
		return nil
	}

	var comp compiler.Compilation
	if info := model.Tree.Modules; info != nil && info.RootFile != "" {
		// The root package of one file given alone: the file again, and
		// not the directory that holds it.
		comp = compiler.New().WithFile(info.RootFile, model.Tree.Source.Text)
	} else if model.Tree.Modules != nil && model.Tree.Source.Path != "" {
		comp = compiler.New().WithPackageDir(model.Tree.Source.Path)
		for _, sd := range model.Tree.Modules.SourceDirs {
			if sd.Path == model.Tree.Source.Path && sd.IncludeTests {
				comp = comp.WithTestFiles(true)
				break
			}
		}
	} else {
		path := model.Tree.Source.Path
		if path == "" {
			path = spec.Prefix + "_explore.oak"
		}
		comp = compiler.New().WithSource(path, model.Tree.Source.Text)
	}
	cCode, err := comp.WithSyntaxRewrite(rewrite).EmitC().Get()
	if err != nil {
		return nil, fmt.Errorf("explore: emit C for %s: %w", spec.Name, err)
	}

	workDir := opts.WorkDir
	ownWorkDir := false
	var removeScratch func()
	if workDir == "" {
		workDir, err = os.MkdirTemp("", "oak-explore-*")
		if err != nil {
			return nil, fmt.Errorf("explore: create temp dir: %w", err)
		}
		ownWorkDir = true
		removeScratch = childproc.Scratch(workDir)
	} else if err := os.MkdirAll(workDir, 0o755); err != nil {
		return nil, fmt.Errorf("explore: create work dir %s: %w", workDir, err)
	}
	cleanupOnErr := func() {
		if removeScratch != nil {
			removeScratch()
			removeScratch = nil
		}
	}

	cPath := filepath.Join(workDir, spec.Prefix+"_explorer.c")
	binPath := filepath.Join(workDir, spec.Prefix+"_explorer")
	if err := os.WriteFile(cPath, []byte(cCode), 0o644); err != nil {
		cleanupOnErr()
		return nil, fmt.Errorf("explore: write C source: %w", err)
	}

	optFlag := opts.OptimizationLevel
	if optFlag == "" {
		optFlag = "-O2"
	}
	ccPath, ccPrefixArgs, err := resolveHostCCompiler()
	if err != nil {
		cleanupOnErr()
		return nil, err
	}
	ccArgs := append([]string{}, ccPrefixArgs...)
	ccArgs = append(ccArgs, "-std=c99", optFlag, "-ffp-contract=off", "-Wno-parentheses-equality", "-o", binPath, cPath, "-lm")
	cmd := exec.Command(ccPath, ccArgs...)
	var combined bytes.Buffer
	cmd.Stdout = &combined
	cmd.Stderr = &combined
	if err := childproc.Run(cmd); err != nil {
		cleanupOnErr()
		return nil, fmt.Errorf("explore: C compilation failed (%s): %w\n%s", ccPath, err, combined.String())
	}

	return &CompiledExplorer{
		model:           model,
		env:             env,
		plan:            plan,
		opts:            opts,
		oakSource:       oakSrc,
		cSource:         cCode,
		workDir:         workDir,
		ownWorkDir:      ownWorkDir,
		removeScratch:   removeScratch,
		binPath:         binPath,
		compileDuration: time.Since(start),
	}, nil
}

func resolveHostCCompiler() (string, []string, error) {
	drv, err := toolchain.Resolve(target.Host(), toolchain.Options{}, exec.LookPath, os.Getenv)
	if err == nil && drv.Path != "" {
		return drv.Path, drv.Args, nil
	}
	cc, lookErr := exec.LookPath("cc")
	if lookErr != nil {
		return "", nil, fmt.Errorf("explore: no host C compiler found: %w", lookErr)
	}
	return cc, nil, nil
}

func buildExplorerPlan(model *compiler.SemanticModel, spec *protocolSpec, decl *ast.ProtocolDeclaration, opts Options) (*explorerPlan, error) {
	maxStates := opts.MaxStates
	if maxStates <= 0 {
		maxStates = DefaultMaxStates
	}
	if maxStates > (1 << 28) {
		return nil, fmt.Errorf("explore: max states %d exceeds supported bound %d", maxStates, 1<<28)
	}

	prefix := chooseUniquePrefix(model.Tree.Root)
	functions := map[string]*ast.FunctionStatement{}
	for _, stmt := range model.Tree.Root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Name != nil {
			functions[fn.Name.Value] = fn
		}
	}

	// Resolve reachability targets.
	reachPredNames := map[string]bool{}
	var reachTargets []resolvedReachTarget
	for _, rs := range opts.Reachability {
		name := rs.Name
		if rs.StateName != "" {
			si, ok := spec.StateIndex[rs.StateName]
			if !ok {
				return nil, fmt.Errorf("explore: reachability target state %q is not a state of %s", rs.StateName, spec.Name)
			}
			if name == "" {
				name = rs.StateName
			}
			reachTargets = append(reachTargets, resolvedReachTarget{
				Name:      name,
				StateIdx:  si,
				StateName: rs.StateName,
			})
		} else if rs.PredicateName != "" {
			fn := functions[rs.PredicateName]
			if fn == nil || !matchesProtocolPredicateSignature(fn, spec) {
				return nil, fmt.Errorf("explore: reachability predicate %q must be a function/theorem over (%s%s)",
					rs.PredicateName, spec.StateType, ternaryStr(spec.WithData, ", "+spec.DataType, ""))
			}
			if name == "" {
				name = rs.PredicateName
			}
			reachPredNames[rs.PredicateName] = true
			reachTargets = append(reachTargets, resolvedReachTarget{
				Name:          name,
				StateIdx:      -1,
				PredicateName: rs.PredicateName,
			})
		} else {
			return nil, fmt.Errorf("explore: reachability spec %q must specify StateName or PredicateName", rs.Name)
		}
	}

	// Resolve terminal state/predicate exemptions for deadlock detection.
	var termIndices []int
	for _, ts := range opts.TerminalStates {
		si, ok := spec.StateIndex[ts]
		if !ok {
			return nil, fmt.Errorf("explore: terminal state %q is not a state of %s", ts, spec.Name)
		}
		termIndices = append(termIndices, si)
	}
	if opts.TerminalPredicate != "" {
		fn := functions[opts.TerminalPredicate]
		if fn == nil || !matchesProtocolPredicateSignature(fn, spec) {
			return nil, fmt.Errorf("explore: terminal predicate %q must take (%s%s)",
				opts.TerminalPredicate, spec.StateType, ternaryStr(spec.WithData, ", "+spec.DataType, ""))
		}
	}

	// Resolve liveness entries.
	var livenessEntries []resolvedLivenessEntry
	declaredFairness := make([]FairnessRule, 0, len(decl.Fairness))
	if opts.OverrideFairness != nil {
		declaredFairness = append(declaredFairness, opts.OverrideFairness...)
	} else {
		for _, f := range decl.Fairness {
			declaredFairness = append(declaredFairness, FairnessRule{
				StepName: f.Step.Value,
				Strong:   f.Strong,
			})
		}
		declaredFairness = append(declaredFairness, opts.ExtraFairness...)
	}

	if !opts.DisableLiveness {
		for k, entry := range decl.Liveness {
			rowName := fmt.Sprintf("%s_live%d", spec.Prefix, k+1)
			le := resolvedLivenessEntry{
				Name:      rowName,
				HasFrom:   entry.From != nil,
				FromState: -1,
				ToState:   -1,
				ToPred:    compiler.ProtocolLivenessName(spec.Name, k+1, "to"),
				Fairness:  append([]FairnessRule(nil), declaredFairness...),
			}
			if entry.From != nil {
				le.FromPred = compiler.ProtocolLivenessName(spec.Name, k+1, "from")
			}
			livenessEntries = append(livenessEntries, le)
		}
		for idx, ls := range opts.LivenessSpecs {
			name := ls.Name
			if name == "" {
				name = fmt.Sprintf("%s_custom_live%d", spec.Prefix, idx+1)
			}
			le := resolvedLivenessEntry{
				Name:      name,
				FromState: -1,
				ToState:   -1,
			}
			if ls.FromState != "" {
				si, ok := spec.StateIndex[ls.FromState]
				if !ok {
					return nil, fmt.Errorf("explore: liveness %q from state %q not in %s", name, ls.FromState, spec.Name)
				}
				le.HasFrom = true
				le.FromState = si
				le.FromStateN = ls.FromState
			} else if ls.FromPredicate != "" {
				fn := functions[ls.FromPredicate]
				if fn == nil || !matchesProtocolPredicateSignature(fn, spec) {
					return nil, fmt.Errorf("explore: liveness %q from predicate %q invalid", name, ls.FromPredicate)
				}
				le.HasFrom = true
				le.FromPred = ls.FromPredicate
			}
			if ls.ToState != "" {
				si, ok := spec.StateIndex[ls.ToState]
				if !ok {
					return nil, fmt.Errorf("explore: liveness %q to state %q not in %s", name, ls.ToState, spec.Name)
				}
				le.ToState = si
				le.ToStateN = ls.ToState
			} else if ls.ToPredicate != "" {
				fn := functions[ls.ToPredicate]
				if fn == nil || !matchesProtocolPredicateSignature(fn, spec) {
					return nil, fmt.Errorf("explore: liveness %q to predicate %q invalid", name, ls.ToPredicate)
				}
				le.ToPred = ls.ToPredicate
			} else {
				return nil, fmt.Errorf("explore: liveness %q must specify ToState or ToPredicate", name)
			}
			if ls.Fairness != nil {
				le.Fairness = append([]FairnessRule(nil), ls.Fairness...)
			} else {
				le.Fairness = append([]FairnessRule(nil), declaredFairness...)
			}
			livenessEntries = append(livenessEntries, le)
		}
	}

	// Validate fairness rules early so bad step names fail cleanly before compilation.
	for _, le := range livenessEntries {
		if _, err := compileFairConditions(spec, le.Fairness); err != nil {
			return nil, err
		}
	}

	// Resolve safety invariants.
	var invariants []string
	if opts.Invariants == nil {
		for _, cand := range spec.InvariantCandidates {
			if reachPredNames[cand] || cand == opts.TerminalPredicate {
				continue
			}
			invariants = append(invariants, cand)
		}
	} else {
		for _, inv := range opts.Invariants {
			fn := functions[inv]
			if fn == nil || !matchesProtocolPredicateSignature(fn, spec) {
				return nil, fmt.Errorf("explore: invariant %q must be a theorem/function over (%s%s)",
					inv, spec.StateType, ternaryStr(spec.WithData, ", "+spec.DataType, ""))
			}
			invariants = append(invariants, inv)
		}
	}

	maxBranching := uint32(len(spec.Actions))
	if maxBranching == 0 {
		maxBranching = 1
	}

	return &explorerPlan{
		Spec:                       spec,
		Prefix:                     prefix,
		EntryName:                  prefix + "main",
		MaxStates:                  uint32(maxStates),
		MaxBranching:               maxBranching,
		Invariants:                 invariants,
		CheckDeadlock:              opts.CheckDeadlock,
		TerminalStateIndices:       termIndices,
		TerminalPredicate:          opts.TerminalPredicate,
		Reachability:               reachTargets,
		RecordEdges:                len(livenessEntries) > 0,
		LivenessEntries:            livenessEntries,
		StopOnFirstSafetyViolation: opts.StopOnFirstSafetyViolation,
	}, nil
}

func ternaryStr(cond bool, a, b string) string {
	if cond {
		return a
	}
	return b
}

// Run executes the compiled native protocol explorer binary, decodes the
// results, runs liveness Tarjan+Emerson-Lei lasso reconstruction if enabled,
// and independently verifies emitted traces via VerifyTrace (unless disabled).
func (ce *CompiledExplorer) Run(ctx context.Context) (*Result, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	runStart := time.Now()
	cmd := exec.CommandContext(ctx, ce.binPath)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := childproc.Run(cmd)
	elapsed := time.Since(runStart)
	if err != nil {
		if ctx.Err() != nil {
			return nil, fmt.Errorf("explore: running compiled explorer for %s cancelled: %w", ce.plan.Spec.Name, ctx.Err())
		}
		return nil, fmt.Errorf("explore: running compiled explorer for %s failed: %w\nstderr: %s", ce.plan.Spec.Name, err, stderr.String())
	}

	wire, err := decodeWireReport(stdout.Bytes())
	if err != nil {
		return nil, fmt.Errorf("explore: decode binary report for %s: %w", ce.plan.Spec.Name, err)
	}
	if wire.oom {
		return nil, fmt.Errorf("explore: compiled explorer ran out of memory at %d states", wire.nStates)
	}

	bfsDur := time.Duration(wire.bfsNanos)
	statesPerSec := 0.0
	if elapsed > 0 {
		statesPerSec = float64(wire.nStates) / elapsed.Seconds()
	}
	bfsStatesPerSec := 0.0
	if bfsDur > 0 {
		bfsStatesPerSec = float64(wire.nStates) / bfsDur.Seconds()
	}
	digestHex := fmt.Sprintf("%016x", wire.stateDigest)

	res := &Result{
		Protocol:        ce.plan.Spec.Name,
		States:          wire.nStates,
		Transitions:     wire.nTransitions,
		MaxDepth:        wire.maxDepth,
		Truncated:       wire.truncated,
		StateDigest:     digestHex,
		WordsPerState:   wire.wordsPerState,
		CompileDuration: ce.compileDuration,
		ExploreDuration: elapsed,
		BFSDuration:     bfsDur,
		StatesPerSec:    statesPerSec,
		BFSStatesPerSec: bfsStatesPerSec,
	}

	verifyEnabled := ce.opts.VerifyTraces == nil || *ce.opts.VerifyTraces
	pe := newProtocolEvaluator(ce.model, ce.env, ce.plan.Spec)

	var initState evalState
	var initSummary StateSummary
	needInit := false
	for _, tf := range wire.invFailures {
		if tf.state != wireNone {
			needInit = true
		}
	}
	if wire.hasDeadlock && wire.deadlock.state != wireNone {
		needInit = true
	}
	for _, rh := range wire.reachHits {
		if rh.state != wireNone {
			needInit = true
		}
	}
	if wire.hasGraph {
		needInit = true
	}
	if needInit {
		ce.evalMu.Lock()
		defer ce.evalMu.Unlock()
		initState, err = pe.initial()
		if err != nil {
			return nil, fmt.Errorf("explore: evaluate initial state for trace materialization: %w", err)
		}
		initSummary = initState.summary()
	}

	makeTrace := func(prop string, kind PropertyKind, verdict Verdict, detail string, stemRanks []int64) (*ExploreTrace, error) {
		steps, _, err := buildActionSteps(pe, initState, stemRanks)
		if err != nil {
			return nil, fmt.Errorf("explore: materialize %s trace for %s: %w", kind, prop, err)
		}
		cmds := make([]ReplayCommand, len(steps))
		for i, s := range steps {
			cmds[i] = s.Command
		}
		ranksCopy := append([]int64(nil), stemRanks...)
		if ranksCopy == nil {
			ranksCopy = []int64{}
		}
		return &ExploreTrace{
			SchemaVersion: TraceSchemaVersion,
			Protocol:      ce.plan.Spec.Name,
			Property:      prop,
			Kind:          kind,
			Verdict:       verdict,
			Detail:        detail,
			States:        wire.nStates,
			Transitions:   wire.nTransitions,
			MaxDepth:      wire.maxDepth,
			Truncated:     wire.truncated,
			StateDigest:   digestHex,
			DurationNanos: elapsed.Nanoseconds(),
			StatesPerSec:  statesPerSec,
			InitialState:  initSummary,
			Stem:          steps,
			InputFormat:   ReplayCommandFormat,
			Commands:      cmds,
			ActionRanks:   ranksCopy,
		}, nil
	}

	// 1. Safety invariants.
	for i, invName := range ce.plan.Invariants {
		tf := wire.invFailures[i]
		if tf.state != wireNone {
			detail := fmt.Sprintf("invariant %s violated at depth %d (explored %d states)", invName, len(tf.ranks), wire.nStates)
			tr, err := makeTrace(invName, PropertySafety, VerdictRefuted, detail, tf.ranks)
			if err != nil {
				return nil, err
			}
			if verifyEnabled {
				if err := verifyTraceWith(ce.env, ce.plan.Spec, ce.plan.Spec.Decl, tr); err != nil {
					return nil, fmt.Errorf("explore: safety counterexample failed independent verification: %w", err)
				}
				tr.Verified = true
			}
			res.Safety = append(res.Safety, PropertyResult{
				Name:    invName,
				Kind:    PropertySafety,
				Verdict: VerdictRefuted,
				Detail:  detail,
				Trace:   tr,
			})
		} else if wire.truncated || (ce.plan.StopOnFirstSafetyViolation && anyInvFailed(wire.invFailures)) {
			reason := fmt.Sprintf("truncated at state budget %d (not decided)", ce.plan.MaxStates)
			if !wire.truncated {
				reason = "stopped early on another safety violation (not decided)"
			}
			res.Safety = append(res.Safety, PropertyResult{
				Name:    invName,
				Kind:    PropertySafety,
				Verdict: VerdictOpen,
				Detail:  reason,
			})
		} else {
			res.Safety = append(res.Safety, PropertyResult{
				Name:    invName,
				Kind:    PropertySafety,
				Verdict: VerdictDecided,
				Detail:  fmt.Sprintf("holds on all %d reachable states (%d transitions)", wire.nStates, wire.nTransitions),
			})
		}
	}

	// 2. Deadlock detection.
	if ce.plan.CheckDeadlock {
		if wire.deadlock.state != wireNone {
			detail := fmt.Sprintf("deadlock reached at depth %d (zero enabled transitions)", len(wire.deadlock.ranks))
			tr, err := makeTrace("deadlock_free", PropertyDeadlock, VerdictRefuted, detail, wire.deadlock.ranks)
			if err != nil {
				return nil, err
			}
			tr.TerminalStates = append([]string(nil), ce.opts.TerminalStates...)
			tr.TerminalPredicate = ce.opts.TerminalPredicate
			if verifyEnabled {
				if err := verifyTraceWith(ce.env, ce.plan.Spec, ce.plan.Spec.Decl, tr); err != nil {
					return nil, fmt.Errorf("explore: deadlock trace failed independent verification: %w", err)
				}
				tr.Verified = true
			}
			res.Deadlock = &PropertyResult{
				Name:    "deadlock_free",
				Kind:    PropertyDeadlock,
				Verdict: VerdictRefuted,
				Detail:  detail,
				Trace:   tr,
			}
		} else if wire.truncated || (ce.plan.StopOnFirstSafetyViolation && anyInvFailed(wire.invFailures)) {
			res.Deadlock = &PropertyResult{
				Name:    "deadlock_free",
				Kind:    PropertyDeadlock,
				Verdict: VerdictOpen,
				Detail:  fmt.Sprintf("truncated at state budget %d (deadlock freedom not decided)", ce.plan.MaxStates),
			}
		} else {
			res.Deadlock = &PropertyResult{
				Name:    "deadlock_free",
				Kind:    PropertyDeadlock,
				Verdict: VerdictDecided,
				Detail:  fmt.Sprintf("deadlock-free across all %d reachable states", wire.nStates),
			}
		}
	}

	// 3. Reachability checking.
	for i, rt := range ce.plan.Reachability {
		rh := wire.reachHits[i]
		if rh.state != wireNone {
			detail := fmt.Sprintf("reachable at depth %d (shortest witness)", len(rh.ranks))
			tr, err := makeTrace(rt.Name, PropertyReachability, VerdictDecided, detail, rh.ranks)
			if err != nil {
				return nil, err
			}
			tr.TargetState = rt.StateName
			tr.TargetPredicate = rt.PredicateName
			if verifyEnabled {
				if err := verifyTraceWith(ce.env, ce.plan.Spec, ce.plan.Spec.Decl, tr); err != nil {
					return nil, fmt.Errorf("explore: reachability witness failed independent verification: %w", err)
				}
				tr.Verified = true
			}
			res.Reachability = append(res.Reachability, PropertyResult{
				Name:         rt.Name,
				Kind:         PropertyReachability,
				Verdict:      VerdictDecided,
				Reachability: "reachable",
				Detail:       detail,
				Trace:        tr,
			})
		} else if wire.truncated || (ce.plan.StopOnFirstSafetyViolation && anyInvFailed(wire.invFailures)) {
			res.Reachability = append(res.Reachability, PropertyResult{
				Name:         rt.Name,
				Kind:         PropertyReachability,
				Verdict:      VerdictOpen,
				Reachability: "open",
				Detail:       fmt.Sprintf("not witnessed within state budget %d (truncated)", ce.plan.MaxStates),
			})
		} else {
			res.Reachability = append(res.Reachability, PropertyResult{
				Name:         rt.Name,
				Kind:         PropertyReachability,
				Verdict:      VerdictRefuted,
				Reachability: "unreachable",
				Detail:       fmt.Sprintf("unreachable across all %d reachable states", wire.nStates),
			})
		}
	}

	// 4. Liveness & fairness lasso reconstruction (Tarjan SCC + Emerson-Lei).
	if len(ce.plan.LivenessEntries) > 0 {
		if wire.truncated || !wire.hasGraph {
			for _, le := range ce.plan.LivenessEntries {
				res.Liveness = append(res.Liveness, PropertyResult{
					Name:    le.Name,
					Kind:    PropertyLiveness,
					Verdict: VerdictOpen,
					Detail:  fmt.Sprintf("truncated at state budget %d (liveness requires closed state graph)", ce.plan.MaxStates),
				})
			}
		} else {
			graph := buildStateGraph(wire, ce.plan.Spec)
			res.Graph = graph
			lwords := int(wire.liveWordsPerState)
			for k, le := range ce.plan.LivenessEntries {
				conds, err := compileFairConditions(ce.plan.Spec, le.Fairness)
				if err != nil {
					return nil, err
				}
				var fromMask []bool
				if le.HasFrom {
					fromMask = extractLivenessBit(wire.liveBits, graph.NumStates, lwords, 2*k)
				}
				toMask := extractLivenessBit(wire.liveBits, graph.NumStates, lwords, 2*k+1)

				fairDescs := make([]string, len(le.Fairness))
				for fi, f := range le.Fairness {
					fairDescs[fi] = f.Describe()
				}
				under := "with no fairness declared"
				if len(fairDescs) > 0 {
					under = "under " + strings.Join(fairDescs, ", ")
				}

				lasso := graph.findFairLasso(fromMask, toMask, conds)
				if lasso == nil {
					res.Liveness = append(res.Liveness, PropertyResult{
						Name:    le.Name,
						Kind:    PropertyLiveness,
						Verdict: VerdictDecided,
						Detail:  fmt.Sprintf("holds on all %d reachable states %s", graph.NumStates, under),
					})
					continue
				}

				// Materialize rich Stem + Cycle ActionSteps.
				stemSteps, loopState, err := buildActionSteps(pe, initState, lasso.StemRanks)
				if err != nil {
					return nil, fmt.Errorf("explore: materialize liveness stem for %s: %w", le.Name, err)
				}
				cycleSteps, _, err := buildActionSteps(pe, loopState, lasso.CycleRanks)
				if err != nil {
					return nil, fmt.Errorf("explore: materialize liveness cycle for %s: %w", le.Name, err)
				}
				cmds := make([]ReplayCommand, 0, len(stemSteps)+len(cycleSteps))
				for _, s := range stemSteps {
					cmds = append(cmds, s.Command)
				}
				for _, s := range cycleSteps {
					cmds = append(cmds, s.Command)
				}
				stemRanksCopy := append([]int64(nil), lasso.StemRanks...)
				if stemRanksCopy == nil {
					stemRanksCopy = []int64{}
				}
				cycleRanksCopy := append([]int64(nil), lasso.CycleRanks...)

				detail := fmt.Sprintf("counterexample lasso %s (stem=%d, cycle=%d, trap=%d states)",
					under, len(stemSteps), len(cycleSteps), len(lasso.TrapStates))
				tr := &ExploreTrace{
					SchemaVersion:     TraceSchemaVersion,
					Protocol:          ce.plan.Spec.Name,
					Property:          le.Name,
					Kind:              PropertyLiveness,
					Verdict:           VerdictRefuted,
					Detail:            detail,
					States:            wire.nStates,
					Transitions:       wire.nTransitions,
					MaxDepth:          wire.maxDepth,
					Truncated:         false,
					StateDigest:       digestHex,
					DurationNanos:     elapsed.Nanoseconds(),
					StatesPerSec:      statesPerSec,
					InitialState:      initSummary,
					Stem:              stemSteps,
					Cycle:             cycleSteps,
					StutterCycle:      lasso.Stutter,
					FromIndex:         lasso.FromIndex,
					Fairness:          fairDescs,
					FairnessRules:     append([]FairnessRule(nil), le.Fairness...),
					InputFormat:       ReplayCommandFormat,
					Commands:          cmds,
					ActionRanks:       stemRanksCopy,
					CycleRanks:        cycleRanksCopy,
					LivenessFromState: le.FromStateN,
					LivenessFromPred:  le.FromPred,
					LivenessToState:   le.ToStateN,
					LivenessToPred:    le.ToPred,
				}
				if verifyEnabled {
					if err := verifyTraceWith(ce.env, ce.plan.Spec, ce.plan.Spec.Decl, tr); err != nil {
						return nil, fmt.Errorf("explore: liveness lasso for %s failed independent verification: %w", le.Name, err)
					}
					tr.Verified = true
				}
				res.Liveness = append(res.Liveness, PropertyResult{
					Name:    le.Name,
					Kind:    PropertyLiveness,
					Verdict: VerdictRefuted,
					Detail:  detail,
					Trace:   tr,
				})
			}
		}
	}

	return res, nil
}

func anyInvFailed(list []wireTrace) bool {
	for _, t := range list {
		if t.state != wireNone {
			return true
		}
	}
	return false
}

type wireTrace struct {
	state uint32
	ranks []int64
}

type wireEdge struct {
	from uint32
	to   uint32
	act  uint32
}

type wireReport struct {
	truncated         bool
	hasGraph          bool
	oom               bool
	wordsPerState     uint32
	nStates           uint64
	nTransitions      uint64
	maxDepth          uint32
	stateDigest       uint64
	bfsNanos          uint64
	invFailures       []wireTrace
	hasDeadlock       bool
	deadlock          wireTrace
	reachHits         []wireTrace
	graphStates       uint32
	parents           []uint32
	actions           []uint32
	liveWordsPerState uint32
	liveBits          []uint32
	edges             []wireEdge
}

func decodeWireReport(data []byte) (*wireReport, error) {
	r := bytes.NewReader(data)
	readU32 := func() (uint32, error) {
		var v uint32
		if err := binary.Read(r, binary.LittleEndian, &v); err != nil {
			return 0, err
		}
		return v, nil
	}
	readU64 := func() (uint64, error) {
		var v uint64
		if err := binary.Read(r, binary.LittleEndian, &v); err != nil {
			return 0, err
		}
		return v, nil
	}
	readTrace := func() (wireTrace, error) {
		st, err := readU32()
		if err != nil {
			return wireTrace{}, err
		}
		wt := wireTrace{state: st}
		if st == wireNone {
			return wt, nil
		}
		n, err := readU32()
		if err != nil {
			return wireTrace{}, err
		}
		wt.ranks = make([]int64, n)
		for i := uint32(0); i < n; i++ {
			rk, err := readU32()
			if err != nil {
				return wireTrace{}, err
			}
			wt.ranks[i] = int64(rk)
		}
		return wt, nil
	}

	magic, err := readU32()
	if err != nil {
		return nil, fmt.Errorf("read magic (got %d bytes): %w", len(data), err)
	}
	if magic != wireMagic {
		return nil, fmt.Errorf("invalid magic 0x%08X (expected 0x%08X)", magic, wireMagic)
	}
	ver, err := readU32()
	if err != nil {
		return nil, err
	}
	if ver != wireVersion {
		return nil, fmt.Errorf("unsupported wire version %d", ver)
	}
	flags, err := readU32()
	if err != nil {
		return nil, err
	}
	wps, err := readU32()
	if err != nil {
		return nil, err
	}
	nStates, err := readU64()
	if err != nil {
		return nil, err
	}
	nTrans, err := readU64()
	if err != nil {
		return nil, err
	}
	maxDepth, err := readU32()
	if err != nil {
		return nil, err
	}
	digest, err := readU64()
	if err != nil {
		return nil, err
	}
	bfsNanos, err := readU64()
	if err != nil {
		return nil, err
	}
	nInv, err := readU32()
	if err != nil {
		return nil, err
	}
	nReach, err := readU32()
	if err != nil {
		return nil, err
	}
	checkDeadlock, err := readU32()
	if err != nil {
		return nil, err
	}
	_, err = readU32() // nLiveness
	if err != nil {
		return nil, err
	}

	rep := &wireReport{
		truncated:     (flags & 1) != 0,
		hasGraph:      (flags & 2) != 0,
		oom:           (flags & 4) != 0,
		wordsPerState: wps,
		nStates:       nStates,
		nTransitions:  nTrans,
		maxDepth:      maxDepth,
		stateDigest:   digest,
		bfsNanos:      bfsNanos,
		hasDeadlock:   checkDeadlock != 0,
	}
	if rep.oom {
		return rep, nil
	}

	rep.invFailures = make([]wireTrace, nInv)
	for i := uint32(0); i < nInv; i++ {
		if rep.invFailures[i], err = readTrace(); err != nil {
			return nil, fmt.Errorf("read invariant %d trace: %w", i, err)
		}
	}
	if rep.hasDeadlock {
		if rep.deadlock, err = readTrace(); err != nil {
			return nil, fmt.Errorf("read deadlock trace: %w", err)
		}
	}
	rep.reachHits = make([]wireTrace, nReach)
	for i := uint32(0); i < nReach; i++ {
		if rep.reachHits[i], err = readTrace(); err != nil {
			return nil, fmt.Errorf("read reachability %d trace: %w", i, err)
		}
	}

	if rep.hasGraph {
		gs, err := readU32()
		if err != nil {
			return nil, fmt.Errorf("read graph states: %w", err)
		}
		rep.graphStates = gs
		rep.parents = make([]uint32, gs)
		for i := uint32(0); i < gs; i++ {
			if rep.parents[i], err = readU32(); err != nil {
				return nil, err
			}
		}
		rep.actions = make([]uint32, gs)
		for i := uint32(0); i < gs; i++ {
			if rep.actions[i], err = readU32(); err != nil {
				return nil, err
			}
		}
		lw, err := readU32()
		if err != nil {
			return nil, err
		}
		rep.liveWordsPerState = lw
		if lw > 0 {
			total := uint64(gs) * uint64(lw)
			rep.liveBits = make([]uint32, total)
			for i := uint64(0); i < total; i++ {
				if rep.liveBits[i], err = readU32(); err != nil {
					return nil, err
				}
			}
		}
		nEdges, err := readU64()
		if err != nil {
			return nil, err
		}
		rep.edges = make([]wireEdge, nEdges)
		for i := uint64(0); i < nEdges; i++ {
			f, err := readU32()
			if err != nil {
				return nil, err
			}
			t, err := readU32()
			if err != nil {
				return nil, err
			}
			a, err := readU32()
			if err != nil {
				return nil, err
			}
			rep.edges[i] = wireEdge{from: f, to: t, act: a}
		}
	}

	if r.Len() != 0 {
		return nil, fmt.Errorf("unexpected %d trailing bytes in explorer output (%w)", r.Len(), io.ErrUnexpectedEOF)
	}
	return rep, nil
}

func buildStateGraph(wire *wireReport, spec *protocolSpec) *StateGraph {
	n := int(wire.graphStates)
	parents := make([]int, n)
	actions := make([]int, n)
	for i := 0; i < n; i++ {
		if wire.parents[i] == wireNone {
			parents[i] = -1
		} else {
			parents[i] = int(wire.parents[i])
		}
		if wire.actions[i] == wireNone {
			actions[i] = -1
		} else {
			actions[i] = int(wire.actions[i])
		}
	}
	edges := make([][]graphEdge, n)
	// Pre-count out-degrees for contiguous allocation.
	deg := make([]int, n)
	for _, e := range wire.edges {
		if int(e.from) < n {
			deg[e.from]++
		}
	}
	for i := 0; i < n; i++ {
		if deg[i] > 0 {
			edges[i] = make([]graphEdge, 0, deg[i])
		}
	}
	for _, e := range wire.edges {
		vi := -1
		if int(e.act) < len(spec.Actions) {
			vi = spec.Actions[e.act].VariantIndex
		}
		edges[e.from] = append(edges[e.from], graphEdge{
			From:       int(e.from),
			To:         int(e.to),
			ActionRank: int(e.act),
			VariantIdx: vi,
		})
	}
	return &StateGraph{
		NumStates: n,
		Parents:   parents,
		Actions:   actions,
		Edges:     edges,
	}
}

func extractLivenessBit(bits []uint32, nStates, wordsPerState, bitIdx int) []bool {
	out := make([]bool, nStates)
	if wordsPerState == 0 {
		return out
	}
	wordOff := bitIdx / 32
	mask := uint32(1) << (bitIdx % 32)
	for s := 0; s < nStates; s++ {
		if (bits[s*wordsPerState+wordOff] & mask) != 0 {
			out[s] = true
		}
	}
	return out
}
