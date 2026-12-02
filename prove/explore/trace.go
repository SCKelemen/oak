package explore

import (
	"encoding/binary"
	"encoding/json"
	"fmt"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
)

// TraceSchemaVersion is the version of the ExploreTrace JSON format.
const TraceSchemaVersion = 1

// ReplayCommandFormat matches testrunner's typed-command binary encoding
// (`testrunner/commands.go`), enabling direct replay through compiled lanes.
const ReplayCommandFormat = "commands-v1-u32x3le"

// ReplayCommand is the 12-byte (u32x3 little-endian) typed command carrier
// matching testrunner.Command and derive.test_encode.
type ReplayCommand struct {
	Kind   uint32 `json:"kind"`
	Target uint32 `json:"target"`
	Value  uint32 `json:"value"`
}

// StateSummary is a canonical human- and machine-readable snapshot of a
// protocol state (control state variant and optional data record fields).
type StateSummary struct {
	Control string            `json:"control"`
	Data    map[string]string `json:"data,omitempty"`
	Text    string            `json:"text"`
}

// ActionStep records one concrete transition in a counterexample or witness trace.
type ActionStep struct {
	Index      int               `json:"index"`
	ActionRank int64             `json:"action_rank"`
	StepName   string            `json:"step_name"`
	Variant    string            `json:"variant"`
	Payload    string            `json:"payload,omitempty"`
	Args       map[string]string `json:"args,omitempty"`
	Command    ReplayCommand     `json:"command"`
	State      StateSummary      `json:"state"`
}

// FairnessRule specifies weak or strong fairness for liveness checking.
// StepName may be either the protocol transition name (e.g. "acquire") or its
// projected step variant name (e.g. "Acquire"). When PerPayload is true,
// fairness is enforced independently for each concrete action rank (payload
// value) of that step.
type FairnessRule struct {
	StepName   string `json:"step_name"`
	Strong     bool   `json:"strong,omitempty"`
	PerPayload bool   `json:"per_payload,omitempty"`
}

func (r FairnessRule) Describe() string {
	prefix := "fair "
	if r.Strong {
		prefix = "strongly fair "
	}
	if r.PerPayload {
		prefix += "each "
	}
	return prefix + r.StepName
}

// ExploreTrace is a versioned, self-contained, replayable counterexample or
// witness artifact emitted by the compiled Oak protocol explorer.
type ExploreTrace struct {
	SchemaVersion int             `json:"schema_version"`
	Protocol      string          `json:"protocol"`
	Property      string          `json:"property"`
	Kind          PropertyKind    `json:"kind"`
	Verdict       Verdict         `json:"verdict"`
	Detail        string          `json:"detail,omitempty"`
	States        uint64          `json:"states"`
	Transitions   uint64          `json:"transitions"`
	MaxDepth      uint32          `json:"max_depth"`
	Truncated     bool            `json:"truncated,omitempty"`
	StateDigest   string          `json:"state_digest,omitempty"`
	DurationNanos int64           `json:"duration_nanos"`
	StatesPerSec  float64         `json:"states_per_sec"`
	InitialState  StateSummary    `json:"initial_state"`
	Stem          []ActionStep    `json:"stem"`
	Cycle         []ActionStep    `json:"cycle,omitempty"`
	StutterCycle  bool            `json:"stutter_cycle,omitempty"`
	FromIndex     int             `json:"from_index,omitempty"`
	Fairness      []string        `json:"fairness,omitempty"`
	FairnessRules []FairnessRule  `json:"fairness_rules,omitempty"`
	InputFormat   string          `json:"input_format,omitempty"`
	Commands      []ReplayCommand `json:"commands,omitempty"`
	ActionRanks   []int64         `json:"action_ranks"`
	CycleRanks    []int64         `json:"cycle_ranks,omitempty"`
	// Optional target metadata used by VerifyTrace for reachability, deadlock,
	// and custom liveness properties.
	TargetState       string   `json:"target_state,omitempty"`
	TargetPredicate   string   `json:"target_predicate,omitempty"`
	TerminalStates    []string `json:"terminal_states,omitempty"`
	TerminalPredicate string   `json:"terminal_predicate,omitempty"`
	LivenessFromState string   `json:"liveness_from_state,omitempty"`
	LivenessFromPred  string   `json:"liveness_from_predicate,omitempty"`
	LivenessToState   string   `json:"liveness_to_state,omitempty"`
	LivenessToPred    string   `json:"liveness_to_predicate,omitempty"`
	Verified          bool     `json:"verified"`
}

// MarshalIndentedJSON serializes the trace as deterministic indented JSON
// ending with a newline.
func (t *ExploreTrace) MarshalIndentedJSON() ([]byte, error) {
	b, err := json.MarshalIndent(t, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(b, '\n'), nil
}

// ParseExploreTrace decodes and validates the schema version of a JSON trace.
func ParseExploreTrace(data []byte) (*ExploreTrace, error) {
	var trace ExploreTrace
	if err := json.Unmarshal(data, &trace); err != nil {
		return nil, fmt.Errorf("explore: decode trace: %w", err)
	}
	if trace.SchemaVersion != TraceSchemaVersion {
		return nil, fmt.Errorf("explore: unsupported trace schema_version %d (expected %d)", trace.SchemaVersion, TraceSchemaVersion)
	}
	return &trace, nil
}

// EncodeCommands encodes the trace's command sequence in Oak's testrunner
// `commands-v1-u32x3le` binary format (12 bytes per command).
func (t *ExploreTrace) EncodeCommands() []byte {
	cmds := t.Commands
	if len(cmds) == 0 && len(t.Stem) > 0 {
		cmds = make([]ReplayCommand, len(t.Stem))
		for i, s := range t.Stem {
			cmds[i] = s.Command
		}
	}
	out := make([]byte, 12*len(cmds))
	for i, c := range cmds {
		binary.LittleEndian.PutUint32(out[i*12:], c.Kind)
		binary.LittleEndian.PutUint32(out[i*12+4:], c.Target)
		binary.LittleEndian.PutUint32(out[i*12+8:], c.Value)
	}
	return out
}

// DecodeCommands decodes a `commands-v1-u32x3le` binary buffer into ReplayCommands.
func DecodeCommands(data []byte) ([]ReplayCommand, error) {
	if len(data)%12 != 0 {
		return nil, fmt.Errorf("explore: command buffer length %d is not a multiple of 12", len(data))
	}
	cmds := make([]ReplayCommand, len(data)/12)
	for i := range cmds {
		cmds[i] = ReplayCommand{
			Kind:   binary.LittleEndian.Uint32(data[i*12:]),
			Target: binary.LittleEndian.Uint32(data[i*12+4:]),
			Value:  binary.LittleEndian.Uint32(data[i*12+8:]),
		}
	}
	return cmds, nil
}

// protocolEvaluator executes a protocol's projected functions in the Go
// interpreter independently of the compiled explorer binary.
type protocolEvaluator struct {
	env    *object.Environment
	spec   *protocolSpec
	prefix string
	nans   object.NaNs
}

type evalState struct {
	state object.Object
	data  object.Object
}

func (s evalState) args() []object.Object {
	if s.data == nil {
		return []object.Object{s.state}
	}
	return []object.Object{s.state, s.data}
}

func (s evalState) summary() StateSummary {
	return stateSummaryFromObjects(s.state, s.data)
}

func (s evalState) key() string {
	if s.data == nil {
		return formatObjectCanonical(s.state)
	}
	return formatObjectCanonical(s.state) + "|" + formatObjectCanonical(s.data)
}

func newProtocolEvaluator(model *compiler.SemanticModel, env *object.Environment, spec *protocolSpec) *protocolEvaluator {
	return &protocolEvaluator{
		env:    env,
		spec:   spec,
		prefix: spec.Prefix,
	}
}

func (p *protocolEvaluator) call(name string, args ...object.Object) (object.Object, error) {
	fn, ok := p.env.Get(name)
	if !ok {
		return nil, fmt.Errorf("missing function %q", name)
	}
	before := p.nans.Observed()
	out, stopped := evaluator.GuardSomeNaN(&p.nans, func() object.Object {
		return evaluator.ApplyTrackingNaNs(fn, args, &p.nans)
	})
	if stopped || p.nans.Observed() != before {
		return nil, fmt.Errorf("%s observed implementation-defined NaN bits", name)
	}
	if e, ok := out.(*object.Error); ok {
		return nil, fmt.Errorf("%s: %s", name, e.Message)
	}
	return out, nil
}

func (p *protocolEvaluator) initial() (evalState, error) {
	st, err := p.call(p.prefix + "_initial")
	if err != nil {
		return evalState{}, err
	}
	var data object.Object
	if p.spec.WithData {
		data, err = p.call(p.prefix + "_initial_data")
		if err != nil {
			return evalState{}, err
		}
	}
	return evalState{state: st, data: data}, nil
}

func (p *protocolEvaluator) isLegal(st evalState, stepObj object.Object) (bool, error) {
	args := append(st.args(), stepObj)
	out, err := p.call(p.prefix+"_legal", args...)
	if err != nil {
		return false, err
	}
	b, ok := out.(*object.Boolean)
	if !ok {
		return false, fmt.Errorf("%s_legal did not return Bool", p.prefix)
	}
	return b.Value, nil
}

func (p *protocolEvaluator) step(st evalState, stepObj object.Object) (evalState, bool, error) {
	legal, err := p.isLegal(st, stepObj)
	if err != nil || !legal {
		return st, false, err
	}
	if st.data != nil {
		buf := &object.Array{Elements: []object.Object{deepCopyObject(st.data)}}
		span := &object.View{Array: buf, Len: 1, Writable: true}
		nextState, err := p.call(p.prefix+"_next", st.state, span, stepObj)
		if err != nil {
			return st, false, err
		}
		return evalState{state: nextState, data: buf.Elements[0]}, true, nil
	}
	nextState, err := p.call(p.prefix+"_next", st.state, stepObj)
	if err != nil {
		return st, false, err
	}
	return evalState{state: nextState}, true, nil
}

func (p *protocolEvaluator) evalPredicate(fnName string, st evalState) (bool, error) {
	out, err := p.call(fnName, st.args()...)
	if err != nil {
		return false, err
	}
	b, ok := out.(*object.Boolean)
	if !ok {
		return false, fmt.Errorf("predicate %s did not return Bool", fnName)
	}
	return b.Value, nil
}

// buildActionSteps materializes rich ActionStep entries (with step names,
// payload args, commands, and resulting state snapshots) by replaying a
// sequence of action ranks from a starting state.
func buildActionSteps(pe *protocolEvaluator, start evalState, ranks []int64) ([]ActionStep, evalState, error) {
	cur := start
	steps := make([]ActionStep, 0, len(ranks))
	for i, rank := range ranks {
		if rank < 0 || int(rank) >= len(pe.spec.Actions) {
			return nil, cur, fmt.Errorf("step %d: action rank %d out of range [0, %d)", i, rank, len(pe.spec.Actions))
		}
		act := pe.spec.Actions[rank]
		next, legal, err := pe.step(cur, act.StepObj)
		if err != nil {
			return nil, cur, fmt.Errorf("step %d (%s): %w", i, act.StepName, err)
		}
		if !legal {
			return nil, cur, fmt.Errorf("step %d (%s, rank %d) is illegal at %s", i, act.StepName, rank, cur.summary().Text)
		}
		cur = next
		var argsCopy map[string]string
		if len(act.Args) > 0 {
			argsCopy = make(map[string]string, len(act.Args))
			for k, v := range act.Args {
				argsCopy[k] = v
			}
		}
		steps = append(steps, ActionStep{
			Index:      i,
			ActionRank: rank,
			StepName:   act.StepName,
			Variant:    act.VariantName,
			Payload:    act.PayloadDisplay,
			Args:       argsCopy,
			Command:    act.Command,
			State:      cur.summary(),
		})
	}
	return steps, cur, nil
}

// VerifyTrace independently replays trace from the protocol's initial state
// using the checked model's own semantics to confirm:
//   - every step in Stem (and Cycle, if present) is legal and matches its
//     recorded action name, variant, and resulting state summary;
//   - for safety refutations: the invariant evaluates to false at the final state;
//   - for deadlock refutations: zero concrete protocol transitions are legal at
//     the final state (and it is not marked terminal);
//   - for reachability witnesses: the target state or predicate holds at the
//     final state;
//   - for liveness refutations: the stem reaches the loop entry while avoiding
//     the target from FromIndex onward, the cycle closes back to the exact loop
//     entry while avoiding the target at every step, and every weak/strong
//     fairness assumption is satisfied on the cycle.
func VerifyTrace(model *compiler.SemanticModel, trace *ExploreTrace) error {
	if trace == nil {
		return fmt.Errorf("explore: nil trace")
	}
	if trace.SchemaVersion != TraceSchemaVersion {
		return fmt.Errorf("explore: unsupported trace schema version %d", trace.SchemaVersion)
	}
	decl, err := selectProtocol(model, trace.Protocol)
	if err != nil {
		return err
	}
	env, err := loadModelEnvironment(model)
	if err != nil {
		return err
	}
	spec, err := analyzeProtocolSpec(model, env, decl, DefaultMaxStepDomain)
	if err != nil {
		return err
	}
	return verifyTraceWith(env, spec, decl, trace)
}

func verifyTraceWith(env *object.Environment, spec *protocolSpec, decl *ast.ProtocolDeclaration, trace *ExploreTrace) error {
	pe := newProtocolEvaluator(nil, env, spec)
	initState, err := pe.initial()
	if err != nil {
		return fmt.Errorf("verify trace: initial state: %w", err)
	}
	initSummary := initState.summary()
	if trace.InitialState.Text != "" && trace.InitialState.Text != initSummary.Text {
		return fmt.Errorf("verify trace: initial state mismatch: trace has %q, protocol yields %q", trace.InitialState.Text, initSummary.Text)
	}

	// Cross-check ActionRanks vs Stem if both are populated.
	if len(trace.ActionRanks) > 0 && len(trace.Stem) > 0 && len(trace.ActionRanks) != len(trace.Stem) {
		return fmt.Errorf("verify trace: action_ranks length %d != stem length %d", len(trace.ActionRanks), len(trace.Stem))
	}
	stemRanks := make([]int64, 0, max(len(trace.Stem), len(trace.ActionRanks)))
	if len(trace.Stem) > 0 {
		for i, s := range trace.Stem {
			if len(trace.ActionRanks) > i && trace.ActionRanks[i] != s.ActionRank {
				return fmt.Errorf("verify trace: stem[%d].action_rank=%d != action_ranks[%d]=%d", i, s.ActionRank, i, trace.ActionRanks[i])
			}
			stemRanks = append(stemRanks, s.ActionRank)
		}
	} else {
		stemRanks = append(stemRanks, trace.ActionRanks...)
	}

	// Replay Stem from initial state, recording every visited state.
	stemStates := make([]evalState, 0, len(stemRanks)+1)
	stemStates = append(stemStates, initState)
	cur := initState
	for i, rank := range stemRanks {
		if rank < 0 || int(rank) >= len(spec.Actions) {
			return fmt.Errorf("verify trace: stem[%d] rank %d out of range [0, %d)", i, rank, len(spec.Actions))
		}
		act := spec.Actions[rank]
		if i < len(trace.Stem) {
			s := trace.Stem[i]
			if s.StepName != "" && s.StepName != act.StepName {
				return fmt.Errorf("verify trace: stem[%d] step_name %q != rank %d step %q", i, s.StepName, rank, act.StepName)
			}
			if s.Variant != "" && s.Variant != act.VariantName {
				return fmt.Errorf("verify trace: stem[%d] variant %q != rank %d variant %q", i, s.Variant, rank, act.VariantName)
			}
		}
		next, legal, err := pe.step(cur, act.StepObj)
		if err != nil {
			return fmt.Errorf("verify trace: stem[%d] (%s): %w", i, act.StepName, err)
		}
		if !legal {
			return fmt.Errorf("verify trace: stem[%d] (%s, rank %d) is illegal at %s", i, act.StepName, rank, cur.summary().Text)
		}
		if i < len(trace.Stem) && trace.Stem[i].State.Text != "" {
			got := next.summary().Text
			if got != trace.Stem[i].State.Text {
				return fmt.Errorf("verify trace: stem[%d] state mismatch: trace has %q, replay produced %q", i, trace.Stem[i].State.Text, got)
			}
		}
		cur = next
		stemStates = append(stemStates, cur)
	}

	switch trace.Kind {
	case PropertySafety:
		if trace.Verdict != VerdictRefuted {
			return nil
		}
		holds, err := pe.evalPredicate(trace.Property, cur)
		if err != nil {
			return fmt.Errorf("verify trace: evaluate safety invariant %s: %w", trace.Property, err)
		}
		if holds {
			return fmt.Errorf("verify trace: safety invariant %s still holds at end of trace (%s)", trace.Property, cur.summary().Text)
		}
		return nil

	case PropertyDeadlock:
		if trace.Verdict != VerdictRefuted {
			return nil
		}
		// Check terminal exemptions.
		curCtrl := cur.summary().Control
		for _, ts := range trace.TerminalStates {
			if curCtrl == ts {
				return fmt.Errorf("verify trace: final state %s is declared terminal", curCtrl)
			}
		}
		if trace.TerminalPredicate != "" {
			isTerm, err := pe.evalPredicate(trace.TerminalPredicate, cur)
			if err != nil {
				return fmt.Errorf("verify trace: terminal predicate %s: %w", trace.TerminalPredicate, err)
			}
			if isTerm {
				return fmt.Errorf("verify trace: final state %s satisfies terminal predicate %s", cur.summary().Text, trace.TerminalPredicate)
			}
		}
		// Independently verify EVERY concrete step is illegal at cur.
		for _, act := range spec.Actions {
			legal, err := pe.isLegal(cur, act.StepObj)
			if err != nil {
				return fmt.Errorf("verify trace: deadlock legality check (%s): %w", act.StepName, err)
			}
			if legal {
				return fmt.Errorf("verify trace: state %s is not deadlocked; action %s (rank %d) is enabled", cur.summary().Text, act.StepName, act.Rank)
			}
		}
		return nil

	case PropertyReachability:
		if trace.Verdict != VerdictDecided {
			return nil
		}
		if trace.TargetState != "" {
			if cur.summary().Control != trace.TargetState {
				return fmt.Errorf("verify trace: reachability witness ends in %s, expected state %s", cur.summary().Control, trace.TargetState)
			}
			return nil
		}
		predName := trace.TargetPredicate
		if predName == "" {
			// Fall back to checking if Property is a state name or predicate name.
			if _, isState := spec.StateIndex[trace.Property]; isState {
				if cur.summary().Control != trace.Property {
					return fmt.Errorf("verify trace: reachability witness ends in %s, expected state %s", cur.summary().Control, trace.Property)
				}
				return nil
			}
			predName = trace.Property
		}
		reached, err := pe.evalPredicate(predName, cur)
		if err != nil {
			return fmt.Errorf("verify trace: evaluate reachability target %s: %w", predName, err)
		}
		if !reached {
			return fmt.Errorf("verify trace: reachability predicate %s is false at end of witness (%s)", predName, cur.summary().Text)
		}
		return nil

	case PropertyLiveness:
		if trace.Verdict != VerdictRefuted {
			return nil
		}
		return verifyLivenessLasso(pe, spec, decl, trace, stemStates)

	default:
		return fmt.Errorf("verify trace: unknown property kind %q", trace.Kind)
	}
}

func verifyLivenessLasso(pe *protocolEvaluator, spec *protocolSpec, decl *ast.ProtocolDeclaration, trace *ExploreTrace, stemStates []evalState) error {
	// Resolve from/to evaluators.
	evalSide := func(stateName, predName string) (func(evalState) (bool, error), bool) {
		if stateName != "" {
			return func(st evalState) (bool, error) {
				return st.summary().Control == stateName, nil
			}, true
		}
		if predName != "" {
			return func(st evalState) (bool, error) {
				return pe.evalPredicate(predName, st)
			}, true
		}
		return nil, false
	}
	evalFrom, hasFrom := evalSide(trace.LivenessFromState, trace.LivenessFromPred)
	evalTo, hasTo := evalSide(trace.LivenessToState, trace.LivenessToPred)

	// If not explicitly populated on the trace, infer from `<prefix>_liveK` in decl.Liveness.
	if !hasTo && decl != nil {
		livePrefix := spec.Prefix + "_live"
		if strings.HasPrefix(trace.Property, livePrefix) {
			if k, err := strconv.Atoi(strings.TrimPrefix(trace.Property, livePrefix)); err == nil && k >= 1 && k <= len(decl.Liveness) {
				entry := decl.Liveness[k-1]
				toFn := compiler.ProtocolLivenessName(spec.Name, k, "to")
				evalTo, hasTo = evalSide("", toFn)
				if entry.From != nil && !hasFrom {
					fromFn := compiler.ProtocolLivenessName(spec.Name, k, "from")
					evalFrom, hasFrom = evalSide("", fromFn)
				}
			}
		}
	}
	if !hasTo {
		return fmt.Errorf("verify trace: cannot resolve liveness target predicate for %q", trace.Property)
	}

	if trace.FromIndex < 0 || trace.FromIndex >= len(stemStates) {
		return fmt.Errorf("verify trace: from_index %d out of range [0, %d)", trace.FromIndex, len(stemStates))
	}
	if hasFrom {
		ok, err := evalFrom(stemStates[trace.FromIndex])
		if err != nil {
			return fmt.Errorf("verify trace: evaluate liveness from predicate: %w", err)
		}
		if !ok {
			return fmt.Errorf("verify trace: liveness 'from' predicate does not hold at stem state %d (%s)", trace.FromIndex, stemStates[trace.FromIndex].summary().Text)
		}
	}
	for i := trace.FromIndex; i < len(stemStates); i++ {
		hit, err := evalTo(stemStates[i])
		if err != nil {
			return fmt.Errorf("verify trace: evaluate liveness target at stem state %d: %w", i, err)
		}
		if hit {
			return fmt.Errorf("verify trace: liveness target unexpectedly holds at stem state %d (%s)", i, stemStates[i].summary().Text)
		}
	}

	// Replay Cycle starting from loopEntry = stemStates[len(stemStates)-1].
	loopEntry := stemStates[len(stemStates)-1]
	loopEntryKey := loopEntry.key()

	if len(trace.CycleRanks) > 0 && len(trace.Cycle) > 0 && len(trace.CycleRanks) != len(trace.Cycle) {
		return fmt.Errorf("verify trace: cycle_ranks length %d != cycle length %d", len(trace.CycleRanks), len(trace.Cycle))
	}
	cycleRanks := make([]int64, 0, max(len(trace.Cycle), len(trace.CycleRanks)))
	if len(trace.Cycle) > 0 {
		for i, s := range trace.Cycle {
			if len(trace.CycleRanks) > i && trace.CycleRanks[i] != s.ActionRank {
				return fmt.Errorf("verify trace: cycle[%d].action_rank=%d != cycle_ranks[%d]=%d", i, s.ActionRank, i, trace.CycleRanks[i])
			}
			cycleRanks = append(cycleRanks, s.ActionRank)
		}
	} else {
		cycleRanks = append(cycleRanks, trace.CycleRanks...)
	}
	if len(cycleRanks) == 0 && !trace.StutterCycle {
		return fmt.Errorf("verify trace: liveness cycle is empty without stutter_cycle=true")
	}

	cycleStates := []evalState{loopEntry}
	takenStepChanging := map[string]bool{}
	takenRankChanging := map[int]bool{}

	cur := loopEntry
	for i, rank := range cycleRanks {
		if rank < 0 || int(rank) >= len(spec.Actions) {
			return fmt.Errorf("verify trace: cycle[%d] rank %d out of range", i, rank)
		}
		act := spec.Actions[rank]
		if i < len(trace.Cycle) {
			s := trace.Cycle[i]
			if s.StepName != "" && s.StepName != act.StepName {
				return fmt.Errorf("verify trace: cycle[%d] step_name %q != %q", i, s.StepName, act.StepName)
			}
			if s.Variant != "" && s.Variant != act.VariantName {
				return fmt.Errorf("verify trace: cycle[%d] variant %q != %q", i, s.Variant, act.VariantName)
			}
		}
		prevKey := cur.key()
		next, legal, err := pe.step(cur, act.StepObj)
		if err != nil {
			return fmt.Errorf("verify trace: cycle[%d] (%s): %w", i, act.StepName, err)
		}
		if !legal {
			return fmt.Errorf("verify trace: cycle[%d] (%s, rank %d) is illegal at %s", i, act.StepName, rank, cur.summary().Text)
		}
		if i < len(trace.Cycle) && trace.Cycle[i].State.Text != "" && next.summary().Text != trace.Cycle[i].State.Text {
			return fmt.Errorf("verify trace: cycle[%d] state mismatch: trace has %q, replay produced %q", i, trace.Cycle[i].State.Text, next.summary().Text)
		}
		hit, err := evalTo(next)
		if err != nil {
			return fmt.Errorf("verify trace: evaluate liveness target at cycle[%d]: %w", i, err)
		}
		if hit {
			return fmt.Errorf("verify trace: liveness target unexpectedly holds at cycle[%d] (%s)", i, next.summary().Text)
		}
		if next.key() != prevKey {
			takenStepChanging[act.VariantName] = true
			takenRankChanging[int(rank)] = true
		}
		cur = next
		if i < len(cycleRanks)-1 {
			cycleStates = append(cycleStates, cur)
		}
	}
	if cur.key() != loopEntryKey {
		return fmt.Errorf("verify trace: liveness cycle does not close (ended at %s, loop entry was %s)", cur.summary().Text, loopEntry.summary().Text)
	}

	// Verify fairness rules over the cycle states.
	rules := trace.FairnessRules
	if rules == nil && decl != nil {
		for _, f := range decl.Fairness {
			rules = append(rules, FairnessRule{StepName: f.Step.Value, Strong: f.Strong})
		}
	}
	if len(rules) == 0 {
		return nil
	}

	// Deduplicate cycle states by canonical key before checking enabled changing actions.
	uniqStates := make([]evalState, 0, len(cycleStates))
	seenKeys := make(map[string]bool, len(cycleStates))
	for _, st := range cycleStates {
		k := st.key()
		if !seenKeys[k] {
			seenKeys[k] = true
			uniqStates = append(uniqStates, st)
		}
	}

	// For each unique cycle state, compute enabled changing steps & ranks.
	enabledStepsAt := make([]map[string]bool, len(uniqStates))
	enabledRanksAt := make([]map[int]bool, len(uniqStates))
	for si, st := range uniqStates {
		enabledStepsAt[si] = make(map[string]bool)
		enabledRanksAt[si] = make(map[int]bool)
		sk := st.key()
		for _, act := range spec.Actions {
			next, legal, err := pe.step(st, act.StepObj)
			if err != nil {
				return fmt.Errorf("verify trace: fairness enabledness check: %w", err)
			}
			if legal && next.key() != sk {
				enabledStepsAt[si][act.VariantName] = true
				enabledRanksAt[si][act.Rank] = true
			}
		}
	}

	for _, rule := range rules {
		variant := stepVariantName(rule.StepName)
		if !rule.PerPayload {
			if takenStepChanging[variant] {
				continue
			}
			enabledAll := true
			enabledAny := false
			for si := range uniqStates {
				if enabledStepsAt[si][variant] {
					enabledAny = true
				} else {
					enabledAll = false
				}
			}
			if rule.Strong && enabledAny {
				return fmt.Errorf("verify trace: lasso violates %s (enabled on cycle without being taken)", rule.Describe())
			}
			if !rule.Strong && enabledAll {
				return fmt.Errorf("verify trace: lasso violates %s (continuously enabled on cycle without being taken)", rule.Describe())
			}
		} else {
			for _, act := range spec.Actions {
				if act.VariantName != variant {
					continue
				}
				if takenRankChanging[act.Rank] {
					continue
				}
				enabledAll := true
				enabledAny := false
				for si := range uniqStates {
					if enabledRanksAt[si][act.Rank] {
						enabledAny = true
					} else {
						enabledAll = false
					}
				}
				if rule.Strong && enabledAny {
					return fmt.Errorf("verify trace: lasso violates %s (rank %d enabled on cycle without being taken)", rule.Describe(), act.Rank)
				}
				if !rule.Strong && enabledAll {
					return fmt.Errorf("verify trace: lasso violates %s (rank %d continuously enabled on cycle without being taken)", rule.Describe(), act.Rank)
				}
			}
		}
	}
	return nil
}
