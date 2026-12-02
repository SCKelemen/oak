package prove

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

const currentEvidenceVersion = 10

// Evidence is bound to one theorem in a self-contained checked source file.
// Verdicts are computed by ReplayEvidence. The producer supplies no status.
type Evidence struct {
	Version      int              `json:"version"`
	SourceSHA256 string           `json:"source_sha256"`
	Property     string           `json:"property"`
	Kind         string           `json:"kind"`
	Predicates   []string         `json:"predicates,omitempty"`
	Obligations  []ClauseEvidence `json:"obligations,omitempty"`
	Trace        *ProtocolTrace   `json:"trace,omitempty"`
	Tree         []Discovery      `json:"tree,omitempty"`
}

type Discovery struct {
	Parent int `json:"parent"`
	Action int `json:"action"`
}

type ClauseEvidence struct {
	Name          string `json:"name"`
	FormulaSHA256 string `json:"formula_sha256"`
	Method        string `json:"method"`
	LRAT          string `json:"lrat,omitempty"`
	Model         []int  `json:"model,omitempty"`
}

type evidenceFormula struct {
	name string
	cnf  asm.CNF
}

var ErrEvidenceOpen = errors.New("open")

type EvidenceSolver func(asm.CNF) (SATOutcome, error)
type EvidenceLRATChecker func(formula, proof string) error

func digest(text string) string { return fmt.Sprintf("%x", sha256.Sum256([]byte(text))) }

func evidenceModel(source compiler.SourceText) (*compiler.SemanticModel, error) {
	comp := compiler.New().WithSource(source.Path, source.Text)
	tree, err := comp.Parse().Get()
	if err != nil {
		return nil, err
	}
	imported := false
	walkAST(tree.Root, func(n ast.Node) {
		switch n.(type) {
		case *ast.ImportExpression, *ast.ImportStatement:
			imported = true
		}
	})
	if imported {
		return nil, fmt.Errorf("evidence requires a self-contained source file")
	}
	return comp.WithSyntaxRewrite(Obligations).Check().Get()
}

func scalarProofFormulas(model *compiler.SemanticModel, property string, version int) ([]evidenceFormula, error) {
	produced, reason, err := cnfForVersion(model, property, version)
	if err != nil {
		return nil, err
	}
	if reason != "" {
		return nil, fmt.Errorf("%s", reason)
	}
	equivalence, err := scalarTranslationForVersion(model, property, produced, version)
	if err != nil {
		return nil, err
	}
	return []evidenceFormula{{property + " translation", equivalence}, {property, produced}}, nil
}

// ScalarTranslationFor rebuilds the source semantics without the ordinary
// theorem lowerer and ties them to this exact exporter's claim and traps.
func ScalarTranslationFor(model *compiler.SemanticModel, property string, produced asm.CNF) (asm.CNF, error) {
	return scalarTranslationForVersion(model, property, produced, currentEvidenceVersion)
}

func scalarTranslationForVersion(model *compiler.SemanticModel, property string, produced asm.CNF, version int) (asm.CNF, error) {
	fns, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return asm.CNF{}, err
	}
	return asm.CheckedScalarTranslationForVersion(fns[property], model.TypeChecker, produced, version)
}

// Rebuild the complete final conjunction without invoking candidate search or
// reading the search report's status. Every pair of guards, base, universal
// legal step (including payloads), and implication gets its own obligation.
func inductionFormulas(source compiler.SourceText, property string, retained []string, version int) ([]evidenceFormula, error) {
	subject, err := loadSynthesisSubject(source, property)
	if err != nil {
		return nil, err
	}
	if subject.reason != "" {
		return nil, fmt.Errorf("%s", subject.reason)
	}
	if len(retained) > MaxSynthesisCandidates {
		return nil, fmt.Errorf("too many retained predicates")
	}
	var predicates []string
	for _, candidate := range retained {
		expr, err := parseSynthesisPredicate(candidate)
		if err != nil || !synthesisPredicate(expr, subject.state, subject.data, subject.fields) {
			return nil, fmt.Errorf("invalid retained predicate %q", candidate)
		}
		predicates = append(predicates, expr.String())
	}
	generated, names := synthesisObligations(subject.target, subject.decl, predicates)
	model, err := compiler.New().WithSource(source.Path, source.Text).WithSyntaxRewrite(synthesisAppend(generated)).Check().Get()
	if err != nil {
		return nil, err
	}
	var formulas []evidenceFormula
	add := func(m *compiler.SemanticModel, name string) error {
		cnf, reason, err := cnfForVersion(m, name, version)
		if err != nil {
			return err
		}
		if reason != "" {
			return fmt.Errorf("%s: %s", name, reason)
		}
		formulas = append(formulas, evidenceFormula{name, cnf})
		return nil
	}
	for _, name := range subject.exclusivity {
		if err := add(subject.model, name); err != nil {
			return nil, err
		}
	}
	for _, name := range names[:3] {
		if err := add(model, name); err != nil {
			return nil, err
		}
	}
	extra, err := scalarInduction(subject, predicates, version)
	if err != nil {
		return nil, err
	}
	return append(formulas, extra...), nil
}

func produceClause(f evidenceFormula, solve EvidenceSolver) (ClauseEvidence, error) {
	e := ClauseEvidence{Name: f.name, FormulaSHA256: digest(f.cnf.Text)}
	if f.cnf.Settled != nil {
		e.Method = "fold"
		return e, nil
	}
	if solve == nil {
		return e, fmt.Errorf("missing SAT solver for %s", f.name)
	}
	answer, err := solve(f.cnf)
	if err != nil {
		return e, err
	}
	switch {
	case answer.Unsatisfiable && !answer.Satisfiable:
		e.Method, e.LRAT = "lrat", answer.Certificate
	case answer.Satisfiable && !answer.Unsatisfiable:
		e.Method, e.Model = "model", answer.Model
	default:
		return e, fmt.Errorf("%s: solver gave no verdict", f.name)
	}
	return e, nil
}

// Check the reconstructed formula before interpreting a proof or a model.
func checkClause(f evidenceFormula, e ClauseEvidence, oak EvidenceLRATChecker) (Status, error) {
	if e.Name != f.name || e.FormulaSHA256 != digest(f.cnf.Text) {
		return Open, fmt.Errorf("wrong obligation for %s", f.name)
	}
	switch e.Method {
	case "fold":
		if f.cnf.Settled != nil && e.LRAT == "" && e.Model == nil {
			switch f.cnf.Settled.Kind {
			case asm.DecisionProven:
				return Decided, nil
			case asm.DecisionRefuted:
				return Refuted, nil
			}
		}
	case "lrat":
		if f.cnf.Settled == nil && e.Model == nil {
			if _, err := CheckLRAT(f.cnf.Text, e.LRAT); err != nil {
				return Open, err
			}
			if oak == nil {
				return Open, fmt.Errorf("missing Oak LRAT checker")
			}
			if err := oak(f.cnf.Text, e.LRAT); err != nil {
				return Open, err
			}
			return Decided, nil
		}
	case "model":
		if f.cnf.Settled == nil && e.LRAT == "" {
			ok, err := ModelSatisfies(f.cnf.Text, e.Model)
			if err != nil {
				return Open, err
			}
			if ok && f.cnf.Confirms(f.cnf.ModelParams(e.Model)) {
				return Refuted, nil
			}
		}
	}
	return Open, fmt.Errorf("%s: refused %s evidence", f.name, e.Method)
}

func ProduceEvidence(source compiler.SourceText, property string, options SynthesisOptions, solve EvidenceSolver) (Evidence, error) {
	cases := options.Cases
	e := Evidence{Version: currentEvidenceVersion, SourceSHA256: digest(source.Text), Property: property}
	if cases < 0 || options.MaxRounds < 0 {
		return e, fmt.Errorf("evidence budgets must be nonnegative")
	}
	model, err := evidenceModel(source)
	if err != nil {
		return e, err
	}
	var formulas []evidenceFormula
	decl := invariantCandidates(model.Tree)[property]
	if decl == nil {
		if options.Candidates != nil || options.MaxRounds != 0 {
			return e, fmt.Errorf("candidate search requires a protocol property")
		}
		e.Kind = "scalar"
		formulas, err = scalarProofFormulas(model, property, e.Version)
		if err != nil {
			return e, err
		}
	} else {
		search, searchErr := SynthesizeInvariant(source, property, options)
		if searchErr != nil && options.Candidates != nil {
			return e, searchErr
		}
		if searchErr == nil && search.Status == Decided {
			e.Kind, e.Predicates = "induction", search.Retained
			formulas, err = inductionFormulas(source, property, e.Predicates, e.Version)
			if err != nil {
				return e, err
			}
		} else {
			if cases <= 0 {
				cases = DefaultCases
			}
			env, err := proofEnvironment(model)
			if err != nil {
				return e, err
			}
			if _, err := replayProtocolTrace(model, env, decl, property, ProtocolTrace{}); err == nil {
				e.Kind, e.Trace = "trace", &ProtocolTrace{Actions: []int64{}}
				return e, nil
			}
			graph, why := exploreProtocol(model.TypeChecker, env, decl, cases)
			if graph == nil {
				return e, fmt.Errorf("%w: reachable states: %s", ErrEvidenceOpen, why)
			}
			holds, detail := graph.evaluate(env, property)
			if detail != "" {
				return e, fmt.Errorf("%s", detail)
			}
			if at := slices.Index(holds, false); at >= 0 {
				trace := graph.trace(at)
				e.Kind, e.Trace = "trace", &trace
				return e, nil
			}
			if why != "" {
				return e, fmt.Errorf("%w: reachable states: %s", ErrEvidenceOpen, why)
			}
			e.Kind = "closure"
			for _, st := range graph.states[1:] {
				e.Tree = append(e.Tree, Discovery{st.parent, st.action})
			}
			return e, nil
		}
	}
	for _, f := range formulas {
		ob, err := produceClause(f, solve)
		if err != nil {
			return e, err
		}
		e.Obligations = append(e.Obligations, ob)
	}
	return e, nil
}

func ReplayEvidence(source compiler.SourceText, property string, e Evidence, cases int, oak EvidenceLRATChecker) (Result, error) {
	r := Result{Name: property, Status: Open, EvidenceClass: EvidenceNone}
	if e.Version < 1 || e.Version > currentEvidenceVersion || e.SourceSHA256 != digest(source.Text) || e.Property != property {
		return r, fmt.Errorf("evidence does not match the source and requested theorem")
	}
	model, err := evidenceModel(source)
	if err != nil {
		return r, err
	}
	decl := invariantCandidates(model.Tree)[property]
	var formulas []evidenceFormula
	switch e.Kind {
	case "scalar":
		if decl != nil || len(e.Predicates) != 0 {
			return r, fmt.Errorf("expected a scalar theorem")
		}
		formulas, err = scalarProofFormulas(model, property, e.Version)
		if err != nil {
			return r, err
		}
	case "induction":
		formulas, err = inductionFormulas(source, property, e.Predicates, e.Version)
		if err != nil {
			return r, err
		}
	case "trace", "closure":
		if decl == nil || len(e.Obligations) != 0 || len(e.Predicates) != 0 {
			return r, fmt.Errorf("expected protocol reachability evidence")
		}
		if e.Kind == "trace" {
			if e.Trace == nil || e.Trace.Actions == nil || len(e.Tree) != 0 {
				return r, fmt.Errorf("expected an action path")
			}
			state, err := ReplayProtocolTrace(model, property, *e.Trace, cases)
			if err != nil {
				return r, err
			}
			r.Status, r.Detail = Refuted, "replayed violation at "+state
			r.EvidenceClass, r.Certified = EvidenceCounterexample, true
			return r, nil
		}
		if e.Trace != nil {
			return r, fmt.Errorf("unexpected trace")
		}
		if err := checkClosure(model, decl, property, e.Tree, cases); err != nil {
			return r, err
		}
		r.Status, r.Detail = Decided, fmt.Sprintf("checked closure of %d reachable states", len(e.Tree)+1)
		r.EvidenceClass, r.Certified = EvidenceReachableClosure, true
		return r, nil
	default:
		return r, fmt.Errorf("unknown evidence kind %q", e.Kind)
	}
	if len(formulas) != len(e.Obligations) || e.Trace != nil || len(e.Tree) != 0 {
		return r, fmt.Errorf("wrong evidence for %s", property)
	}
	for i, f := range formulas {
		status, err := checkClause(f, e.Obligations[i], oak)
		if err != nil {
			return r, err
		}
		if status == Refuted {
			if e.Kind != "scalar" || i != len(formulas)-1 {
				return r, fmt.Errorf("proof obligation %s fails", f.name)
			}
			modelLits := e.Obligations[i].Model
			values := f.cnf.ModelParams(modelLits)
			witness, err := ReplayScalarCounterexample(model, property, f.cnf, values)
			if err != nil {
				return r, err
			}
			r.Status, r.Detail = Refuted, "replayed source counterexample "+witness
			r.EvidenceClass, r.Certified = EvidenceCounterexample, true
			return r, nil
		}
	}
	r.Status, r.Detail = Decided, fmt.Sprintf("checked %s proof (%d obligations)", e.Kind, len(formulas))
	if e.Kind == "induction" {
		r.EvidenceClass = EvidenceInduction
	} else {
		r.EvidenceClass = EvidenceLRATCertificate
	}
	r.Certified = true
	return r, nil
}

// ReplayScalarCounterexample confirms the false return or trap at the inputs
// decoded from a checked scalar SAT model and formats them at their source types.
func ReplayScalarCounterexample(model *compiler.SemanticModel, property string, cnf asm.CNF, values map[string]uint64) (string, error) {
	refuted, trapped := cnf.CounterexampleAt(values)
	if !refuted {
		return "", fmt.Errorf("counterexample does not refute the reconstructed terms")
	}
	return confirmScalarViolation(model, property, values, trapped)
}

func confirmScalarViolation(model *compiler.SemanticModel, property string, values map[string]uint64, trapped bool) (string, error) {
	env, err := proofEnvironment(model)
	if err != nil {
		return "", err
	}
	fn, found := env.Get(property)
	fns, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return "", err
	}
	if !found || fns[property] == nil {
		return "", fmt.Errorf("missing scalar theorem %s", property)
	}
	var args []object.Object
	var inputs []string
	for _, p := range fns[property].Parameters {
		v := values[p.Name.Value]
		typ := p.Type.String()
		var display string
		switch {
		case typ == "Bool":
			args = append(args, evaluator.Bool(v != 0))
			display = strconv.FormatBool(v != 0)
		case strings.HasPrefix(typ, "i"):
			// Model parameters are bit patterns. The interpreter represents
			// every signed parameter as a sign-extended Go int64.
			shift := 64 - typechecker.PrimitiveBits(typ)
			signed := int64(v<<shift) >> shift
			args = append(args, &object.Integer{Value: signed})
			display = strconv.FormatInt(signed, 10)
		default:
			args = append(args, &object.Integer{Value: int64(v)})
			display = strconv.FormatUint(v, 10)
		}
		inputs = append(inputs, p.Name.Value+"="+display)
	}
	witness := strings.Join(inputs, ", ")
	switch actual := evaluator.Apply(fn, args).(type) {
	case *object.Boolean:
		if !trapped && !actual.Value {
			return witness, nil
		}
	case *object.Error:
		name, overflow := strings.CutPrefix(actual.Message, "arithmetic overflow in ")
		arithmeticTrap := overflow && scalarArithmeticMode(name, currentEvidenceVersion) == "trapping"
		zeroDivisor := actual.Message == "division by zero" || actual.Message == "modulo by zero"
		if trapped && (arithmeticTrap || zeroDivisor || actual.Message == "assertion failed" || strings.HasPrefix(actual.Message, "shift count out of range:")) {
			return strings.TrimSpace(witness + " (" + actual.Message + ")"), nil
		}
	}
	return "", fmt.Errorf("source does not confirm the scalar counterexample")
}

func checkClosure(model *compiler.SemanticModel, decl *ast.ProtocolDeclaration, property string, tree []Discovery, cases int) error {
	if cases <= 0 {
		cases = DefaultCases
	}
	if len(tree) >= cases {
		return fmt.Errorf("certificate exceeds %d states", cases)
	}
	env, err := proofEnvironment(model)
	if err != nil {
		return err
	}
	p, err := newProtocolProjection(model, env, decl)
	if err != nil {
		return err
	}
	size, why := p.domains.size(p.stepType)
	if why != "" {
		return fmt.Errorf("step domain: %s", why)
	}
	if size > int64(cases) {
		return fmt.Errorf("closure requires checking %d actions per state, above %d cases", size, cases)
	}
	steps, why := p.domains.values(p.stepType)
	if why != "" {
		return fmt.Errorf("step domain: %s", why)
	}
	key := func(st liveState) string {
		var names []string
		buf := encodeCanonicalKey(nil, st.state, &names)
		return string(encodeCanonicalKey(buf, st.data, &names))
	}
	states := []liveState{p.initial}
	members := map[string]bool{key(p.initial): true}
	for _, edge := range tree {
		if edge.Parent < 0 || edge.Parent >= len(states) {
			return fmt.Errorf("invalid parent %d", edge.Parent)
		}
		if edge.Action < 0 || edge.Action >= len(steps) {
			return fmt.Errorf("invalid discovery action %d", edge.Action)
		}
		dst, legal, err := p.successor(states[edge.Parent], steps[edge.Action])
		if err != nil {
			return err
		}
		k := key(dst)
		if !legal || members[k] {
			return fmt.Errorf("invalid discovery edge")
		}
		states = append(states, dst)
		members[k] = true
	}
	for _, st := range states {
		holds, err := p.holds(st, property)
		if err != nil {
			return err
		}
		if !holds {
			return fmt.Errorf("property fails at %s", st.describe())
		}
		for _, step := range steps {
			dst, legal, err := p.successor(st, step)
			if err != nil {
				return err
			}
			if legal && !members[key(dst)] {
				return fmt.Errorf("missing successor of %s", st.describe())
			}
		}
	}
	return nil
}
