package prove

import (
	"fmt"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/object"
)

// isGenuineRuntimeTrapError reports whether errObj is an actual Oak runtime
// trap (division/modulo by zero, shift out of range, failed assertion or
// refinement check, trapping overflow, out-of-bounds index/slice, invalid UTF-8)
// as opposed to an unquantified package-state sentinel or interpreter limitation.
func isGenuineRuntimeTrapError(errObj *object.Error, unavailable map[*object.Error]bool) bool {
	if errObj == nil || unavailable[errObj] {
		return false
	}
	msg := errObj.Message
	switch {
	case msg == "division by zero",
		msg == "modulo by zero",
		msg == "assertion failed",
		msg == "non-exhaustive pattern match",
		msg == "str_from_utf8: the bytes are not valid UTF-8",
		strings.HasPrefix(msg, "assertion failed:"),
		strings.HasPrefix(msg, "shift count out of range:"),
		strings.HasPrefix(msg, "arithmetic overflow in "),
		strings.HasPrefix(msg, "array index out of bounds:"),
		strings.HasPrefix(msg, "view index out of bounds:"),
		strings.HasPrefix(msg, "span index out of bounds:"),
		strings.HasPrefix(msg, "slice out of range:"),
		strings.HasPrefix(msg, "subslice out of range:"),
		strings.Contains(msg, "(the compiled program traps)"),
		strings.Contains(msg, "(trap)"):
		return true
	}
	if strings.HasPrefix(msg, "simd.") && strings.Contains(msg, " out of bounds:") {
		return true
	}
	return false
}

// VerifyCertificateJSON decodes raw JSON strictly and independently verifies
// the certificate against model. Flipping any byte of a canonical certificate
// JSON fails closed.
func VerifyCertificateJSON(model *compiler.SemanticModel, raw []byte, opts VerifyOptions) (Certificate, Result, error) {
	cert, err := DecodeCertificate(raw)
	if err != nil {
		return Certificate{}, Result{Status: Open, EvidenceClass: EvidenceNone}, err
	}
	res, err := VerifyCertificate(model, cert, opts)
	if err != nil {
		return cert, Result{Name: cert.Theorem, Status: Open, EvidenceClass: EvidenceNone}, err
	}
	return cert, res, nil
}

// VerifyCertificate independently verifies cert against the checked Oak model.
// It fails closed on any schema, digest, source/AST binding, or semantic proof
// discrepancy without trusting any prover verdict string.
func VerifyCertificate(model *compiler.SemanticModel, cert Certificate, opts VerifyOptions) (Result, error) {
	open := Result{Name: cert.Theorem, Status: Open, EvidenceClass: EvidenceNone}
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return open, fmt.Errorf("verify: no checked program")
	}
	if cert.SchemaVersion != CertSchemaVersion {
		return open, fmt.Errorf("verify: unsupported certificate schema_version %d (want %d)", cert.SchemaVersion, CertSchemaVersion)
	}
	if cert.Theorem == "" {
		return open, fmt.Errorf("verify: missing theorem name")
	}
	if !ValidEvidenceClass(cert.Class) || cert.Class == EvidenceNone || cert.Class == EvidenceLean {
		return open, fmt.Errorf("verify: non-certifiable evidence class %q", cert.Class)
	}

	// Verify canonical payload integrity digest.
	wantPayloadDigest, err := computePayloadDigest(cert)
	if err != nil {
		return open, fmt.Errorf("verify: compute payload digest: %w", err)
	}
	if cert.PayloadSHA256 == "" || cert.PayloadSHA256 != wantPayloadDigest {
		return open, fmt.Errorf("verify: payload_sha256 mismatch (certificate tampered or unsealed)")
	}

	// Verify exact source and theorem AST bindings.
	wantSource := SourceDigest(model)
	if cert.SourceSHA256 == "" || cert.SourceSHA256 != wantSource {
		return open, fmt.Errorf("verify: source_sha256 does not match checked source")
	}
	wantAST, err := TheoremASTDigest(model, cert.Theorem)
	if err != nil {
		return open, fmt.Errorf("verify: theorem AST binding failed: %w", err)
	}
	if cert.TheoremASTSHA256 == "" || cert.TheoremASTSHA256 != wantAST {
		return open, fmt.Errorf("verify: theorem_ast_sha256 does not match theorem %q", cert.Theorem)
	}

	// Enforce exact 1-to-1 payload presence for cert.Class and expected Verdict.
	if err := validateCertificatePayloadShape(cert); err != nil {
		return open, err
	}

	var detail string
	switch cert.Class {
	case EvidenceLRATCertificate:
		detail, err = verifyLRATCertificate(model, cert, opts)
	case EvidenceEnumeration:
		detail, err = verifyEnumerationCertificate(model, cert)
	case EvidenceWordNormalForm:
		if err = verifyWordNFCertificate(model, cert); err == nil {
			detail = fmt.Sprintf("verified word-normal-form certificate (%d claims)", len(cert.WordNormalForm.Claims))
		}
	case EvidenceCounterexample:
		detail, err = verifyCounterexampleCertificate(model, cert)
	case EvidenceReachableClosure:
		detail, err = verifyClosureCertificate(model, cert)
	case EvidenceInduction:
		detail, err = verifyInductionCertificate(model, cert, opts)
	case EvidenceDiagram:
		detail, err = verifyDiagramCertificate(model, cert)
	default:
		err = fmt.Errorf("verify: unsupported class %q", cert.Class)
	}
	if err != nil {
		return open, err
	}
	res := Result{
		Name:          cert.Theorem,
		Status:        cert.Verdict,
		Detail:        detail,
		EvidenceClass: cert.Class,
		Certified:     true,
	}
	if cert.Diagram != nil {
		res.Order = cert.Diagram.Order
		res.Nodes = cert.Diagram.BDDNodes
	}
	if cert.Counterexample != nil && cert.Counterexample.Trace != nil {
		res.Trace = &ProtocolTrace{Actions: slices.Clone(cert.Counterexample.Trace.Actions)}
	}
	return res, nil
}

func validateCertificatePayloadShape(cert Certificate) error {
	present := 0
	if cert.LRAT != nil {
		present++
	}
	if cert.Enumeration != nil {
		present++
	}
	if cert.WordNormalForm != nil {
		present++
	}
	if cert.Counterexample != nil {
		present++
	}
	if cert.Induction != nil {
		present++
	}
	if cert.ReachableClosure != nil {
		present++
	}
	if cert.Diagram != nil {
		present++
	}
	if present != 1 {
		return fmt.Errorf("verify: certificate must carry exactly one class payload (got %d)", present)
	}
	wantVerdict := Decided
	if cert.Class == EvidenceCounterexample {
		wantVerdict = Refuted
	}
	if cert.Verdict != wantVerdict {
		return fmt.Errorf("verify: class %q requires verdict %q, got %q", cert.Class, wantVerdict, cert.Verdict)
	}
	switch cert.Class {
	case EvidenceLRATCertificate:
		if cert.LRAT == nil {
			return fmt.Errorf("verify: missing lrat payload")
		}
	case EvidenceEnumeration:
		if cert.Enumeration == nil {
			return fmt.Errorf("verify: missing enumeration payload")
		}
	case EvidenceWordNormalForm:
		if cert.WordNormalForm == nil {
			return fmt.Errorf("verify: missing word_normal_form payload")
		}
	case EvidenceCounterexample:
		if cert.Counterexample == nil {
			return fmt.Errorf("verify: missing counterexample payload")
		}
	case EvidenceInduction:
		if cert.Induction == nil {
			return fmt.Errorf("verify: missing induction payload")
		}
	case EvidenceReachableClosure:
		if cert.ReachableClosure == nil {
			return fmt.Errorf("verify: missing reachable_closure payload")
		}
	case EvidenceDiagram:
		if cert.Diagram == nil {
			return fmt.Errorf("verify: missing diagram payload")
		}
	}
	return nil
}

func verifyLRATCertificate(model *compiler.SemanticModel, cert Certificate, opts VerifyOptions) (string, error) {
	lc := cert.LRAT
	cnf, reason, err := CNFFor(model, cert.Theorem)
	if err != nil {
		return "", fmt.Errorf("verify lrat: %w", err)
	}
	if reason != "" {
		return "", fmt.Errorf("verify lrat: %s", reason)
	}
	if cnf.Settled != nil || cnf.Text == "" {
		return "", fmt.Errorf("verify lrat: obligation has no CNF clauses")
	}
	if lc.FormulaSHA256 != digest(cnf.Text) {
		return "", fmt.Errorf("verify lrat: formula_sha256 mismatch")
	}
	if lc.Variables != cnf.Variables || lc.Clauses != cnf.Clauses {
		return "", fmt.Errorf("verify lrat: formula dimension mismatch (cert %d/%d, source %d/%d)",
			lc.Variables, lc.Clauses, cnf.Variables, cnf.Clauses)
	}
	checked, err := CheckLRAT(cnf.Text, lc.LRAT)
	if err != nil {
		return "", fmt.Errorf("verify lrat: internal/lrat rejected proof: %w", err)
	}
	if checked.Additions != lc.Additions || checked.Deletions != lc.Deletions {
		return "", fmt.Errorf("verify lrat: step count mismatch (checked %d/%d, cert %d/%d)",
			checked.Additions, checked.Deletions, lc.Additions, lc.Deletions)
	}
	if opts.OakLRATCheck != nil {
		if err := opts.OakLRATCheck(cnf.Text, lc.LRAT); err != nil {
			return "", fmt.Errorf("verify lrat: Oak LRAT checker rejected proof: %w", err)
		}
	}
	return fmt.Sprintf("verified lrat-certificate (%d additions, %d deletions)", checked.Additions, checked.Deletions), nil
}

func verifyEnumerationCertificate(model *compiler.SemanticModel, cert Certificate) (string, error) {
	ec := cert.Enumeration
	if ec.CaseBudget <= 0 || ec.TotalCases < 0 || ec.TotalCases > ec.CaseBudget {
		return "", fmt.Errorf("verify enumeration: invalid case count %d / budget %d", ec.TotalCases, ec.CaseBudget)
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return "", err
	}
	theorem := functions[cert.Theorem]
	if theorem == nil || !theorem.Theorem {
		return "", fmt.Errorf("verify enumeration: unknown theorem %q", cert.Theorem)
	}
	if len(ec.Domains) != len(theorem.Parameters) {
		return "", fmt.Errorf("verify enumeration: domain count mismatch (cert %d, params %d)", len(ec.Domains), len(theorem.Parameters))
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	recomputed, err := evaluateEnumerationDigest(model, theorem, functions, decls, ec.CaseBudget)
	if err != nil {
		return "", fmt.Errorf("verify enumeration: independent re-evaluation failed: %w", err)
	}
	if recomputed.TotalCases != ec.TotalCases {
		return "", fmt.Errorf("verify enumeration: total_cases mismatch (cert %d, actual %d)", ec.TotalCases, recomputed.TotalCases)
	}
	if !slices.Equal(recomputed.Domains, ec.Domains) {
		return "", fmt.Errorf("verify enumeration: parameter domains mismatch")
	}
	if recomputed.EvaluationDigest != ec.EvaluationDigest {
		return "", fmt.Errorf("verify enumeration: evaluation_digest mismatch")
	}
	return fmt.Sprintf("verified enumeration certificate (all %d cases)", recomputed.TotalCases), nil
}

func verifyCounterexampleCertificate(model *compiler.SemanticModel, cert Certificate) (string, error) {
	ce := cert.Counterexample
	switch ce.Kind {
	case "protocol-trace":
		if ce.Trace == nil || ce.Trace.Actions == nil || len(ce.Bindings) != 0 || ce.Trap || ce.TrapMessage != "" {
			return "", fmt.Errorf("verify counterexample: malformed protocol-trace payload")
		}
		state, err := ReplayProtocolTrace(model, cert.Theorem, *ce.Trace, DefaultCases)
		if err != nil {
			return "", fmt.Errorf("verify counterexample: protocol trace replay failed: %w", err)
		}
		if state != ce.State {
			return "", fmt.Errorf("verify counterexample: violated state mismatch (cert %q, replayed %q)", ce.State, state)
		}
		return fmt.Sprintf("verified counterexample trace (%d steps) at %s", len(ce.Trace.Actions), state), nil

	case "assignment":
		if ce.Trace != nil || ce.State != "" {
			return "", fmt.Errorf("verify counterexample: assignment payload must not carry trace or state")
		}
		if !ce.Trap && ce.TrapMessage != "" {
			return "", fmt.Errorf("verify counterexample: non-trap assignment carries trap_message")
		}
		if ce.Trap && ce.TrapMessage == "" {
			return "", fmt.Errorf("verify counterexample: trap assignment missing trap_message")
		}
		functions, err := proofFunctions(model.Tree.Root)
		if err != nil {
			return "", err
		}
		theorem := functions[cert.Theorem]
		if theorem == nil || !theorem.Theorem {
			return "", fmt.Errorf("verify counterexample: unknown theorem %q", cert.Theorem)
		}
		if len(ce.Bindings) != len(theorem.Parameters) {
			return "", fmt.Errorf("verify counterexample: binding count %d != parameter count %d", len(ce.Bindings), len(theorem.Parameters))
		}
		env, unavailable, err := proofEnvironmentTracked(model)
		if err != nil {
			return "", err
		}
		fn, found := env.Get(cert.Theorem)
		if !found {
			return "", fmt.Errorf("verify counterexample: theorem %s not loaded", cert.Theorem)
		}
		space := newFiniteDomains(model.TypeChecker, env)
		args := make([]object.Object, len(theorem.Parameters))
		for i, param := range theorem.Parameters {
			b := ce.Bindings[i]
			if b.Param != param.Name.Value || b.Type != param.Type.String() {
				return "", fmt.Errorf("verify counterexample: binding %d (%s: %s) does not match parameter (%s: %s)",
					i, b.Param, b.Type, param.Name.Value, param.Type.String())
			}
			typ := model.TypeChecker.ParseTypeExpression(param.Type)
			if typ == nil {
				return "", fmt.Errorf("verify counterexample: parameter %s type does not resolve", param.Name.Value)
			}
			obj, err := parseCounterexampleValue(space, typ, b.Value)
			if err != nil {
				return "", fmt.Errorf("verify counterexample: invalid value for %s: %w", param.Name.Value, err)
			}
			args[i] = obj
		}
		nans := &object.NaNs{}
		outcome := applyTracked(fn, args, nans)
		if nans.Observed() != 0 {
			return "", fmt.Errorf("verify counterexample: evaluation depends on implementation-chosen NaN")
		}
		if ce.Trap {
			errObj, isErr := outcome.(*object.Error)
			if !isErr {
				return "", fmt.Errorf("verify counterexample: expected trap %q, got %T", ce.TrapMessage, outcome)
			}
			if !isGenuineRuntimeTrapError(errObj, unavailable) {
				return "", fmt.Errorf("verify counterexample: error %q is not a genuine runtime trap", errObj.Message)
			}
			if errObj.Message != ce.TrapMessage {
				return "", fmt.Errorf("verify counterexample: trap message mismatch (cert %q, actual %q)", ce.TrapMessage, errObj.Message)
			}
			return fmt.Sprintf("verified counterexample trap (%s)", errObj.Message), nil
		}
		bVal, isBool := outcome.(*object.Boolean)
		if !isBool || bVal.Value {
			return "", fmt.Errorf("verify counterexample: witness did not evaluate to false (got %s)", outcome.Inspect())
		}
		return "verified counterexample assignment", nil

	default:
		return "", fmt.Errorf("verify counterexample: unknown kind %q", ce.Kind)
	}
}

func verifyClosureCertificate(model *compiler.SemanticModel, cert Certificate) (string, error) {
	cc := cert.ReachableClosure
	if cc.CaseBudget <= 0 || cc.StateCount != len(cc.Tree)+1 {
		return "", fmt.Errorf("verify reachable-closure: state_count %d != len(tree)+1 (%d) or invalid budget %d",
			cc.StateCount, len(cc.Tree)+1, cc.CaseBudget)
	}
	if cc.LivenessIndex == 0 {
		decl := invariantCandidates(model.Tree)[cert.Theorem]
		if decl == nil || decl.Name == nil || decl.Name.Value != cc.Protocol {
			return "", fmt.Errorf("verify reachable-closure: %q is not an invariant of protocol %q", cert.Theorem, cc.Protocol)
		}
		if err := checkClosure(model, decl, cert.Theorem, cc.Tree, cc.CaseBudget); err != nil {
			return "", fmt.Errorf("verify reachable-closure: %w", err)
		}
		return fmt.Sprintf("verified reachable-closure certificate (%d reachable states)", cc.StateCount), nil
	}

	// Verify liveness over replayed discovery tree without BFS search.
	var targetDecl *ast.ProtocolDeclaration
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl != nil && decl.Name != nil && decl.Name.Value == cc.Protocol {
			targetDecl = decl
			break
		}
	}
	if targetDecl == nil {
		return "", fmt.Errorf("verify reachable-closure: unknown protocol %q", cc.Protocol)
	}
	prefix := compiler.ProtocolPrefix(targetDecl.Name.Value)
	wantName := fmt.Sprintf("%s_live%d", prefix, cc.LivenessIndex)
	if cert.Theorem != wantName || cc.LivenessIndex < 1 || cc.LivenessIndex > len(targetDecl.Liveness) {
		return "", fmt.Errorf("verify reachable-closure: liveness property %q does not match index %d", cert.Theorem, cc.LivenessIndex)
	}
	if err := checkLivenessClosure(model, targetDecl, cc.LivenessIndex-1, cc.Tree, cc.CaseBudget); err != nil {
		return "", fmt.Errorf("verify reachable-closure: %w", err)
	}
	return fmt.Sprintf("verified liveness reachable-closure certificate (%d reachable states)", cc.StateCount), nil
}

// checkLivenessClosure replays a discovery tree, confirms successor closure of
// the state set, reconstructs exact transition edges, and verifies absence of
// any fair trap avoiding the liveness target.
func checkLivenessClosure(model *compiler.SemanticModel, decl *ast.ProtocolDeclaration, entryIdx int, tree []Discovery, cases int) error {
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
	stepVariants := make([]string, len(steps))
	for i, step := range steps {
		if adt, isADT := step.(*object.ADTValue); isADT {
			stepVariants[i] = adt.Variant
		}
	}
	key := func(st liveState) string {
		var names []string
		buf := encodeCanonicalKey(nil, st.state, &names)
		if st.data != nil {
			buf = append(buf, '|')
			buf = encodeCanonicalKey(buf, st.data, &names)
		}
		return string(buf)
	}
	graph := &liveGraph{
		states: []liveState{p.initial},
		edges:  [][]liveEdge{nil},
		index:  map[string]int{key(p.initial): 0},
		nans:   &p.nans,
	}
	for _, edge := range tree {
		if edge.Parent < 0 || edge.Parent >= len(graph.states) {
			return fmt.Errorf("invalid parent %d", edge.Parent)
		}
		if edge.Action < 0 || edge.Action >= len(steps) {
			return fmt.Errorf("invalid discovery action %d", edge.Action)
		}
		dst, legal, err := p.successor(graph.states[edge.Parent], steps[edge.Action])
		if err != nil {
			return err
		}
		k := key(dst)
		if !legal {
			return fmt.Errorf("illegal discovery edge")
		}
		if _, exists := graph.index[k]; exists {
			return fmt.Errorf("duplicate discovery state")
		}
		graph.index[k] = len(graph.states)
		graph.states = append(graph.states, dst)
		graph.edges = append(graph.edges, nil)
	}
	for at, st := range graph.states {
		for si, step := range steps {
			dst, legal, err := p.successor(st, step)
			if err != nil {
				return err
			}
			if !legal {
				continue
			}
			to, ok := graph.index[key(dst)]
			if !ok {
				return fmt.Errorf("missing successor of %s", st.describe())
			}
			graph.edges[at] = append(graph.edges[at], liveEdge{
				step:    stepVariants[si],
				to:      to,
				changes: to != at,
			})
		}
	}
	return checkLivenessOnGraph(env, decl, graph, entryIdx)
}

func verifyInductionCertificate(model *compiler.SemanticModel, cert Certificate, opts VerifyOptions) (string, error) {
	ic := cert.Induction
	decl := invariantCandidates(model.Tree)[cert.Theorem]
	if decl == nil || decl.Name == nil || decl.Name.Value != ic.Protocol {
		return "", fmt.Errorf("verify induction: %q is not an invariant of protocol %q", cert.Theorem, ic.Protocol)
	}

	hasChildCerts := ic.BaseCert != nil || ic.StepCert != nil
	hasClauses := len(ic.Obligations) > 0
	if hasChildCerts == hasClauses {
		return "", fmt.Errorf("verify induction: must carry either (base_cert, step_cert) or obligations")
	}

	if hasChildCerts {
		if ic.BaseCert == nil || ic.StepCert == nil || len(ic.Predicates) != 0 || ic.EvidenceVersion != 0 {
			return "", fmt.Errorf("verify induction: malformed base/step child certificates")
		}
		wantBase := cert.Theorem + BaseSuffix
		wantStep := cert.Theorem + StepSuffix
		functions, err := proofFunctions(model.Tree.Root)
		if err != nil {
			return "", fmt.Errorf("verify induction: %w", err)
		}
		baseFn := functions[wantBase]
		stepFn := functions[wantStep]
		if baseFn == nil || stepFn == nil || !baseFn.Theorem || !stepFn.Theorem ||
			baseFn.ProtocolProof == nil || baseFn.ProtocolProof.Invariant != cert.Theorem ||
			stepFn.ProtocolProof == nil || stepFn.ProtocolProof.Invariant != cert.Theorem {
			return "", fmt.Errorf("verify induction: base/step obligations for %q were not generated by ProtocolObligations", cert.Theorem)
		}
		if ic.BaseCert.Theorem != wantBase {
			return "", fmt.Errorf("verify induction: base_cert theorem %q, want %q", ic.BaseCert.Theorem, wantBase)
		}
		if ic.StepCert.Theorem != wantStep {
			return "", fmt.Errorf("verify induction: step_cert theorem %q, want %q", ic.StepCert.Theorem, wantStep)
		}
		if ic.BaseCert.Class == EvidenceInduction || ic.StepCert.Class == EvidenceInduction ||
			ic.BaseCert.Class == EvidenceCounterexample || ic.StepCert.Class == EvidenceCounterexample {
			return "", fmt.Errorf("verify induction: invalid child certificate class")
		}
		baseRes, err := VerifyCertificate(model, *ic.BaseCert, opts)
		if err != nil {
			return "", fmt.Errorf("verify induction base: %w", err)
		}
		if baseRes.Status != Decided {
			return "", fmt.Errorf("verify induction base did not decide (%s)", baseRes.Status)
		}
		stepRes, err := VerifyCertificate(model, *ic.StepCert, opts)
		if err != nil {
			return "", fmt.Errorf("verify induction step: %w", err)
		}
		if stepRes.Status != Decided {
			return "", fmt.Errorf("verify induction step did not decide (%s)", stepRes.Status)
		}
		return fmt.Sprintf("verified induction certificate (base %s, step %s)", ic.BaseCert.Class, ic.StepCert.Class), nil
	}

	// Mode B: strengthened clause-evidence induction unified with prove/evidence.go.
	if model.Tree.Source.Text == "" {
		return "", fmt.Errorf("verify induction: clause-evidence induction requires self-contained source text")
	}
	ver := ic.EvidenceVersion
	if ver < 1 || ver > currentEvidenceVersion {
		return "", fmt.Errorf("verify induction: invalid evidence_version %d", ver)
	}
	source := model.Tree.Source
	formulas, err := inductionFormulas(source, cert.Theorem, ic.Predicates, ver)
	if err != nil {
		return "", fmt.Errorf("verify induction: %w", err)
	}
	if len(formulas) != len(ic.Obligations) {
		return "", fmt.Errorf("verify induction: obligation count %d != %d", len(ic.Obligations), len(formulas))
	}
	oakCheck := opts.OakLRATCheck
	if oakCheck == nil {
		// Default to internal/lrat Go kernel check when no external Oak checker is supplied.
		oakCheck = func(formula, proof string) error {
			_, err := CheckLRAT(formula, proof)
			return err
		}
	}
	for i, f := range formulas {
		status, err := checkClause(f, ic.Obligations[i], oakCheck)
		if err != nil {
			return "", fmt.Errorf("verify induction obligation %s: %w", f.name, err)
		}
		if status != Decided {
			return "", fmt.Errorf("verify induction obligation %s did not decide (%s)", f.name, status)
		}
	}
	return fmt.Sprintf("verified strengthened induction certificate (%d obligations)", len(formulas)), nil
}

func verifyDiagramCertificate(model *compiler.SemanticModel, cert Certificate) (string, error) {
	cnf, reason, err := CNFFor(model, cert.Theorem)
	if err != nil {
		return "", fmt.Errorf("verify diagram: %w", err)
	}
	if reason != "" {
		return "", fmt.Errorf("verify diagram: %s", reason)
	}
	if cnf.Settled != nil || cnf.Text == "" {
		return "", fmt.Errorf("verify diagram: obligation has no CNF clauses")
	}
	if err := checkERLRAT(cnf.Text, cert.Diagram); err != nil {
		return "", fmt.Errorf("verify diagram: %w", err)
	}
	return fmt.Sprintf("verified diagram ER-LRAT certificate (%d BDD nodes, %d RUP steps)",
		cert.Diagram.BDDNodes, cert.Diagram.RUPSteps), nil
}
