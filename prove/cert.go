package prove

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

// EvidenceClass identifies the closed proof-evidence category behind a Result
// (docs/notes/v1-roadmap-2026-12/prover.md, Gate G14 / B10).
type EvidenceClass string

const (
	EvidenceEnumeration      EvidenceClass = "enumeration"
	EvidenceWordNormalForm   EvidenceClass = "word-normal-form"
	EvidenceDiagram          EvidenceClass = "diagram"
	EvidenceLRATCertificate  EvidenceClass = "lrat-certificate"
	EvidenceInduction        EvidenceClass = "induction"
	EvidenceReachableClosure EvidenceClass = "reachable-closure"
	EvidenceCounterexample   EvidenceClass = "counterexample"
	EvidenceLean             EvidenceClass = "lean"
	EvidenceNone             EvidenceClass = "none"
)

// AllEvidenceClasses returns the closed set of evidence classes in canonical order.
func AllEvidenceClasses() []EvidenceClass {
	return []EvidenceClass{
		EvidenceEnumeration,
		EvidenceWordNormalForm,
		EvidenceDiagram,
		EvidenceLRATCertificate,
		EvidenceInduction,
		EvidenceReachableClosure,
		EvidenceCounterexample,
		EvidenceLean,
		EvidenceNone,
	}
}

// ValidEvidenceClass reports whether c belongs to the closed EvidenceClass set.
func ValidEvidenceClass(c EvidenceClass) bool {
	switch c {
	case EvidenceEnumeration,
		EvidenceWordNormalForm,
		EvidenceDiagram,
		EvidenceLRATCertificate,
		EvidenceInduction,
		EvidenceReachableClosure,
		EvidenceCounterexample,
		EvidenceLean,
		EvidenceNone:
		return true
	default:
		return false
	}
}

// ClassifyEvidence returns the exact closed EvidenceClass for r.
// If r already carries a valid explicit non-none class compatible with its
// status (and no higher-precedence LRAT upgrade occurred), that class is kept.
func ClassifyEvidence(r Result) EvidenceClass {
	switch r.Status {
	case Open, Pending, "":
		return EvidenceNone
	case Proved:
		return EvidenceLean
	case Refuted:
		return EvidenceCounterexample
	case Decided:
		// If the certificate rung upgraded the verdict with a checked LRAT proof,
		// prefer lrat-certificate over the prior uncertified rung.
		if strings.Contains(r.Detail, "LRAT certificate") {
			return EvidenceLRATCertificate
		}
		if ValidEvidenceClass(r.EvidenceClass) && r.EvidenceClass != EvidenceNone &&
			r.EvidenceClass != EvidenceCounterexample && r.EvidenceClass != EvidenceLean {
			return r.EvidenceClass
		}
		d := r.Detail
		switch {
		case strings.Contains(d, "word-level"):
			return EvidenceWordNormalForm
		case strings.Contains(d, "reachable states") || strings.Contains(d, "closure of"):
			return EvidenceReachableClosure
		case strings.Contains(d, "invariant: base ") || strings.Contains(d, "checked induction proof"):
			return EvidenceInduction
		case r.Order != "" || r.Nodes > 0 || strings.Contains(d, "BDD nodes") || strings.Contains(d, "control skeleton"):
			return EvidenceDiagram
		case strings.Contains(d, "checked scalar proof"):
			return EvidenceLRATCertificate
		case r.Exhaustive != "" || (strings.HasPrefix(d, "all ") && strings.Contains(d, " cases")) ||
			strings.Contains(d, "enumerated in Oak") || strings.Contains(d, "pairwise exclusive") ||
			strings.Contains(d, "folds to a constant") || strings.Contains(d, "obligation is constant"):
			return EvidenceEnumeration
		case strings.Contains(d, "at the bit level"):
			return EvidenceDiagram
		default:
			return EvidenceNone
		}
	default:
		return EvidenceNone
	}
}

// PopulateEvidenceClasses fills EvidenceClass on every Result in place.
func PopulateEvidenceClasses(results []Result) {
	for i := range results {
		results[i].EvidenceClass = ClassifyEvidence(results[i])
	}
}

// CertSchemaVersion is the JSON schema version for standalone certificates.
const CertSchemaVersion = 1

// Default limits for standalone certificate generation and verification.
const (
	DefaultDiagramCertNodes = 50_000
	DefaultDiagramCertSteps = 500_000
	DefaultDPLLLRATSteps    = 100_000
)

// Certificate is a self-contained, source-bound, independently verifiable proof
// artifact for one Oak theorem or protocol property.
type Certificate struct {
	SchemaVersion    int           `json:"schema_version"`
	Theorem          string        `json:"theorem"`
	Class            EvidenceClass `json:"class"`
	Verdict          Status        `json:"verdict"`
	SourceSHA256     string        `json:"source_sha256"`
	TheoremASTSHA256 string        `json:"theorem_ast_sha256"`
	PayloadSHA256    string        `json:"payload_sha256"`

	LRAT             *LRATCertificate      `json:"lrat,omitempty"`
	Enumeration      *EnumCertificate      `json:"enumeration,omitempty"`
	WordNormalForm   *WordNFCertificate    `json:"word_normal_form,omitempty"`
	Counterexample   *CounterexampleCert   `json:"counterexample,omitempty"`
	Induction        *InductionCertificate `json:"induction,omitempty"`
	ReachableClosure *ClosureCertificate   `json:"reachable_closure,omitempty"`
	Diagram          *DiagramCertificate   `json:"diagram,omitempty"`
}

// LRATCertificate binds a theorem's Tseitin CNF obligation to a RUP-only LRAT
// proof checked by internal/lrat (and optionally prove/solver/lrat.oak).
type LRATCertificate struct {
	FormulaSHA256 string `json:"formula_sha256"`
	Variables     int    `json:"variables"`
	Clauses       int    `json:"clauses"`
	LRAT          string `json:"lrat"`
	Additions     int    `json:"additions"`
	Deletions     int    `json:"deletions"`
}

// EnumParamDomain records the declared type and finite cardinality of one
// theorem parameter.
type EnumParamDomain struct {
	Name string `json:"name"`
	Type string `json:"type"`
	Size int64  `json:"size"`
}

// EnumCertificate records exact parameter domains, case count, and a digest of
// the exhaustive evaluation stream verified independently over every input.
type EnumCertificate struct {
	Domains          []EnumParamDomain `json:"domains"`
	TotalCases       int               `json:"total_cases"`
	CaseBudget       int               `json:"case_budget"`
	EvaluationDigest string            `json:"evaluation_digest"`
}

// WordPolyTerm is one nonzero term coeff * monomial modulo 2^w.
// The empty monomial "" denotes the constant term.
type WordPolyTerm struct {
	Monomial string `json:"monomial"`
	CoeffHex string `json:"coeff_hex"`
}

// WordRewriteStep records one algebraic normalization witness step.
type WordRewriteStep struct {
	Rule string `json:"rule"`
	From string `json:"from"`
	To   string `json:"to"`
}

// WordNFClaim records one normalized equality obligation modulo 2^Width.
type WordNFClaim struct {
	Width          int               `json:"width"`
	ModulusBits    int               `json:"modulus_bits"`
	LeftExpr       string            `json:"left_expr"`
	RightExpr      string            `json:"right_expr"`
	Hypotheses     []string          `json:"hypotheses,omitempty"`
	NormalForm     []WordPolyTerm    `json:"normal_form"`
	DifferenceZero bool              `json:"difference_zero"`
	Steps          []WordRewriteStep `json:"steps"`
}

// WordNFCertificate witnesses that every claim conjunct of a trap-free theorem
// reduces to identical canonical polynomials modulo 2^w.
type WordNFCertificate struct {
	Claims          []WordNFClaim `json:"claims"`
	TrapFreeChecked bool          `json:"trap_free_checked"`
}

// CounterexampleBinding pairs a parameter name and checked type with its
// concrete refuting value.
type CounterexampleBinding struct {
	Param string `json:"param"`
	Type  string `json:"type"`
	Value string `json:"value"`
}

// CounterexampleCert witnesses a refutation by concrete parameter assignment
// or protocol action-rank trace.
type CounterexampleCert struct {
	Kind        string                  `json:"kind"` // "assignment" or "protocol-trace"
	Bindings    []CounterexampleBinding `json:"bindings,omitempty"`
	Trace       *ProtocolTrace          `json:"trace,omitempty"`
	Trap        bool                    `json:"trap"`
	TrapMessage string                  `json:"trap_message,omitempty"`
	State       string                  `json:"state,omitempty"`
}

// InductionCertificate witnesses a protocol invariant via independently
// certified base and step obligations (or strengthened clause obligations
// unified with prove/evidence.go).
type InductionCertificate struct {
	Protocol        string           `json:"protocol"`
	Predicates      []string         `json:"predicates,omitempty"`
	EvidenceVersion int              `json:"evidence_version,omitempty"`
	Obligations     []ClauseEvidence `json:"obligations,omitempty"`
	BaseCert        *Certificate     `json:"base_cert,omitempty"`
	StepCert        *Certificate     `json:"step_cert,omitempty"`
}

// ClosureCertificate witnesses a protocol invariant or liveness property over
// the complete reachable state set via a BFS discovery tree replayed without
// graph search.
type ClosureCertificate struct {
	Protocol      string      `json:"protocol"`
	StateCount    int         `json:"state_count"`
	CaseBudget    int         `json:"case_budget"`
	Tree          []Discovery `json:"tree"`
	LivenessIndex int         `json:"liveness_index,omitempty"`
}

// ERStep is one step in an Extended-Resolution LRAT proof (Bryant-Heule).
// Kind is "define" (fresh extension variable u <-> ITE(cond, high, low)) or
// "rup" (reverse unit propagation clause justified by Hints).
type ERStep struct {
	Kind          string `json:"kind"`
	FirstClauseID int    `json:"first_clause_id"`
	Var           int    `json:"var,omitempty"`
	Cond          int    `json:"cond,omitempty"`
	High          string `json:"high,omitempty"`
	Low           string `json:"low,omitempty"`
	Lits          []int  `json:"lits,omitempty"`
	Hints         []int  `json:"hints,omitempty"`
}

// DiagramCertificate binds a bit-level ROBDD decision to the theorem's exact
// CNF formula via a Bryant-Heule extended-resolution proof deriving the empty
// clause.
type DiagramCertificate struct {
	FormulaSHA256 string   `json:"formula_sha256"`
	Order         string   `json:"order"`
	Variables     int      `json:"variables"`
	Clauses       int      `json:"clauses"`
	BDDNodes      int      `json:"bdd_nodes"`
	DefineSteps   int      `json:"define_steps"`
	RUPSteps      int      `json:"rup_steps"`
	Steps         []ERStep `json:"steps"`
}

// CertificateOptions configures certificate emission.
type CertificateOptions struct {
	Cases        int
	NodeBudget   int
	StepBudget   int
	Solver       EvidenceSolver
	OakLRATCheck EvidenceLRATChecker
}

// VerifyOptions configures independent certificate verification.
type VerifyOptions struct {
	OakLRATCheck EvidenceLRATChecker
}

// SourceDigest returns the SHA-256 digest binding a certificate to the checked
// model's source text (single file) or canonical checked AST (multi-file package).
func SourceDigest(model *compiler.SemanticModel) string {
	if model == nil || model.Tree == nil {
		return ""
	}
	if model.Tree.Source.Text != "" {
		return digest(model.Tree.Source.Text)
	}
	if model.Tree.Root != nil {
		return digest(model.Tree.Root.String())
	}
	return ""
}

// TheoremASTDigest computes a deterministic SHA-256 digest of the target
// theorem (or protocol property) together with all transitively referenced
// declarations (functions, ADTs/records, constants, protocols) in model.
func TheoremASTDigest(model *compiler.SemanticModel, name string) (string, error) {
	if model == nil || model.Tree == nil || model.Tree.Root == nil {
		return "", fmt.Errorf("certificate: no checked program")
	}
	if name == "" {
		return "", fmt.Errorf("certificate: empty theorem name")
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return "", err
	}
	adts := map[string]*ast.ADTType{}
	globals := map[string]*ast.VariableDeclaration{}
	for _, stmt := range model.Tree.Root.Statements {
		switch s := stmt.(type) {
		case *ast.ADTType:
			if s.Name != nil {
				adts[s.Name.Value] = s
			}
		case *ast.VariableDeclaration:
			if s.Name != nil {
				globals[s.Name.Value] = s
			}
		}
	}
	protocols := map[string]*ast.ProtocolDeclaration{}
	livenessProto := map[string]*ast.ProtocolDeclaration{}
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl == nil || decl.Name == nil {
			continue
		}
		protocols[decl.Name.Value] = decl
		prefix := compiler.ProtocolPrefix(decl.Name.Value)
		for k := range decl.Liveness {
			livenessProto[fmt.Sprintf("%s_live%d", prefix, k+1)] = decl
		}
	}

	rootFn := functions[name]
	protoDecl := livenessProto[name]
	if rootFn == nil && protoDecl == nil {
		return "", fmt.Errorf("certificate: unknown theorem or property %q", name)
	}
	if cand := invariantCandidates(model.Tree)[name]; cand != nil {
		protoDecl = cand
	}

	seenFn := map[string]bool{}
	seenADT := map[string]bool{}
	seenGlobal := map[string]bool{}
	seenProto := map[string]bool{}
	var queue []ast.Node

	enqueueFn := func(fnName string) {
		if seenFn[fnName] {
			return
		}
		if fn := functions[fnName]; fn != nil {
			seenFn[fnName] = true
			queue = append(queue, fn)
		}
	}
	enqueueADT := func(adtName string) {
		if seenADT[adtName] {
			return
		}
		if a := adts[adtName]; a != nil {
			seenADT[adtName] = true
			queue = append(queue, a)
		}
	}
	enqueueGlobal := func(gName string) {
		if seenGlobal[gName] {
			return
		}
		if g := globals[gName]; g != nil {
			seenGlobal[gName] = true
			queue = append(queue, g)
		}
	}
	enqueueProto := func(p *ast.ProtocolDeclaration) {
		if p == nil || p.Name == nil || seenProto[p.Name.Value] {
			return
		}
		seenProto[p.Name.Value] = true
		queue = append(queue, p)
		prefix := compiler.ProtocolPrefix(p.Name.Value)
		enqueueFn(prefix + "_initial")
		enqueueFn(prefix + "_initial_data")
		enqueueFn(prefix + "_legal")
		enqueueFn(prefix + "_next")
		enqueueADT(p.Name.Value + "State")
		enqueueADT(p.Name.Value + "Data")
		enqueueADT(p.Name.Value + "Step")
		for k := range p.Liveness {
			enqueueFn(compiler.ProtocolLivenessName(p.Name.Value, k+1, "from"))
			enqueueFn(compiler.ProtocolLivenessName(p.Name.Value, k+1, "to"))
		}
	}

	if rootFn != nil {
		enqueueFn(name)
		// Include generated base/step obligations for protocol invariant candidates.
		enqueueFn(name + BaseSuffix)
		enqueueFn(name + StepSuffix)
	}
	if protoDecl != nil {
		enqueueProto(protoDecl)
	}

	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		walkAST(cur, func(n ast.Node) {
			if id, ok := n.(*ast.Identifier); ok && id.Value != "" {
				enqueueFn(id.Value)
				enqueueADT(id.Value)
				enqueueGlobal(id.Value)
				if p := protocols[id.Value]; p != nil {
					enqueueProto(p)
				}
			}
		})
	}

	var b strings.Builder
	fmt.Fprintf(&b, "theorem:%s\n", name)
	fnNames := sortedKeys(seenFn)
	for _, fnName := range fnNames {
		fmt.Fprintf(&b, "fn:%s=%s\n", fnName, functions[fnName].String())
	}
	adtNames := sortedKeys(seenADT)
	for _, adtName := range adtNames {
		fmt.Fprintf(&b, "adt:%s=%s\n", adtName, adts[adtName].String())
	}
	globalNames := sortedKeys(seenGlobal)
	for _, gName := range globalNames {
		fmt.Fprintf(&b, "global:%s=%s\n", gName, globals[gName].String())
	}
	protoNames := sortedKeys(seenProto)
	for _, pName := range protoNames {
		fmt.Fprintf(&b, "proto:%s=%s\n", pName, protocols[pName].String())
	}
	return digest(b.String()), nil
}

func sortedKeys(m map[string]bool) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

// computePayloadDigest computes the canonical SHA-256 integrity digest of c
// with PayloadSHA256 cleared.
func computePayloadDigest(c Certificate) (string, error) {
	c.PayloadSHA256 = ""
	raw, err := json.Marshal(c)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(raw)
	return fmt.Sprintf("%x", sum), nil
}

// Seal populates c.PayloadSHA256 from the canonical JSON payload.
func (c *Certificate) Seal() error {
	if c == nil {
		return fmt.Errorf("certificate: nil certificate")
	}
	d, err := computePayloadDigest(*c)
	if err != nil {
		return err
	}
	c.PayloadSHA256 = d
	return nil
}

// MarshalCertificate serializes c as compact canonical JSON (no insignificant
// whitespace) after verifying its PayloadSHA256 is present.
func MarshalCertificate(c Certificate) ([]byte, error) {
	if c.PayloadSHA256 == "" {
		if err := c.Seal(); err != nil {
			return nil, err
		}
	}
	return json.Marshal(c)
}

// DecodeCertificate strictly decodes a JSON certificate, rejecting malformed
// syntax, unknown fields, duplicate object keys at any nesting level, and
// trailing tokens.
func DecodeCertificate(raw []byte) (Certificate, error) {
	if len(raw) == 0 {
		return Certificate{}, fmt.Errorf("certificate: empty JSON input")
	}
	if err := validateStrictJSON(raw); err != nil {
		return Certificate{}, fmt.Errorf("certificate: invalid JSON: %w", err)
	}
	var c Certificate
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&c); err != nil {
		return Certificate{}, fmt.Errorf("certificate: decode failed: %w", err)
	}
	if err := dec.Decode(new(any)); err != io.EOF {
		return Certificate{}, fmt.Errorf("certificate: trailing data after JSON object")
	}
	return c, nil
}

// validateStrictJSON checks well-formed JSON, rejects duplicate keys in any
// object, and rejects trailing tokens.
func validateStrictJSON(raw []byte) error {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	if err := validateJSONValue(dec); err != nil {
		return err
	}
	if _, err := dec.Token(); err != io.EOF {
		return fmt.Errorf("trailing token")
	}
	return nil
}

func validateJSONValue(dec *json.Decoder) error {
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		seen := map[string]bool{}
		for dec.More() {
			kTok, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := kTok.(string)
			if !ok {
				return fmt.Errorf("non-string object key")
			}
			if seen[key] {
				return fmt.Errorf("duplicate object key %q", key)
			}
			seen[key] = true
			if err := validateJSONValue(dec); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim('}') {
			return fmt.Errorf("expected closing brace")
		}
	case '[':
		for dec.More() {
			if err := validateJSONValue(dec); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim(']') {
			return fmt.Errorf("expected closing bracket")
		}
	default:
		return fmt.Errorf("unexpected delimiter %q", delim)
	}
	return nil
}

func newBaseCertificate(model *compiler.SemanticModel, name string, class EvidenceClass, verdict Status) (Certificate, error) {
	astDigest, err := TheoremASTDigest(model, name)
	if err != nil {
		return Certificate{}, err
	}
	return Certificate{
		SchemaVersion:    CertSchemaVersion,
		Theorem:          name,
		Class:            class,
		Verdict:          verdict,
		SourceSHA256:     SourceDigest(model),
		TheoremASTSHA256: astDigest,
	}, nil
}

// EmitCertificateForResult emits a standalone replayable Certificate for a
// settled Result against model. It fails closed on open, Lean-only, or
// uncertifiable rows.
func EmitCertificateForResult(model *compiler.SemanticModel, r Result, opts CertificateOptions) (Certificate, error) {
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return Certificate{}, fmt.Errorf("certificate: no checked program")
	}
	if r.Status != Decided && r.Status != Refuted {
		return Certificate{}, fmt.Errorf("certificate: %s has status %q (only decided or refuted rows are natively certifiable)", r.Name, r.Status)
	}
	if opts.Cases <= 0 {
		opts.Cases = DefaultCases
	}
	class := ClassifyEvidence(r)
	switch class {
	case EvidenceLRATCertificate:
		return EmitLRATCertificate(model, r.Name, opts)
	case EvidenceEnumeration:
		cert, err := EmitEnumerationCertificate(model, r.Name, opts.Cases)
		if err == nil {
			return cert, nil
		}
		// Constant-folded bit-level obligations with large domains fall back
		// to word-normal-form or diagram certificates if applicable.
		if wf, werr := EmitWordNFCertificate(model, r.Name); werr == nil {
			return wf, nil
		}
		if dg, derr := EmitDiagramCertificate(model, r.Name, r.Order, opts); derr == nil {
			return dg, nil
		}
		return Certificate{}, err
	case EvidenceWordNormalForm:
		cert, err := EmitWordNFCertificate(model, r.Name)
		if err == nil {
			return cert, nil
		}
		// Some word-level decisions (e.g. guarded unsigned division bounds or
		// unrolled loops) can still be independently certified via ER-LRAT
		// diagrams or exhaustive enumeration.
		if dg, derr := EmitDiagramCertificate(model, r.Name, r.Order, opts); derr == nil {
			return dg, nil
		}
		if en, eerr := EmitEnumerationCertificate(model, r.Name, opts.Cases); eerr == nil {
			return en, nil
		}
		return Certificate{}, fmt.Errorf("word-normal-form certification failed for %s: %w", r.Name, err)
	case EvidenceDiagram:
		cert, err := EmitDiagramCertificate(model, r.Name, r.Order, opts)
		if err == nil {
			return cert, nil
		}
		// Constant-folded obligations may already be proved algebraically or by
		// exhaustive enumeration.
		if wf, werr := EmitWordNFCertificate(model, r.Name); werr == nil {
			return wf, nil
		}
		if en, eerr := EmitEnumerationCertificate(model, r.Name, opts.Cases); eerr == nil {
			return en, nil
		}
		return Certificate{}, fmt.Errorf("diagram certification failed for %s: %w", r.Name, err)
	case EvidenceInduction:
		return EmitInductionCertificate(model, r.Name, opts)
	case EvidenceReachableClosure:
		return EmitClosureCertificate(model, r.Name, opts.Cases)
	case EvidenceCounterexample:
		return EmitCounterexampleCertificate(model, r, opts)
	case EvidenceLean:
		return Certificate{}, fmt.Errorf("certificate: %s rests on external Lean evidence, not a native certificate", r.Name)
	default:
		return Certificate{}, fmt.Errorf("certificate: %s has no certifiable evidence class (%q)", r.Name, class)
	}
}

// EmitLRATCertificate emits an LRAT certificate for a bit-level theorem.
func EmitLRATCertificate(model *compiler.SemanticModel, name string, opts CertificateOptions) (Certificate, error) {
	cnf, reason, err := CNFFor(model, name)
	if err != nil {
		return Certificate{}, err
	}
	if reason != "" {
		return Certificate{}, fmt.Errorf("lrat-certificate: %s: %s", name, reason)
	}
	if cnf.Settled != nil || cnf.Text == "" {
		return Certificate{}, fmt.Errorf("lrat-certificate: %s folded to a constant without clauses", name)
	}
	var proofText string
	if opts.Solver != nil {
		outcome, err := opts.Solver(cnf)
		if err != nil {
			return Certificate{}, fmt.Errorf("lrat-certificate: solver failed for %s: %w", name, err)
		}
		if !outcome.Unsatisfiable || outcome.Satisfiable {
			return Certificate{}, fmt.Errorf("lrat-certificate: solver did not establish UNSAT for %s", name)
		}
		proofText = outcome.Certificate
	} else {
		budget := opts.StepBudget
		if budget <= 0 {
			budget = DefaultDPLLLRATSteps
		}
		proofText, err = proveCNFLRAT(cnf.Text, budget)
		if err != nil {
			return Certificate{}, fmt.Errorf("lrat-certificate: %s: %w", name, err)
		}
	}
	checked, err := CheckLRAT(cnf.Text, proofText)
	if err != nil {
		return Certificate{}, fmt.Errorf("lrat-certificate: internal/lrat rejected proof for %s: %w", name, err)
	}
	if opts.OakLRATCheck != nil {
		if err := opts.OakLRATCheck(cnf.Text, proofText); err != nil {
			return Certificate{}, fmt.Errorf("lrat-certificate: Oak LRAT checker rejected proof for %s: %w", name, err)
		}
	}
	cert, err := newBaseCertificate(model, name, EvidenceLRATCertificate, Decided)
	if err != nil {
		return Certificate{}, err
	}
	cert.LRAT = &LRATCertificate{
		FormulaSHA256: digest(cnf.Text),
		Variables:     cnf.Variables,
		Clauses:       cnf.Clauses,
		LRAT:          proofText,
		Additions:     checked.Additions,
		Deletions:     checked.Deletions,
	}
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

// EmitEnumerationCertificate emits an exhaustive finite-domain certificate for
// theorem name.
func EmitEnumerationCertificate(model *compiler.SemanticModel, name string, cases int) (Certificate, error) {
	if cases <= 0 {
		cases = DefaultCases
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return Certificate{}, err
	}
	theorem := functions[name]
	if theorem == nil || !theorem.Theorem {
		return Certificate{}, fmt.Errorf("enumeration: unknown theorem %q", name)
	}
	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	enumCert, err := evaluateEnumerationDigest(model, theorem, functions, decls, cases)
	if err != nil {
		return Certificate{}, err
	}
	cert, err := newBaseCertificate(model, name, EvidenceEnumeration, Decided)
	if err != nil {
		return Certificate{}, err
	}
	cert.Enumeration = &enumCert
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

// evaluateEnumerationDigest independently derives all parameter domains for
// theorem, exhaustively evaluates every tuple in the Cartesian product under
// NaN-tracking and lowered-NaN checks, and hashes the ordered stream of verified
// `true` outcomes.
func evaluateEnumerationDigest(model *compiler.SemanticModel, theorem *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, decls asm.Declarations, cases int) (EnumCertificate, error) {
	env, err := proofEnvironment(model)
	if err != nil {
		return EnumCertificate{}, err
	}
	space := newFiniteDomains(model.TypeChecker, env)
	fn, found := env.Get(theorem.Name.Value)
	if !found {
		return EnumCertificate{}, fmt.Errorf("enumeration: theorem %s not loaded", theorem.Name.Value)
	}

	paramDomains := make([]EnumParamDomain, len(theorem.Parameters))
	types := make([]typechecker.Type, len(theorem.Parameters))
	total := 1
	hasZeroFactor := false
	for i, param := range theorem.Parameters {
		typ := model.TypeChecker.ParseTypeExpression(param.Type)
		if typ == nil {
			return EnumCertificate{}, fmt.Errorf("enumeration: parameter %s type does not resolve", param.Name.Value)
		}
		size, reason := space.size(typ)
		if reason != "" {
			return EnumCertificate{}, fmt.Errorf("enumeration: parameter %s: %s", param.Name.Value, reason)
		}
		paramDomains[i] = EnumParamDomain{
			Name: param.Name.Value,
			Type: param.Type.String(),
			Size: size,
		}
		types[i] = typ
		if size == 0 {
			hasZeroFactor = true
			total = 0
		} else if !hasZeroFactor {
			if size > int64(cases/total) {
				return EnumCertificate{}, fmt.Errorf("enumeration: domain exceeds %d cases", cases)
			}
			total *= int(size)
		}
	}

	hasher := sha256.New()
	fmt.Fprintf(hasher, "enum:%s:total=%d\n", theorem.Name.Value, total)
	for _, d := range paramDomains {
		fmt.Fprintf(hasher, "param:%s:%s:%d\n", d.Name, d.Type, d.Size)
	}

	if hasZeroFactor {
		return EnumCertificate{
			Domains:          paramDomains,
			TotalCases:       0,
			CaseBudget:       cases,
			EvaluationDigest: fmt.Sprintf("%x", hasher.Sum(nil)),
		}, nil
	}

	domains := make([]domain, len(theorem.Parameters))
	for i, typ := range types {
		vals, reason := space.values(typ)
		if reason != "" {
			return EnumCertificate{}, fmt.Errorf("enumeration: parameter %s values: %s", theorem.Parameters[i].Name.Value, reason)
		}
		if int64(len(vals)) != paramDomains[i].Size {
			return EnumCertificate{}, fmt.Errorf("enumeration: parameter %s domain size mismatch", theorem.Parameters[i].Name.Value)
		}
		domains[i] = domain{name: theorem.Parameters[i].Name.Value, values: vals}
	}

	nan := nanRungFor(model.TypeChecker, decls, theorem, functions)
	lowered := nan.cases != nil
	if lowered && nan.cases.SomeNaN() && len(domains) > 0 {
		first := make([]object.Object, len(domains))
		for i, d := range domains {
			first[i] = d.values[0]
		}
		if _, scalar := scalarCase(domains, first); !scalar {
			lowered = false
		}
	}
	settle := lowered && nan.cases.SomeNaN()
	globalsLoaded := loadedSomeNaN(fn)
	tracked := !lowered || globalsLoaded || (lowered && nan.cases.SomeNaN())
	var nans *object.NaNs
	if tracked {
		nans = &object.NaNs{}
	}

	args := make([]object.Object, len(domains))
	indices := make([]int, len(domains))
	evaluated := 0
	for {
		for i, d := range domains {
			args[i] = d.values[indices[i]]
		}
		var outcome object.Object
		depends := false
		if tracked {
			before := nans.Observed()
			outcome = applyTracked(fn, args, nans)
			depends = nans.Observed() != before
		} else {
			outcome = evaluator.Apply(fn, args)
		}
		verdict := asm.CaseHolds
		if settle {
			envMap, _ := scalarCase(domains, args)
			verdict = nan.cases.At(envMap)
			truth, isBool := outcome.(*object.Boolean)
			switch {
			case verdict != asm.CaseDepends:
				depends = depends && globalsLoaded
			case tracked && !depends && isBool:
				verdict = asm.CaseFails
				if truth.Value {
					verdict = asm.CaseHolds
				}
			default:
				depends = true
			}
		}
		bVal, isBool := outcome.(*object.Boolean)
		if !isBool {
			if e, isErr := outcome.(*object.Error); isErr {
				return EnumCertificate{}, fmt.Errorf("enumeration: case %d trapped at %s: %s", evaluated, assignment(domains, args), e.Message)
			}
			return EnumCertificate{}, fmt.Errorf("enumeration: case %d did not return Bool", evaluated)
		}
		if depends {
			return EnumCertificate{}, fmt.Errorf("enumeration: case %d depends on an operation's NaN at %s", evaluated, assignment(domains, args))
		}
		if settle && (verdict == asm.CaseTraps || (verdict == asm.CaseHolds) != bVal.Value) {
			return EnumCertificate{}, fmt.Errorf("enumeration: lowered claim disagrees at %s", assignment(domains, args))
		}
		if !bVal.Value {
			return EnumCertificate{}, fmt.Errorf("enumeration: refuted at %s", assignment(domains, args))
		}
		fmt.Fprintf(hasher, "case:%d:%s=true\n", evaluated, assignment(domains, args))
		evaluated++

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
	if evaluated != total {
		return EnumCertificate{}, fmt.Errorf("enumeration: evaluated %d cases, expected %d", evaluated, total)
	}
	return EnumCertificate{
		Domains:          paramDomains,
		TotalCases:       total,
		CaseBudget:       cases,
		EvaluationDigest: fmt.Sprintf("%x", hasher.Sum(nil)),
	}, nil
}

// EmitCounterexampleCertificate emits a concrete counterexample certificate
// (parameter assignment or protocol trace) independently confirmed against model.
func EmitCounterexampleCertificate(model *compiler.SemanticModel, r Result, opts CertificateOptions) (Certificate, error) {
	if opts.Cases <= 0 {
		opts.Cases = DefaultCases
	}
	candidates := invariantCandidates(model.Tree)
	if decl := candidates[r.Name]; decl != nil {
		var trace ProtocolTrace
		if r.Trace != nil {
			trace = ProtocolTrace{Actions: slices.Clone(r.Trace.Actions)}
		} else {
			env, err := proofEnvironment(model)
			if err != nil {
				return Certificate{}, err
			}
			if _, err := replayProtocolTrace(model, env, decl, r.Name, ProtocolTrace{Actions: []int64{}}); err == nil {
				trace = ProtocolTrace{Actions: []int64{}}
			} else {
				graph, _ := exploreProtocol(model.TypeChecker, env, decl, opts.Cases)
				if graph == nil {
					return Certificate{}, fmt.Errorf("counterexample: cannot find protocol trace for %s", r.Name)
				}
				holds, detail := graph.evaluate(env, r.Name)
				if detail != "" {
					return Certificate{}, fmt.Errorf("counterexample: %s", detail)
				}
				at := slices.Index(holds, false)
				if at < 0 {
					return Certificate{}, fmt.Errorf("counterexample: no violating reachable state found for %s", r.Name)
				}
				trace = graph.trace(at)
			}
		}
		state, err := ReplayProtocolTrace(model, r.Name, trace, opts.Cases)
		if err != nil {
			return Certificate{}, fmt.Errorf("counterexample: protocol trace replay failed: %w", err)
		}
		cert, err := newBaseCertificate(model, r.Name, EvidenceCounterexample, Refuted)
		if err != nil {
			return Certificate{}, err
		}
		cert.Counterexample = &CounterexampleCert{
			Kind:  "protocol-trace",
			Trace: &trace,
			State: state,
		}
		if err := cert.Seal(); err != nil {
			return Certificate{}, err
		}
		return cert, nil
	}

	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return Certificate{}, err
	}
	theorem := functions[r.Name]
	if theorem == nil || !theorem.Theorem {
		return Certificate{}, fmt.Errorf("counterexample: unknown theorem %q", r.Name)
	}
	env, unavailable, err := proofEnvironmentTracked(model)
	if err != nil {
		return Certificate{}, err
	}
	fn, found := env.Get(r.Name)
	if !found {
		return Certificate{}, fmt.Errorf("counterexample: theorem %s not loaded", r.Name)
	}
	space := newFiniteDomains(model.TypeChecker, env)

	parsed := ParseCounterexample(r.Detail)
	bindings := make([]CounterexampleBinding, len(theorem.Parameters))
	args := make([]object.Object, len(theorem.Parameters))
	for i, param := range theorem.Parameters {
		typ := model.TypeChecker.ParseTypeExpression(param.Type)
		if typ == nil {
			return Certificate{}, fmt.Errorf("counterexample: parameter %s type does not resolve", param.Name.Value)
		}
		rawVal, ok := parsed[param.Name.Value]
		var obj object.Object
		if ok {
			obj, err = parseCounterexampleValue(space, typ, rawVal)
			if err != nil {
				return Certificate{}, fmt.Errorf("counterexample: parameter %s=%q: %w", param.Name.Value, rawVal, err)
			}
		} else {
			obj, rawVal, err = defaultCounterexampleValue(space, typ)
			if err != nil {
				return Certificate{}, fmt.Errorf("counterexample: missing binding for parameter %s: %w", param.Name.Value, err)
			}
		}
		bindings[i] = CounterexampleBinding{
			Param: param.Name.Value,
			Type:  param.Type.String(),
			Value: rawVal,
		}
		args[i] = obj
	}

	nans := &object.NaNs{}
	outcome := applyTracked(fn, args, nans)
	if nans.Observed() != 0 {
		return Certificate{}, fmt.Errorf("counterexample: evaluation at witness depends on implementation-chosen NaN")
	}
	ce := &CounterexampleCert{
		Kind:     "assignment",
		Bindings: bindings,
	}
	switch v := outcome.(type) {
	case *object.Boolean:
		if v.Value {
			return Certificate{}, fmt.Errorf("counterexample: witness for %s evaluates to true", r.Name)
		}
		ce.Trap = false
	case *object.Error:
		if !isGenuineRuntimeTrapError(v, unavailable) {
			return Certificate{}, fmt.Errorf("counterexample: error %q for %s is not a runtime trap", v.Message, r.Name)
		}
		ce.Trap = true
		ce.TrapMessage = v.Message
	default:
		return Certificate{}, fmt.Errorf("counterexample: witness for %s did not evaluate to Bool or trap", r.Name)
	}

	cert, err := newBaseCertificate(model, r.Name, EvidenceCounterexample, Refuted)
	if err != nil {
		return Certificate{}, err
	}
	cert.Counterexample = ce
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

// EmitClosureCertificate emits a reachable-state discovery-tree closure
// certificate for a protocol invariant or liveness property.
func EmitClosureCertificate(model *compiler.SemanticModel, name string, cases int) (Certificate, error) {
	if cases <= 0 {
		cases = DefaultCases
	}
	env, err := proofEnvironment(model)
	if err != nil {
		return Certificate{}, err
	}
	if decl := invariantCandidates(model.Tree)[name]; decl != nil {
		graph, why := exploreProtocol(model.TypeChecker, env, decl, cases)
		if graph == nil || why != "" {
			return Certificate{}, fmt.Errorf("reachable-closure: %s: %s", name, why)
		}
		holds, detail := graph.evaluate(env, name)
		if detail != "" {
			return Certificate{}, fmt.Errorf("reachable-closure: %s: %s", name, detail)
		}
		if slices.Contains(holds, false) {
			return Certificate{}, fmt.Errorf("reachable-closure: invariant %s fails on a reachable state", name)
		}
		tree := make([]Discovery, 0, len(graph.states)-1)
		for _, st := range graph.states[1:] {
			tree = append(tree, Discovery{Parent: st.parent, Action: st.action})
		}
		cert, err := newBaseCertificate(model, name, EvidenceReachableClosure, Decided)
		if err != nil {
			return Certificate{}, err
		}
		cert.ReachableClosure = &ClosureCertificate{
			Protocol:   decl.Name.Value,
			StateCount: len(graph.states),
			CaseBudget: cases,
			Tree:       tree,
		}
		if err := cert.Seal(); err != nil {
			return Certificate{}, err
		}
		return cert, nil
	}

	// Check protocol liveness entries (`<prefix>_live<k>`).
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl == nil || decl.Name == nil {
			continue
		}
		prefix := compiler.ProtocolPrefix(decl.Name.Value)
		for k := range decl.Liveness {
			rowName := fmt.Sprintf("%s_live%d", prefix, k+1)
			if rowName != name {
				continue
			}
			graph, why := exploreProtocol(model.TypeChecker, env, decl, cases)
			if graph == nil || why != "" {
				return Certificate{}, fmt.Errorf("reachable-closure: %s: %s", name, why)
			}
			if err := checkLivenessOnGraph(env, decl, graph, k); err != nil {
				return Certificate{}, fmt.Errorf("reachable-closure: %s: %w", name, err)
			}
			tree := make([]Discovery, 0, len(graph.states)-1)
			for _, st := range graph.states[1:] {
				tree = append(tree, Discovery{Parent: st.parent, Action: st.action})
			}
			cert, err := newBaseCertificate(model, name, EvidenceReachableClosure, Decided)
			if err != nil {
				return Certificate{}, err
			}
			cert.ReachableClosure = &ClosureCertificate{
				Protocol:      decl.Name.Value,
				StateCount:    len(graph.states),
				CaseBudget:    cases,
				Tree:          tree,
				LivenessIndex: k + 1,
			}
			if err := cert.Seal(); err != nil {
				return Certificate{}, err
			}
			return cert, nil
		}
	}
	return Certificate{}, fmt.Errorf("reachable-closure: %q is not a protocol invariant or liveness property", name)
}

// EmitInductionCertificate emits an induction certificate for a protocol
// invariant by certifying its generated base and step obligations independently.
func EmitInductionCertificate(model *compiler.SemanticModel, name string, opts CertificateOptions) (Certificate, error) {
	decl := invariantCandidates(model.Tree)[name]
	if decl == nil {
		return Certificate{}, fmt.Errorf("induction: %q is not a protocol invariant", name)
	}
	if opts.Cases <= 0 {
		opts.Cases = DefaultCases
	}
	baseName := name + BaseSuffix
	stepName := name + StepSuffix
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return Certificate{}, err
	}
	baseFn := functions[baseName]
	stepFn := functions[stepName]
	if baseFn == nil || stepFn == nil || !baseFn.Theorem || !stepFn.Theorem ||
		baseFn.ProtocolProof == nil || baseFn.ProtocolProof.Invariant != name ||
		stepFn.ProtocolProof == nil || stepFn.ProtocolProof.Invariant != name {
		return Certificate{}, fmt.Errorf("induction: missing generated base/step obligations for %s", name)
	}

	certifyObligation := func(obName string) (Certificate, error) {
		if c, err := EmitEnumerationCertificate(model, obName, opts.Cases); err == nil {
			return c, nil
		}
		if c, err := EmitWordNFCertificate(model, obName); err == nil {
			return c, nil
		}
		if c, err := EmitDiagramCertificate(model, obName, "", opts); err == nil {
			return c, nil
		}
		if c, err := EmitLRATCertificate(model, obName, opts); err == nil {
			return c, nil
		}
		return Certificate{}, fmt.Errorf("induction: could not certify obligation %s", obName)
	}

	baseCert, err := certifyObligation(baseName)
	if err != nil {
		return Certificate{}, err
	}
	stepCert, err := certifyObligation(stepName)
	if err != nil {
		return Certificate{}, err
	}

	cert, err := newBaseCertificate(model, name, EvidenceInduction, Decided)
	if err != nil {
		return Certificate{}, err
	}
	cert.Induction = &InductionCertificate{
		Protocol: decl.Name.Value,
		BaseCert: &baseCert,
		StepCert: &stepCert,
	}
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

// EmitStrengthenedInductionCertificate wraps prove/evidence.go's strengthened
// induction clause obligations in a unified Certificate.
func EmitStrengthenedInductionCertificate(source compiler.SourceText, property string, opts SynthesisOptions, solve EvidenceSolver, oak EvidenceLRATChecker) (Certificate, error) {
	ev, err := ProduceEvidence(source, property, opts, solve)
	if err != nil {
		return Certificate{}, err
	}
	if ev.Kind != "induction" {
		return Certificate{}, fmt.Errorf("induction: ProduceEvidence returned kind %q, want induction", ev.Kind)
	}
	model, err := evidenceModel(source)
	if err != nil {
		return Certificate{}, err
	}
	decl := invariantCandidates(model.Tree)[property]
	if decl == nil {
		return Certificate{}, fmt.Errorf("induction: %q is not a protocol invariant", property)
	}
	if _, err := ReplayEvidence(source, property, ev, opts.Cases, oak); err != nil {
		return Certificate{}, err
	}
	cert, err := newBaseCertificate(model, property, EvidenceInduction, Decided)
	if err != nil {
		return Certificate{}, err
	}
	cert.Induction = &InductionCertificate{
		Protocol:        decl.Name.Value,
		Predicates:      slices.Clone(ev.Predicates),
		EvidenceVersion: ev.Version,
		Obligations:     slices.Clone(ev.Obligations),
	}
	if err := cert.Seal(); err != nil {
		return Certificate{}, err
	}
	return cert, nil
}

func checkLivenessOnGraph(env *object.Environment, decl *ast.ProtocolDeclaration, graph *liveGraph, entryIdx int) error {
	if entryIdx < 0 || entryIdx >= len(decl.Liveness) {
		return fmt.Errorf("invalid liveness index %d", entryIdx)
	}
	weak, strong := map[string]bool{}, map[string]bool{}
	for _, f := range decl.Fairness {
		variant := stepVariant(f.Step.Value)
		if f.Strong {
			strong[variant] = true
		} else {
			weak[variant] = true
		}
	}
	name := decl.Name.Value
	entry := decl.Liveness[entryIdx]
	target, reason := graph.evaluate(env, compiler.ProtocolLivenessName(name, entryIdx+1, "to"))
	if reason != "" {
		return fmt.Errorf("%s", reason)
	}
	var starts []int
	if entry.From == nil {
		if !target[0] {
			starts = []int{0}
		}
	} else {
		from, reason := graph.evaluate(env, compiler.ProtocolLivenessName(name, entryIdx+1, "from"))
		if reason != "" {
			return fmt.Errorf("%s", reason)
		}
		for i := range graph.states {
			if from[i] && !target[i] {
				starts = append(starts, i)
			}
		}
	}
	if _, trap := graph.fairTrap(starts, target, weak, strong); trap != nil {
		return fmt.Errorf("fair counterexample cycle exists")
	}
	return nil
}

// parseCounterexampleValue strictly parses a serialized counterexample value
// into a checked Oak object, rejecting values outside the declared type or
// refinement predicate.
func parseCounterexampleValue(space *finiteDomains, typ typechecker.Type, raw string) (object.Object, error) {
	raw = strings.TrimSpace(raw)
	switch t := typ.(type) {
	case *typechecker.BoolType:
		switch raw {
		case "true":
			return evaluator.Bool(true), nil
		case "false":
			return evaluator.Bool(false), nil
		default:
			return nil, fmt.Errorf("invalid Bool literal %q", raw)
		}
	case *typechecker.PrimitiveType:
		val, err := parsePrimitiveCounterexample(t.Name, raw)
		if err != nil {
			return nil, err
		}
		if t.Refinement != "" {
			vals, reason := space.values(typ)
			if reason != "" {
				return nil, fmt.Errorf("cannot verify refinement %s: %s", t.Refinement, reason)
			}
			key := canonicalKey(val)
			matched := false
			for _, candidate := range vals {
				if canonicalKey(candidate) == key {
					matched = true
					break
				}
			}
			if !matched {
				return nil, fmt.Errorf("value %s does not satisfy refinement %s", raw, t.Refinement)
			}
		}
		return val, nil
	case *typechecker.UnitType:
		if raw == "()" {
			return evaluator.NULL, nil
		}
		return nil, fmt.Errorf("invalid unit literal %q", raw)
	case *typechecker.ADTType, *typechecker.RecordType:
		size, reason := space.size(typ)
		if reason != "" || size > int64(DefaultCases) {
			return nil, fmt.Errorf("aggregate counterexample type %s outside finite verification bound", typ.String())
		}
		vals, reason := space.values(typ)
		if reason != "" {
			return nil, fmt.Errorf("aggregate values for %s: %s", typ.String(), reason)
		}
		for _, candidate := range vals {
			if candidate.Inspect() == raw || canonicalKey(candidate) == raw {
				return candidate, nil
			}
			// Handle qualified enum variants (e.g. "Color.Red" vs ".Red" or "Red").
			if adt, isADT := candidate.(*object.ADTValue); isADT && adt.Value == nil {
				bare := strings.TrimPrefix(adt.Variant, ".")
				if raw == bare || raw == "."+bare || raw == adt.TypeName+"."+bare {
					return candidate, nil
				}
			}
		}
		return nil, fmt.Errorf("value %q is not a member of %s", raw, typ.String())
	default:
		return nil, fmt.Errorf("unsupported counterexample parameter type %s", typ.String())
	}
}

func defaultCounterexampleValue(space *finiteDomains, typ typechecker.Type) (object.Object, string, error) {
	switch t := typ.(type) {
	case *typechecker.BoolType:
		return evaluator.Bool(false), "false", nil
	case *typechecker.UnitType:
		return evaluator.NULL, "()", nil
	case *typechecker.PrimitiveType:
		if t.Refinement != "" {
			vals, reason := space.values(typ)
			if reason != "" || len(vals) == 0 {
				return nil, "", fmt.Errorf("cannot pick default for refined type %s", t.Refinement)
			}
			return vals[0], vals[0].Inspect(), nil
		}
		switch t.Name {
		case "u8", "u16", "u32", "u64", "byte", "i8", "i16", "i32", "i64", "int", "uint":
			return &object.Integer{Value: 0}, "0", nil
		case "u128":
			return &object.U128{}, "0", nil
		case "f32":
			return &object.Float{Value: 0, Bits: 32}, "0x0p+00", nil
		case "f64":
			return &object.Float{Value: 0, Bits: 64}, "0x0p+00", nil
		}
	case *typechecker.ADTType, *typechecker.RecordType:
		size, reason := space.size(typ)
		if reason == "" && size > 0 && size <= int64(DefaultCases) {
			vals, reason := space.values(typ)
			if reason == "" && len(vals) > 0 {
				return vals[0], canonicalKey(vals[0]), nil
			}
		}
	}
	return nil, "", fmt.Errorf("unsupported default for type %s", typ.String())
}

func parsePrimitiveCounterexample(prim, raw string) (object.Object, error) {
	switch prim {
	case "u8", "byte":
		u, err := strconv.ParseUint(raw, 0, 8)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: int64(u)}, nil
	case "u16":
		u, err := strconv.ParseUint(raw, 0, 16)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: int64(u)}, nil
	case "u32":
		u, err := strconv.ParseUint(raw, 0, 32)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: int64(u)}, nil
	case "u64", "uint":
		u, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: int64(u)}, nil
	case "i8":
		v, err := strconv.ParseInt(raw, 0, 8)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: v}, nil
	case "i16":
		v, err := strconv.ParseInt(raw, 0, 16)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: v}, nil
	case "i32":
		v, err := strconv.ParseInt(raw, 0, 32)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: v}, nil
	case "i64", "int":
		v, err := strconv.ParseInt(raw, 0, 64)
		if err != nil {
			return nil, err
		}
		return &object.Integer{Value: v}, nil
	case "u128":
		n, ok := new(big.Int).SetString(raw, 0)
		if !ok || n.Sign() < 0 || n.BitLen() > 128 {
			return nil, fmt.Errorf("invalid u128 literal %q", raw)
		}
		lo := n.Uint64()
		hi := new(big.Int).Rsh(n, 64).Uint64()
		return &object.U128{Hi: hi, Lo: lo}, nil
	case "f32":
		return parseFloatCounterexample(raw, 32)
	case "f64":
		return parseFloatCounterexample(raw, 64)
	default:
		return nil, fmt.Errorf("unsupported primitive type %s", prim)
	}
}

func parseFloatCounterexample(raw string, bits int) (object.Object, error) {
	if strings.HasPrefix(raw, "NaN(") && strings.HasSuffix(raw, ")") {
		hexStr := strings.TrimSuffix(strings.TrimPrefix(raw, "NaN("), ")")
		u, err := strconv.ParseUint(hexStr, 0, bits)
		if err != nil {
			return nil, err
		}
		if bits == 32 {
			f := math.Float32frombits(uint32(u))
			if !math.IsNaN(float64(f)) {
				return nil, fmt.Errorf("%q is not a NaN bit pattern", raw)
			}
			return &object.Float{Value: float64(f), Bits: 32}, nil
		}
		f := math.Float64frombits(u)
		if !math.IsNaN(f) {
			return nil, fmt.Errorf("%q is not a NaN bit pattern", raw)
		}
		return &object.Float{Value: f, Bits: 64}, nil
	}
	f, err := strconv.ParseFloat(raw, bits)
	if err != nil {
		return nil, err
	}
	if bits == 32 {
		f = float64(float32(f))
	}
	return &object.Float{Value: f, Bits: bits}, nil
}

// proveCNFLRAT is a small, self-contained, untrusted DPLL-to-LRAT proof
// producer for pure-Go LRAT certificate generation when no external SAT solver
// is configured. Its emitted proof is always verified independently by
// internal/lrat (CheckLRAT).
func proveCNFLRAT(cnfText string, stepBudget int) (string, error) {
	numVars, clauses, err := ParseDIMACS(cnfText)
	if err != nil {
		return "", err
	}
	if stepBudget <= 0 {
		stepBudget = DefaultDPLLLRATSteps
	}
	nextID := len(clauses)
	var out strings.Builder
	steps := 0

	// Check if an initial clause is already empty.
	for i, cl := range clauses {
		if len(cl) == 0 {
			nextID++
			fmt.Fprintf(&out, "%d 0 %d 0\n", nextID, i+1)
			return out.String(), nil
		}
	}

	// Build positive/negative occurrence lists for fast unit propagation.
	posOcc := make([][]int, numVars+1)
	negOcc := make([][]int, numVars+1)
	for i, cl := range clauses {
		for _, lit := range cl {
			if lit > 0 {
				posOcc[lit] = append(posOcc[lit], i)
			} else {
				negOcc[-lit] = append(negOcc[-lit], i)
			}
		}
	}

	assign := make([]int8, numVars+1) // 0 unassigned, 1 true, -1 false
	var trail []int
	var trailReasons []int // 0 for decision literals, >0 for unit-propagated reason clause IDs

	litVal := func(lit int) int8 {
		if lit > 0 {
			return assign[lit]
		}
		return -assign[-lit]
	}

	collectReasons := func() []int {
		out := make([]int, 0, len(trailReasons)+2)
		for _, rid := range trailReasons {
			if rid > 0 {
				out = append(out, rid)
			}
		}
		return out
	}

	// propagate returns conflictClauseID (0 if no conflict), appending every
	// propagated literal and its reason clause ID onto trail/trailReasons.
	propagate := func(startTrail int) int {
		// Check initial unit clauses on first call if startTrail == 0.
		if startTrail == 0 {
			for i, cl := range clauses {
				unassigned := 0
				unitLit := 0
				sat := false
				for _, lit := range cl {
					v := litVal(lit)
					if v > 0 {
						sat = true
						break
					}
					if v == 0 {
						unassigned++
						unitLit = lit
					}
				}
				if sat {
					continue
				}
				if unassigned == 0 {
					return i + 1
				}
				if unassigned == 1 {
					v := unitLit
					if v > 0 {
						assign[v] = 1
					} else {
						assign[-v] = -1
					}
					trail = append(trail, unitLit)
					trailReasons = append(trailReasons, i+1)
				}
			}
		}
		for head := startTrail; head < len(trail); head++ {
			lit := trail[head]
			var watch []int
			if lit > 0 {
				watch = negOcc[lit]
			} else {
				watch = posOcc[-lit]
			}
			for _, ci := range watch {
				cl := clauses[ci]
				unassigned := 0
				unitLit := 0
				sat := false
				for _, l := range cl {
					v := litVal(l)
					if v > 0 {
						sat = true
						break
					}
					if v == 0 {
						unassigned++
						unitLit = l
					}
				}
				if sat {
					continue
				}
				if unassigned == 0 {
					return ci + 1
				}
				if unassigned == 1 {
					if unitLit > 0 {
						assign[unitLit] = 1
					} else {
						assign[-unitLit] = -1
					}
					trail = append(trail, unitLit)
					trailReasons = append(trailReasons, ci+1)
				}
			}
		}
		return 0
	}

	unwind := func(to int) {
		for len(trail) > to {
			l := trail[len(trail)-1]
			trail = trail[:len(trail)-1]
			trailReasons = trailReasons[:len(trailReasons)-1]
			if l > 0 {
				assign[l] = 0
			} else {
				assign[-l] = 0
			}
		}
	}

	emitRUP := func(lits []int, hints []int) (int, error) {
		steps++
		if steps > stepBudget {
			return 0, errors.New("DPLL-LRAT step budget exceeded")
		}
		nextID++
		fmt.Fprintf(&out, "%d", nextID)
		for _, l := range lits {
			fmt.Fprintf(&out, " %d", l)
		}
		out.WriteString(" 0")
		for _, h := range hints {
			fmt.Fprintf(&out, " %d", h)
		}
		out.WriteString(" 0\n")
		return nextID, nil
	}

	var solve func(assumptions []int, startTrail int) (int, error)
	solve = func(assumptions []int, startTrail int) (int, error) {
		saved := len(trail)
		conflictID := propagate(startTrail)
		if conflictID != 0 {
			hints := append(collectReasons(), conflictID)
			unwind(saved)
			lits := make([]int, len(assumptions))
			for i, a := range assumptions {
				lits[i] = -a
			}
			return emitRUP(lits, hints)
		}

		// Pick an unassigned variable from the shortest unsatisfied clause
		// (prefers binary clauses near the obligation root).
		branchVar := 0
		bestLen := math.MaxInt
		for _, cl := range clauses {
			sat := false
			unassigned := 0
			firstUn := 0
			for _, l := range cl {
				v := litVal(l)
				if v > 0 {
					sat = true
					break
				}
				if v == 0 {
					unassigned++
					if firstUn == 0 {
						if l > 0 {
							firstUn = l
						} else {
							firstUn = -l
						}
					}
				}
			}
			if !sat && firstUn != 0 && unassigned < bestLen {
				bestLen = unassigned
				branchVar = firstUn
				if bestLen == 2 {
					break
				}
			}
		}
		if branchVar == 0 {
			// Satisfying assignment found -> formula is SAT, not UNSAT.
			return 0, errors.New("formula is satisfiable")
		}

		// Branch +branchVar.
		beforeBranch := len(trail)
		assign[branchVar] = 1
		trail = append(trail, branchVar)
		trailReasons = append(trailReasons, 0)
		posID, err := solve(append(assumptions, branchVar), beforeBranch)
		unwind(beforeBranch)
		if err != nil {
			return 0, err
		}

		// Branch -branchVar.
		assign[branchVar] = -1
		trail = append(trail, -branchVar)
		trailReasons = append(trailReasons, 0)
		negID, err := solve(append(assumptions, -branchVar), beforeBranch)
		unwind(beforeBranch)
		if err != nil {
			return 0, err
		}

		hints := append(collectReasons(), posID, negID)
		unwind(saved)

		lits := make([]int, len(assumptions))
		for i, a := range assumptions {
			lits[i] = -a
		}
		return emitRUP(lits, hints)
	}

	if _, err := solve(nil, 0); err != nil {
		return "", err
	}
	return out.String(), nil
}
