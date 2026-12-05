package prove

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/token"
	"github.com/SCKelemen/oak/typechecker"
)

// JSONSchemaVersion is the schema version of `oak prove --json` reports.
const JSONSchemaVersion = 1

// Diagnostic codes for proof verdicts (docs/spec/15-diagnostics.md section 2.1).
const (
	CodeTheoremRefuted = "OAK-V0101"
	CodeTheoremOpen    = "OAK-V0102"
)

// JSONReport is the structured JSON output of `oak prove --json` and LSP
// proof commands.
type JSONReport struct {
	SchemaVersion int           `json:"schema_version"`
	Verdicts      []JSONVerdict `json:"verdicts"`
	Summary       JSONSummary   `json:"summary"`
}

// JSONSummary counts verdicts by status.
type JSONSummary struct {
	Total     int `json:"total"`
	Decided   int `json:"decided"`
	Proved    int `json:"proved,omitempty"`
	Refuted   int `json:"refuted"`
	Open      int `json:"open"`
	Pending   int `json:"pending,omitempty"`
	Certified int `json:"certified,omitempty"`
}

// JSONVerdict is the machine-readable representation of one Result.
type JSONVerdict struct {
	Name           string            `json:"name"`
	Status         Status            `json:"status"`
	EvidenceClass  EvidenceClass     `json:"evidence_class"`
	Certified      bool              `json:"certified"`
	Detail         string            `json:"detail,omitempty"`
	File           string            `json:"file,omitempty"`
	Line           int               `json:"line,omitempty"`
	Column         int               `json:"column,omitempty"`
	EndLine        int               `json:"end_line,omitempty"`
	EndColumn      int               `json:"end_column,omitempty"`
	Order          string            `json:"order,omitempty"`
	Nodes          int               `json:"nodes,omitempty"`
	Advisory       bool              `json:"advisory,omitempty"`
	Invariant      bool              `json:"invariant,omitempty"`
	Counterexample map[string]string `json:"counterexample,omitempty"`
	Trace          *ProtocolTrace    `json:"trace,omitempty"`
}

func (r *Result) copyLocationFrom(src Result) {
	if r.Line == 0 && src.Line > 0 {
		r.File = src.File
		r.Line = src.Line
		r.Column = src.Column
		r.EndLine = src.EndLine
		r.EndColumn = src.EndColumn
	}
}

// VerdictJSON converts a single Result into its structured JSON form,
// parsing any counterexample bindings when refuted. The detail and the
// bindings name what they name as the program and the chapters spell it
// (ShownText): an obligation's parameters by the names its generator has
// for them.
func VerdictJSON(r Result) JSONVerdict {
	detail := ShownText(r.Detail)
	v := JSONVerdict{
		Name:          r.Name,
		Status:        r.Status,
		EvidenceClass: ClassifyEvidence(r),
		Certified:     r.Certified,
		Detail:        detail,
		File:          r.File,
		Line:          r.Line,
		Column:        r.Column,
		EndLine:       r.EndLine,
		EndColumn:     r.EndColumn,
		Order:         r.Order,
		Nodes:         r.Nodes,
		Advisory:      r.Advisory,
		Invariant:     r.Invariant,
		Trace:         r.Trace,
	}
	if r.Status == Refuted {
		v.Counterexample = ParseCounterexample(detail)
	}
	return v
}

// BuildJSONReport converts proof results into a deterministic JSONReport.
func BuildJSONReport(results []Result) JSONReport {
	verdicts := make([]JSONVerdict, 0, len(results))
	var summary JSONSummary
	for _, r := range results {
		verdicts = append(verdicts, VerdictJSON(r))
		summary.Total++
		if r.Certified {
			summary.Certified++
		}
		switch r.Status {
		case Decided:
			summary.Decided++
		case Proved:
			summary.Proved++
		case Refuted:
			summary.Refuted++
		case Open:
			summary.Open++
		case Pending:
			summary.Pending++
		}
	}
	return JSONReport{
		SchemaVersion: JSONSchemaVersion,
		Verdicts:      verdicts,
		Summary:       summary,
	}
}

// FormatJSON encodes results as deterministic, indented JSON ending with a newline.
func FormatJSON(results []Result) ([]byte, error) {
	report := BuildJSONReport(results)
	encoded, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(encoded, '\n'), nil
}

// ParseCounterexample extracts parameter name-to-value bindings from a
// refutation detail string produced by the Go interpreter, the Go bit-level
// decider, or the Oak solver. It returns nil when the detail carries no
// concrete parameter assignments (for example, parameter-less theorems or
// non-counterexample details).
func ParseCounterexample(detail string) map[string]string {
	var rest string
	switch {
	case strings.HasPrefix(detail, "counterexample "):
		rest = strings.TrimPrefix(detail, "counterexample ")
	case strings.HasPrefix(detail, "the body traps at "):
		rest = strings.TrimPrefix(detail, "the body traps at ")
	case strings.HasPrefix(detail, "replayed source counterexample "):
		rest = strings.TrimPrefix(detail, "replayed source counterexample ")
	default:
		return nil
	}
	rest = strings.TrimSpace(rest)
	if rest == "" || strings.HasPrefix(rest, "(no parameters)") {
		return nil
	}
	// Strip trailing provenance suffixes ("; the Go decider agrees",
	// " (lowered and decided in Oak)", " (the Oak solver)", etc.) at top level.
	rest = trimCounterexampleSuffix(rest)
	if rest == "" {
		return nil
	}
	parts := splitTopLevelCommas(rest)
	bindings := make(map[string]string, len(parts))
	for _, part := range parts {
		part = strings.TrimSpace(part)
		if part == "" {
			continue
		}
		eq := strings.IndexByte(part, '=')
		if eq <= 0 {
			continue
		}
		key := strings.TrimSpace(part[:eq])
		val := strings.TrimSpace(part[eq+1:])
		if key == "" || val == "" || strings.ContainsAny(key, " \t\n:") {
			continue
		}
		bindings[key] = val
	}
	if len(bindings) == 0 {
		return nil
	}
	return bindings
}

// trimCounterexampleSuffix cuts off provenance notes appended after the
// parameter assignments (at depth 0, outside quotes and brackets).
func trimCounterexampleSuffix(s string) string {
	depth := 0
	inString := false
	escaped := false
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if inString {
			if escaped {
				escaped = false
				continue
			}
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inString = false
			}
			continue
		}
		switch ch {
		case '"':
			inString = true
		case '{', '[', '(':
			if ch == '(' && depth == 0 && i > 0 && s[i-1] == ' ' {
				return strings.TrimSpace(s[:i])
			}
			depth++
		case '}', ']', ')':
			if depth > 0 {
				depth--
			}
		case ';':
			if depth == 0 {
				return strings.TrimSpace(s[:i])
			}
		}
	}
	return strings.TrimSpace(s)
}

// splitTopLevelCommas splits s on commas that are not inside {}, [], (), or "".
func splitTopLevelCommas(s string) []string {
	var parts []string
	depth := 0
	inString := false
	escaped := false
	start := 0
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if inString {
			if escaped {
				escaped = false
				continue
			}
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inString = false
			}
			continue
		}
		switch ch {
		case '"':
			inString = true
		case '{', '[', '(':
			depth++
		case '}', ']', ')':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	parts = append(parts, s[start:])
	return parts
}

// AttachLocations populates File, Line, Column, EndLine, and EndColumn on any
// result that does not yet have a source location, using the checked model's
// AST declarations.
func AttachLocations(results []Result, model *compiler.SemanticModel) {
	if len(results) == 0 || model == nil || model.Tree == nil || model.Tree.Root == nil {
		return
	}
	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return
	}
	attachLocations(results, model, functions)
}

func attachLocations(results []Result, model *compiler.SemanticModel, functions map[string]*ast.FunctionStatement) {
	if len(results) == 0 || model == nil || model.Tree == nil {
		return
	}
	fallbackFile := model.Tree.Source.Path
	protocols := compiler.Protocols(model.Tree)
	livenessTokens := make(map[string]token.Token)
	protocolByName := make(map[string]*ast.ProtocolDeclaration, len(protocols))
	for _, decl := range protocols {
		if decl == nil || decl.Name == nil {
			continue
		}
		protocolByName[decl.Name.Value] = decl
		prefix := compiler.ProtocolPrefix(decl.Name.Value)
		for k, entry := range decl.Liveness {
			rowName := fmt.Sprintf("%s_live%d", prefix, k+1)
			tok := entry.Token
			if tok.Line <= 0 {
				tok = decl.Name.Token
			}
			livenessTokens[rowName] = tok
		}
	}

	for i := range results {
		if results[i].Line > 0 {
			continue
		}
		tok, ok := tokenForResult(results[i], functions, protocolByName, livenessTokens)
		if !ok {
			continue
		}
		file, line, col, endLine, endCol := locationFromToken(tok, fallbackFile)
		results[i].File = file
		results[i].Line = line
		results[i].Column = col
		results[i].EndLine = endLine
		results[i].EndColumn = endCol
	}
}

func tokenForResult(r Result, functions map[string]*ast.FunctionStatement, protocols map[string]*ast.ProtocolDeclaration, livenessTokens map[string]token.Token) (token.Token, bool) {
	// Liveness property rows (`<prefix>_live<k>`).
	if tok, ok := livenessTokens[r.Name]; ok && tok.Line > 0 {
		return tok, true
	}
	// Guard-exclusivity advisory rows (`<Protocol>: guards of <step> from <state>`).
	if r.Advisory {
		if protoName, rest, ok := strings.Cut(r.Name, ": guards of "); ok {
			if decl := protocols[protoName]; decl != nil {
				step, from, hasFrom := strings.Cut(rest, " from ")
				if hasFrom {
					for _, tr := range decl.Transitions {
						if tr != nil && tr.Guard != nil && tr.Name != nil && tr.From != nil && tr.Name.Value == step && tr.From.Value == from {
							if tr.Name.Token.Line > 0 {
								return tr.Name.Token, true
							}
							if tr.Token.Line > 0 {
								return tr.Token, true
							}
						}
					}
				}
				if decl.Name != nil && decl.Name.Token.Line > 0 {
					return decl.Name.Token, true
				}
			}
		}
	}
	// Generated operator law theorems (`law_<fn>_<law>`): map to the declaring function.
	if owner, isLaw := IsLawObligation(r.Name); isLaw {
		if ownerFn := functions[owner]; ownerFn != nil && ownerDeclaresLaw(ownerFn, r.Name) {
			if tok, ok := fnNameToken(ownerFn); ok {
				return tok, true
			}
		}
	}
	// Source theorems, invariant candidates, and generated invariant obligations.
	if fn := functions[r.Name]; fn != nil {
		if fn.ProtocolProof != nil && fn.ProtocolProof.Invariant != "" {
			if owner := functions[fn.ProtocolProof.Invariant]; owner != nil {
				if tok, ok := fnNameToken(owner); ok {
					return tok, true
				}
			}
		}
		if tok, ok := fnNameToken(fn); ok {
			return tok, true
		}
	}
	return token.Token{}, false
}

func fnNameToken(fn *ast.FunctionStatement) (token.Token, bool) {
	if fn == nil {
		return token.Token{}, false
	}
	if fn.Name != nil && fn.Name.Token.Line > 0 {
		return fn.Name.Token, true
	}
	if fn.Token.Line > 0 {
		return fn.Token, true
	}
	return token.Token{}, false
}

func ownerDeclaresLaw(fn *ast.FunctionStatement, theoremName string) bool {
	if fn == nil || fn.Name == nil || len(fn.Laws) == 0 {
		return false
	}
	prefix := "law_" + fn.Name.Value + "_"
	if !strings.HasPrefix(theoremName, prefix) {
		return false
	}
	suffix := strings.TrimPrefix(theoremName, prefix)
	for _, law := range fn.Laws {
		if law == nil {
			continue
		}
		for _, want := range lawTheoremSuffixes[law.Name] {
			if suffix == want {
				return true
			}
		}
	}
	return false
}

func locationFromToken(tok token.Token, fallbackFile string) (file string, line, col, endLine, endCol int) {
	if tok.Line <= 0 {
		return "", 0, 0, 0, 0
	}
	_, file = tok.Origin()
	if file == "" {
		file = fallbackFile
	}
	rng := diagnostic.TokenToRange(&tok)
	return file, rng.Start.Line + 1, rng.Start.Character + 1, rng.End.Line + 1, rng.End.Character + 1
}

// cancelDetail explains why a theorem was skipped due to context cancellation.
func cancelDetail(err error) string {
	if errors.Is(err, context.DeadlineExceeded) {
		return "budget exceeded"
	}
	return "cancelled"
}

// IsCancelledResult reports whether r was left open solely because its context
// was cancelled or timed out.
func IsCancelledResult(r Result) bool {
	return r.Status == Open && (r.Detail == "cancelled" || r.Detail == "budget exceeded")
}

// TheoremsWithContext discharges every theorem of the checked model in source
// order using the in-process Go ladder without invoking cc or any external
// solver binary. It stops promptly when ctx is cancelled or its deadline
// expires; any theorems not completed before cancellation are returned as Open
// with "cancelled" or "budget exceeded" rather than Decided or Refuted.
func TheoremsWithContext(ctx context.Context, model *compiler.SemanticModel, cases int) ([]Result, error) {
	return proveWithContext(ctx, model, cases, nil)
}

// TheoremsForNamesWithContext runs the in-process Go ladder for the named
// theorems (plus any protocol invariant obligations belonging to them).
func TheoremsForNamesWithContext(ctx context.Context, model *compiler.SemanticModel, names []string, cases int) ([]Result, error) {
	if len(names) == 0 {
		return nil, nil
	}
	wanted := make(map[string]bool, len(names))
	for _, n := range names {
		wanted[n] = true
	}
	return proveWithContext(ctx, model, cases, wanted)
}

func proveWithContext(ctx context.Context, model *compiler.SemanticModel, cases int, wanted map[string]bool) ([]Result, error) {
	ice.Enter(ice.Prove)
	if ctx == nil {
		ctx = context.Background()
	}
	if model == nil || model.Tree == nil || model.Tree.Root == nil || model.TypeChecker == nil {
		return nil, fmt.Errorf("prove: no checked program")
	}
	if cases <= 0 {
		cases = DefaultCases
	}

	allTheorems := typechecker.Theorems(model.Tree.Root)
	var theorems []*ast.FunctionStatement
	if wanted == nil {
		theorems = allTheorems
	} else {
		for _, thm := range allTheorems {
			if thm == nil || thm.Name == nil {
				continue
			}
			if wanted[thm.Name.Value] || (thm.ProtocolProof != nil && thm.ProtocolProof.Invariant != "" && wanted[thm.ProtocolProof.Invariant]) {
				theorems = append(theorems, thm)
			}
		}
	}

	var livenessNames []string
	for _, decl := range compiler.Protocols(model.Tree) {
		if decl == nil || decl.Name == nil {
			continue
		}
		prefix := compiler.ProtocolPrefix(decl.Name.Value)
		for k := range decl.Liveness {
			rowName := fmt.Sprintf("%s_live%d", prefix, k+1)
			if wanted == nil || wanted[rowName] {
				livenessNames = append(livenessNames, rowName)
			}
		}
	}
	if len(theorems) == 0 && len(livenessNames) == 0 {
		return nil, nil
	}

	functions, err := proofFunctions(model.Tree.Root)
	if err != nil {
		return nil, err
	}
	candidates := invariantCandidates(model.Tree)

	// Fast path when context is already cancelled before loading the interpreter.
	if err := ctx.Err(); err != nil {
		return cancelledResults(theorems, livenessNames, candidates, functions, model, cancelDetail(err)), nil
	}

	env, err := proofEnvironment(model)
	if err != nil {
		return nil, fmt.Errorf("prove: loading the program in the interpreter: %w", err)
	}
	if err := ctx.Err(); err != nil {
		return cancelledResults(theorems, livenessNames, candidates, functions, model, cancelDetail(err)), nil
	}

	decls := declarationsOf(model.Tree.Root, model.TypeChecker)
	space := newFiniteDomains(model.TypeChecker, env)
	preps := make([]prepared, len(theorems))
	preparedCount := 0
	for i, theorem := range theorems {
		if err := ctx.Err(); err != nil {
			break
		}
		p := prepare(space, functions, theorem, cases, false)
		p.ctx = ctx
		preps[i] = p
		preparedCount++
	}
	if preparedCount < len(theorems) {
		return cancelledResults(theorems, livenessNames, candidates, functions, model, cancelDetail(ctx.Err())), nil
	}

	results := make([]Result, len(theorems))
	completed := make([]bool, len(theorems))
	cancelled := false
	if len(preps) > 0 {
		type theoremOutcome struct {
			index  int
			result Result
		}
		outcomes := make(chan theoremOutcome, len(preps))
		workers := runtime.GOMAXPROCS(0)
		if workers > len(preps) {
			workers = len(preps)
		}
		if workers < 1 {
			workers = 1
		}
		var next atomic.Int64
		var wg sync.WaitGroup
		var crash ice.Relay
		done := make(chan struct{})
		for w := 0; w < workers; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				defer crash.Catch(nil)
				for {
					if ctx.Err() != nil {
						return
					}
					i := int(next.Add(1)) - 1
					if i >= len(preps) {
						return
					}
					if ctx.Err() != nil {
						return
					}
					r := preps[i].run(model.TypeChecker, decls, functions)
					outcomes <- theoremOutcome{index: i, result: r}
				}
			}()
		}
		go func() {
			wg.Wait()
			close(done)
		}()

		remaining := len(preps)
		for remaining > 0 && !cancelled {
			select {
			case out := <-outcomes:
				results[out.index] = out.result
				completed[out.index] = true
				remaining--
			case <-done:
				for {
					select {
					case out := <-outcomes:
						results[out.index] = out.result
						completed[out.index] = true
						remaining--
					default:
						goto drained
					}
				}
			case <-ctx.Done():
				cancelled = true
			}
		}
	drained:
		if !cancelled {
			<-done
			crash.Rethrow()
		} else {
			for {
				select {
				case out := <-outcomes:
					results[out.index] = out.result
					completed[out.index] = true
				default:
					goto fillIncomplete
				}
			}
		}
	fillIncomplete:
		if ctx.Err() != nil {
			reason := cancelDetail(ctx.Err())
			for i, thm := range theorems {
				if !completed[i] {
					results[i] = Result{Name: thm.Name.Value, Status: Open, Detail: reason}
				}
			}
		}
	}

	if ctx.Err() == nil && !cancelled {
		results = summarizeInvariants(results, functions, candidates)
		results = summarizeExclusivity(results, functions)
		if ctx.Err() == nil {
			results = exploreInvariants(results, model, env, cases, candidates, functions)
		}
		for i := range results {
			results[i].Invariant = candidates[results[i].Name] != nil
		}
		if len(livenessNames) > 0 {
			if ctx.Err() == nil {
				live := protocolLiveness(model, env, cases)
				if wanted == nil {
					results = append(results, live...)
				} else {
					for _, r := range live {
						if wanted[r.Name] {
							results = append(results, r)
						}
					}
				}
			} else {
				reason := cancelDetail(ctx.Err())
				for _, name := range livenessNames {
					results = append(results, Result{Name: name, Status: Open, Detail: reason})
				}
			}
		}
	} else {
		// Context cancelled: do not access env concurrently with any lingering
		// worker; fold read-only exclusivity rows and report uncompleted items
		// as Open with the cancellation reason.
		reason := cancelDetail(ctx.Err())
		results = summarizeExclusivity(results, functions)
		for i := range results {
			if candidates[results[i].Name] != nil {
				results[i].Invariant = true
				if results[i].Status != Open || results[i].Detail == "" {
					results[i] = Result{Name: results[i].Name, Status: Open, Invariant: true, Detail: reason}
				}
			}
		}
		for _, name := range livenessNames {
			results = append(results, Result{Name: name, Status: Open, Detail: reason})
		}
	}

	PopulateEvidenceClasses(results)
	attachLocations(results, model, functions)
	return results, nil
}

func cancelledResults(theorems []*ast.FunctionStatement, livenessNames []string, candidates map[string]*ast.ProtocolDeclaration, functions map[string]*ast.FunctionStatement, model *compiler.SemanticModel, reason string) []Result {
	results := make([]Result, 0, len(theorems)+len(livenessNames))
	for _, thm := range theorems {
		results = append(results, Result{
			Name:          thm.Name.Value,
			Status:        Open,
			EvidenceClass: EvidenceNone,
			Invariant:     candidates[thm.Name.Value] != nil,
			Detail:        reason,
		})
	}
	results = summarizeExclusivity(results, functions)
	for _, name := range livenessNames {
		results = append(results, Result{Name: name, Status: Open, EvidenceClass: EvidenceNone, Detail: reason})
	}
	PopulateEvidenceClasses(results)
	attachLocations(results, model, functions)
	return results
}
