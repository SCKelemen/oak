package compiler

import (
	"fmt"
	"os"
	"reflect"
	"sort"
	"strings"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/typechecker"
)

// Instruction realizations on the native AArch64 lane
// (docs/spec/94-assembler.md §9 "Instruction realizations",
// docs/spec/75-standard-library.md §11 and §18). The portable Oak body is
// a function's definition; the lane may emit one instruction for it only
// under a machine-checked equality. This file is where that equality is
// established and where it is used.
//
// For a candidate function f (nativegen.RealizationCandidate) and each
// instruction expression R its signature admits
// (nativegen.RealizationTemplates), the lane lowers R and asks the
// verifier two questions about the one lowered body A:
//
//	A = f's Oak body   (for every operand, traps included)
//	A = R              (the same, against R as the body)
//
// Both proven give R = f's Oak body by transitivity through A. Only then is
// f realized: its own native body is lowered from R and held, as every
// native body is, to a proven verdict against the Oak body as written; and
// the verifier takes a call to f at R instead of at f's Oak body, on both
// sides of a caller's comparison, so a caller that has R's instruction
// where the call was is compared term for term. No rule about the shape of
// f's body is involved, and nothing is trusted that the verifier did not
// decide in this compilation (or in an earlier one under the verdict
// cache's key).
//
// OAK_NATIVE_REALIZE=0 turns the search off: every body lowers as written.

// nativeRealization is one function's proven instruction realization.
type nativeRealization struct {
	// function carries f's signature with the realization as its body.
	function *ast.FunctionStatement
	// spelling is the realization as Oak source.
	spelling string
	// evidence is the verifier's statement that the realization's lowering
	// equals f's Oak body.
	evidence string
	// rules are the spelling rules either proof used (asm.Verdict.Rules):
	// every body compared against the realization rests on them too.
	rules []string
}

// realizationSearch holds what the search needs of the lowering pass.
type realizationSearch struct {
	functions    map[string]*ast.FunctionStatement
	externs      map[string]*ast.FunctionStatement
	records      map[string]*ast.RecordLiteral
	adts         map[string]*ast.ADTType
	constants    map[string]asm.Constant
	tc           *typechecker.TypeChecker
	symbols      map[string]bool
	declarations string
	cacheDir     string
	lane         nativegen.Lane
	verified     *int
	fromCache    *int
}

// realize searches every admitted function, callees before callers, and
// returns the realizations with the function map the rest of the lowering
// pass uses: each realized function standing as its realization. A callee
// realized earlier is taken at its realization while a caller is judged,
// which is sound for the same reason it is sound in any caller.
func (s *realizationSearch) realize(admitted func(*ast.FunctionStatement) bool) (map[string]*nativeRealization, map[string]*ast.FunctionStatement) {
	realized := map[string]*nativeRealization{}
	current := make(map[string]*ast.FunctionStatement, len(s.functions))
	for name, fn := range s.functions {
		current[name] = fn
	}
	if s.lane.Arch != asm.ArchArm64 || os.Getenv("OAK_NATIVE_REALIZE") == "0" {
		return realized, current
	}
	names := make([]string, 0, len(s.functions))
	for name := range s.functions {
		names = append(names, name)
	}
	sort.Strings(names)
	visited := map[string]bool{}
	var visit func(name string)
	visit = func(name string) {
		fn := s.functions[name]
		if fn == nil || visited[name] {
			return
		}
		visited[name] = true
		if !admitted(fn) || !nativegen.RealizationCandidate(fn, s.functions) {
			return
		}
		identifiersUnder(fn.Body, visit) // callees first
		if realization := s.realizeOne(fn, current); realization != nil {
			realized[name] = realization
			current[name] = realization.function
		}
	}
	for _, name := range names {
		visit(name)
	}
	return realized, current
}

// realizeOne tries f's templates in order and returns the first the
// verifier proves, or nil.
func (s *realizationSearch) realizeOne(fn *ast.FunctionStatement, current map[string]*ast.FunctionStatement) *nativeRealization {
	var fields []string
	if record, isRecord := s.records[fn.ReturnType.String()]; isRecord {
		for _, field := range record.FieldOrder {
			if field.Value == nil || field.Value.String() != "u64" {
				return nil
			}
			fields = append(fields, field.Name)
		}
		if len(fields) != 2 {
			return nil
		}
	}
	for _, template := range nativegen.RealizationTemplates(fn, fields) {
		parsed := parser.New(layout.New(scanner.New(nativegen.RealizationSource(fn, template))))
		program := parsed.ParseProgram()
		if len(parsed.Errors()) != 0 || len(program.Statements) != 1 {
			continue
		}
		shape, isFunction := program.Statements[0].(*ast.FunctionStatement)
		if !isFunction || shape.Body == nil {
			continue
		}
		markRealizationCalls(shape.Body)
		candidate := *fn
		candidate.Body = shape.Body
		lowered, err := nativegen.CompileFor(nativegen.PlainLane(s.lane), &candidate, current, s.records, s.adts, s.constants, s.tc)
		if err != nil || lowered.Body != nil {
			// Outside the lane, or lowered through a rewrite whose result
			// would be the verifier's reference instead of the body.
			continue
		}
		lowered.Callees = current
		lowered.Externs = s.externs
		// The definition's body is the checked program's; the realization
		// was parsed here and has no entry in the record, so it is read
		// from its declarations as before (asm.Function.CheckedTypes).
		lowered.CheckedTypes = checkedTypesOf(s.tc)
		if findings := asm.CheckWithFacts(lowered, &candidate, s.symbols, nil); len(findings) > 0 {
			continue
		}
		// The lowering equals the Oak body as written …
		definition := s.verify(lowered, fn, current)
		if definition.Kind != asm.VerdictProven {
			continue
		}
		// … and equals the realization, so the two are equal. Only a proof
		// of each, for every operand, admits the realization: agreement on
		// witnesses, however many, admits nothing.
		expression := s.verify(lowered, &candidate, current)
		if expression.Kind != asm.VerdictProven {
			continue
		}
		evidence := definition.Message
		if _, rest, found := strings.Cut(evidence, ": "); found {
			evidence = rest
		}
		return &nativeRealization{function: &candidate, spelling: template, evidence: evidence, rules: definition.WithRules(expression.Rules).Rules}
	}
	return nil
}

// markRealizationCalls marks the calls of the arm64 instruction functions
// in a realization as calls of the library (ast.CallLibrary). A realization
// is written by the search and parsed here, and the checker never types it:
// its calls carry no mark, and a stage that asks the mark (as the effect
// analysis and the C emitter do, and as the native lane's readers are to)
// would not know them. The search writes `arm64.` for the library and for
// nothing else (nativegen.RealizationTemplates), whatever the function's
// parameters are called: under a parameter named `arm64` the realization
// `arm64.cnt32(arm64)` is still the instruction of the parameter. So the
// pass that wrote the calls says what it meant, and the name is not looked
// up where the call lands. Only a member of the library's catalog is
// marked, as the checker marks one (typechecker.KnownLibraryMember).
func markRealizationCalls(body ast.Expression) {
	walkSyntax(reflect.ValueOf(body), func(node any) bool {
		call, isCall := node.(*ast.InvocationExpression)
		if !isCall {
			return true
		}
		access, isAccess := call.Function.(*ast.IndexExpression)
		if !isAccess || !access.Dot {
			return true
		}
		library, isName := access.Left.(*ast.Identifier)
		member, isMember := access.Index.(*ast.Identifier)
		if isName && isMember && library.Value == "arm64" && typechecker.KnownLibraryMember("arm64", member.Value) {
			call.CheckedBinding = ast.CallLibrary
		}
		return true
	})
}

// verify judges a lowered body against a function's body through the
// verdict cache, as the candidate search does.
func (s *realizationSearch) verify(lowered *asm.Function, against *ast.FunctionStatement, current map[string]*ast.FunctionStatement) asm.Verdict {
	key := ""
	if s.cacheDir != "" {
		key = verdictCacheKey(lowered, against, current, s.declarations)
	}
	verdict, cached := cachedVerdict(s.cacheDir, key, current)
	if cached {
		*s.fromCache++
	} else {
		verdict = asm.Verify(lowered, against, against.Body)
		storeVerdict(s.cacheDir, key, verdict)
	}
	*s.verified++
	return verdict
}

// describeRealization is the report line of a realized function.
func describeRealization(name string, realization *nativeRealization) string {
	return fmt.Sprintf("native backend: %s is realized as %s: %s", name, realization.spelling, realization.evidence)
}

// realizedRules are the spelling rules the realizations a body can reach
// were proved under: the body's callees, transitively, that stand as their
// realizations in the pass.
func realizedRules(fn *ast.FunctionStatement, functions map[string]*ast.FunctionStatement, realizations map[string]*nativeRealization) []string {
	if len(realizations) == 0 || fn == nil || fn.Body == nil {
		return nil
	}
	var rules []string
	reached := map[string]bool{}
	var reach func(name string)
	reach = func(name string) {
		callee, isFunction := functions[name]
		if !isFunction || reached[name] {
			return
		}
		reached[name] = true
		if realization := realizations[name]; realization != nil {
			rules = append(rules, realization.rules...)
		}
		identifiersUnder(callee.Body, reach)
	}
	identifiersUnder(fn.Body, reach)
	return rules
}

// verdictTotals counts the verdict classes of a lowering pass. A proof
// that rests on a spelling rule the verifier cannot itself decide is
// counted within the proven and named apart.
func verdictTotals(verdicts map[string]asm.Verdict) string {
	proven, beyond, ruled, witnessed, trusted, effects := 0, 0, 0, 0, 0, 0
	for _, verdict := range verdicts {
		switch verdict.Kind {
		case asm.VerdictProven:
			proven++
			if len(verdict.SystemEffects) > 0 {
				effects++
			}
			if verdict.Beyond() {
				beyond++
			}
			if len(verdict.Rules) > 0 {
				ruled++
			}
		case asm.VerdictWitnessed:
			witnessed++
		default:
			trusted++
		}
	}
	totals := fmt.Sprintf("verdicts: %d proven (%d of them using a spelling rule, %d of those a rule the verifier does not decide), %d witness-checked, %d trusted", proven, ruled, beyond, witnessed, trusted)
	if effects > 0 {
		// Counted within the proven and named apart: what the system
		// instructions do is trusted (asm.Verdict.SystemEffects).
		totals += fmt.Sprintf("; %d of the proven as ordered system effects (what the instructions do is trusted)", effects)
	}
	return totals
}
