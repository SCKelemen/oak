package compiler

import (
	"fmt"
	"os"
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
		if findings := asm.CheckWithFacts(lowered, &candidate, s.symbols, nil); len(findings) > 0 {
			continue
		}
		// The lowering equals the Oak body as written …
		definition := s.verify(lowered, fn, current)
		if definition.Kind != asm.VerdictProven {
			continue
		}
		// … and equals the realization, so the two are equal.
		if s.verify(lowered, &candidate, current).Kind != asm.VerdictProven {
			continue
		}
		evidence := definition.Message
		if _, rest, found := strings.Cut(evidence, ": "); found {
			evidence = rest
		}
		return &nativeRealization{function: &candidate, spelling: template, evidence: evidence}
	}
	return nil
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
