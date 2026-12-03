package typechecker

import (
	"runtime"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/object"
)

func patternAnalysisChecker() *TypeChecker {
	env := object.NewEnvironment()
	env.SetADTType("OptionBool", &object.ADTType{
		Name: "OptionBool",
		Variants: []*object.ADTVariantDef{
			{Name: "Some", Payload: "Bool"},
			{Name: "None"},
		},
	})
	env.SetADTType("Inner", &object.ADTType{
		Name: "Inner",
		Variants: []*object.ADTVariantDef{
			{Name: "A"},
			{Name: "B"},
		},
	})
	env.SetADTType("Outer", &object.ADTType{
		Name: "Outer",
		Variants: []*object.ADTVariantDef{
			{Name: "Wrap", Payload: "Inner"},
			{Name: "Empty"},
		},
	})
	env.SetADTType("Void", &object.ADTType{Name: "Void"})
	return New(env)
}

func variantPattern(name string, payload ast.Pattern) *ast.VariantPattern {
	return &ast.VariantPattern{
		Variant: &ast.Identifier{Value: name},
		Payload: payload,
	}
}

func boolPattern(value bool) *ast.LiteralPattern {
	return &ast.LiteralPattern{Value: &ast.Boolean{Value: value}}
}

func wildcardPattern() *ast.WildcardPattern { return &ast.WildcardPattern{} }

func arm(pattern ast.Pattern) *ast.MatchArm {
	return &ast.MatchArm{Pattern: pattern, Body: &ast.IntegerLiteral{Value: 0}}
}

func TestPatternAnalysisProducesNestedCounterexample(t *testing.T) {
	tc := patternAnalysisChecker()
	expr := &ast.MatchExpression{
		Scrutinee: &ast.Identifier{Value: "x"},
		Arms: []*ast.MatchArm{
			arm(variantPattern("Some", boolPattern(true))),
			arm(variantPattern("None", nil)),
		},
	}

	analysis := tc.analyzeMatch(expr, &ADTType{Name: "OptionBool"})
	if !analysis.Reliable {
		t.Fatal("valid patterns should produce reliable coverage")
	}
	if len(analysis.Missing) != 1 || analysis.Missing[0] != ".Some(false)" {
		t.Fatalf("missing = %#v, want [.Some(false)]", analysis.Missing)
	}
	if got := analysis.Arms[0].Refinements; len(got) != 1 || got[0].Subject != "x" || got[0].Constructor != "Some" {
		t.Fatalf("refinements = %#v", got)
	}
}

func TestPatternAnalysisNestedADTCanBecomeExhaustive(t *testing.T) {
	tc := patternAnalysisChecker()
	expr := &ast.MatchExpression{Arms: []*ast.MatchArm{
		arm(variantPattern("Wrap", variantPattern("A", nil))),
		arm(variantPattern("Wrap", variantPattern("B", nil))),
		arm(variantPattern("Empty", nil)),
	}}

	analysis := tc.analyzeMatch(expr, &ADTType{Name: "Outer"})
	if len(analysis.Missing) != 0 {
		t.Fatalf("unexpected missing cases: %#v", analysis.Missing)
	}
	for i, state := range analysis.Arms {
		if !state.Reachable {
			t.Fatalf("arm %d unexpectedly unreachable: %#v", i, state)
		}
	}
}

func TestPatternAnalysisDetectsRedundantArm(t *testing.T) {
	tc := patternAnalysisChecker()
	expr := &ast.MatchExpression{Arms: []*ast.MatchArm{
		arm(variantPattern("Some", wildcardPattern())),
		arm(variantPattern("Some", boolPattern(true))),
		arm(variantPattern("None", nil)),
	}}

	analysis := tc.analyzeMatch(expr, &ADTType{Name: "OptionBool"})
	if !analysis.Arms[1].Redundant || analysis.Arms[1].Reachable {
		t.Fatalf("second arm should be redundant: %#v", analysis.Arms[1])
	}
	if len(analysis.Missing) != 0 {
		t.Fatalf("unexpected missing cases: %#v", analysis.Missing)
	}
}

func TestPatternAnalysisUsesRefinedConstructorUniverse(t *testing.T) {
	tc := patternAnalysisChecker()
	expr := &ast.MatchExpression{Arms: []*ast.MatchArm{
		arm(variantPattern("None", nil)),
		arm(variantPattern("Some", wildcardPattern())),
	}}

	analysis := tc.analyzeMatch(expr, &NarrowedADTVariantType{ADTName: "OptionBool", VariantName: "Some"})
	if !analysis.Arms[0].Impossible || analysis.Arms[0].Reachable {
		t.Fatalf("None arm should be impossible after Some refinement: %#v", analysis.Arms[0])
	}
	if !analysis.Arms[1].Reachable {
		t.Fatalf("Some arm should remain reachable: %#v", analysis.Arms[1])
	}
	if len(analysis.Missing) != 0 {
		t.Fatalf("unexpected missing cases: %#v", analysis.Missing)
	}
}

func TestPatternAnalysisEmptyReachableSpaceIsExhaustive(t *testing.T) {
	tc := patternAnalysisChecker()
	coverage := newCoverageNode(&ADTType{Name: "Void"})
	if !tc.coverageComplete(coverage) {
		t.Fatal("empty semantic case space must be vacuously exhaustive")
	}
	if missing := tc.coverageWitnesses(coverage, 4); len(missing) != 0 {
		t.Fatalf("empty case space has counterexamples: %#v", missing)
	}
}

func TestInvalidPatternSuppressesDerivativeExhaustiveness(t *testing.T) {
	tc := patternAnalysisChecker()
	expr := &ast.MatchExpression{Arms: []*ast.MatchArm{
		arm(variantPattern("Some", &ast.LiteralPattern{Value: &ast.StringLiteral{Value: "wrong"}})),
	}}
	analysis := tc.analyzeMatch(expr, &ADTType{Name: "OptionBool"})
	if analysis.Reliable {
		t.Fatal("type-invalid payload pattern must make coverage unreliable")
	}
	tc.emitMatchAnalysisDiagnostics(expr, analysis)
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeMatchNonExhaustive {
			t.Fatalf("invalid pattern caused derivative exhaustiveness diagnostic: %#v", d)
		}
	}
}

func TestPatternDiagnosticsCarryCounterexamplesAndUnnecessaryTags(t *testing.T) {
	tc := patternAnalysisChecker()
	expr := &ast.MatchExpression{Arms: []*ast.MatchArm{
		arm(variantPattern("Some", wildcardPattern())),
		arm(variantPattern("Some", boolPattern(true))),
	}}
	analysis := tc.analyzeMatch(expr, &ADTType{Name: "OptionBool"})
	tc.emitMatchAnalysisDiagnostics(expr, analysis)

	var sawMissing, sawRedundant bool
	for _, d := range tc.Diagnostics() {
		switch d.Code {
		case CodeMatchNonExhaustive:
			sawMissing = true
			data, ok := d.Data.(map[string]interface{})
			if !ok {
				t.Fatalf("counterexample data missing: %#v", d.Data)
			}
			cases, ok := data["counterexamples"].([]string)
			if !ok || len(cases) != 1 || cases[0] != ".None" {
				t.Fatalf("counterexamples = %#v", data["counterexamples"])
			}
		case CodeMatchRedundantArm:
			sawRedundant = true
			if d.Severity != diagnostic.SeverityWarning {
				t.Fatalf("redundant arm severity = %v", d.Severity)
			}
			if len(d.Tags) != 1 || d.Tags[0] != diagnostic.TagUnnecessary {
				t.Fatalf("redundant tags = %#v", d.Tags)
			}
		}
	}
	if !sawMissing || !sawRedundant {
		t.Fatalf("diagnostics = %#v", tc.Diagnostics())
	}
}

// An arm that does not count leaves the coverage as it was: the pattern
// is applied to the coverage tree itself and what it changed is taken
// back (undoCoverage), where the tree used to be copied for every arm. The
// arms below are malformed, impossible or redundant under what the arms
// before them cover; each is applied and taken back, and the tree is
// compared with a copy made before it, constructor by constructor and
// literal by literal. An arm that counts is then kept.
func TestCoverageOfAnArmThatDoesNotCountIsTakenBack(t *testing.T) {
	tc := patternAnalysisChecker()
	var copyOf func(*coverageNode) *coverageNode
	copyOf = func(node *coverageNode) *coverageNode {
		clone := newCoverageNode(node.typ)
		clone.full = node.full
		for name, child := range node.constructors {
			clone.constructors[name] = copyOf(child)
		}
		for literal, covered := range node.literals {
			clone.literals[literal] = covered
		}
		return clone
	}
	var same func(a, b *coverageNode) bool
	same = func(a, b *coverageNode) bool {
		if a.full != b.full || len(a.constructors) != len(b.constructors) || len(a.literals) != len(b.literals) {
			return false
		}
		for name, child := range a.constructors {
			if other, has := b.constructors[name]; !has || !same(child, other) {
				return false
			}
		}
		for literal, covered := range a.literals {
			if b.literals[literal] != covered {
				return false
			}
		}
		return true
	}

	outer := newCoverageNode(&ADTType{Name: "Outer"})
	var changes []coverageChange
	keep := func(pattern ast.Pattern) {
		changes = changes[:0]
		if changed, possible, valid := tc.applyCoverage(outer, pattern, &changes); !changed || !possible || !valid {
			t.Fatalf("an arm that counts: changed %v, possible %v, valid %v", changed, possible, valid)
		}
	}
	back := func(name string, pattern ast.Pattern, wantChanged, wantValid bool) {
		before := copyOf(outer)
		changes = changes[:0]
		changed, _, valid := tc.applyCoverage(outer, pattern, &changes)
		if changed != wantChanged || valid != wantValid {
			t.Errorf("%s: changed %v, valid %v, want %v and %v", name, changed, valid, wantChanged, wantValid)
		}
		undoCoverage(changes)
		if !same(outer, before) {
			t.Errorf("%s: the coverage is not what it was before the arm", name)
		}
	}

	// A payload of the wrong kind under a constructor not yet seen: the
	// constructor's node is made for it and goes with it.
	back("a malformed payload", variantPattern("Wrap", boolPattern(true)), false, false)
	if _, made := outer.constructors["Wrap"]; made {
		t.Error("a constructor's node is left behind by a malformed arm")
	}
	// An arm that would count, applied and taken back.
	back("an arm taken back", variantPattern("Wrap", variantPattern("A", nil)), true, true)
	keep(variantPattern("Wrap", variantPattern("A", nil)))
	back("a redundant arm", variantPattern("Wrap", variantPattern("A", nil)), false, true)
	back("a second arm taken back", variantPattern("Wrap", variantPattern("B", nil)), true, true)
	back("a catch-all taken back", wildcardPattern(), true, true)
	keep(variantPattern("Wrap", variantPattern("B", nil)))
	keep(variantPattern("Empty", nil))
	if !tc.coverageComplete(outer) {
		t.Error("the arms that count do not cover the type")
	}

	// A literal of a Bool payload, and one already covered.
	option := newCoverageNode(&ADTType{Name: "OptionBool"})
	outer = option
	keep(variantPattern("Some", boolPattern(true)))
	back("a covered literal", variantPattern("Some", boolPattern(true)), false, true)
	back("the other literal taken back", variantPattern("Some", boolPattern(false)), true, true)
	if tc.coverageComplete(option) || len(option.constructors["Some"].literals) != 1 {
		t.Error("a literal that was taken back is still covered")
	}
}

// A match of many arms costs its arms: the coverage of the arms before is
// not copied for each. The test counts the bytes one analysis allocates
// for a match of n literal arms and of four times as many, and holds the
// second under eight times the first: the table of the literals grows by
// doubling, which is more than four times for four times the arms, and a
// copy of it for each arm is sixteen times.
func TestMatchAnalysisCostsItsArms(t *testing.T) {
	tc := patternAnalysisChecker()
	match := func(n int) *ast.MatchExpression {
		expr := &ast.MatchExpression{Scrutinee: &ast.Identifier{Value: "x"}}
		for i := 0; i < n; i++ {
			expr.Arms = append(expr.Arms, arm(&ast.LiteralPattern{Value: &ast.IntegerLiteral{Value: int64(i)}}))
		}
		expr.Arms = append(expr.Arms, arm(wildcardPattern()))
		return expr
	}
	allocated := func(n int) uint64 {
		expr := match(n)
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		analysis := tc.analyzeMatch(expr, &PrimitiveType{Name: "u32"})
		runtime.ReadMemStats(&after)
		if len(analysis.Missing) != 0 || !analysis.Reliable || !analysis.Arms[n].Reachable {
			t.Fatalf("a match of %d literal arms and a catch-all: %v missing, reliable %v", n, analysis.Missing, analysis.Reliable)
		}
		return after.TotalAlloc - before.TotalAlloc
	}
	const small, large = 500, 2000
	few, many := allocated(small), allocated(large)
	t.Logf("%d bytes for %d arms, %d for %d", few, small, many, large)
	if few == 0 || many > 8*few {
		t.Errorf("%d bytes allocated for %d arms and %d for %d: more than 8 times as many for four times the arms", few, small, many, large)
	}
}
