package typechecker

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/object"
)

func TestTypedResourceDoubleConsumeInsideUnsafeBlock(t *testing.T) {
	input := `
Handle: type = struct { id: u32 }
close: (h: Handle): () = {}
f: (h: Handle): () {
  unsafe {
    close(h)
    close(h)
  }
}`
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgramWithResources(program, resourceTestModel())

	got := resourceDiagnostics(tc)
	if len(got) != 1 {
		t.Fatalf("expected one OAK-B0111 diagnostic inside unsafe block, got %v (all errors: %v)", got, tc.Errors())
	}
}

func TestTypedResourceJoinPreservesUseAfterConsumeOnReboundAlias(t *testing.T) {
	input := `
Handle: type = struct { id: u32 }
open: (): Handle = Handle { id: 1 }
close: (h: Handle): () = {}
f: (h: Handle, flag: Bool): u32 {
  x: Handle = h
  flag ? {
    x = open()
    close(x)
  } | {
    close(x)
  }
  x.id
}`
	model := resourceTestModel()
	model.MarkOperation("open", ResourceOperation{ReturnsFresh: true})
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgramWithResources(program, model)

	got := resourceDiagnostics(tc)
	if len(got) == 0 {
		t.Fatalf("expected OAK-B0111 after join drops rebound alias provenance, got none (all errors: %v)", tc.Errors())
	}
}

func TestTypedResourceBreakChecksLoopScopedObligation(t *testing.T) {
	input := `
Handle: type = struct { id: u32 }
open: (): Handle = Handle { id: 1 }
close: (h: Handle): () = {}
f: (flag: Bool): () {
  i: u32 = 0
  while i < 1 {
    h: Handle = open()
    flag ? {
      break
    } | {
      close(h)
    }
    i = i + 1
  }
}`
	model := resourceTestModel()
	model.MarkOperation("open", ResourceOperation{ReturnsFresh: true})
	model.MarkOperation("close", ResourceOperation{Consumes: []int{0}, Terminal: true})
	model.MarkObligation("Handle", ResourceObligation{Terminal: []string{"Closed"}, Closers: []string{"close"}})
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgramWithResources(program, model)

	foundUnclosed := false
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeResourceUnclosed {
			foundUnclosed = true
			break
		}
	}
	if !foundUnclosed {
		t.Fatalf("expected %s when breaking out of loop with unclosed loop-local handle, got diagnostics: %v", CodeResourceUnclosed, tc.Diagnostics())
	}
}

func TestTypedResourceConditionalTailReturnDoesNotSuppressLeak(t *testing.T) {
	input := `
Handle: type = struct { id: u32 }
MaybeHandle: type = Some: Handle | None
open: (): Handle = Handle { id: 1 }
close: (h: Handle): () = {}
f: (take: Bool): MaybeHandle {
  h: Handle = open()
  take ? .Some(h) | .None
}`
	model := resourceTestModel()
	model.MarkOperation("open", ResourceOperation{ReturnsFresh: true})
	model.MarkOperation("close", ResourceOperation{Consumes: []int{0}, Terminal: true})
	model.MarkObligation("Handle", ResourceObligation{Terminal: []string{"Closed"}, Closers: []string{"close"}})
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgramWithResources(program, model)

	foundUnclosed := false
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeResourceUnclosed {
			foundUnclosed = true
			break
		}
	}
	if !foundUnclosed {
		t.Fatalf("expected %s when handle is only returned on one arm of tail conditional, got diagnostics: %v", CodeResourceUnclosed, tc.Diagnostics())
	}
}

func TestLocalFunctionParameterCaptureRejected(t *testing.T) {
	input := `
wrap: (f: (u32) -> u32): (u32) -> u32 {
  g := fn(x: u32): u32 = f(x)
  g
}`
	tc := setupTypeChecker(input)
	program := parseProgram(input)
	tc.CheckProgram(program)

	found := false
	for _, d := range tc.Diagnostics() {
		if d.Code == CodeClosureCaptureStorage {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("expected %s for closure capturing local function-typed parameter, got diagnostics: %v", CodeClosureCaptureStorage, tc.Diagnostics())
	}
}

func TestPatternAnalysisLiteralTagADTExhaustiveness(t *testing.T) {
	env := object.NewEnvironment()
	env.SetADTType("Status", &object.ADTType{
		Name: "Status",
		Variants: []*object.ADTVariantDef{
			{Name: "Ok", Literal: &object.Integer{Value: 200}},
			{Name: "NotFound", Literal: &object.Integer{Value: 404}},
		},
	})
	tc := New(env)

	// Without a wildcard arm, matching a primitive u32 against literal-tag ADT
	// variants must stay reliable and report non-exhaustive (missing wildcard).
	incomplete := &ast.MatchExpression{
		Scrutinee: &ast.Identifier{Value: "code"},
		Arms: []*ast.MatchArm{
			arm(variantPattern("Ok", nil)),
			arm(variantPattern("NotFound", nil)),
		},
	}
	analysis := tc.analyzeMatch(incomplete, &PrimitiveType{Name: "i32"})
	if !analysis.Reliable {
		t.Fatal("literal-tag ADT variant match on primitive scrutinee should be reliable")
	}
	if len(analysis.Missing) == 0 {
		t.Fatalf("expected missing wildcard counterexample for primitive match without fallback, got none")
	}

	// Duplicate literal-tag variant must be detected as redundant.
	duplicate := &ast.MatchExpression{
		Scrutinee: &ast.Identifier{Value: "code"},
		Arms: []*ast.MatchArm{
			arm(variantPattern("Ok", nil)),
			arm(variantPattern("Ok", nil)),
			arm(wildcardPattern()),
		},
	}
	dupAnalysis := tc.analyzeMatch(duplicate, &PrimitiveType{Name: "i32"})
	if !dupAnalysis.Reliable {
		t.Fatal("duplicate literal-tag ADT match should remain reliable")
	}
	if len(dupAnalysis.Missing) != 0 {
		t.Fatalf("expected exhaustive match with wildcard, missing: %v", dupAnalysis.Missing)
	}
	if len(dupAnalysis.Arms) != 3 || !dupAnalysis.Arms[1].Redundant {
		t.Fatalf("expected second .Ok arm to be flagged redundant, got arms: %#v", dupAnalysis.Arms)
	}
}

func TestSubstitutionApplyVariablePreservesOuterBindings(t *testing.T) {
	outerVar := &TypeVar{ID: 100}
	innerVar := &TypeVar{ID: 101}
	mono := Substitution{
		innerVar: &ArrayType{ElementType: outerVar, IsSlice: true},
	}
	innerVar.Monomorphic = mono

	outerSub := Substitution{
		outerVar: &PrimitiveType{Name: "u32"},
	}

	got := outerSub.Apply(innerVar)
	arr, ok := got.(*ArrayType)
	if !ok || arr.ElementType == nil || !strings.EqualFold(arr.ElementType.String(), "u32") {
		t.Fatalf("expected []u32 after applying outer substitution through persistent monomorphic solution, got %v", got)
	}
}
