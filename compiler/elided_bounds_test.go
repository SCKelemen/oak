package compiler

import (
	"encoding/json"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/nativegen"
	"github.com/SCKelemen/oak/target"
)

const elidedBoundsProgram = `
sum: (v: []u64): u64 {
  total: u64 = 0
  i: u32 = 0
  while i < len(v) {
    total = total + v[i]
    i = i + u32(1)
  }
  total
}

main: (): i32 = 0
`

// elidedBoundsCompilation targets a native assembler lane explicitly: the
// obligations are a property of native lowering, and a host without a lane
// (amd64) would lower nothing and make the tests vacuous.
func elidedBoundsCompilation() Compilation {
	return New().WithSource("elided_bounds.oak", elidedBoundsProgram).
		WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64})
}

func elidedBoundsModel(t *testing.T) *SemanticModel {
	t.Helper()
	model, err := elidedBoundsCompilation().WithNativeBodies().Check().Get()
	if err != nil {
		t.Fatalf("lowering failed: %v", err)
	}
	return model
}

// elidedOnlyModel keeps the obligations and the typechecker's proof table,
// leaving the other verified-profile gates out of the focused test.
func elidedOnlyModel(model *SemanticModel) *SemanticModel {
	claims := append([]asm.ElidedBoundsClaim(nil), model.NativeElidedBounds["sum"]...)
	return &SemanticModel{
		TypeChecker:                   model.TypeChecker,
		NativeElidedBounds:            map[string][]asm.ElidedBoundsClaim{"sum": claims},
		NativeElidedGuards:            map[string]int{"sum": model.NativeElidedGuards["sum"]},
		NativeBoundsElisionsAccounted: map[string]bool{"sum": true},
	}
}

func TestElidedBoundsClaimEmitted(t *testing.T) {
	model := elidedBoundsModel(t)
	claims := model.NativeElidedBounds["sum"]
	if len(claims) == 0 {
		t.Fatal("eliding a proved index emitted no obligation")
	}
	if got := model.NativeElidedGuards["sum"]; got != len(claims) {
		t.Fatalf("elision count %d does not match %d obligation(s)", got, len(claims))
	}
	if !model.NativeBoundsElisionsAccounted["sum"] {
		t.Fatal("ordinary native lowering did not account for bounds elision")
	}
	accounted := false
	for _, fn := range model.AsmFunctions {
		if fn.Signature != nil && fn.Signature.Name.Value == "sum" && fn.BoundsElisionsAccounted {
			accounted = true
		}
	}
	if !accounted {
		t.Fatal("asm.Function does not carry bounds-elision coverage")
	}
	for _, claim := range claims {
		if claim.Function != "sum" {
			t.Errorf("claim function = %q, want sum", claim.Function)
		}
		if claim.Source == "" {
			t.Error("claim has no source position")
		}
		if claim.Missing {
			t.Errorf("proved access emitted a missing claim: %+v", claim)
		}
		if claim.ProofID == "" || claim.Proposition == "" || claim.Witness == "" {
			t.Errorf("claim does not carry its typechecker proof: %+v", claim)
		}
	}
}

func TestElidedBoundsManifestStable(t *testing.T) {
	a := asm.ElidedBoundsClaim{Function: "alpha", Source: "line 2:3", FactKind: "index-in-extent", ProofID: "a", Proposition: "index-in-extent", Scope: "line 2:3", Provenance: "checked", Witness: "i < len(v)"}
	b := asm.ElidedBoundsClaim{Function: "alpha", Source: "line 1:2", FactKind: "index-in-extent", ProofID: "b", Proposition: "index-in-extent", Scope: "line 1:2", Provenance: "checked", Witness: "i < len(v)"}
	first, err := NewElidedBoundsManifest([]asm.ElidedBoundsClaim{a, b}).JSON()
	if err != nil {
		t.Fatal(err)
	}
	second, err := NewElidedBoundsManifest([]asm.ElidedBoundsClaim{b, a}).JSON()
	if err != nil {
		t.Fatal(err)
	}
	if string(first) != string(second) {
		t.Fatalf("manifest order depends on input order:\n%s\n%s", first, second)
	}
	var manifest struct {
		Version int                     `json:"version"`
		Claims  []asm.ElidedBoundsClaim `json:"claims"`
	}
	if err := json.Unmarshal(first, &manifest); err != nil {
		t.Fatal(err)
	}
	if manifest.Version != ElidedBoundsManifestVersion {
		t.Fatalf("version = %d", manifest.Version)
	}
	if len(manifest.Claims) != 2 || manifest.Claims[0].ProofID != "b" || manifest.Claims[1].ProofID != "a" {
		t.Fatalf("claims are not in stable source order: %+v", manifest.Claims)
	}
	empty, err := NewElidedBoundsManifest(nil).JSON()
	if err != nil {
		t.Fatal(err)
	}
	if string(empty) != `{"version":1,"claims":[]}` {
		t.Fatalf("empty manifest = %s", empty)
	}
}

func TestVerifiedElidedBoundsBuild(t *testing.T) {
	comp := elidedBoundsCompilation().WithVerifiedProfile()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("lowering failed: %v", err)
	}
	claims := model.NativeElidedBounds["sum"]
	if len(claims) == 0 {
		t.Fatal("verified build test is vacuous: the real lowering emitted no obligation")
	}
	if got := model.NativeElidedGuards["sum"]; got != len(claims) {
		t.Fatalf("elision count %d does not match %d obligation(s)", got, len(claims))
	}
	if !model.NativeBoundsElisionsAccounted["sum"] {
		t.Fatal("real native lowering did not account for bounds elision")
	}
	if _, err := comp.EmitC().Get(); err != nil {
		t.Fatalf("verified build with proved elision: %v", err)
	}
}

func TestVerifiedProfileBoundsElisionCoverage(t *testing.T) {
	comp := New().WithVerifiedProfile()
	model := func(accounted map[string]bool) *SemanticModel {
		return &SemanticModel{
			NativeVerdicts:                map[string]asm.Verdict{"f": {Kind: asm.VerdictProven}},
			NativeBoundsElisionsAccounted: accounted,
		}
	}

	t.Run("unaccounted zero-elision function rejected", func(t *testing.T) {
		err := comp.verifiedProfile(&LoweredProgram{Model: model(nil)})
		if err == nil || !strings.Contains(err.Error(), "does not account for bounds-check elision") {
			t.Fatalf("unaccounted zero-elision function: err = %v", err)
		}
	})

	t.Run("accounted zero-elision function accepted", func(t *testing.T) {
		if err := comp.verifiedProfile(&LoweredProgram{Model: model(map[string]bool{"f": true})}); err != nil {
			t.Fatalf("accounted zero-elision function rejected: %v", err)
		}
	})

	t.Run("UseOptIR-style unaccounted function rejected", func(t *testing.T) {
		err := comp.verifiedProfile(&LoweredProgram{Model: model(map[string]bool{"f": false})})
		if err == nil || !strings.Contains(err.Error(), "does not account for bounds-check elision") {
			t.Fatalf("UseOptIR-style unaccounted function: err = %v", err)
		}
	})

	t.Run("demoted unaccounted function adds no coverage refusal", func(t *testing.T) {
		demoted := &SemanticModel{
			NativeVerdicts:                map[string]asm.Verdict{},
			NativeFallbacks:               map[string]string{"f": "left to the C backend"},
			NativeBoundsElisionsAccounted: map[string]bool{"f": false},
		}
		if refused := demoted.boundsElisionsUnaccounted(); len(refused) != 0 {
			t.Fatalf("fallback function is still unaccounted: %v", refused)
		}
		err := comp.verifiedProfile(&LoweredProgram{Model: demoted})
		if err == nil || !strings.Contains(err.Error(), "left to the C backend") {
			t.Fatalf("demoted function should still be named by the fallback gate: %v", err)
		}
		if strings.Contains(err.Error(), "does not account for bounds-check elision") {
			t.Fatalf("demoted function still causes a coverage refusal: %v", err)
		}
	})
}

func TestVerifiedProfileElidedBounds(t *testing.T) {
	model := elidedBoundsModel(t)
	comp := New().WithVerifiedProfile()

	t.Run("matching proof accepted", func(t *testing.T) {
		if err := comp.verifiedProfile(&LoweredProgram{Model: elidedOnlyModel(model)}); err != nil {
			t.Fatalf("matching obligation rejected: %v", err)
		}
	})

	t.Run("missing obligation rejected", func(t *testing.T) {
		focused := elidedOnlyModel(model)
		focused.NativeElidedBounds["sum"] = nil
		err := comp.verifiedProfile(&LoweredProgram{Model: focused})
		if err == nil || !strings.Contains(err.Error(), "lack proof obligations") {
			t.Fatalf("missing obligation: err = %v", err)
		}
	})

	t.Run("unproved obligation rejected", func(t *testing.T) {
		focused := elidedOnlyModel(model)
		focused.NativeElidedBounds["sum"][0].Missing = true
		err := comp.verifiedProfile(&LoweredProgram{Model: focused})
		if err == nil || !strings.Contains(err.Error(), "no independent typechecker proof") {
			t.Fatalf("unproved obligation: err = %v", err)
		}
	})

	t.Run("tampered obligation rejected", func(t *testing.T) {
		focused := elidedOnlyModel(model)
		focused.NativeElidedBounds["sum"][0].Witness += " tampered"
		err := comp.verifiedProfile(&LoweredProgram{Model: focused})
		if err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Fatalf("tampered obligation: err = %v", err)
		}
	})

	t.Run("tampered token rejected", func(t *testing.T) {
		focused := elidedOnlyModel(model)
		focused.NativeElidedBounds["sum"][0].Token = "not-the-access"
		err := comp.verifiedProfile(&LoweredProgram{Model: focused})
		if err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Fatalf("tampered token: err = %v", err)
		}
	})

	t.Run("tampered source rejected", func(t *testing.T) {
		focused := elidedOnlyModel(model)
		focused.NativeElidedBounds["sum"][0].Source = "line 99:1"
		err := comp.verifiedProfile(&LoweredProgram{Model: focused})
		if err == nil || !strings.Contains(err.Error(), "does not match") {
			t.Fatalf("tampered source: err = %v", err)
		}
	})

	t.Run("unknown proof rejected", func(t *testing.T) {
		focused := elidedOnlyModel(model)
		focused.NativeElidedBounds["sum"][0].ProofID = "not-a-proof"
		err := comp.verifiedProfile(&LoweredProgram{Model: focused})
		if err == nil || !strings.Contains(err.Error(), "not in the typechecker's proofs") {
			t.Fatalf("unknown proof: err = %v", err)
		}
	})

	t.Run("no claims accepted", func(t *testing.T) {
		empty := &SemanticModel{
			TypeChecker:                   model.TypeChecker,
			NativeElidedBounds:            map[string][]asm.ElidedBoundsClaim{},
			NativeElidedGuards:            map[string]int{},
			NativeBoundsElisionsAccounted: map[string]bool{},
		}
		if err := comp.verifiedProfile(&LoweredProgram{Model: empty}); err != nil {
			t.Fatalf("empty elision set rejected: %v", err)
		}
	})
}

// The OptIR selector has no elision instrumentation, so a verified-profile
// build does not waive coverage for an OptIR candidate: selection falls
// back to the ordinary instrumented native lowering, which accounts for
// the elisions it makes.
func TestOptIRBoundsElisionCoverage(t *testing.T) {
	requireArm64Host(t)
	comp := New().WithSource("native_optir.oak", nativeOptIRProgram).WithVerifiedProfile()
	model, err := comp.Check().Get()
	if err != nil {
		t.Fatalf("lowering failed: %v", err)
	}
	var selected *asm.Function
	for _, fn := range model.AsmFunctions {
		if fn.Name == "common" {
			selected = fn
			break
		}
	}
	if selected == nil {
		t.Fatal("the function was not lowered")
	}
	if nativegen.OptIRLowered(selected) != 0 {
		t.Fatal("verified profile kept an unaccounted OptIR-selected body")
	}
	if !selected.BoundsElisionsAccounted {
		t.Fatal("fallback native body does not account for bounds elision")
	}
	if !model.NativeBoundsElisionsAccounted["common"] {
		t.Fatal("model does not carry the fallback body's coverage")
	}
	if _, err := comp.EmitExecutable().Get(); err != nil {
		t.Fatalf("verified build through instrumented native lowering: %v", err)
	}
}
