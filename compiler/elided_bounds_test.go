package compiler

import (
	"encoding/json"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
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

func elidedBoundsModel(t *testing.T) *SemanticModel {
	t.Helper()
	model, err := New().WithSource("elided_bounds.oak", elidedBoundsProgram).WithNativeBodies().Check().Get()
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
		TypeChecker:        model.TypeChecker,
		NativeElidedBounds: map[string][]asm.ElidedBoundsClaim{"sum": claims},
		NativeElidedGuards: map[string]int{"sum": model.NativeElidedGuards["sum"]},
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
	if _, err := New().WithSource("elided_bounds.oak", elidedBoundsProgram).WithVerifiedProfile().EmitC().Get(); err != nil {
		t.Fatalf("verified build with proved elision: %v", err)
	}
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
			TypeChecker:        model.TypeChecker,
			NativeElidedBounds: map[string][]asm.ElidedBoundsClaim{},
			NativeElidedGuards: map[string]int{},
		}
		if err := comp.verifiedProfile(&LoweredProgram{Model: empty}); err != nil {
			t.Fatalf("empty elision set rejected: %v", err)
		}
	})
}
