package asm

import (
	"encoding/json"
	"strings"
	"testing"
)

// The coverage bit is part of the function's stable lowering metadata.
func TestFunctionBoundsElisionCoverageJSON(t *testing.T) {
	got, err := json.Marshal(Function{BoundsElisionsAccounted: true})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(got), `"bounds_elisions_accounted":true`) {
		t.Fatalf("function JSON lacks bounds-elision coverage: %s", got)
	}
}

// The obligation's JSON shape is the stable contract between native lowering
// and the verified profile: the fields a checker needs to resolve the
// typechecker proof, and Missing when no such proof existed.
func TestElidedBoundsClaimJSONShape(t *testing.T) {
	claim := ElidedBoundsClaim{
		Function:    "sum",
		Token:       "[",
		Source:      "line 4:12",
		FactKind:    "index-in-extent",
		ProofID:     "index-in-extent:v:0:i",
		Proposition: "index-in-extent",
		Container:   "v",
		Extent:      4,
		Scope:       "line 4:12",
		Provenance:  "checked",
		Witness:     "i < len(v)",
		Missing:     false,
	}
	got, err := json.Marshal(claim)
	if err != nil {
		t.Fatal(err)
	}
	want := `{"function":"sum","token":"[","source":"line 4:12","fact_kind":"index-in-extent","proof_id":"index-in-extent:v:0:i","proposition":"index-in-extent","container":"v","extent":4,"scope":"line 4:12","provenance":"checked","witness":"i \u003c len(v)","missing":false}`
	if string(got) != want {
		t.Fatalf("claim JSON shape changed:\n got %s\nwant %s", got, want)
	}
	var roundTrip ElidedBoundsClaim
	if err := json.Unmarshal(got, &roundTrip); err != nil {
		t.Fatal(err)
	}
	if roundTrip != claim {
		t.Fatalf("round trip: got %+v want %+v", roundTrip, claim)
	}
}
