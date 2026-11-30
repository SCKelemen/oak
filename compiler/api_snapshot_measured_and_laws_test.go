package compiler

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/packageapi"
)

// types-as-proofs F6 (measured constant ranges): a public measured constant's
// inclusive range is part of the public API snapshot. Widening, narrowing,
// shifting, removing, or adding a measured clause is Major; changing the
// pinned default within the same range or changing a private measured constant
// stays Patch.
func TestAPISnapshotMeasuredConstantRanges(t *testing.T) {
	baseSrc := `
pub GROUPS: u32 (measured: 1, 8) = 1
pub DEPTH: i32 (measured: -4, 4) = -1
pub LIMIT: u32 = 8
hidden_knob: u32 (measured: 1, 8) = 4
`
	base := mustPackageSnapshot(t, baseSrc)

	if got := base.Exports["GROUPS"]; got.Kind != "value" || got.Type != "u32 (measured: 1, 8)" {
		t.Fatalf("GROUPS export = %+v, want value with u32 (measured: 1, 8)", got)
	}
	if got := base.Exports["DEPTH"]; got.Kind != "value" || got.Type != "i32 (measured: -4, 4)" {
		t.Fatalf("DEPTH export = %+v, want value with i32 (measured: -4, 4)", got)
	}
	if got := base.Exports["LIMIT"]; got.Kind != "value" || got.Type != "u32" {
		t.Fatalf("LIMIT export = %+v, want plain u32 value", got)
	}
	if _, leaked := base.Exports["hidden_knob"]; leaked {
		t.Fatalf("private measured constant leaked into snapshot: %+v", base.Exports["hidden_knob"])
	}

	// Patch edits: changing the pinned default inside the same range and
	// editing a private measured constant remain Patch.
	patchPinned := strings.Replace(baseSrc, "pub GROUPS: u32 (measured: 1, 8) = 1", "pub GROUPS: u32 (measured: 1, 8) = 4", 1)
	if report := packageapi.Compare(base, mustPackageSnapshot(t, patchPinned)); report.Required != packageapi.Patch {
		t.Fatalf("pinned value change within same measured range must be patch, got %+v", report)
	}
	patchPrivate := strings.Replace(baseSrc, "hidden_knob: u32 (measured: 1, 8) = 4", "hidden_knob: u32 (measured: 1, 16) = 8", 1)
	if report := packageapi.Compare(base, mustPackageSnapshot(t, patchPrivate)); report.Required != packageapi.Patch {
		t.Fatalf("private measured constant range change must be patch, got %+v", report)
	}

	majorCases := []struct {
		name   string
		mutate func(string) string
		export string
	}{
		{
			name: "widen upper bound",
			mutate: func(s string) string {
				return strings.Replace(s, "pub GROUPS: u32 (measured: 1, 8) = 1", "pub GROUPS: u32 (measured: 1, 16) = 1", 1)
			},
			export: "GROUPS",
		},
		{
			name: "narrow lower bound",
			mutate: func(s string) string {
				return strings.Replace(s, "pub GROUPS: u32 (measured: 1, 8) = 1", "pub GROUPS: u32 (measured: 2, 8) = 2", 1)
			},
			export: "GROUPS",
		},
		{
			name: "change signed negative lower bound",
			mutate: func(s string) string {
				return strings.Replace(s, "pub DEPTH: i32 (measured: -4, 4) = -1", "pub DEPTH: i32 (measured: -8, 4) = -1", 1)
			},
			export: "DEPTH",
		},
		{
			name: "remove measured clause",
			mutate: func(s string) string {
				return strings.Replace(s, "pub GROUPS: u32 (measured: 1, 8) = 1", "pub GROUPS: u32 = 1", 1)
			},
			export: "GROUPS",
		},
		{
			name: "add measured clause to ordinary constant",
			mutate: func(s string) string {
				return strings.Replace(s, "pub LIMIT: u32 = 8", "pub LIMIT: u32 (measured: 1, 16) = 8", 1)
			},
			export: "LIMIT",
		},
	}

	for _, tc := range majorCases {
		t.Run(tc.name, func(t *testing.T) {
			next := mustPackageSnapshot(t, tc.mutate(baseSrc))
			report := packageapi.Compare(base, next)
			if report.Required != packageapi.Major {
				t.Fatalf("required = %s, want major (changes=%+v, base=%+v, next=%+v)", report.Required, report.Changes, base.Exports[tc.export], next.Exports[tc.export])
			}
			found := false
			for _, ch := range report.Changes {
				if ch.Name == tc.export && ch.Level == packageapi.Major {
					found = true
				}
			}
			if !found {
				t.Fatalf("expected major change on %q, got %+v", tc.export, report.Changes)
			}
		})
	}
}

// types-as-proofs F6 (declared law clauses): laws on public functions and
// operators are exported as Kind "law" entries so removing, weakening, or
// changing a law is Major, reordering laws or refactoring bodies is Patch,
// and adding a new law is Minor.
func TestAPISnapshotDeclaredLaws(t *testing.T) {
	baseSrc := `
pub Vec: type = struct { x: u32, y: u32 }
pub vec_zero: (): Vec = Vec { x: u32(0), y: u32(0) }
pub vec_one: (): Vec = Vec { x: u32(1), y: u32(1) }

pub merge: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)) } = a | b
pub operator(+) add: (a: Vec, b: Vec): Vec laws { associative, commutative, identity(vec_zero()), idempotent } = Vec { x: a.x | b.x, y: a.y | b.y }
hidden_join: (a: u32, b: u32): u32 laws { associative, commutative } = a | b
`
	base := mustPackageSnapshot(t, baseSrc)

	// Plain function keeps its own signature intact and exports each law.
	if got := base.Exports["merge"]; got.Kind != "function" || got.Type != "fn(u32,u32)->u32" {
		t.Fatalf("merge export = %+v", got)
	}
	if got := base.Exports["merge::law::associative"]; got.Kind != "law" || got.Type != "law(associative): fn(u32,u32)->u32" {
		t.Fatalf("merge::law::associative = %+v", got)
	}
	if got := base.Exports["merge::law::commutative"]; got.Kind != "law" || got.Type != "law(commutative): fn(u32,u32)->u32" {
		t.Fatalf("merge::law::commutative = %+v", got)
	}
	if got := base.Exports["merge::law::identity"]; got.Kind != "law" || got.Type != "law(identity(u32(0))): fn(u32,u32)->u32" {
		t.Fatalf("merge::law::identity = %+v", got)
	}

	// Operator laws include the operator symbol and identity expression.
	if got := base.Exports["add::law::associative"]; got.Kind != "law" || got.Type != "law(associative): operator(+) fn(Vec,Vec)->Vec" {
		t.Fatalf("add::law::associative = %+v", got)
	}
	if got := base.Exports["add::law::identity"]; got.Kind != "law" || got.Type != "law(identity(vec_zero())): operator(+) fn(Vec,Vec)->Vec" {
		t.Fatalf("add::law::identity = %+v", got)
	}
	if got := base.Exports["add::law::idempotent"]; got.Kind != "law" || got.Type != "law(idempotent): operator(+) fn(Vec,Vec)->Vec" {
		t.Fatalf("add::law::idempotent = %+v", got)
	}

	// Private function's laws never leak into the snapshot.
	for name := range base.Exports {
		if strings.HasPrefix(name, "hidden_join") {
			t.Fatalf("private function or law leaked into snapshot: %s", name)
		}
	}

	// Patch edits: body-only refactor, reordering laws, whitespace inside
	// identity argument, and removing laws from a private function remain Patch.
	patchSrc := strings.Replace(baseSrc, "laws { associative, commutative, identity(u32(0)) } = a | b", "laws { identity( u32( 0 ) ), commutative, associative } = b | a", 1)
	patchSrc = strings.Replace(patchSrc, "hidden_join: (a: u32, b: u32): u32 laws { associative, commutative } = a | b", "hidden_join: (a: u32, b: u32): u32 = a | b", 1)
	if report := packageapi.Compare(base, mustPackageSnapshot(t, patchSrc)); report.Required != packageapi.Patch {
		t.Fatalf("body refactor + law reorder must be patch, got %+v", report)
	}

	// Minor edit: adding a new law strengthens the contract.
	minorSrc := strings.Replace(baseSrc, "laws { associative, commutative, identity(u32(0)) }", "laws { associative, commutative, identity(u32(0)), idempotent }", 1)
	if report := packageapi.Compare(base, mustPackageSnapshot(t, minorSrc)); report.Required != packageapi.Minor {
		t.Fatalf("adding a new law must be minor, got %+v", report)
	}

	majorCases := []struct {
		name   string
		mutate func(string) string
		export string
	}{
		{
			name: "remove all laws from public function",
			mutate: func(s string) string {
				return strings.Replace(s, " laws { associative, commutative, identity(u32(0)) }", "", 1)
			},
			export: "merge::law::associative",
		},
		{
			name: "remove one law from public function",
			mutate: func(s string) string {
				return strings.Replace(s, "laws { associative, commutative, identity(u32(0)) }", "laws { associative, identity(u32(0)) }", 1)
			},
			export: "merge::law::commutative",
		},
		{
			name: "change identity element on public function",
			mutate: func(s string) string {
				return strings.Replace(s, "identity(u32(0))", "identity(u32(1))", 1)
			},
			export: "merge::law::identity",
		},
		{
			name: "remove law from public operator",
			mutate: func(s string) string {
				return strings.Replace(s, "laws { associative, commutative, identity(vec_zero()), idempotent }", "laws { associative, commutative, identity(vec_zero()) }", 1)
			},
			export: "add::law::idempotent",
		},
		{
			name: "change identity element on public operator",
			mutate: func(s string) string {
				return strings.Replace(s, "identity(vec_zero())", "identity(vec_one())", 1)
			},
			export: "add::law::identity",
		},
		{
			name: "change operator symbol on public operator with laws",
			mutate: func(s string) string {
				return strings.Replace(s, "pub operator(+) add:", "pub operator(*) add:", 1)
			},
			export: "add::law::associative",
		},
	}

	for _, tc := range majorCases {
		t.Run(tc.name, func(t *testing.T) {
			next := mustPackageSnapshot(t, tc.mutate(baseSrc))
			report := packageapi.Compare(base, next)
			if report.Required != packageapi.Major {
				t.Fatalf("required = %s, want major (changes=%+v)", report.Required, report.Changes)
			}
			found := false
			for _, ch := range report.Changes {
				if ch.Name == tc.export && ch.Level == packageapi.Major {
					found = true
				}
			}
			if !found {
				t.Fatalf("expected major change on %q, got %+v", tc.export, report.Changes)
			}
		})
	}
}

// End-to-end reproduction of types-as-proofs F6 across a full module:
// Slot refinement, GROUPS measured range, merge laws, step forbids, and
// bounded theorem are all captured; sealed imports of functions with laws
// stay compatible; VerifyArchiveAPI round-trips deterministically; and
// nested modules preserve measured ranges and laws with clean spelling.
func TestModuleAPISnapshotTypesAsProofsF6AndNestedModules(t *testing.T) {
	libV1 := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6\noak 0.1.0\nversion 1.0.0\n",
		"lib/lib.oak": `package lib

pub Slot: type = u16 where value < u16(8)
pub GROUPS: u32 (measured: 1, 8) = 1
pub low: (x: u16): Slot = Slot(x & u16(7))
pub merge: (a: u32, b: u32): u32 laws { associative, commutative } = a | b
pub step: (n: u32): u32 forbids { Memory.Allocate } = n + u32(1)
pub bounded: theorem (x: u16) { u16(low(x)) < u16(8) }
`,
	})

	snapA, err := ModuleAPISnapshot(libV1, "1.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot v1 failed: %v", err)
	}
	// Determinism across repeated runs.
	for i := 0; i < 3; i++ {
		again, err := ModuleAPISnapshot(libV1, "1.0.0")
		if err != nil {
			t.Fatal(err)
		}
		if !reflect.DeepEqual(snapA, again) {
			t.Fatalf("ModuleAPISnapshot not deterministic on run %d", i)
		}
	}

	// VerifyArchiveAPI round-trip.
	raw, err := json.Marshal(snapA)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(libV1, "api.json"), raw, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := VerifyArchiveAPI(libV1, packageapi.Version{Major: 1}); err != nil {
		t.Fatalf("VerifyArchiveAPI failed: %v", err)
	}

	// Sealed import of a function declaring laws remains compatible.
	clientDir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6app\noak 0.1.0\nrequire example.org/f6 1.0.0\nreplace example.org/f6 => " + libV1 + "\n",
		"main.oak": `package main

l: { merge: (u32, u32) -> u32 } = import("example.org/f6/lib")

main: (): i32 = l.merge(u32(1), u32(2)) == u32(3) ? 0 | 1
`,
	})
	problems, err := CheckSealedCompatibility(clientDir, snapA)
	if err != nil || len(problems) != 0 {
		t.Fatalf("sealed import of function with laws must remain compatible: err=%v problems=%+v", err, problems)
	}

	// Version B mutates measured range and removes laws -> EnforceModule requires 2.0.0.
	libV2 := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6\noak 0.1.0\nversion 2.0.0\n",
		"lib/lib.oak": `package lib

pub Slot: type = u16 where value < u16(8)
pub GROUPS: u32 (measured: 1, 16) = 1
pub low: (x: u16): Slot = Slot(x & u16(7))
pub merge: (a: u32, b: u32): u32 = a | b
pub step: (n: u32): u32 forbids { Memory.Allocate } = n + u32(1)
pub bounded: theorem (x: u16) { u16(low(x)) < u16(8) }
`,
	})
	snapB, err := ModuleAPISnapshot(libV2, "2.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot v2 failed: %v", err)
	}
	report, err := packageapi.EnforceModule(snapA, snapB)
	if err != nil || report.Required != packageapi.Major {
		t.Fatalf("measured range + removed laws must require major bump: err=%v report=%+v", err, report)
	}

	// Nested modules preserve measured ranges and laws in package-relative spelling.
	nestedDir := writeModule(t, map[string]string{
		"oak.mod": "module example.org/f6nested\noak 0.1.0\nversion 1.0.0\n",
		"pkg/pkg.oak": `package pkg

module inner {
  pub Vec: type = struct { x: u32 }
  pub vec_zero: (): Vec = Vec { x: u32(0) }
  pub GROUPS: u32 (measured: 2, 16) = 4
  pub operator(+) add: (a: Vec, b: Vec): Vec laws { associative, identity(vec_zero()) } = Vec { x: a.x + b.x }
}

pub read_groups: (): u32 = inner.GROUPS
`,
	})
	nestedSnap, err := ModuleAPISnapshot(nestedDir, "1.0.0")
	if err != nil {
		t.Fatalf("ModuleAPISnapshot nested failed: %v", err)
	}
	inner := nestedSnap.Packages["example.org/f6nested/pkg/inner"]
	if got := inner.Exports["GROUPS"]; got.Kind != "value" || got.Type != "u32 (measured: 2, 16)" {
		t.Fatalf("nested GROUPS = %+v", got)
	}
	if got := inner.Exports["add::law::associative"]; got.Kind != "law" || got.Type != "law(associative): operator(+) fn(Vec,Vec)->Vec" {
		t.Fatalf("nested add::law::associative = %+v", got)
	}
	if got := inner.Exports["add::law::identity"]; got.Kind != "law" || got.Type != "law(identity(vec_zero())): operator(+) fn(Vec,Vec)->Vec" {
		t.Fatalf("nested add::law::identity = %+v", got)
	}
}
