package prove

import (
	"reflect"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/typechecker"
)

func TestFiniteRefinementEvidence(t *testing.T) {
	const source = `
Empty: type = u8 where value < u8(0)
Pair: type = struct { flag: Bool, impossible: Empty }
WideFirst: type = struct { word: u32, impossible: Empty }
WideLast: type = struct { impossible: Empty, word: u32 }
Choice: type = Ordinary | Impossible: Pair
Partial: type = u8 where u8(1) / value == u8(1)
Positive: type = u16 where value > u16(0)
empty: theorem (x: Empty) = false
empty_product: theorem (x: Pair) = false
empty_before_wide: theorem (e: Empty, x: u32) = false
empty_after_wide: theorem (x: u32, e: Empty) = false
empty_after_cap: theorem (x: u8, e: Empty) = false
empty_field_after_wide: theorem (x: WideFirst) = false
empty_field_before_wide: theorem (x: WideLast) = false
inhabited_sum: theorem (x: Choice) = x ? | .Ordinary => true | .Impossible(_) => false
partial: theorem (x: Partial) = x == u8(1)
guarded_block: theorem (x: Positive) { assert(x != u16(0)); true }
main: (): i32 = 0
`
	model := check(t, source)
	results, err := Theorems(model, 16)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range results {
		switch r.Name {
		case "empty", "empty_product", "empty_before_wide", "empty_after_wide", "empty_after_cap", "empty_field_after_wide", "empty_field_before_wide":
			if r.Status != Decided || r.Detail != "all 0 cases" {
				t.Errorf("%s: %+v", r.Name, r)
			}
		case "inhabited_sum":
			if r.Status != Decided || r.Detail != "all 1 cases" {
				t.Errorf("%s: %+v", r.Name, r)
			}
		case "partial":
			if r.Status != Open || !strings.Contains(r.Detail, "Partial at 0") {
				t.Errorf("%s: %+v", r.Name, r)
			}
		case "guarded_block":
			if r.Status != Decided {
				t.Errorf("%s: %+v", r.Name, r)
			}
		}
	}
	if _, reason, err := CNFFor(model, "partial"); err != nil || reason == "" {
		t.Fatalf("partial membership treated as a Boolean CNF hypothesis: %q %v", reason, err)
	}
	for _, name := range []string{"empty", "empty_before_wide", "empty_after_wide", "empty_after_cap", "empty_field_after_wide", "empty_field_before_wide"} {
		if r, ok := GoEnumeration(model, name, 16); !ok || r.Detail != "all 0 cases" {
			t.Fatalf("finite cross-check %s: %+v, %v", name, r, ok)
		}
	}
}

func TestSharedRefinementUsesItsProofEnvironment(t *testing.T) {
	for _, cut := range []string{"2", "3", "2"} {
		src := "Small: type = u8 where value < u8(" + cut + ")\n" + `
identity: theorem (x: Small) = x == x
below_two: theorem (x: Small) = x < u8(2)
`
		results, err := Theorems(check(t, src), 0)
		if err != nil {
			t.Fatal(err)
		}
		if len(results) != 2 || results[0].Status != Decided || results[0].Detail != "all "+cut+" cases" {
			t.Fatalf("threshold %s: %v", cut, results)
		}
		want := Decided
		if cut == "3" {
			want = Refuted
		}
		if results[1].Status != want {
			t.Fatalf("threshold %s: %v", cut, results[1])
		}
	}
}

func TestFiniteRecordRanks(t *testing.T) {
	const source = `
Phase: type = Idle | Ready: () | Done
Modes: type = struct { z: Bool, p: Phase, a: Bool }
law: theorem (x: Modes) = x == x
`
	model := check(t, source)
	space := newFiniteDomains(model.TypeChecker, nil)
	typ := model.TypeChecker.ParseTypeExpression(typechecker.Theorems(model.Tree.Root)[0].Parameters[0].Type)
	values, detail := space.values(typ)
	if detail != "" || len(values) != 12 {
		t.Fatalf("got %d ranks: %s", len(values), detail)
	}
	rank := 0
	for _, z := range []bool{false, true} {
		for _, phase := range []string{"Idle", "Ready", "Done"} {
			for _, a := range []bool{false, true} {
				decoded, detail := space.valueAt(typ, int64(rank))
				if detail != "" || !reflect.DeepEqual(values[rank], decoded) {
					t.Fatalf("direct rank %d: %v %s", rank, decoded, detail)
				}
				record := values[rank].(*object.Record)
				tag := record.Fields["p"].(*object.ADTValue)
				if strings.Join(record.Order, ",") != "z,p,a" || record.Fields["z"] != evaluator.Bool(z) ||
					record.Fields["a"] != evaluator.Bool(a) || tag.Variant != phase ||
					(phase == "Ready" && tag.Value != evaluator.NULL) || (phase != "Ready" && tag.Value != nil) {
					t.Fatalf("rank %d: %v (%s)", rank, record.Order, record.Inspect())
				}
				rank++
			}
		}
	}
}
