package prove

import (
	"reflect"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
)

// leafBits is an Oak verdict's variable list for these leaf values: each
// set bit as leaf * 64 + bit (prove/solver/driver.oak).
func leafBits(values ...uint64) []uint32 {
	var vars []uint32
	for leaf, value := range values {
		for bit := 0; bit < 64; bit++ {
			if value>>bit&1 == 1 {
				vars = append(vars, uint32(leaf*64+bit))
			}
		}
	}
	return vars
}

// A refutation the Oak lowering produced or enumerated names its input by
// its leaves, every unset bit zero, as leafCounterexample prints it: a
// signed leaf by its bits, with a quantifier's binder, a fresh symbol and
// the marks (mentioned, signed, float) naming no parameter. One over a
// problem the Go lowering exported names it by that problem's parameters.
func TestOakInputReadsARefutationsLeaves(t *testing.T) {
	vars := leafBits(6, 1, 8, 255)
	vars = append(vars,
		4*64,                      // a fresh symbol past the leaves
		leafMentioned|0,           // x is mentioned
		leafSigned|uint32(3*64+7), // s is signed, 8 bits
		leafFloat|uint32(1*64+31), // a float mark, read for printing only
	)
	got, named := oakInput(SolverVerdict{Status: 7, Lowered: true, LeafNames: []string{"x", "b", "y@q1", "s"}, Vars: vars}, nil)
	if want := map[string]uint64{"x": 6, "b": 1, "s": 255}; !named || !reflect.DeepEqual(got, want) {
		t.Fatalf("lowered: %v %v, want %v", got, named, want)
	}
	if got, named := oakInput(SolverVerdict{Status: 1, Lowered: true, LeafNames: []string{"x"}}, nil); !named || !reflect.DeepEqual(got, map[string]uint64{"x": 0}) {
		t.Fatalf("lowered, no bit set: %v %v", got, named)
	}
	problems := []asm.Problem{{}, {Owners: map[uint32]asm.VariableOwner{5: {Param: "x", Bit: 2}, 9: {Param: "y", Bit: 0}}}}
	if got, named := oakInput(SolverVerdict{Status: 1, Winner: 1, Vars: []uint32{5, 9, 11}}, problems); !named || !reflect.DeepEqual(got, map[string]uint64{"x": 4, "y": 1}) {
		t.Fatalf("exported problem: %v %v", got, named)
	}
	for _, winner := range []int{-1, 2} {
		if got, named := oakInput(SolverVerdict{Status: 1, Winner: winner}, problems); named {
			t.Fatalf("winner %d names %v", winner, got)
		}
	}
}

// HoldsAtOakInput is true only where the interpreter evaluates the claim
// to true at the refutation's input: never at a real counterexample, a
// trap, a refined parameter, or an input that leaves a parameter out.
func TestHoldsAtOakInputEvaluatesTheClaim(t *testing.T) {
	const source = `low: theorem (x: u16) { x < 256 }
signed: theorem (x: i8, b: Bool) { b || x >= 0 }
traps: theorem (x: u8) { u8(10) / x > u8(0) }
closed: theorem () { u8(3) == u8(3) }
Small: type = u8 where value < 10
refined: theorem (x: Small) { x < 10 }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(Obligations).WithSource("held.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	checks := NewCrossCheck(model)
	lowered := func(names []string, values ...uint64) SolverVerdict {
		return SolverVerdict{Status: 7, Lowered: true, LeafNames: names, Vars: leafBits(values...)}
	}
	for _, test := range []struct {
		name  string
		v     SolverVerdict
		holds bool
	}{
		{"low", lowered([]string{"x"}, 6), true},
		{"low", lowered([]string{"x"}, 256), false},
		{"low", lowered([]string{"y"}, 6), false},
		{"signed", lowered([]string{"x", "b"}, 0xFF, 0), false},
		{"signed", lowered([]string{"x", "b"}, 1, 0), true},
		{"signed", lowered([]string{"x", "b"}, 0xFF, 1), true},
		{"traps", lowered([]string{"x"}, 0), false},
		{"traps", lowered([]string{"x"}, 5), true},
		{"closed", lowered(nil), true},
		{"refined", lowered([]string{"x"}, 3), false},
	} {
		if got := checks.HoldsAtOakInput(test.name, test.v, nil); got != test.holds {
			t.Errorf("%s at %v: holds %v, want %v", test.name, test.v.Vars, got, test.holds)
		}
	}
	// The Oak solver's refutation over the problems the Go lowering
	// exported, read through the winning problem's owners.
	stated, callees, guards, decls, reason, err := checks.inputs("low")
	if err != nil || reason != "" {
		t.Fatalf("low: %v %q", err, reason)
	}
	problems, why, ok := asm.ExportProblems(stated, callees, guards, decls, asm.NodeBudget)
	if !ok || len(problems) == 0 {
		t.Fatalf("low is not exported: %s", why)
	}
	at := func(x uint64) []uint32 {
		var vars []uint32
		for v, owner := range problems[0].Owners {
			if owner.Param == "x" && x>>owner.Bit&1 == 1 {
				vars = append(vars, v)
			}
		}
		return vars
	}
	if !checks.HoldsAtOakInput("low", SolverVerdict{Status: 1, Winner: 0, Vars: at(6)}, problems) {
		t.Errorf("low holds at x = 6 through the exported problem")
	}
	if checks.HoldsAtOakInput("low", SolverVerdict{Status: 1, Winner: 0, Vars: at(256)}, problems) {
		t.Errorf("low fails at x = 256 through the exported problem")
	}
}
