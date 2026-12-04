package asm

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
)

// The grid of loop witnesses draws every scalar from small non-negative
// values, so a signed parameter was never negative on a witness and no
// constant of the body was among its values unless the grid held it
// (docs/spec/94-assembler.md §9, "The inputs of a witness"). The edge
// inputs hold, for each integer parameter at its own width, the edges of
// the type and the body's constants with their neighbours; a span's
// length, a Bool, and a float are the grid's.
func TestLoopWitnessEdgesHoldTheTypesEdgesAndTheBodysConstants(t *testing.T) {
	spec, err := parseSignatureWithBody(`hits: (a: i8, n: u32, on: Bool, bytes: []u8, scale: f64) -> u32 = {
  k: u32 = 0
  i: u32 = 0
  while i < n {
    k = k + (a == (3 - 7) ? u32(1) | u32(0)) + (n > 1000 ? u32(1) | u32(0))
    i = i + 1
  }
  k
}`)
	if err != nil {
		t.Fatal(err)
	}
	fn := &Function{}
	grid := loopWitnessInputs(fn, spec)
	edges := loopWitnessEdgeInputs(fn, spec, grid)
	if len(edges) == 0 {
		t.Fatal("no edge inputs")
	}
	onGrid := func(name string, value uint64) bool {
		for _, env := range grid {
			if env[name] == value {
				return true
			}
		}
		return false
	}
	held := map[string]map[uint64]bool{"a": {}, "n": {}}
	for _, env := range edges {
		for name := range held {
			held[name][env[name]] = true
		}
		// What is not an integer parameter stays as the grid has it.
		if !onGrid("on", env["on"]) || env["on"] > 1 {
			t.Errorf("an edge input sets the Bool to %d", env["on"])
		}
		if !onGrid(spanLenName("bytes"), env[spanLenName("bytes")]) {
			t.Errorf("an edge input sets the span's length to %d", env[spanLenName("bytes")])
		}
		if !onGrid("scale", env["scale"]) {
			t.Errorf("an edge input sets the float to %d", env["scale"])
		}
		if env["a"] > 0xff {
			t.Errorf("an edge input holds %d for the i8", env["a"])
		}
	}
	// The i8: -1, -2, the minimum and the maximum; -4 with -5 and -3.
	for _, want := range []uint64{0xff, 0xfe, 0x80, 0x7f, 0xfc, 0xfb, 0xfd} {
		if !held["a"][want] {
			t.Errorf("no edge input holds %#x for the i8", want)
		}
		if want >= 0x80 && onGrid("a", want) {
			t.Errorf("the grid holds %#x for the i8: the test's premise is gone", want)
		}
	}
	// The u32: its edges, and 1000 with its neighbours.
	for _, want := range []uint64{0xffffffff, 0xfffffffe, 0x80000000, 0x7fffffff, 1000, 999, 1001} {
		if !held["n"][want] {
			t.Errorf("no edge input holds %d for the u32", want)
		}
	}
	// One parameter leaves the grid at a time.
	for _, env := range edges {
		off := 0
		for _, name := range []string{"a", "n"} {
			if !onGrid(name, env[name]) {
				off++
			}
		}
		if off > 1 {
			t.Errorf("an edge input moves both parameters off the grid: %v", env)
		}
	}
}

// The constants are the body's and its callees', folded where they are
// expressions of literals. The ones a comparison reads come first,
// whatever their size, then the others nearest zero; what the limit
// leaves out is counted, and a witnessed unit's line says it.
func TestWitnessConstantsDrawTheComparedOnesFirst(t *testing.T) {
	spec, err := parseSignatureWithBody(`f: (a: i32) -> i32 = {
  a > 70000 ? g(a) + (3 - 7) + -9 + 100 * 3 + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16 | 0
}`)
	if err != nil {
		t.Fatal(err)
	}
	callee, err := parseSignatureWithBody("g: (a: i32) -> i32 = a == (0 - 40000) ? 1 | a - 50000")
	if err != nil {
		t.Fatal(err)
	}
	// A function of the program the body does not reach: its constants
	// are not the body's.
	apart, err := parseSignatureWithBody("h: (a: i32) -> i32 = a == 5 ? 1 | 2")
	if err != nil {
		t.Fatal(err)
	}
	fn := &Function{Callees: map[string]*ast.FunctionStatement{"g": callee, "h": apart}}
	constants, dropped, compared := witnessConstants(fn, spec)
	if compared != 0 {
		t.Errorf("%d compared constants are counted as left out of two", compared)
	}
	if len(constants) != witnessConstantLimit {
		t.Fatalf("%d constants, want %d: %v", len(constants), witnessConstantLimit, constants)
	}
	// The compared ones lead: the callee's folded -40000 and the body's
	// 70000, nearest zero first; then the small ones.
	if constants[0] != -40000 || constants[1] != 70000 {
		t.Errorf("the compared constants do not lead: %v", constants)
	}
	has := func(v int64) bool {
		for _, c := range constants {
			if c == v {
				return true
			}
		}
		return false
	}
	if has(5) && constants[2] == 5 {
		t.Errorf("a constant of a function the body does not reach is drawn as a compared one: %v", constants)
	}
	for _, want := range []int64{0, 1, 2, 3, -4, 4} {
		if !has(want) {
			t.Errorf("the constants lack %d: %v", want, constants)
		}
	}
	if has(50000) || has(300) {
		t.Errorf("a constant far from zero that nothing compares is kept before the near ones: %v", constants)
	}
	if dropped == 0 {
		t.Errorf("no constant is counted as left out: %v", constants)
	}
	if note := witnessUndrawnNote(fn, spec); note != fmt.Sprintf("; %d constants of the body were not drawn", dropped) {
		t.Errorf("the note is %q for %d constants left out", note, dropped)
	}
	if note := witnessUndrawnNote(&Function{}, callee); note != "" {
		t.Errorf("a body all of whose constants are drawn has the note %q", note)
	}
	// More compared constants than the limit: the line says how many of
	// the ones that decide a branch were not drawn.
	many := "m: (a: i32) -> i32 = {\n  r: i32 = 0\n"
	for k := 0; k < witnessConstantLimit+3; k++ {
		many += fmt.Sprintf("  r = r + (a == %d ? 1 | 0)\n", 1000+k)
	}
	many += "  r\n}"
	wide, err := parseSignatureWithBody(many)
	if err != nil {
		t.Fatal(err)
	}
	if _, _, compared := witnessConstants(&Function{}, wide); compared != 3 {
		t.Errorf("%d compared constants counted as left out, want 3", compared)
	}
	if note := witnessUndrawnNote(&Function{}, wide); !strings.Contains(note, ", 3 of them compared") {
		t.Errorf("the note does not say the compared ones: %q", note)
	}
}

// A unit's line says how many of its agreeing inputs stand at an edge or
// a constant of the body, and says so where such inputs were made and
// none ran to an end: its agreement is then the grid's alone.
func TestWitnessLineSaysWhatTheEdgesDid(t *testing.T) {
	for _, tc := range []struct {
		made, ran int
		want      string
	}{
		{0, 0, ""},
		{24, 0, " (none of the 24 at an edge or a constant of the body ran to an end)"},
		{24, 9, " (9 of them at an edge or a constant of the body)"},
	} {
		if got := witnessEdgesNote(&oakLowering{edgeWitnesses: tc.made, edgeWitnessesRan: tc.ran}); got != tc.want {
			t.Errorf("%d made, %d ran: %q, want %q", tc.made, tc.ran, got, tc.want)
		}
	}
}
