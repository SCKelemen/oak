package asm

import (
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
// expressions of literals, the ones nearest zero first, and bounded.
func TestWitnessConstantsAreFoldedAndBounded(t *testing.T) {
	spec, err := parseSignatureWithBody(`f: (a: i32) -> i32 = {
  a + (3 - 7) + -9 + 100 * 3 + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12
}`)
	if err != nil {
		t.Fatal(err)
	}
	callee, err := parseSignatureWithBody("g: (a: i32) -> i32 = a - 40000")
	if err != nil {
		t.Fatal(err)
	}
	constants := witnessConstants(&Function{Callees: map[string]*ast.FunctionStatement{"g": callee}}, spec)
	if len(constants) != witnessConstantLimit {
		t.Fatalf("%d constants, want %d: %v", len(constants), witnessConstantLimit, constants)
	}
	has := func(v int64) bool {
		for _, c := range constants {
			if c == v {
				return true
			}
		}
		return false
	}
	// -4 is the folded difference; 3 and 7 are its literals.
	for _, want := range []int64{1, 2, 3, -4, 4} {
		if !has(want) {
			t.Errorf("the constants lack %d: %v", want, constants)
		}
	}
	if has(40000) || has(300) {
		t.Errorf("a constant far from zero is kept before the near ones: %v", constants)
	}
}
