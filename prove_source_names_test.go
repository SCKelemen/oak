package main

import (
	"fmt"
	"strings"
	"testing"
)

// The fix effort's probe of what tools say (row a08 of D92): `oak prove .`
// named a theorem of a nested module by its internal name,
// `example_dcom_sa08_sinner__holds`, and so a theorem of an imported package
// when the root package is the target. The module below declares a theorem
// at the root's top level, a protocol's invariant (with its two generated
// obligations), three theorems in nested modules of the root (one false),
// and imports a package that declares one at its top level and one in a
// nested module.
var sourceNamesTree = map[string]string{
	"oak.mod": "module example.com/m\noak 0.1.0\n",
	"m.oak": `package m

import("example.com/m/sub")

Counter: protocol = {
  initial Run
  data { n: u8 }
  init { n: u8(0) }
  step: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }
}

bounded: theorem (s: CounterState, d: CounterData) { d.n <= u8(3) }

top: theorem (x: u8) { sub.same(x) == x }

module inner {
  holds: theorem (x: u8) { x == x }
  never: theorem (x: u8) { x != x }
  module deeper {
    deep: theorem (x: u8) { x | x == x }
  }
}
`,
	"sub/s.oak": `package sub

pub same: (x: u8): u8 = x

kept: theorem (x: u8) { same(x) == x }

module n {
  t: theorem (x: u8) { x == x }
}
`,
}

// TestProveNamesATheoremAsItsSourceDoes checks the rows of that module
// (docs/spec/125-verification.md section 4): a theorem of a nested module of
// the root is named through its modules, as `oak test --list` names it, one
// of the imported package by its import path, and the root's own theorems
// and the protocol's obligations by their names. Every verdict is the same
// in the default mode and under the Go ladder, and no row holds an internal
// name.
func TestProveNamesATheoremAsItsSourceDoes(t *testing.T) {
	dir := writeTree(t, sourceNamesTree)
	rows := []struct{ status, name string }{
		{"decided", "inner.deeper.deep"},
		{"decided", "example.com/m/sub/n.t"},
		{"decided", "inner.holds"},
		{"refuted", "inner.never"},
		{"decided", "example.com/m/sub.kept"},
		{"decided", "bounded"},
		{"decided", "top"},
		{"decided", "bounded__base"},
		{"decided", "bounded__step"},
	}
	for _, args := range [][]string{{"prove", dir}, {"prove", "--solver", "go", dir}} {
		code, out := oak(t, args...)
		if code != 1 || !strings.Contains(out, "oak prove: 8 decided, 1 refuted") {
			t.Fatalf("oak %s: exit %d, want 1 with 8 decided and 1 refuted:\n%s", strings.Join(args, " "), code, out)
		}
		for _, row := range rows {
			if !strings.Contains(out, fmt.Sprintf("%-9s %s: ", row.status, row.name)) {
				t.Errorf("oak %s: no row %s %s:\n%s", strings.Join(args, " "), row.status, row.name, out)
			}
		}
		if strings.Contains(out, "example_dcom_sm_s") {
			t.Errorf("oak %s: a row holds an internal name:\n%s", strings.Join(args, " "), out)
		}
	}
}

// TestProveWitnessNamesWhatItLeftAsTheSourceDoes checks the line of
// `--witness` that names the theorems the compiled driver leaves to the
// interpreter: a theorem of a nested module, and the type of its parameter
// declared there, are named through the module, as the theorem's row is.
func TestProveWitnessNamesWhatItLeftAsTheSourceDoes(t *testing.T) {
	dir := writeTree(t, map[string]string{
		"oak.mod": "module example.com/w\noak 0.1.0\n",
		"m.oak": `package w

module inner {
  Cell: type = struct { v: u8 }
  rec: theorem (c: Cell) { c.v == c.v }
}

main: (): i32 = 0
`,
	})
	code, out := oak(t, "prove", "--solver", "go", "--witness", dir)
	left := "oak prove: witness left to the interpreter: inner.rec (parameter c: inner.Cell is not enumerable by the driver)"
	if code != 0 || !strings.Contains(out, left) || !strings.Contains(out, "decided   inner.rec: all 256 cases") {
		t.Fatalf("oak prove --solver go --witness: exit %d, want 0 with the line\n%s\nand the theorem decided:\n%s", code, left, out)
	}
}
