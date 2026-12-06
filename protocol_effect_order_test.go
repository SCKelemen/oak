package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// An effect is read in order by the prover as by the program (library
// request D102).
//
// The statements of an effect run one after the other, and a statement
// reads what the earlier ones stored (docs/spec/112-protocols.md section
// 1). The model-checker module wrote every right-hand side and every
// index over the record before the step, so of an invariant that parts
// the two readings TLC and `oak prove` said opposite things: TLC found no
// error in an invariant the prover refuted, and the other way.
//
// The rows here are the prover's half. Two protocols whose effect reads
// its own store, one through an index and one through a right-hand side,
// each with a theorem that holds in order and fails at once, and one the
// other way: both modes of the prover decide the first and refute the
// second at a state the program reaches, in one file and in a module
// nested in a file. A row is held by its verdict, the theorem's own name
// and what is said of it: the prover's name for a theorem of a module is
// the prover's to give. The module's half, with TLC where the tools are
// at hand, and the program's value are held over the same effects by
// compiler.TestAnEffectIsReadInOrderByEveryReaderOfItsLine.
func TestAnEffectIsReadInOrderByTheProver(t *testing.T) {
	type verdict struct{ word, theorem, said string }
	for _, row := range []struct {
		name, protocol string
		rows           []verdict
	}{
		{"an index reads a field an earlier statement stored", `Gate: protocol = {
  data { pos: u8, cells: [4]u8 }
  init { pos: 0, cells: [4]u8{ 0, 0, 0, 0 } }
  initial Idle
  put: Idle -> Idle when data.pos < 3 then { data.pos = data.pos + 1; data.cells[data.pos] = 1 }
}
first: theorem (s: GateState, d: GateData) { d.cells[0] == 0 }
last: theorem (s: GateState, d: GateData) { d.cells[3] == 0 }
`, []verdict{
			{"decided", "first", "invariant: base all 1 cases, step "},
			{"refuted", "last", "invariant fails at the reachable state Idle with {cells: [0, 1, 1, 1], pos: 3}"},
		}},
		{"a right-hand side reads a field an earlier statement stored", `Gate: protocol = {
  data { a: u8, b: u8 }
  init { a: 0, b: 0 }
  initial Idle
  step: Idle -> Idle when data.a < 3 then { data.a = data.a + 1; data.b = data.a }
}
follows: theorem (s: GateState, d: GateData) { d.b == d.a }
lags: theorem (s: GateState, d: GateData) { d.a == 0 || d.b + 1 == d.a }
`, []verdict{
			{"decided", "follows", "invariant: base all 1 cases, step "},
			{"refuted", "lags", "invariant fails at the reachable state Idle with {a: 1, b: 1}"},
		}},
	} {
		indented := "  " + strings.ReplaceAll(strings.TrimSuffix(row.protocol, "\n"), "\n", "\n  ") + "\n"
		for _, placed := range []struct{ name, text string }{
			{"one file", row.protocol + "main: (): i32 = 42\n"},
			{"a nested module", "module m {\n" + indented + "  pub run: (): i32 = 42\n}\nmain: (): i32 = m.run()\n"},
		} {
			path := filepath.Join(t.TempDir(), "main.oak")
			if err := os.WriteFile(path, []byte(placed.text), 0o644); err != nil {
				t.Fatal(err)
			}
			for _, mode := range [][]string{nil, {"--solver", "go"}} {
				args := append(append([]string{"prove"}, mode...), path)
				said := row.name + ", " + placed.name + ", oak " + strings.Join(args[:len(args)-1], " ")
				code, text := oak(t, args...)
				for _, want := range row.rows {
					found := false
					for _, line := range strings.Split(text, "\n") {
						if strings.HasPrefix(line, want.word+" ") && strings.Contains(line, want.theorem+": "+want.said) {
							found = true
						}
					}
					if !found {
						t.Errorf("%s: no row that says %s of %s, %q, in:\n%s", said, want.word, want.theorem, want.said, text)
					}
				}
				if code != 1 || !strings.Contains(text, "1 refuted") || strings.Contains(text, "\nopen ") || strings.HasPrefix(text, "open ") {
					t.Errorf("%s: exit %d, want one theorem refuted and every other row decided:\n%s", said, code, text)
				}
			}
		}
	}
}
