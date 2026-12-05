package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A guard reads globals of the program that are spelled like binders of
// the projections it is spliced into: `state`, the parameter of
// gate_legal and gate_next, and `oak_done`, a local of gate_next. The
// binders are the compiler's (docs/spec/83-modules.md section 7), so the
// guard reads the globals on both sides: the Oak shell's protocol
// lowering spells the binders it declares as compiler/synth.go does
// (prove/solver/protocol.oak own_str), its rows are the Go ladder's, and
// its Lean projection escapes them as codegen/lean does
// (prove/solver/lean.oak ident; docs/spec/95-extraction.md section 4a),
// byte for byte. With the binders under their plain names, the shell read
// the guard's `state` as the parameter and left the theorems open
// (reason 17), and its projection differed from the extractor's at every
// projected function of a protocol.
func TestOakShellSpellsTheProjectionsBinders(t *testing.T) {
	const source = `state: Bool = true
oak_done: Bool = true

Gate: protocol = {
  initial Idle
  go: Idle -> Busy when state && oak_done
  back: Busy -> Idle
}

opens: theorem () { gate_legal(gate_initial(), .Go) }
moves: theorem () { gate_next(gate_initial(), .Go) == .Busy }
`
	dir := t.TempDir()
	file := filepath.Join(dir, "gate.oak")
	if err := os.WriteFile(file, []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	lean := filepath.Join(dir, "gate.lean")
	code, out := oak(t, "prove", "--solver", "self", "--cross", "go", "--lean", lean, file)
	if code != 0 {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	for _, want := range []string{
		"decided   opens",
		"decided   moves",
		"the Go ladder agrees on 2 of 2 rows",
		"the Lean projection agrees with the Go extractor",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q:\n%s", want, out)
		}
	}
	text, err := os.ReadFile(lean)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"def state : Bool",
		"def oak_done : Bool",
		"(oak_name__0gen_ustate : GateState)",
		"oak_name__0gen_uoak_udone",
	} {
		if !strings.Contains(string(text), want) {
			t.Errorf("the projection lacks %q:\n%s", want, text)
		}
	}
}
