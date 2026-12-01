package main

import (
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// A theorem the Oak shell makes no row for is never passed over in silence:
// under --solver self --cross none, each theorem of the checked model that
// the shell's rows do not name is an open row of its own, and the run is not
// clean (selfMissingRows). A law's obligation says whose law it is.
func TestSelfMissingRowsNameWhatTheShellLeft(t *testing.T) {
	const source = `bad_sub: (a: u32, b: u32): u32 laws { associative } = a - b
twice: theorem (x: u8) { x + x == x * u8(2) }

main: (): i32 = 0
`
	model, err := compiler.New().WithSyntaxRewrite(prove.Obligations).WithSource("law.oak", source).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	missing := selfMissingRows("decided   twice: all 256 cases\noak prove: 1 decided\n", model)
	want := "open      law_bad_sub_associative: a law of bad_sub, whose obligation the Oak shell does not state yet"
	if len(missing) != 1 || missing[0] != want {
		t.Fatalf("missing rows %q, want [%q]", missing, want)
	}
	if rows := selfMissingRows("decided   twice: x\nrefuted   law_bad_sub_associative: y\n", model); len(rows) != 0 {
		t.Fatalf("every theorem has a row, yet %q", rows)
	}
}
