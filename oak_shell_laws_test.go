package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The Oak shell states the theorems a function's laws declare, as the Go
// rewrite does (prove/laws.go; prove/solver/tree.oak func_clauses,
// parse_law_source): associativity, commutativity, idempotence, and an
// identity element, over a scalar or a record of scalars. The parser written
// in Oak reads the `laws`, `effects`, and `forbids` clauses (it skipped any
// function with one, reason 354, so a law was never checked and a theorem
// that called the function was declined). A false law is refuted, and the
// Go ladder agrees on every row.
func TestOakShellStatesLaws(t *testing.T) {
	const source = `Box: type = struct { v: u8 }
add_mod: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)) } = a + b
max8: (a: u8, b: u8): u8 laws { idempotent, commutative } = a > b ? a | b
box_or: (a: Box, b: Box): Box laws { idempotent, associative } = Box { v: a.v | b.v }
bad_sub: (a: u32, b: u32): u32 laws { commutative } = a - b
fx: (a: u32, b: u32): u32 effects { } = a ^ b
uses_fx: theorem (a: u32) { fx(a, a) == u32(0) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "laws.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "go", file)
	for _, name := range []string{"uses_fx", "law_add_mod_associative", "law_add_mod_commutative", "law_add_mod_identity_left", "law_add_mod_identity_right", "law_max8_idempotent", "law_max8_commutative", "law_box_or_idempotent", "law_box_or_associative"} {
		if !strings.Contains(text, "decided   "+name+":") {
			t.Fatalf("want %s decided in:\n%s", name, text)
		}
	}
	if !strings.Contains(text, "refuted   law_bad_sub_commutative:") || !strings.Contains(text, "the Go ladder agrees on 10 of 10 rows") {
		t.Fatalf("want the false law refuted and Go agreeing on every row:\n%s", text)
	}
}
