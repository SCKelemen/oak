package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// The payloads of a sum type's variants share their bytes. A function
// that hands a value of the type on to another hands on a record whose
// leaves stand at one offset, and the verifier took one of them for the
// callee's parameter whatever the tag: the unit was refused with a
// counterexample the machine code does not have, or left trusted where
// the widths differ (docs/spec/94-assembler.md §9, "Leaves at one
// offset"). Both functions are proven, and the program has its value.
func TestE2ENativeSumTypeHandedOnIsProven(t *testing.T) {
	requireArm64Host(t)
	cases := []struct {
		name, variants, body string
	}{
		{"one width", "  | Both: i64\n  | Pair: Two\n", `  a: Rel = .Pair(Two { x: 300, y: 7 })
  b: Rel = .Pair(Two { x: 44, y: 7 })
  c: Rel = .Pair(Two { x: 300, y: 7 })
  d: Rel = .Both(300)
  e: Rel = .Both(300)
  (same(a, c) && !same(a, b) && same(d, e) && !same(a, d)) ? 42 | 1`},
		{"widths that differ", "  | Small: u8\n  | Mid: i32\n  | Pair: Two\n  | Wide: i64\n", `  a: Rel = .Pair(Two { x: 300, y: 7 })
  b: Rel = .Pair(Two { x: 44, y: 7 })
  c: Rel = .Pair(Two { x: 300, y: 7 })
  s: Rel = .Small(9)
  t: Rel = .Small(9)
  m: Rel = .Mid(-5)
  n: Rel = .Mid(5)
  w: Rel = .Wide(-9223372036854775807)
  v: Rel = .Wide(-9223372036854775807)
  (same(a, c) && !same(a, b) && same(s, t) && !same(m, n) && same(w, v) && !same(s, m) && !same(w, a)) ? 42 | 1`},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			source := "Two: type = struct { x: i64, y: u8 }\n\nRel: type =\n" + c.variants +
				"\nsame: (a: Rel, b: Rel): Bool = derive.equal\n\nmain: (): i32 {\n" + c.body + "\n}\n"
			var msgs []string
			comp := New().WithSource("shared_offset.oak", source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			for _, unit := range []string{"same", "__derive_equal_Rel"} {
				if !strings.Contains(report(), "asm unit "+unit+": proven equal to its Oak body") {
					t.Errorf("the unit %s is not proven:\n%s", unit, report())
				}
			}
			if code, abnormal := runNativeLane(t, "shared_offset", source); abnormal || code != 42 {
				t.Errorf("the native lane gives %d, want 42 (abnormal %v)\n%s", code, abnormal, report())
			}
		})
	}
}
