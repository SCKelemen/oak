package compiler

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/diagnostic"
)

// A value of a sum type stored through a span parameter is lowered right
// and was refused: the verifier's two sides did not agree on the memory
// of a payload that two variants share, and a disagreement ends the build
// (docs/spec/94-assembler.md §9, "A sum type stored through a span").
// Each program here builds on the native lane and exits 0, no unit
// disagrees, and the reports say what is proven and what is declined.
func TestE2ENativeUnionStoredThroughASpan(t *testing.T) {
	requireArm64Host(t)
	const shape = "Shape: type =\n  | Circle: i32\n  | Square: i32\n  | Empty\n\n"
	const val = "val: (t: Shape): i32 = t ? | .Circle(r) => r | .Square(w) => w * w | .Empty => 1000\n\n"
	cases := []struct {
		name, source string
		reports      []string
	}{
		{"callee_stores_a_variant", shape + val + `set: (items: [*]Shape): () {
  items[0] = .Circle(6)
}

main: (): i32 {
  store: [3]Shape = [.Circle(5), .Square(3), .Empty]
  set(span(&store))
  val(store[0]) + val(store[1]) + val(store[2]) == 1015 ? 0 | 1
}
`, []string{"asm unit set: proven", "asm unit main: proven"}},
		{"callee_stores_a_variant_without_a_payload", shape + val + `clear: (items: [*]Shape, i: u32): () {
  items[i] = .Empty
}

main: (): i32 {
  store: [3]Shape = [.Circle(5), .Square(3), .Empty]
  clear(span(&store), u32(1))
  val(store[0]) + val(store[1]) + val(store[2]) == 2005 ? 0 | 1
}
`, []string{"asm unit clear: proven", "asm unit main: proven"}},
		{"callee_fills_in_a_loop", shape + val + `fill: (items: [*]Shape, n: i32): () {
  i: u32 = 0
  while i < len(items) {
    items[i] = i % u32(2) == u32(0) ? .Circle(n) | .Square(n)
    i = i + 1
  }
}

main: (): i32 {
  a: [3]Shape = [.Empty, .Empty, .Empty]
  fill(span(&a), 4)
  val(a[0]) + val(a[1]) + val(a[2]) == 24 ? 0 | 1
}
`, []string{"asm unit main: proven"}},
		// Payloads of three widths at one offset share bytes and no place:
		// the store and the write-back are declined, and labeled.
		{"payloads_of_several_widths", `Tok: type =
  | Byte: u8
  | Word: u32
  | Wide: u64
  | None

put: (items: [*]Tok, i: u32, k: u32): () {
  k == u32(0) ? { items[i] = .Byte(u8(200)) } | k == u32(1) ? { items[i] = .Word(u32(70000)) } | k == u32(2) ? { items[i] = .Wide(u64(5000000000)) } | { items[i] = .None }
}

val: (t: Tok): u64 = t ? | .Byte(b) => u64(b) | .Word(x) => u64(x) | .Wide(x) => x | .None => u64(1)

main: (): i32 {
  s: [4]Tok = [.None, .None, .None, .None]
  put(span(&s), u32(0), u32(2))
  put(span(&s), u32(1), u32(0))
  put(span(&s), u32(2), u32(1))
  put(span(&s), u32(0), u32(0))
  put(span(&s), u32(3), u32(2))
  put(span(&s), u32(3), u32(3))
  t: u64 = val(s[0]) + val(s[1]) + val(s[2]) + val(s[3])
  t == u64(70401) ? 0 | 1
}
`, []string{"asm unit put: not verified", "asm unit main: not verified (a call to put: the span parameter items has the leaves .Byte and .Word, of 8 and 32 bits at one offset)"}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var msgs []string
			comp := New().WithSource(tc.name+".oak", tc.source).WithNativeBodies().WithNativeAsm().WithDiagnosticSink(func(d *diagnostic.Diagnostic) {
				if d.Source == "native" {
					msgs = append(msgs, d.Message)
				}
			})
			report := func() string { return strings.Join(msgs, "\n") }
			if _, err := comp.SemanticModel().Get(); err != nil {
				t.Fatalf("the native lane must build the program: %v\n%s", err, report())
			}
			for _, want := range tc.reports {
				if !strings.Contains(report(), want) {
					t.Errorf("the report lacks %q:\n%s", want, report())
				}
			}
			if strings.Contains(report(), "disagrees") {
				t.Errorf("a unit disagrees with its Oak body:\n%s", report())
			}
			if failures, abnormal := runNativeLane(t, tc.name, tc.source); abnormal || failures != 0 {
				t.Errorf("the native lane computed another value: exit %d, abnormal %v\n%s", failures, abnormal, report())
			}
		})
	}
}
