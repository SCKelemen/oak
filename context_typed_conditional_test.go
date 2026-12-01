package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A conditional or a match checked against an expected type has that type
// (docs/spec/20-types.md section 3.1): `v: u16 = -(b ? a | a)` over a u8 is
// a negation at u16, 65503 for 33. The serializer written in Oak typed the
// conditional by its arms, so the Oak lowering negated at u8 and widened,
// 223, and --solver self decided the false claim and refuted the true
// one, in the exhaustive rung and at the word level; the default mode left
// both open on the disagreement. It now types the conditional by its
// context as the checker does (prove/solver/syntax.oak sr_context_type),
// as the Go serializer does from the checker. An operand with a type of
// its own keeps it, and the right operand takes the left one's type.
func TestOakSerializerTypesAConditionalByItsContext(t *testing.T) {
	const source = `negation: theorem (b: Bool, a: u8) { v: u16 = -(b ? a | a)
  a != u8(33) || v == u16(65503) }
negation_narrow: theorem (b: Bool, a: u8) { v: u16 = -(b ? a | a)
  a != u8(33) || v == u16(223) }
complement: theorem (b: Bool, a: u8) { v: u16 = ^(b ? a | a)
  a != u8(33) || v == u16(65502) }
complement_narrow: theorem (b: Bool, a: u8) { v: u16 = ^(b ? a | a)
  a != u8(33) || v == u16(222) }
product: theorem (b: Bool, a: u8) { v: u16 = (b ? a | a) * (b ? a | a)
  a != u8(200) || v == u16(40000) }
product_narrow: theorem (b: Bool, a: u8) { v: u16 = (b ? a | a) * (b ? a | a)
  a != u8(200) || v == u16(64) }
signed: theorem (b: Bool, a: i8) { v: i16 = -(b ? a | a)
  a != i8(-128) || v == i16(128) }
signed_narrow: theorem (b: Bool, a: i8) { v: i16 = -(b ? a | a)
  a != i8(-128) || v == i16(-128) }
matched: theorem (k: u8, a: u8) { v: u16 = -(k ? | 0 => a | _ => a)
  a != u8(33) || v == u16(65503) }
matched_narrow: theorem (k: u8, a: u8) { v: u16 = -(k ? | 0 => a | _ => a)
  a != u8(33) || v == u16(223) }
peer: theorem (b: Bool, a: u8) { v: u16 = a + (b ? a | a)
  a != u8(200) || v == u16(144) }
peer_wide: theorem (b: Bool, a: u8) { v: u16 = a + (b ? a | a)
  a != u8(200) || v == u16(400) }
left: theorem (b: Bool, a: u8) { v: u16 = (b ? a | a) + a
  a != u8(200) || v == u16(400) }
left_narrow: theorem (b: Bool, a: u8) { v: u16 = (b ? a | a) + a
  a != u8(200) || v == u16(144) }
own_type: theorem (a: u8) { v: u16 = -a
  a != u8(33) || v == u16(223) }
wide: theorem (b: Bool, a: u32) { v: u64 = -(b ? a | a)
  a != u32(33) || v == u64(18446744073709551583) }
wide_narrow: theorem (b: Bool, a: u32) { v: u64 = -(b ? a | a)
  a != u32(33) || v == u64(4294967263) }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "context.oak")
	if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"negation": "decided", "negation_narrow": "refuted", "complement": "decided", "complement_narrow": "refuted",
		"product": "decided", "product_narrow": "refuted", "signed": "decided", "signed_narrow": "refuted",
		"matched": "decided", "matched_narrow": "refuted", "peer": "decided", "peer_wide": "refuted",
		"left": "decided", "left_narrow": "refuted", "own_type": "decided", "wide": "decided", "wide_narrow": "refuted",
	}
	for _, mode := range [][]string{{"--solver", "self", "--cross", "none"}, nil, {"--solver", "go"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), file)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for name, status := range want {
			if rows[name] != status {
				t.Errorf("%v: want %s %s, got %q", mode, name, status, rows[name])
			}
		}
		if strings.Contains(text, "disagree") {
			t.Errorf("%v: a disagreement", mode)
		}
		if t.Failed() {
			t.Fatalf("%v:\n%s", mode, text)
		}
	}
}
