package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

// A saturating conversion `{T}_saturating_{S}` clamps its operand, which
// the checker checks against S, to T's range (docs/spec/20-types.md
// section 11.1). An integer literal there is of type S, but alone it has
// no width, and the Oak lowering takes the clamp at the operand's width
// (prove/solver/lower.oak step_saturating_conv): it declined
// `i8_saturating_i64(300)` (reason 58), 336 rows of the model
// differential's bodies, where the Go lowering reads S from the call's
// name and decides them. Both serializers now wrap such a literal in S's
// conversion (prove/solver/syntax.oak, asm/syntax.go), as they wrap an
// integer literal a named row turns into a float. The tables agree word
// for word, and each claim is decided and its false twin refuted, where
// the false twin is what the literal clamped at T's width would give.
func TestOakClampsALiteralAtItsNamedSource(t *testing.T) {
	const src = `package main

high: (b: i64): i64 = i64(i8_saturating_i64(300)) + b
low: (b: i64): i64 = i64(i8_saturating_i64(-300)) + b
wide: (b: u64): u64 = u64(u32_saturating_u64(5000000000)) + b
inside: (b: u32): u32 = u32(u16_saturating_u32(4)) + b
mixed: (b: i64): i64 = i64(i8_saturating_i64(8)) - i64(i8_saturating_i64(b))

clamp_high: theorem (b: i64) { high(b) == i64(127) + b }
clamp_high_f: theorem (b: i64) { high(b) == i64(44) + b }
clamp_low: theorem (b: i64) { low(b) == i64(-128) + b }
clamp_low_f: theorem (b: i64) { low(b) == i64(-44) + b }
clamp_wide: theorem (b: u64) { wide(b) == u64(4294967295) + b }
clamp_wide_f: theorem (b: u64) { wide(b) == u64(705032704) + b }
in_range: theorem (b: u32) { inside(b) == u32(4) + b }
in_range_f: theorem (b: u32) { inside(b) == u32(5) + b }
beside: theorem (b: i64) { b < i64(-128) || b > i64(127) || mixed(b) == i64(8) - b }
beside_f: theorem (b: i64) { b < i64(-128) || b > i64(127) || mixed(b) == i64(8) + b }

main: (): i32 = 0
`
	names, tables := oakSyntaxTables(t, src)
	if len(names) == 0 {
		t.Fatal("no theorem reached the bit level")
	}
	model := checkedProofModel(t, src)
	for i, name := range names {
		got, serialized := tables[i]
		if !serialized {
			t.Errorf("%s: not serialized in Oak", name)
			continue
		}
		want, ok := prove.GoSyntax(model, name)
		if !ok {
			t.Errorf("%s: serialized in Oak, refused by the Go serializer", name)
			continue
		}
		if len(got) != len(want) {
			t.Errorf("%s: %d words in Oak, %d in Go", name, len(got), len(want))
			continue
		}
		for k := range got {
			if got[k] != want[k] {
				t.Errorf("%s: word %d is %d in Oak, %d in Go", name, k, got[k], want[k])
				break
			}
		}
	}
	path := filepath.Join(t.TempDir(), "clamps.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	stems := []string{"clamp_high", "clamp_low", "clamp_wide", "in_range", "beside"}
	for _, mode := range [][]string{{"--solver", "self", "--cross", "go"}, nil, {"--solver", "go"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
		rows := map[string]string{}
		for _, line := range strings.Split(text, "\n") {
			if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
				rows[strings.TrimSuffix(fields[1], ":")] = fields[0]
			}
		}
		for _, stem := range stems {
			if rows[stem] != "decided" || rows[stem+"_f"] != "refuted" {
				t.Errorf("%v: want %s decided and %s_f refuted, got %q and %q in:\n%s", mode, stem, stem, rows[stem], rows[stem+"_f"], text)
			}
		}
		if len(mode) == 4 && !strings.Contains(text, "the Go ladder agrees on 10 of 10 rows") {
			t.Errorf("%v: the Go ladder does not agree on every row:\n%s", mode, text)
		}
	}
}
