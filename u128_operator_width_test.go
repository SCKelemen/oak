package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The lowering of a theorem over u128 (prove/u128_bits.go) took the width
// of a negation or a complement from its operand's lowered value. Two
// operands have a wider type than that value:
//
//   - a conditional under the operator, which the checker types by the
//     operator's expected type, its arms widened one by one
//     (docs/spec/20-types.md §3.1; docs/spec/94-assembler.md §8):
//     `-(c ? n | m)` over u8 in a u128 result is a 128-bit negation;
//   - a call, whose value has the callee's declared result type: `-f(n)`
//     over `f: (n: u8): u128 = n` is one too.
//
// At 8 bits, every mode decided the false claims below by word-level
// normalization and refuted the true ones. The default mode refuted a
// closed claim through the Go witness pass (oak-0a's 52nd class; the
// enumeration of `--solver go` answered first there). Each program runs
// first, to show what it computes; every mode must then give the verdicts
// listed. An operand of its own type keeps its width (`own`).
func TestU128OperatorTakesTheCheckersWidth(t *testing.T) {
	for _, test := range []struct {
		name, src string
		want      map[string]string // theorem -> decided or refuted
	}{
		{"conditional_operand", `wide: (c: Bool, n: u8, m: u8): u128 = -(c ? n | m)
wcpl: (c: Bool, n: u8, m: u8): u128 = ^(c ? n | m)
neg_small: theorem (c: Bool, n: u8, m: u8) { wide(c, n, m) < u128(256) }
neg_exact: theorem (c: Bool, n: u8, m: u8) { wide(c, n, m) == u128(0) - (c ? u128(n) | u128(m)) }
cpl_small: theorem (c: Bool, n: u8, m: u8) { wcpl(c, n, m) < u128(256) }
cpl_exact: theorem (c: Bool, n: u8, m: u8) { wcpl(c, n, m) == ^(c ? u128(n) | u128(m)) }
closed: theorem () { wide(true, 6, 3) != u128(250) }
main: (): i32 = wide(true, 6, 3) == u128(0) - u128(6) && wcpl(false, 6, 3) == ^u128(3) ? 42 | 7
`, map[string]string{"neg_small": "refuted", "neg_exact": "decided", "cpl_small": "refuted", "cpl_exact": "decided", "closed": "decided"}},
		{"call_operand", `idw: (n: u8): u128 = n
neg_small: theorem (n: u8, k: u128) { k != k || -idw(n) < u128(256) }
neg_exact: theorem (n: u8, k: u128) { k != k || -idw(n) == u128(0) - u128(n) }
cpl_small: theorem (n: u8, k: u128) { k != k || ^idw(n) < u128(256) }
cpl_exact: theorem (n: u8, k: u128) { k != k || ^idw(n) == u128(0) - u128(n) - u128(1) }
main: (): i32 = -idw(6) == u128(0) - u128(6) && ^idw(6) == u128(0) - u128(7) ? 42 | 7
`, map[string]string{"neg_small": "refuted", "neg_exact": "decided", "cpl_small": "refuted", "cpl_exact": "decided"}},
		{"own_operand", `own: (n: u8): u128 = -n
small: theorem (n: u8, k: u128) { k != k || own(n) < u128(256) }
wide: theorem (n: u8, k: u128) { k != k || own(n) == u128(0) - u128(n) }
main: (): i32 = own(6) == u128(250) ? 42 | 7
`, map[string]string{"small": "decided", "wide": "refuted"}},
	} {
		t.Run(test.name, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "width.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if code, out := oak(t, "run", path); code != 42 {
				t.Fatalf("the program exits %d, not 42:\n%s", code, out)
			}
			for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}} {
				_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
				got := map[string]string{}
				for _, line := range strings.Split(text, "\n") {
					if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
						got[strings.TrimSuffix(fields[1], ":")] = line
					}
				}
				for name, verdict := range test.want {
					if !strings.HasPrefix(got[name], verdict+" ") {
						t.Errorf("%v: want %s %s, got %q in:\n%s", mode, verdict, name, got[name], text)
					}
				}
			}
		})
	}
}
