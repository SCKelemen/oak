package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A refinement may take the name of a primitive type
// (compiler/e2e_refinement_globals_test.go). A call of the name is then
// the refinement's construction, which is its argument where the
// predicate holds and a trap elsewhere (docs/spec/20-types.md section
// 12); an annotation of the name is still the primitive. The checker says
// which a call is (ast.CallRefinement). The prover's Go half read the
// name instead, in three places of prove/:
//
//   - the lowering of a theorem over u128 (prove/u128_bits.go lowerCall,
//     inferScalarInfo) took `u8(x)` for the builtin conversion, at the
//     builtin's width, so a claim the program falsifies was decided by
//     word-level normalization and the true one refuted;
//   - the same lowering gave a local annotated `u8` the refinement's
//     predicate, so a true claim was refuted at a trap the program never
//     reaches;
//   - the restatement for the decider (prove/prove.go forDecider) retyped
//     a parameter annotated `u8` as the refinement, with its predicate as
//     a hypothesis, so a construction that traps never did.
//
// Each program runs first, to show what it computes. The Go ladder's
// verdicts must be the ones the same program gets under a name of its own
// (`Above`), and no mode may give a wrong one. The default mode may leave
// a row open where the serializer written in Oak still reads the name
// (sam/prove-oak-skipped-names refuses such a call there).
func TestGoHalfReadsARefinementSpelledLikeAPrimitiveByItsBinding(t *testing.T) {
	for _, test := range []struct {
		name, src string
		want      map[string]string // theorem -> decided or refuted
	}{
		{"u128_construction", `u8: type = u128 where value > 5
f: (x: u128): u128 = u8(x)
small: theorem (x: u128) { x <= u128(5) || f(x) < u128(256) }
keeps: theorem (x: u128) { x <= u128(5) || f(x) == x }
main: (): i32 = f(u128(300)) == u128(300) ? 42 | 7
`, map[string]string{"small": "refuted", "keeps": "decided"}},
		{"u64_construction_widened", `u8: type = u64 where value > 5
f: (x: u64): u128 = u128(u8(x))
small: theorem (x: u64) { x <= u64(5) || f(x) < u128(256) }
keeps: theorem (x: u64) { x <= u64(5) || f(x) == u128(x) }
main: (): i32 = f(u64(300)) == u128(300) ? 42 | 7
`, map[string]string{"small": "refuted", "keeps": "decided"}},
		{"u128_annotated_local", `u8: type = u128 where value > 5
g: (x: u128): u128 {
  y: u8 = u8_trunc_u128(x)
  u128(y)
}
low_byte: theorem (x: u128) { g(x) == x & u128(255) }
whole: theorem (x: u128) { g(x) == x }
main: (): i32 = g(u128(3)) == u128(3) ? 42 | 7
`, map[string]string{"low_byte": "decided", "whole": "refuted"}},
		{"annotated_parameter", `u8: type = byte where value > 5
f: (x: u8): u8 = u8(x)
same: theorem (x: u8) { f(x) == x }
above_five: theorem (x: u8) { x <= 5 || f(x) == x }
main: (): i32 {
  y: u8 = 200
  f(y) == 200 ? 42 | 7
}
`, map[string]string{"same": "refuted", "above_five": "decided"}},
	} {
		t.Run(test.name, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "refined.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if code, out := oak(t, "run", path); code != 42 {
				t.Fatalf("the program exits %d, not 42:\n%s", code, out)
			}
			rows := func(text string) map[string]string {
				lines := map[string]string{}
				for _, line := range strings.Split(text, "\n") {
					if fields := strings.Fields(line); len(fields) >= 2 && strings.HasSuffix(fields[1], ":") && fields[0] != "oak" {
						lines[strings.TrimSuffix(fields[1], ":")] = line
					}
				}
				return lines
			}
			for _, mode := range [][]string{{"--solver", "go"}, {"--solver", "sat", "--cross", "none"}, nil} {
				_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
				got := rows(text)
				for name, verdict := range test.want {
					line := got[name]
					switch {
					case verdict == "decided" && strings.HasPrefix(line, "refuted "),
						verdict == "refuted" && (strings.HasPrefix(line, "decided ") || strings.HasPrefix(line, "proved ")):
						t.Errorf("%v: %s is wrong: %q in:\n%s", mode, name, line, text)
					case mode != nil && !strings.HasPrefix(line, verdict+" "):
						t.Errorf("%v: want %s %s, got %q in:\n%s", mode, name, verdict, line, text)
					case mode == nil && !strings.HasPrefix(line, verdict+" ") && !strings.HasPrefix(line, "open "):
						t.Errorf("the default mode: want %s %s or open, got %q in:\n%s", name, verdict, line, text)
					}
				}
			}
		})
	}
}
