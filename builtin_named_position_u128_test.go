package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// A program may declare a type under a builtin type's name, and the name
// written alone where a type stands is the builtin all the same: in the
// annotation of a field, a parameter, a local and a result
// (docs/spec/20-types.md section 11.0c). Beside
// `int: type = u32 where value > 5`, a field `f: int` holds -3.
//
// The lowering of a theorem over u128 (prove/u128_bits.go) read such an
// annotation through the decider's guards, as the refinement: unsigned,
// with its predicate as a hypothesis or a trap. So every mode decided a
// claim the program falsifies ("f > 5", "f >= 0"), by word-level
// normalization. The rows are the u128 rows of the table at
// reviews/v1-2026-11/fixes/probes/batch10/prover-reads-a-fields-builtin-name-as-the-declaration/table,
// where each program also has a member of u128, so the theorem goes to
// that lowering. The other half of the class, asm's oakTypeOf, is the
// native-validation session's (#1384).
//
// Each program runs first and exits 42, which shows that `low` (and
// `nonneg`) is false at the value main holds. The layout model reads a
// field's annotation as the checker does, and places neither the builtin
// int nor uint (#1386), so the two field programs may stop there instead
// (OAK-R0305: the record has no layout, docs/spec/40-records.md
// section 6). The closed `at`, which `--solver go` evaluates in the
// interpreter, must then be refuted in the build's place. No mode may
// decide a claim the program falsifies (low, nonneg, and the closed at)
// or refute the true one (same).
func TestU128PositionNamedLikeABuiltinIsTheBuiltin(t *testing.T) {
	for _, test := range []struct{ name, src string }{
		{"int_field", `int: type = u32 where value > 5
R: type = struct { f: int, w: u128 }
h: (r: R): Bool = r.f > 5 && r.w == r.w
nn: (r: R): Bool = r.f >= 0 && r.w == r.w
low: theorem (r: R) { h(r) }
nonneg: theorem (r: R) { nn(r) }
at: theorem () { h(R { f: -3, w: u128(1) }) }
same: theorem (r: R) { r.f == r.f && r.w == r.w }
main: (): i32 = h(R { f: -3, w: u128(1) }) ? 7 | 42
`},
		{"int_local", `int: type = u32 where value > 5
h: (y: int, w: u128): Bool {
  x: int = y
  x > 5 && w == w
}
nn: (y: int, w: u128): Bool {
  x: int = y
  x >= 0 && w == w
}
low: theorem (x: int, w: u128) { h(x, w) }
nonneg: theorem (x: int, w: u128) { nn(x, w) }
at: theorem () { h(-3, u128(1)) }
same: theorem (x: int, w: u128) { x == x && w == w }
main: (): i32 = h(-3, u128(1)) ? 7 | 42
`},
		{"int_parameter", `int: type = u32 where value > 5
h: (x: int, w: u128): Bool = x > 5 && w == w
nn: (x: int, w: u128): Bool = x >= 0 && w == w
low: theorem (x: int, w: u128) { h(x, w) }
nonneg: theorem (x: int, w: u128) { nn(x, w) }
at: theorem () { h(-3, u128(1)) }
same: theorem (x: int, w: u128) { x == x && w == w }
main: (): i32 = h(-3, u128(1)) ? 7 | 42
`},
		{"int_result", `int: type = u32 where value > 5
k: (x: int): int = x
h: (x: int, w: u128): Bool = k(x) > 5 && w == w
nn: (x: int, w: u128): Bool = k(x) >= 0 && w == w
low: theorem (x: int, w: u128) { h(x, w) }
nonneg: theorem (x: int, w: u128) { nn(x, w) }
at: theorem () { h(-3, u128(1)) }
same: theorem (x: int, w: u128) { x == x && w == w }
main: (): i32 = h(-3, u128(1)) ? 7 | 42
`},
		{"uint_field", `uint: type = i64 where value > 5
R: type = struct { f: uint, w: u128 }
h: (r: R): Bool = r.f > 5 && r.w == r.w
low: theorem (r: R) { h(r) }
at: theorem () { h(R { f: 0, w: u128(1) }) }
same: theorem (r: R) { r.f == r.f && r.w == r.w }
main: (): i32 = h(R { f: 0, w: u128(1) }) ? 7 | 42
`},
		{"uptr_parameter", `uptr: type = i32 where value > 5
h: (x: uptr, w: u128): Bool = x > 5 && w == w
low: theorem (x: uptr, w: u128) { h(x, w) }
at: theorem () { h(0, u128(1)) }
same: theorem (x: uptr, w: u128) { x == x && w == w }
main: (): i32 = h(0, u128(1)) ? 7 | 42
`},
	} {
		t.Run(test.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "named.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			code, out := oak(t, "run", path)
			built := code == 42
			if !built && !(strings.HasSuffix(test.name, "_field") && strings.Contains(out, "OAK-R0305")) {
				t.Fatalf("the program exits %d, not 42:\n%s", code, out)
			}
			row := regexp.MustCompile(`(?m)^(decided|proved|refuted|open|pending)\s+([A-Za-z0-9_]+):`)
			for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}} {
				_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
				seen, atRefuted := 0, false
				for _, m := range row.FindAllStringSubmatch(text, -1) {
					verdict, theorem := m[1], m[2]
					seen++
					atRefuted = atRefuted || (theorem == "at" && verdict == "refuted")
					switch {
					case theorem == "same" && verdict == "refuted":
						t.Errorf("%v: the true claim %s is refuted:\n%s", mode, theorem, text)
					case theorem != "same" && (verdict == "decided" || verdict == "proved"):
						t.Errorf("%v: %s, which the program falsifies, is %s:\n%s", mode, theorem, verdict, text)
					}
				}
				if !built && strings.Join(mode, " ") == "--solver go" && !atRefuted {
					t.Errorf("%v: the program does not build, and the closed at is not refuted in its place:\n%s", mode, text)
				}
				if seen == 0 {
					t.Errorf("%v: no verdict rows:\n%s", mode, text)
				}
			}
		})
	}
}

// The name in a callee's parameter, under a closed theorem: beside
// `u128: type = u8 where value > 5`, `take(300)` holds 300 and is true,
// and `narrow(300)`, which asks for 44, is false. forDecider restated
// every callee by the annotation's spelling, so `take` became `(k: u8)`;
// the default mode's deferred bit-level rung handed the u128 problem to
// the Go u128 decider, which bound 300 at 8 bits and refuted `kept`,
// while `--solver go` decided it at its exhaustive rung. The row is the
// one at
// reviews/v1-2026-11/fixes/probes/batch10/alias-under-a-builtin-types-name/prover-refutes-u128.
func TestU128CalleeNamedLikeABuiltinIsTheBuiltin(t *testing.T) {
	src := `u128: type = u8 where value > 5
pub take: (k: u128): Bool = k == 300
pub narrow: (k: u128): Bool = k == 44
row: (): Bool {
  take(300)
}
kept: theorem () { row() }
direct: theorem () { take(300) }
wrapped: theorem () { narrow(300) }
main: (): i32 = (row() && !narrow(300)) ? 42 | 7
`
	path := filepath.Join(t.TempDir(), "callee.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "run", path); code != 42 {
		t.Fatalf("the program exits %d, not 42:\n%s", code, out)
	}
	want := map[string]string{"kept": "decided", "direct": "decided", "wrapped": "refuted"}
	verdictRow := regexp.MustCompile(`(?m)^(decided|proved|refuted|open|pending)\s+([A-Za-z0-9_]+):`)
	for _, mode := range [][]string{nil, {"--solver", "go"}, {"--solver", "sat", "--cross", "none"}} {
		_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
		got := map[string]string{}
		for _, m := range verdictRow.FindAllStringSubmatch(text, -1) {
			got[m[2]] = m[1]
		}
		for theorem, verdict := range want {
			if got[theorem] != verdict {
				t.Errorf("%v: %s is %q, want %s:\n%s", mode, theorem, got[theorem], verdict, text)
			}
		}
	}
}
