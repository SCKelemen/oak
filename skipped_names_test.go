package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The Oak parser skips a top-level declaration outside its subset
// (prove/solver/tree.oak px_recover), and a theorem that calls one is to be
// refused. The serializer refused only the names it did not know: a
// skipped function spelled like a builtin (a generic is_nan or min, an abs
// or a len the parser skips at its pipeline) was serialized as the builtin,
// so `--solver self` and the default ladder's enumeration in Oak
// (`--cross none`) refuted what the program makes true and decided its
// negation. The raw table now carries the names the skipped declarations
// claim, and the serializer (prove/solver/syntax.oak raw_skipped, reason
// 202) and the Lean projection (reason 937) refuse a call to one, as the
// Go serializer refuses a call to a generic function. Each program runs
// first: it is the program's function, not the builtin, that main calls.
func TestOakSkippedDeclarationKeepsItsName(t *testing.T) {
	for _, test := range []struct {
		name, decls, params, claim, twin, main string
	}{
		{"is_nan", "is_nan[T]: (x: T): Bool = true", "", "is_nan(0.5)", "!is_nan(0.5)",
			"main: (): i32 = is_nan(0.5) ? 42 | 1"},
		{"min", "min[T]: (a: T, b: T): T = a", "", "min(2.0, 1.0) == 2.0", "min(2.0, 1.0) == 1.0",
			"main: (): i32 = min(2.0, 1.0) == 2.0 ? 42 | 1"},
		{"abs", "keep: (x: f64): f64 = x\nabs: (x: f64): f64 = x |> keep", "", "abs(-2.0) == -2.0", "abs(-2.0) == 2.0",
			"main: (): i32 = abs(-2.0) == -2.0 ? 42 | 1"},
		{"len", "keep: (v: u32): u32 = v\nlen: (x: [1]u8): u32 = u32(7) |> keep", "a: [1]u8", "len(a) == u32(7)", "len(a) == u32(1)",
			"main: (): i32 {\n  a: [1]u8 = [u8(0)]\n  len(a) == u32(7) ? { 42 } | { 1 }\n}"},
	} {
		t.Run(test.name, func(t *testing.T) {
			src := test.decls + "\n\n" +
				"holds: theorem (" + test.params + ") { " + test.claim + " }\n" +
				"fails: theorem (" + test.params + ") { " + test.twin + " }\n\n" +
				test.main + "\n"
			dir := t.TempDir()
			path := filepath.Join(dir, "skipped.oak")
			if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
				t.Fatal(err)
			}
			if code, out := oak(t, "run", path); code != 42 {
				t.Fatalf("the program exits %d, not 42 (its own %s):\n%s", code, test.name, out)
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
			_, text := oak(t, "prove", "--solver", "self", "--cross", "none", "--lean", filepath.Join(dir, "Skipped.lean"), path)
			got := rows(text)
			for _, name := range []string{"holds", "fails"} {
				if !strings.HasPrefix(got[name], "open ") || !strings.Contains(got[name], "(reason 202)") {
					t.Errorf("--solver self: want %s open with reason 202, got %q in:\n%s", name, got[name], text)
				}
			}
			if !strings.Contains(text, "not projected (first reason 937)") {
				t.Errorf("--solver self --lean: want the projection refused with reason 937 in:\n%s", text)
			}
			for _, mode := range [][]string{{"--cross", "none"}, nil} {
				_, text := oak(t, append(append([]string{"prove"}, mode...), path)...)
				got := rows(text)
				if !strings.HasPrefix(got["holds"], "decided ") || !strings.HasPrefix(got["fails"], "refuted ") {
					t.Errorf("%v: want holds decided and fails refuted, got %q and %q in:\n%s", mode, got["holds"], got["fails"], text)
				}
			}
		})
	}
}
