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
// 203) and the Lean projection (reason 937) refuse a call to one, as the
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
				if !strings.HasPrefix(got[name], "open ") || !strings.Contains(got[name], "(reason 203)") {
					t.Errorf("--solver self: want %s open with reason 203, got %q in:\n%s", name, got[name], text)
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

// The Lean projection in Oak (prove/solver/lean.oak step_call_l) took
// `len`, `is_valid_utf8`, `view`, `span` and the conversions for the
// builtins before it looked for the program's function of the name, so a
// program's own `len` was projected as the array's size. The serializer
// and the Go extractor call the program's function (the Go extractor reads
// the checked tree, where compiler/builtin_shadow.go renamed it); the
// projection now agrees with the Go extractor byte for byte.
func TestOakLeanProjectionCallsTheProgramsFunction(t *testing.T) {
	const src = `len: (x: [1]u8): u32 = u32(7)
is_valid_utf8: (x: [1]u8): Bool = false

holds_len: theorem (a: [1]u8) { len(a) == u32(7) }
holds_utf8: theorem (a: [1]u8) { !is_valid_utf8(a) }

main: (): i32 {
  a: [1]u8 = [u8(0)]
  (len(a) == u32(7) && !is_valid_utf8(a)) ? { 42 } | { 1 }
}
`
	dir := t.TempDir()
	path := filepath.Join(dir, "own.oak")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out := oak(t, "run", path); code != 42 {
		t.Fatalf("the program exits %d, not 42 (its own len and is_valid_utf8):\n%s", code, out)
	}
	_, text := oak(t, "prove", "--solver", "self", "--cross", "go", "--lean", filepath.Join(dir, "Own.lean"), path)
	for _, want := range []string{"decided   holds_len:", "decided   holds_utf8:", "the Lean projection agrees with the Go extractor"} {
		if !strings.Contains(text, want) {
			t.Errorf("want %q in:\n%s", want, text)
		}
	}
}

// The serializer written in Oak read `arm64.<member>(x)` as the arm64
// instruction by the library's spelling alone (prove/solver/syntax.oak
// instruction_code). A binding of the name shadows the library
// (docs/spec/92-ffi.md section 2): over a local or a parameter `arm64` of
// a record type, `arm64.rev32(x)` calls the program's rev32 by uniform
// call syntax. `--solver self` and the default ladder's enumeration in Oak
// refuted the claim and decided what the instruction would give. The
// serializer now refuses such a call (reason 110, a call through a
// member), and the Go ladder, which reads the call the checker rewrote,
// decides the claim and refutes its twin.
func TestOakLibraryNameBoundByTheProgram(t *testing.T) {
	for _, test := range []struct{ name, src string }{
		{"local", `Arm: type = struct { v: u32 }

rev32: (a: Arm, x: u32): u32 = x + u32(1)

f: (x: u32): u32 {
  arm64: Arm = Arm { v: 0 }
  arm64.rev32(x)
}

holds: theorem (x: u8) { f(u32(x)) == u32(x) + u32(1) }
fails: theorem () { f(u32(1)) == u32(16777216) }

main: (): i32 = i32_bits_u32(f(u32(41)))
`},
		{"parameter", `Arm: type = struct { v: u32 }

clz32: (a: Arm, x: u32): u32 = x + a.v

f: (arm64: Arm, x: u32): u32 = arm64.clz32(x)

holds: theorem (x: u8) { f(Arm { v: 2 }, u32(x)) == u32(x) + u32(2) }
fails: theorem () { f(Arm { v: 2 }, u32(1)) == u32(31) }

main: (): i32 = i32_bits_u32(f(Arm { v: 2 }, u32(40)))
`},
	} {
		t.Run(test.name, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "bound.oak")
			if err := os.WriteFile(path, []byte(test.src), 0o644); err != nil {
				t.Fatal(err)
			}
			if code, out := oak(t, "run", path); code != 42 {
				t.Fatalf("the program exits %d, not 42 (its own function):\n%s", code, out)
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
			_, text := oak(t, "prove", "--solver", "self", "--cross", "none", path)
			got := rows(text)
			for _, name := range []string{"holds", "fails"} {
				if !strings.HasPrefix(got[name], "open ") || !strings.Contains(got[name], "(reason 110)") {
					t.Errorf("--solver self: want %s open with reason 110, got %q in:\n%s", name, got[name], text)
				}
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
