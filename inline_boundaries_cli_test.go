package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
)

// An inlined call computes what the call computes, on every lane a command
// offers (docs/spec/90-backend.md section 9, "A call's two typed
// boundaries"). The source inliner once replaced `n := wide(b)` by
// `n := b` for `wide: (v: u8): u32 = v`, and the binding was inferred from
// the argument: the first program below exited 1 at `--opt 0`, `1` and
// `2`, with `--native` and under `oak run`, while `oak prove` decided the
// theorem that says the function returns the wide sum. `oak build
// --verified` built it too, with every body "proven equal to its Oak
// body", and it exited 1: the verifier compares the lowering with the body
// the inliner made. The other two programs are the same omission where it
// did not need a narrower argument: a literal body typed by its new place,
// and a record literal and a payload that take their type arguments from
// the declared result, which `oak build` refused after `oak vet` had
// accepted them.
//
// compiler/e2e_inline_boundaries_test.go sweeps the class through the
// compiler's own stages; this test holds the commands to it, each program
// beside the same program with its helpers `pub`, which the pass leaves as
// calls.
func TestInlinedCallAgreesOnEveryLane(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("no C compiler on PATH")
	}
	t.Setenv("OAKCACHE", t.TempDir())
	helper := regexp.MustCompile(`(?m)^h_[a-z0-9_]*`)
	for _, program := range []struct {
		name, source string
		// verified: the verified native profile builds the program with
		// its helpers inlined (docs/spec/94-assembler.md section 9). The
		// profile may refuse a program: it refuses a binding inferred from
		// a call, so each of these with its helpers `pub`, and a generic
		// sum. What it builds must compute the right value.
		verified bool
	}{
		{name: "declared_result", verified: true, source: `h_wide: (v: u8): u32 = v

pub cell: (b: u8): u32 {
  n := h_wide(b)
  n + n
}

law: theorem (b: u8) { cell(b) == u32(b) + u32(b) }

main: (): i32 {
  b: u8 = 200
  n := h_wide(b)
  m := n + n
  (m > 150 && cell(b) == 400) ?
    | true => 7
    | false => 1
}
`},
		{name: "literal_body", verified: true, source: `h_one: (): u64 = 1

h_sum: (): u8 = 200 + 100

pub cell: (first: Bool): u64 {
  x := h_one()
  k: u64 = h_sum()
  first ?
    | true => x + 4294967295 + k
    | false => h_sum()
}

law: theorem (first: Bool) { cell(first) == (first ? u64(4294967340) | u64(44)) }

main: (): i32 = (cell(true) == 4294967340 && cell(false) == 44) ? 7 | 1
`},
		{name: "declared_instance", source: `Box[T]: type = struct { a: T }

Opt[T]: type = Some: T | None

h_box: (v: u8): Box[u32] = Box { a: v }

h_some: (v: u8): Opt[u32] = Opt.Some(v)

pub cell: (b: u8): u32 {
  p := h_box(b)
  m := h_some(b)
  held: u32 = m ?
    | .Some(v) => v + v
    | .None => 0
  p.a + p.a + held
}

law: theorem (b: u8) { cell(b) == u32(b) * 4 }

main: (): i32 = cell(200) == 800 ? 7 | 1
`},
	} {
		for _, variant := range []struct{ name, source string }{
			{"inlined", program.source},
			{"calls", helper.ReplaceAllStringFunc(program.source, func(name string) string { return "pub " + name })},
		} {
			t.Run(program.name+"/"+variant.name, func(t *testing.T) {
				dir := t.TempDir()
				file := filepath.Join(dir, "program.oak")
				if err := os.WriteFile(file, []byte(variant.source), 0o644); err != nil {
					t.Fatal(err)
				}
				if code, out := oak(t, "vet", file); code != 0 {
					t.Fatalf("oak vet: exit %d\n%s", code, out)
				}
				lanes := [][]string{{"--opt", "0"}, {"--opt", "1"}, {"--opt", "2"}}
				if runtime.GOARCH == "arm64" {
					// The native backend lowers on AArch64 alone.
					lanes = append(lanes, []string{"--native"})
				}
				for _, lane := range lanes {
					bin := filepath.Join(dir, "program"+strings.Join(lane, ""))
					args := append(append([]string{"build"}, lane...), "-o", bin, file)
					if code, out := oak(t, args...); code != 0 {
						t.Fatalf("oak %s: exit %d\n%s", strings.Join(args, " "), code, out)
					}
					if code := exitCode(t, exec.Command(bin).Run()); code != 7 {
						t.Errorf("oak build %s: the program exits %d, want 7", strings.Join(lane, " "), code)
					}
				}
				if runtime.GOARCH == "arm64" {
					bin := filepath.Join(dir, "program--verified")
					code, out := oak(t, "build", "--verified", "-o", bin, file)
					switch {
					case code == 0:
						if code := exitCode(t, exec.Command(bin).Run()); code != 7 {
							t.Errorf("oak build --verified: the program it proved exits %d, want 7\n%s", code, out)
						}
					case program.verified && variant.name == "inlined":
						t.Errorf("oak build --verified: exit %d\n%s", code, out)
					}
				}
				cOptLevel = defaultOptLevel()
				if code, out := oak(t, "run", file); code != 7 {
					t.Errorf("oak run: exit %d, want 7\n%s", code, out)
				}
				if code, out := oak(t, "prove", file); code != 0 || !strings.Contains(out, "decided   law:") {
					t.Errorf("oak prove: exit %d, want law decided\n%s", code, out)
				}
			})
		}
	}
}
