package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A body every path of which traps (a division by a zero local) carries a
// trusted verdict, not a proven one, so the verified profile refuses it.
// The refusal must gate every output mode: the C-emitting paths used to
// return before the profile check and left a C file that looked like a
// successful build.
const verifiedGateRefusedProgram = `pub held: (n: u32): u32 {
  zero: u32 = u32(0)
  n / zero
}

main: (): i32 {
  u32(6) == u32(6) ? i32_bits_u32(u32(6) - u32(6)) | i32_bits_u32(held(u32(1)))
}
`

const verifiedGateProvenProgram = `add3: (a: u32, b: u32, c: u32): u32 = a + b + c

clamp: (v: u32, hi: u32): u32 = v > hi ? hi | v

main: (): i32 {
  i32_bits_u32(clamp(add3(u32(1), u32(2), u32(3)), u32(4)) - u32(4))
}
`

func TestBuildVerifiedProfileRefusesEveryOutputMode(t *testing.T) {
	source := filepath.Join(writeTree(t, map[string]string{"main.oak": verifiedGateRefusedProgram}), "main.oak")
	for _, tc := range []struct {
		name   string
		output string
		flags  []string
	}{
		{name: "binary", output: "program"},
		{name: "c output", output: "program.c"},
		{name: "emit-c", output: "program", flags: []string{"--emit-c"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			out := filepath.Join(t.TempDir(), tc.output)
			args := append([]string{"build", "--verified", "--target", "darwin/arm64"}, tc.flags...)
			args = append(args, "-o", out, source)
			code, log := oak(t, args...)
			if code == 0 {
				t.Fatalf("a refused program exited 0:\n%s", log)
			}
			for _, want := range []string{
				"verified profile: 1 bodies are not proven",
				"trusted: every path traps (1): held",
			} {
				if !strings.Contains(log, want) {
					t.Errorf("refusal lacks %q:\n%s", want, log)
				}
			}
			if strings.Contains(log, "Built ") {
				t.Errorf("refused build reported Built:\n%s", log)
			}
			if _, err := os.Stat(out); !os.IsNotExist(err) {
				t.Errorf("refused build left an output artifact at %s", out)
			}
		})
	}
}

// The gate refuses only what the profile refuses: a program whose bodies
// are all proven still emits C under --verified.
func TestBuildVerifiedProfileEmitsCForProvenProgram(t *testing.T) {
	source := filepath.Join(writeTree(t, map[string]string{"main.oak": verifiedGateProvenProgram}), "main.oak")
	out := filepath.Join(t.TempDir(), "program.c")
	code, log := oak(t, "build", "--verified", "--target", "darwin/arm64", "--emit-c", "-o", out, source)
	if code != 0 {
		t.Fatalf("a proven program was refused: %d\n%s", code, log)
	}
	if !strings.Contains(log, "Built ") {
		t.Errorf("a successful C build did not report Built:\n%s", log)
	}
	codeBytes, err := os.ReadFile(out)
	if err != nil {
		t.Fatalf("reading the emitted C: %v", err)
	}
	if len(codeBytes) == 0 {
		t.Fatal("the emitted C is empty")
	}
}
