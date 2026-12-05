package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestOakSolverQuantifierUninterpretedSoundness exercises the Oak solver
// (prove/solver/bdd.oak select_depends_on_leaf) directly to ensure a false
// theorem combining quantifiers with uninterpreted division/float operations
// over the bound variable is never falsely decided.
func TestOakSolverQuantifierUninterpretedSoundness(t *testing.T) {
	const src = `
valid_quant: theorem (y: u32) { exists (x: u8) { u32(x) == (y & u32(255)) } }

div_quant_false: theorem (y: u32) { exists (c: u16) { forall (x: u8) { u16_trunc_u32((y + u32(x)) / u32(3)) == c } } }

float_quant_false: theorem (y: f32) { exists (c: u16) { forall (x: u8) { u16_saturating_f32(f32_round_u8(x) + y) == c } } }

main: (): i32 = 0
`
	file := filepath.Join(t.TempDir(), "quant_uninterpreted.oak")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out := oak(t, "prove", "--solver", "oak", file)
	t.Logf("oak prove --solver oak exit=%d:\n%s", code, out)
	if !strings.Contains(out, "decided   valid_quant:") {
		t.Fatalf("expected Oak solver to decide valid_quant (exit %d):\n%s", code, out)
	}
	for _, name := range []string{"div_quant_false", "float_quant_false"} {
		if strings.Contains(out, "decided   "+name+":") {
			t.Fatalf("Oak solver falsely decided %s:\n%s", name, out)
		}
		if !strings.Contains(out, "open      "+name+":") && !strings.Contains(out, "refuted   "+name+":") {
			t.Fatalf("expected Oak solver to report open or refuted for %s (exit %d):\n%s", name, code, out)
		}
	}
}
