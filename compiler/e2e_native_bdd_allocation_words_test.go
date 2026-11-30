package compiler

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/nativegen"
)

// Select the production solver worker and verify the exact post-schedule lane
// directly so candidate fallback cannot hide an incorrect code transformation.
func TestNativePostScheduleBDDAllocationWords(t *testing.T) {
	model, err := New().WithPackageDir(filepath.Join("..", "prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	const name = "bdd_allocation_words"
	functions, _ := effectFunctions(model.Tree.Root)
	source := functions[name]
	if source == nil {
		t.Fatalf("missing production function %s", name)
	}
	lane := nativegen.Lane{
		Arch: asm.ArchArm64, NoReductions: true,
		Strength: true, Fuse: true, Schedule: true, Reallocate: true,
		Cleanup: true, PostScheduleCleanup: true,
	}
	body, err := nativegen.CompileFor(lane, source, functions, nil, nil, constantGlobals(model.Tree.Root, model.TypeChecker), model.TypeChecker)
	if err != nil {
		t.Fatal(err)
	}
	if errs := asm.Check(body, source, map[string]bool{name: true}); len(errs) != 0 {
		t.Fatal(errs)
	}
	if v := asm.Verify(body, source, source.Body); v.Kind != asm.VerdictProven {
		t.Fatalf("post-schedule worker: %s: %s", v.Kind, v.Message)
	}

	// Reproduce the rejected simplification. AAPCS64 allows the caller to
	// supply any upper 32 bits of X0 alongside its u32 cap in W0.
	broken := *body
	broken.Items = nil
	for _, item := range body.Items {
		if ins, ok := item.(asm.Instruction); ok && ins.String() == "mov w0, w0" {
			continue
		}
		broken.Items = append(broken.Items, item)
	}
	if len(broken.Items) != len(body.Items)-1 {
		t.Fatalf("expected one zero extension of cap in W0:\n%s", nativegen.Describe(body))
	}
	if v := asm.Verify(&broken, source, source.Body); v.Kind != asm.VerdictMismatch || !strings.Contains(v.Message, "cap#upper32=") {
		t.Fatalf("missing upper-word counterexample: %s: %s", v.Kind, v.Message)
	}
}
