package compiler

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/target"
)

// Bind the real source text and complete single-function ELF to the theorem.
// All register states are quantified in Lean. Go supplies artifact witnesses.
func TestARM64ScalarLeafSourceObjectProof(t *testing.T) {
	lake := findLake()
	if lake == "" {
		if os.Getenv("OAK_REQUIRE_ARM64_LEAN") == "1" {
			t.Fatal("OAK_REQUIRE_ARM64_LEAN=1 requires lake")
		}
		t.Skip("Lean toolchain unavailable")
	}
	root := filepath.Join("..", "spec", "lean")
	run := func(t *testing.T, args ...string) string {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), lake, args...)
		cmd.Dir = root
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("lake %v: %v\n%s", args, err, out)
		}
		return string(out)
	}
	run(t, "build", "Oak.AArch64ScalarLeaf")
	var witness strings.Builder
	witness.WriteString("import Oak.AArch64ScalarLeaf\nopen Oak.AArch64ScalarLeaf Oak.NativeBitwiseObject\n")
	var declarations []string
	for _, size := range []struct{ typ, lean string }{{"u32", "w32"}, {"u64", "x64"}} {
		for _, op := range []struct{ symbol, lean string }{
			{"+", "add"}, {"-", "sub"}, {"*", "mul"}, {"&", "and"}, {"|", "or"}, {"^", "xor"},
		} {
			if !t.Run(size.typ+"/"+op.lean, func(t *testing.T) {
				source := fmt.Sprintf("pub combine: (a: %[1]s, b: %[1]s): %[1]s = (a %[2]s b)\n", size.typ, op.symbol)
				obj, err := New().WithSource("leaf.oak", source).
					WithTarget(target.Target{OS: target.OSLinux, Arch: target.ArchArm64}).
					EmitNativeObject(asm.ELF).Get()
				if err != nil {
					t.Fatal(err)
				}
				namespace := size.typ + "_" + op.lean
				fmt.Fprintf(&witness, "namespace %s\ndef obj := fromUInt8 %s\ndef src := %q\n", namespace, rv64ImageLeanBytes(obj), source)

				fmt.Fprintf(&witness, "theorem artifact : accepts src obj .%s .%s = true := by decide +kernel\n", size.lean, op.lean)
				// Change the actual ELF's first text instruction and the actual source
				// independently. Both must be tied to admission.
				fmt.Fprintf(&witness, "example : accepts src (obj.set 64 ((obj.getD 64 0) ^^^ 1)) .%s .%s = false := by decide +kernel\n", size.lean, op.lean)
				fmt.Fprintf(&witness, "example : accepts (src ++ \"x\") obj .%s .%s = false := by decide +kernel\n", size.lean, op.lean)
				witness.WriteString("def execution := @source_object_execution src obj _ _ artifact\n#print axioms artifact\n#print axioms execution\n")
				fmt.Fprintf(&witness, "end %s\n", namespace)
				declarations = append(declarations, namespace+".artifact", namespace+".execution")
			}) {
				return
			}
		}
	}
	path := filepath.Join(t.TempDir(), "ActualLeaves.lean")
	if err := os.WriteFile(path, []byte(witness.String()), 0600); err != nil {
		t.Fatal(err)
	}
	output := run(t, "env", "lean", "-j1", path)
	if err := auditWasmCoreAxioms(output, declarations); err != nil {
		t.Fatalf("proof dependencies: %v\n%s", err, output)
	}
}
