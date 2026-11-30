package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

func TestOakBDDUniqueCollisions(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("requires a system C compiler")
	}
	fixture, err := os.ReadFile("prove/testdata/bdd_unique_driver.oak")
	if err != nil {
		t.Fatal(err)
	}
	source := "package main\n" + lratSourceRegion(t, oakCNFSource, "CNF_INITIAL_SLOTS: u32", "// Reinsert the existing keys") +
		lratSourceRegion(t, oakSolverSource, "NONE: u32", "paused: (") +
		lratSourceRegion(t, oakSolverSource, "next_pow2: (", "variable_node: (") + string(fixture)
	for _, mode := range []string{"c", "native"} {
		t.Run(mode, func(t *testing.T) {
			var diagnostics bytes.Buffer
			build := compiler.New().WithSource("bdd_unique.oak", source).WithDiagnosticSink(asmVerdicts(&diagnostics))
			if mode == "native" {
				if runtime.GOARCH != "arm64" {
					t.Skip("requires ARM64 code generation")
				}
				t.Setenv("OAK_NATIVE_ONLY", "mk")
				build = build.WithNativeBodies()
			}
			bin := filepath.Join(t.TempDir(), "intern")
			if err := compileBinaryTo(&diagnostics, &diagnostics, build, bin, mode, target.Host(), ""); err != nil {
				t.Fatalf("%v\n%s", err, diagnostics.Bytes())
			}
			if mode == "native" && !strings.Contains(diagnostics.String(), "asm unit mk:") {
				t.Fatalf("mk did not reach the native emitter\n%s", diagnostics.Bytes())
			}
			if output, err := exec.CommandContext(t.Context(), bin).CombinedOutput(); err != nil {
				t.Fatalf("%v\n%s", err, output)
			}
		})
	}
}
