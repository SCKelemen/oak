package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestKernelParameterOfUnitIsNamedWhereTheEmitterIsReached holds the words
// of the kernel subset's check for a kernel's parameter of type `()`
// (docs/spec/56-kernels.md section 2; found after the review, D93). The
// parameter has no element, and the Metal emitter's check of what crosses
// to the device said of it "kernel fill:  has no size in the layout
// model", naming neither the parameter nor a type. `oak vet`, every build
// and `oak run` refuse the parameter before the emitter is asked
// (OAK-C0302, docs/spec/90-backend.md section 5b); `oak prove`, in both
// modes, and the session are not held to that restriction and reach the
// emitter, which now names both.
func TestKernelParameterOfUnitIsNamedWhereTheEmitterIsReached(t *testing.T) {
	const kernel = "fill: (gid: u32, u: (), out: [*]f32): () (kernel) = { out[gid] = 1.0 }\n"
	const says = ":1:1: metal: kernel fill: parameter u: a kernel takes buffers, scalars, and records of those, got ()"
	file := filepath.Join(t.TempDir(), "fill.oak")
	if err := os.WriteFile(file, []byte(kernel+"\nholds: theorem (x: u8) { x == x }\n\nmain: (): i32 = 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, args := range [][]string{{"prove", file}, {"prove", "--solver", "go", file}} {
		code, out := oak(t, args...)
		if code != 2 || !strings.Contains(out, "error[OAK-K0101]: "+file+says) || strings.Contains(out, "has no size in the layout model") {
			t.Errorf("oak %s: exit %d, want 2 with the parameter and its type named:\n%s", strings.Join(args[:len(args)-1], " "), code, out)
		}
	}
	if code, out := oak(t, "vet", file); code != 1 || !strings.Contains(out, "error[OAK-C0302]: "+file+":1:21: parameter u: ") || strings.Contains(out, "OAK-K0101") {
		t.Errorf("oak vet: exit %d, want 1 with OAK-C0302 at the parameter:\n%s", code, out)
	}
	stdout, stderr, _ := replSession(t, kernel)
	if session := strings.Join(stdout, "\n") + "\n" + stderr; !strings.Contains(session, "error[OAK-K0101]: repl.oak"+says) || strings.Contains(session, "has no size in the layout model") {
		t.Errorf("the session, want the parameter and its type named:\n%s", session)
	}
}
