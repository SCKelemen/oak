package typechecker

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"
)

// The independent graph oracle runs in the parent test on every machine.
func checkBorrowStorageGraphLean(t *testing.T, presence []bool) {
	t.Helper()
	lake, err := exec.LookPath("lake")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_BORROW_PRESENCE_LEAN") != "" {
			t.Fatal("lake required to compare borrow presence with Lean")
		}
		t.Skip("lake unavailable for borrow-presence correspondence")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()
	run := func(args ...string) []byte {
		t.Helper()
		cmd := exec.CommandContext(ctx, lake, args...)
		cmd.Dir = filepath.Join("..", "spec", "lean")
		output, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("lake %v: %v\n%s", args, err, output)
		}
		return output
	}
	run("build", "Oak.BorrowPresence")
	lean := bytes.TrimSpace(run("env", "lean", "--run", "CheckBorrowPresence.lean"))
	if len(lean) != len(presence) {
		t.Fatalf("Lean returned %d bytes for %d Go decisions", len(lean), len(presence))
	}
	for i, borrowed := range presence {
		want := byte('0')
		if borrowed {
			want = '1'
		}
		if lean[i] != want {
			t.Fatalf("edges=%09b borrowedMask=%03b root=%d: Go=%c Lean=%q", i/(8*3), (i/3)%8, i%3, want, lean[i])
		}
	}
	t.Logf("Go and Lean agree on %d record graph roots", len(presence))
}
