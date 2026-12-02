package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestProofRowsRetainTheirSourceMeaning(t *testing.T) {
	dir := t.TempDir()
	sources := []struct {
		name, body string
		status     int
		rows       []string
	}{
		{"ordinary", `
false_claim: theorem () = false
false_claim__base: theorem () = true
false_claim__step: theorem () = true
ordinary__exclusive__Device__act__Idle__0__1: theorem () = false
`, 1, []string{"refuted   false_claim:", "decided   false_claim__base:", "decided   false_claim__step:", "refuted   ordinary__exclusive__Device__act__Idle__0__1:"}},
		{"reachable", `
Gate: protocol = {
  initial Closed
  unlock(n: u8): Closed -> Unreachable when n < u8(0)
  stay: Unreachable -> Unreachable
}
closed: theorem (s: GateState) = s == .Closed
`, 0, []string{"decided   closed: invariant", "decided   closed__base:", "decided   closed__step:"}},
		{"collision", `
Gate: protocol = { initial Closed; stay: Closed -> Closed }
closed: theorem (s: GateState) = s == .Closed
closed__base: theorem () = true
`, 2, []string{"generated theorem closed__base conflicts"}},
	}
	for _, ex := range sources {
		path := filepath.Join(dir, ex.name+".oak")
		if err := os.WriteFile(path, []byte(ex.body+"\nmain: (): i32 = 0\n"), 0600); err != nil {
			t.Fatal(err)
		}
		for _, mode := range []string{"go", "self"} {
			t.Run(ex.name+"/"+mode, func(t *testing.T) {
				projection := filepath.Join(t.TempDir(), "Theorems.lean")
				args := []string{"prove", "--solver", mode, "--cross", "none", "--witness"}
				if ex.name == "ordinary" {
					args = append(args, "--lean", projection)
				}
				code, out := oak(t, append(args, path)...)
				if code != ex.status {
					t.Fatalf("exit %d, want %d:\n%s", code, ex.status, out)
				}
				for _, row := range ex.rows {
					if !strings.Contains(out, row) {
						t.Errorf("missing %q:\n%s", row, out)
					}
				}
				if ex.name == "ordinary" {
					lean, err := os.ReadFile(projection)
					if err != nil || !strings.Contains(string(lean), "ordinary__exclusive__Device__act__Idle__0__1") {
						t.Errorf("source theorem missing in projection: %v\n%s", err, lean)
					}
				}
			})
		}
	}
}
