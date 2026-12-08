package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// proofRow matches a result row of `oak prove`.
var proofRow = regexp.MustCompile(`(?m)^(decided|proved|refuted|open|pending)\s`)

// A row is an obligation's only when the generator made the declaration.
//
// A file cannot declare a theorem spelled like a generated obligation any
// more: the name contains `__`, which no source may write, in a file given
// alone as in a package (docs/spec/83-modules.md section 7). The front end
// refuses each such name, in the Go ladder's mode and in the mode of the
// solver written in Oak, so the command prints no row and projects nothing.
// That is what the cases `ordinary` and `collision` hold now. What they no
// longer reach is unchanged in the prover and is to be held from below the
// loader: that the row of a user theorem named like an obligation keeps the
// meaning of its source and is projected as a source theorem (`ordinary`),
// and that a generated obligation whose name a declaration has taken stops
// the run (`collision`). `reachable` holds, as before, the rows of the
// obligations the generator makes.
func TestProofRowsRetainTheirSourceMeaning(t *testing.T) {
	dir := t.TempDir()
	const reserved = "error[OAK-M0108]"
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
`, 2, []string{reserved, "false_claim__base", "false_claim__step", "ordinary__exclusive__Device__act__Idle__0__1"}},
		{"reachable", `
Gate: protocol = {
  initial Closed
  unlock(n: u8): Closed -> Unreachable when n < u8(0)
  stay: Unreachable -> Unreachable
}
closed: invariant (s: GateState) = s == .Closed
`, 0, []string{"decided   closed: invariant", "decided   closed__base:", "decided   closed__step:"}},
		{"collision", `
Gate: protocol = { initial Closed; stay: Closed -> Closed }
closed: invariant (s: GateState) = s == .Closed
closed__base: theorem () = true
`, 2, []string{reserved}},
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
				if ex.rows[0] != reserved {
					return
				}
				if proofRow.MatchString(out) {
					t.Errorf("a file the front end rejects has a row:\n%s", out)
				}
				if _, err := os.Stat(projection); ex.name == "ordinary" && err == nil {
					t.Errorf("a file the front end rejects was projected to %s", filepath.Base(projection))
				}
			})
		}
	}
}
