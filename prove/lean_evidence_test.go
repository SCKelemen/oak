package prove

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func evidenceLean(t testing.TB) string {
	t.Helper()
	lean, err := exec.LookPath("lean")
	if err != nil {
		home, _ := os.UserHomeDir()
		lean = filepath.Join(home, ".elan", "bin", "lean")
		if _, err := os.Stat(lean); err != nil {
			t.Skip("Lean toolchain unavailable")
		}
	}
	pin, err := os.ReadFile(filepath.Join("..", "spec", "lean", "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("ELAN_TOOLCHAIN", strings.TrimSpace(string(pin)))
	return lean
}

func TestCheckWithLeanRequiresKernelEvidence(t *testing.T) {
	const projection = `namespace Evidence
axiom assumption : False
theorem good_holds (_ : Nat) : True := by trivial
theorem unfinished_holds (_ : Nat) : False := by sorry
theorem indirect_holds (n : Nat) : False := unfinished_holds n
theorem assumed_holds (_ : Nat) : False := assumption
theorem failed_holds (_ : Nat) : False := by decide
theorem variable__holds (_ : Nat) : True := by trivial
theorem later_holds (_ : Nat) : True := by trivial
end Evidence
`
	path := filepath.Join(t.TempDir(), "claims.lean")
	if err := os.WriteFile(path, []byte(projection), 0600); err != nil {
		t.Fatal(err)
	}
	rows := []Result{{Name: "good", Status: Open}, {Name: "unfinished", Status: Open}, {Name: "indirect", Status: Open}, {Name: "assumed", Status: Open}, {Name: "failed", Status: Open}, {Name: "variable", Status: Open}, {Name: "later", Status: Open}}
	got, err := CheckWithLean(evidenceLean(t), path, projection, rows)
	if err != nil {
		t.Fatal(err)
	}
	for i, row := range got {
		want := Open
		if i == 0 || row.Name == "variable" || i == len(got)-1 {
			want = Proved
		}
		if row.Status != want {
			t.Errorf("%s is %s, want %s (%s)", row.Name, row.Status, want, row.Detail)
		}
	}
	other := strings.Replace(projection, "True := by trivial", "False := by decide", 1)
	if _, err := CheckWithLean(evidenceLean(t), path, other, rows); err == nil {
		t.Fatal("a different on-disk projection was reported as the requested one")
	}
}

// A successful process exit supplies no proof of an individual declaration.
func TestCheckWithLeanRequiresObservedDeclaration(t *testing.T) {
	quiet, err := exec.LookPath("true")
	if err != nil {
		t.Skip("no silent success command")
	}
	path := filepath.Join(t.TempDir(), "claims.lean")
	if err := os.WriteFile(path, []byte(sampleProjection), 0600); err != nil {
		t.Fatal(err)
	}
	got, err := CheckWithLean(quiet, path, sampleProjection, []Result{{Name: "a", Status: Open}})
	if err != nil || got[0].Status != Open || !strings.Contains(got[0].Detail, "no axiom report") {
		t.Fatalf("rows %v, error %v", got, err)
	}
}

func BenchmarkCheckWithLeanProjection(b *testing.B) {
	lean := evidenceLean(b)
	var source strings.Builder
	source.WriteString("namespace Cost\n")
	rows := make([]Result, 128)
	for i := range rows {
		name := fmt.Sprintf("law%d", i)
		fmt.Fprintf(&source, "theorem %s_holds (x : Nat) : x = x := rfl\n", name)
		rows[i] = Result{Name: name, Status: Open}
	}
	source.WriteString("end Cost\n")
	text := source.String()
	path := filepath.Join(b.TempDir(), "cost.lean")
	if err := os.WriteFile(path, []byte(text), 0600); err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	for b.Loop() {
		got, err := CheckWithLean(lean, path, text, rows)
		if err != nil {
			b.Fatal(err)
		}
		for _, row := range got {
			if row.Status != Proved {
				b.Fatalf("%s: %s", row.Name, row.Detail)
			}
		}
	}
}
