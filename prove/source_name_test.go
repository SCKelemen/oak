package prove

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/modules"
)

// nestedTheoremFiles is a module whose root package declares a theorem at
// its top level, a protocol with an invariant candidate (its obligations
// are bounded__base and bounded__step), two theorems in a nested module
// (one false) and one in a module nested in that one, and imports a
// package that declares a theorem at its top level and one in a nested
// module.
var nestedTheoremFiles = map[string]string{
	"oak.mod": "module example.com/m\noak 0.1.0\n",
	"m.oak": `package m

import("example.com/m/sub")

Counter: protocol = {
  initial Run
  data { n: u8 }
  init { n: u8(0) }
  step: Run -> Run when data.n < u8(3) then { data.n = data.n + u8(1) }
}

bounded: theorem (s: CounterState, d: CounterData) { d.n <= u8(3) }

top: theorem (x: u8) { sub.same(x) == x }

module inner {
  holds: theorem (x: u8) { x == x }
  never: theorem (x: u8) { x != x }
  module deeper {
    deep: theorem (x: u8) { x | x == x }
  }
}
`,
	"sub/s.oak": `package sub

pub same: (x: u8): u8 = x

kept: theorem (x: u8) { same(x) == x }

module n {
  t: theorem (x: u8) { x == x }
}
`,
}

func nestedTheoremModel(t *testing.T) *compiler.SemanticModel {
	t.Helper()
	dir := t.TempDir()
	for name, text := range nestedTheoremFiles {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	model, err := compiler.New().WithPackageDir(dir).WithSyntaxRewrite(Obligations).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	return model
}

// A row names a theorem as its source does: one of a nested module of the
// root package through its modules, one of another package by its import
// path, and every other one by its own name, a protocol's obligations
// included (docs/spec/125-verification.md section 4).
func TestSourceNameSpellsATheoremAsItsSourceDoes(t *testing.T) {
	model := nestedTheoremModel(t)
	want := map[string]string{
		"top":           "top",
		"bounded":       "bounded",
		"bounded__base": "bounded__base",
		"bounded__step": "bounded__step",
		modules.Mangle("example.com/m/inner", "holds"):       "inner.holds",
		modules.Mangle("example.com/m/inner", "never"):       "inner.never",
		modules.Mangle("example.com/m/inner/deeper", "deep"): "inner.deeper.deep",
		modules.Mangle("example.com/m/sub", "kept"):          "example.com/m/sub.kept",
		modules.Mangle("example.com/m/sub/n", "t"):           "example.com/m/sub/n.t",
	}
	results, err := Theorems(model, 0)
	if err != nil {
		t.Fatal(err)
	}
	seen := map[string]bool{}
	for _, r := range results {
		seen[r.Name] = true
		spelled, known := want[r.Name]
		if !known {
			t.Errorf("unexpected row %s", r.Name)
			continue
		}
		if got := SourceName(model.Tree.Modules, r.Name); got != spelled {
			t.Errorf("SourceName(%s) = %q, want %q", r.Name, got, spelled)
		}
	}
	for name := range want {
		if !seen[name] {
			t.Errorf("no row for %s", name)
		}
	}
	// Without the loader's facts (a single source compiled alone) a name
	// is returned as it is.
	internal := modules.Mangle("example.com/m/inner", "holds")
	if got := SourceName(nil, internal); got != internal {
		t.Errorf("SourceName(nil, %s) = %q, want it unchanged", internal, got)
	}
}

// Only a theorem declared at the top level of the root package goes to the
// Oak solver. A protocol's obligations are folded into their invariant's row
// before the solver's verdicts land, and the Oak side's parser does not
// reach a theorem of a nested module or of another package: those stay
// with the Go decider (TheoremsWith, prepare).
func TestPackageQualifiedTheoremsStayWithTheGoDecider(t *testing.T) {
	model := nestedTheoremModel(t)
	results, err := TheoremsWith(model, 0, true)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range results {
		pending := r.Status == Pending
		switch shown := SourceName(model.Tree.Modules, r.Name); {
		case r.Name == "top" && !pending:
			t.Errorf("top: %s (%s), want it pending for the Oak solver", r.Status, r.Detail)
		case r.Name != "top" && pending:
			t.Errorf("%s (%s) is pending for the Oak solver, want the Go decider's row", shown, r.Name)
		}
	}
}
