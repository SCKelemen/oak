package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SCKelemen/oak/codegen/lean"
	"github.com/SCKelemen/oak/compiler"
)

// Check the source projections used by the SAT arena and propagation proofs.
func TestOakSATPropagationExtraction(t *testing.T) {
	model, err := compiler.New().WithPackageDir(filepath.Join("prove", "solver")).Check().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The full deletion routine also prints through the host I/O boundary.
	// Project its adjacent record, compaction, reason remap and watch rebuild phases.
	tree := withReduceMarks(t, withReasonRemapPass(t, model.Tree.Root))
	tree = withWatchRebuild(t, withDeletionTrace(t, withClauseCompaction(t, tree)))
	tree = withEliminationMark(t, withPositiveParentLoop(t, withLoadPrefix(t, tree)))
	got, err := lean.Emit(tree, model.TypeChecker, "Oak.SATPropagation", map[string]bool{
		"sat_layout": true, "sat_load_formula_pass": true, "sat_read_clause": true,
		"sat_add_learnt": true, "sat_watch": true, "sat_propagate": true, "sat_backtrack": true,
		"sat_record_word": true, "sat_record_words": true, "sat_preprocessing_open": true,
		"sat_subsumption_shortfall": true, "sat_extend": true,
		"sat_elimination_mark": true, "sat_push_eliminated": true, "sat_positive_parents": true, "sat_elim_sparse": true,
		"sat_save_positive_parents": true,
		"sat_reduce_marks":          true, "sat_delete_binary_trace": true, "sat_compact_clauses_pass": true,
		"sat_remap_reasons_pass": true, "sat_rebuild_watches_pass": true,
	})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(got, "sorry") {
		t.Fatal("SAT propagation extraction contains a proof hole")
	}
	path := filepath.Join("spec", "lean", "Oak", "SATPropagationExtracted.lean")
	if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
		if err := os.WriteFile(path, []byte(got), 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil || string(want) != got {
		t.Fatalf("SAT propagation extraction drift (%v); regenerate with OAK_LEAN_EXTRACT_UPDATE=1", err)
	}
}

func TestOakSATEnqueueLean(t *testing.T) {
	lake, err := exec.LookPath("lake")
	if err != nil {
		if os.Getenv("OAK_REQUIRE_SAT_MODEL_LEAN") != "" {
			t.Fatal("lake is required for the enqueue proof")
		}
		t.Skip("lake unavailable")
	}
	contract := `import Oak.SATEnqueue
open Oak.SATPropagation Oak.SATEnqueue

def l : SatLayout :=
  { (default : SatLayout) with
    vars := 3
    assign_at := 0
    level_at := 3
    reason_at := 6
    trail_at := 9
    literal_state_at := 12
    state_at := 18 }

def initial : Array UInt32 :=
  (((Array.replicate 26 0).setIfInBounds 0 1).setIfInBounds 21 1).setIfInBounds 23 6

def written (lit value reason : UInt32) : Array UInt32 :=
  let m := initial.setIfInBounds 1 value
  let m := m.setIfInBounds (12 + lit.toNat) 1
  let m := m.setIfInBounds (12 + (lit ^^^ 1).toNat) 2
  let m := m.setIfInBounds 4 6
  let m := m.setIfInBounds 7 reason
  let m := m.setIfInBounds 10 lit
  m.setIfInBounds 21 2

example : Ready l initial 3 := by constructor <;> decide +kernel
example : sat_enqueue l initial 3 9 0 = some ((), written 3 2 9) := by decide +kernel
example : sat_enqueue l initial 2 4294967295 0 = some ((), written 2 1 4294967295) := by decide +kernel

-- A second enqueue appends even when the variable is already on the trail.
example : (sat_enqueue l (written 3 2 9) 2 11 0).map (fun result =>
    (trail l result.2, result.2.getD 1 0)) = some ([0, 3, 2], 1) := by decide +kernel
example : ¬ Ready l (initial.setIfInBounds 21 3) 3 := by
  intro ready
  exact (by decide +kernel : ¬ (trailCount l (initial.setIfInBounds 21 3)).toNat < l.vars.toNat) ready.trailRoom

example (l : SatLayout) (m : Array UInt32) (lit reason : UInt32) (fuel : Nat)
    (ready : Ready l m lit) :
    ∃ out, sat_enqueue l m lit reason fuel = some ((), out) ∧ Enqueued l m out lit reason :=
  enqueue l m lit reason fuel ready
`
	names := []string{"literal_true", "enqueue", "of_run", "trail_append", "distinct_variables"}
	for _, name := range names {
		contract += "#print axioms Oak.SATEnqueue." + name + "\n"
	}
	path := filepath.Join(t.TempDir(), "EnqueueContract.lean")
	if err := os.WriteFile(path, []byte(contract), 0600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Minute)
	defer cancel()
	for _, args := range [][]string{{"build", "Oak.SATEnqueue"}, {"env", "lean", path}} {
		cmd := exec.CommandContext(ctx, lake, args...)
		cmd.Dir = filepath.Join("spec", "lean")
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("enqueue proof: %v\n%s", err, out)
		}
		if args[0] == "env" {
			if err := cnfAxiomAudit(string(out), "Oak.SATEnqueue", names); err != nil {
				t.Fatalf("%v\n%s", err, out)
			}
		}
	}
}
