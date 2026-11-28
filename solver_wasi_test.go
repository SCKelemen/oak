package main

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/SCKelemen/oak/prove"
)

func TestWASISolver(t *testing.T) {
	module := os.Getenv("OAK_WASI_SOLVER")
	if module == "" {
		t.Skip("set OAK_WASI_SOLVER to the module built by tools/solver-wasi/build.sh")
	}
	run := func(mode string, frame []byte) string {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), "node", "--no-warnings", filepath.Join("tools", "solver-wasi", "run.mjs"), module, mode)
		cmd.Stdin = bytes.NewReader(frame)
		cmd.Stderr = os.Stderr
		out, err := cmd.Output()
		if err != nil {
			t.Fatalf("%s: %v", mode, err)
		}
		return string(out)
	}
	chain := unitChain(1025)
	sat, err := encodeOakSATInput(cnfOf(len(chain), chain), OakSATBudget)
	if err != nil {
		t.Fatal(err)
	}
	model, err := prove.ParseSolverOutput(run("sat", sat), true)
	if err != nil || !model.Satisfiable || !satisfies(chain, model.Model) {
		t.Fatalf("invalid model for implication chain: %v", err)
	}

	variables, clauses := pigeonhole(6)
	cnf := cnfOf(variables, clauses)
	unsat, err := encodeOakSATInput(cnf, OakSATBudget)
	if err != nil {
		t.Fatal(err)
	}
	result, err := prove.ParseSolverOutput(run("sat", unsat), true)
	if err != nil || !result.Unsatisfiable {
		t.Fatalf("missing UNSAT result: %v", err)
	}
	checked, err := prove.CheckLRAT(cnf.Text, result.Certificate)
	if err != nil {
		t.Fatal(err)
	}
	words, err := prove.EncodeLRATWords(cnf.Text, result.Certificate)
	if err != nil {
		t.Fatal(err)
	}
	proof := encodeSolverTestWords(words)
	want := fmt.Sprintf("lrat 0 %d %d\n", checked.Additions, checked.Deletions)
	if got := run("lrat", proof); got != want {
		t.Fatalf("WASI checker returned %q, want %q", got, want)
	}
	// A syntactically valid empty-clause step supported by only one unit
	// cannot establish a conflict.
	invalid, err := prove.EncodeLRATWords("p cnf 1 1\n1 0\n", "2 0 1 0\n")
	if err != nil {
		t.Fatal(err)
	}
	if got := run("lrat", encodeSolverTestWords(invalid)); got != "lrat 4 0 0\n" {
		t.Fatalf("invalid derivation: %q", got)
	}
	if got := run("lrat", proof[:len(proof)-1]); got != "lrat 1 0 0\n" {
		t.Fatalf("truncated proof: %q", got)
	}
	if got := run("sat", append(sat, 0)); got != "s UNKNOWN 4 0\n" {
		t.Fatalf("overlong SAT frame: %q", got)
	}
	oversized := bytes.Clone(sat)
	binary.LittleEndian.PutUint32(oversized[6*4:], 1<<30)
	if got := run("sat", oversized); got != "s UNKNOWN 5 0\n" {
		t.Fatalf("arena exceeds the wasm32 address space: %q", got)
	}
}
