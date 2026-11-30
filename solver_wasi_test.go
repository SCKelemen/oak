package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

func TestWASISolver(t *testing.T) {
	module := os.Getenv("OAK_WASI_SOLVER")
	if module == "" {
		t.Skip("set OAK_WASI_SOLVER to the module built by tools/solver-wasi/build.sh")
	}
	run := func(t *testing.T, mode string, frame []byte) string {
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
	t.Run("cancellation bitmap", func(t *testing.T) {
		cmd := exec.CommandContext(t.Context(), "node", "--no-warnings", filepath.Join("tools", "solver-wasi", "run.mjs"), module, "bdd", "--worker", "0")
		checkOakCancellationBitmap(t, cmd)
	})
	t.Run("CLI", func(t *testing.T) {
		source := filepath.Join("prove", "testdata", "solver-backends.oak")
		code, out := oak(t, "prove", "--solver", "wasm", "--solver-module", module, "--cross", "go", source)
		var bitwise string
		for line := range strings.SplitSeq(out, "\n") {
			if strings.HasPrefix(line, "decided   advance_mask_bound:") {
				bitwise = line
			}
		}
		if code != 0 || !strings.Contains(bitwise, "the Go lowering and decider agree") || !strings.Contains(out, "oak prove: 2 decided") {
			t.Fatalf("proof exited %d: %s", code, out)
		}
		missing := filepath.Join(t.TempDir(), "missing.wasm")
		code, out = oak(t, "prove", "--solver", "wasm", "--solver-module", missing, source)
		if code != 2 || !strings.Contains(out, "unavailable") {
			t.Fatalf("missing solver exited %d: %s", code, out)
		}
	})
	t.Run("source and problem frames", func(t *testing.T) {
		src := []byte("twice: (x: u32): u32 = x + x\neven: theorem (x: u32) { twice(x) == x * u32(2) }\nwrong: theorem (x: u32) { x != x }\n")
		names := []oakTheorem{{Name: "even"}, {Name: "wrong"}}
		lines := strings.Split(strings.TrimSpace(run(t, "bdd", encodeProblems(names, [][]byte{src}, 0, 4096))), "\n")
		if len(lines) != 2 {
			t.Fatalf("source verdicts: %q", lines)
		}
		for i, line := range lines {
			verdict, index, err := parseOakVerdict(line)
			if err != nil || index != i || int(verdict.Status) != i || !verdict.Lowered {
				t.Fatalf("source theorem %s: %q, %v", names[i].Name, line, err)
			}
		}
		p := cnfParameterFrame()
		parameter := asm.Problem{Words: p[4:], Terms: 1, Leaves: 1}
		line := run(t, "bdd", encodeProblems([]oakTheorem{{Problems: []asm.Problem{parameter}}}, nil, 0, 64))
		verdict, index, err := parseOakVerdict(line)
		if err != nil || index != 0 || verdict.Status != 1 || verdict.Lowered {
			t.Fatalf("serialized false parameter: %q, %v", line, err)
		}
		cnf := encodeSolverTestWords(p)
		output := run(t, "cnf", cnf)
		answer, err := prove.ParseSolverOutput(output, true)
		if err != nil || !answer.Satisfiable || !satisfies([][]int{{-1}}, answer.Model) {
			t.Fatalf("WASI CNF model: %q, %v", output, err)
		}
		if invalid := run(t, "cnf", append(cnf, 0)); invalid != "s UNKNOWN 7\n" {
			t.Fatalf("overlong CNF frame: %q", invalid)
		}
	})
	t.Run("wide serialized counterexamples", func(t *testing.T) {
		checkWideBDDFrames(t, func(frame []byte) string { return run(t, "bdd", frame) })
	})
	t.Run("CNF proof", func(t *testing.T) {
		src, err := os.ReadFile(filepath.Join("prove", "testdata", "solver-backends.oak"))
		if err != nil {
			t.Fatal(err)
		}
		model, err := compiler.New().WithSource("claim.oak", string(src)).SemanticModel().Get()
		if err != nil {
			t.Fatal(err)
		}
		p, reason, err := prove.ProblemFor(model, "advance_mask_bound", "interleaved", asm.NodeBudget)
		if err != nil || reason != "" {
			t.Fatalf("lower theorem: %s, %v", reason, err)
		}
		frame := append([]uint32{uint32(len(p.Words)), asm.NodeBudget, uint32(p.Terms)*6144 + 65536, OakSATBudget}, p.Words...)
		output := run(t, "cnf", encodeSolverTestWords(frame))
		answer, err := prove.ParseSolverOutput(output, true)
		if err != nil || !answer.Unsatisfiable {
			t.Fatalf("missing UNSAT verdict: %v", err)
		}
		var formula strings.Builder
		for _, line := range strings.Split(output, "\n") {
			if strings.HasPrefix(line, "p cnf ") || strings.HasPrefix(line, "f ") {
				formula.WriteString(strings.TrimPrefix(line, "f "))
				formula.WriteByte('\n')
			}
		}
		if _, err := prove.CheckLRAT(formula.String(), answer.Certificate); err != nil {
			t.Fatal(err)
		}
	})
	chain := unitChain(1025)
	sat, err := encodeOakSATInput(cnfOf(len(chain), chain), OakSATBudget)
	if err != nil {
		t.Fatal(err)
	}
	model, err := prove.ParseSolverOutput(run(t, "sat", sat), true)
	if err != nil || !model.Satisfiable || !satisfies(chain, model.Model) {
		t.Fatalf("invalid model for implication chain: %v", err)
	}
	// A verdict that standard output did not take is exit status 1: the
	// command's write hook (tools/solver-wasi/main.c) records the write the
	// host refused, here on a descriptor opened for reading only.
	t.Run("undelivered verdict", func(t *testing.T) {
		readOnly, err := os.Open(os.DevNull)
		if err != nil {
			t.Fatal(err)
		}
		defer readOnly.Close()
		cmd := exec.CommandContext(t.Context(), "node", "--no-warnings", filepath.Join("tools", "solver-wasi", "run.mjs"), module, "sat")
		cmd.Stdin = bytes.NewReader(sat)
		cmd.Stdout = readOnly
		cmd.Stderr = os.Stderr
		var exit *exec.ExitError
		if err := cmd.Run(); !errors.As(err, &exit) || exit.ExitCode() != 1 {
			t.Fatalf("standard output opened for reading only: %v, want exit status 1", err)
		}
	})

	variables, clauses := pigeonhole(6)
	cnf := cnfOf(variables, clauses)
	unsat, err := encodeOakSATInput(cnf, OakSATBudget)
	if err != nil {
		t.Fatal(err)
	}
	result, err := prove.ParseSolverOutput(run(t, "sat", unsat), true)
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
	if got := run(t, "lrat", proof); got != want {
		t.Fatalf("WASI checker returned %q, want %q", got, want)
	}
	// A syntactically valid empty-clause step supported by only one unit
	// cannot establish a conflict.
	invalid, err := prove.EncodeLRATWords("p cnf 1 1\n1 0\n", "2 0 1 0\n")
	if err != nil {
		t.Fatal(err)
	}
	if got := run(t, "lrat", encodeSolverTestWords(invalid)); got != "lrat 4 0 0\n" {
		t.Fatalf("invalid derivation: %q", got)
	}
	if got := run(t, "lrat", proof[:len(proof)-1]); got != "lrat 1 0 0\n" {
		t.Fatalf("truncated proof: %q", got)
	}
	if got := run(t, "sat", append(sat, 0)); got != "s UNKNOWN 4 0\n" {
		t.Fatalf("overlong SAT frame: %q", got)
	}
	oversized := bytes.Clone(sat)
	binary.LittleEndian.PutUint32(oversized[6*4:], 1<<30)
	if got := run(t, "sat", oversized); got != "s UNKNOWN 5 0\n" {
		t.Fatalf("arena exceeds the wasm32 address space: %q", got)
	}
}
