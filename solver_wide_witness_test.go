package main

import (
	"bytes"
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

// The only refuting assignment has exactly bits set bits across its u64s.
func wideWitnessLaw(bits int) string {
	var params, equalities []string
	for i := 0; bits > 0; i++ {
		param := fmt.Sprintf("x%d", i)
		params = append(params, param+": u64")
		width := min(bits, 64)
		value := ^uint64(0) >> (64 - width)
		equalities = append(equalities, fmt.Sprintf("%s == u64(0x%x)", param, value))
		bits -= width
	}
	return "wide: theorem (" + strings.Join(params, ", ") + ") { !(" + strings.Join(equalities, " && ") + ") }\n"
}

func checkWideBDDFrames(t *testing.T, run func([]byte) string) {
	t.Helper()
	const budget = 65536
	for _, bits := range []int{255, 256, 257, 576} {
		source := wideWitnessLaw(bits)
		model, err := compiler.New().WithSource("wide.oak", source).SemanticModel().Get()
		if err != nil {
			t.Fatal(err)
		}
		p, why, err := prove.ProblemFor(model, "wide", "interleaved", budget)
		if err != nil || why != "" {
			t.Fatalf("lower wide witness: %v %s", err, why)
		}
		frame := encodeProblems([]oakTheorem{{Name: "wide", Problems: []asm.Problem{p}}}, nil, 0, budget)
		v, index, err := parseOakVerdict(run(frame))
		if err != nil || index != 0 || v.Status != 1 || v.Lowered || len(v.Vars) != bits || !p.Confirms(v.Vars) {
			t.Fatalf("%d-bit serialized witness: index %d, status %d, %d bits: %v", bits, index, v.Status, len(v.Vars), err)
		}
		if bits == 576 {
			frame = encodeProblems([]oakTheorem{{Name: "wide"}}, [][]byte{[]byte(source)}, 0, budget)
			v, index, err = parseOakVerdict(run(frame))
			if err != nil || index != 0 || v.Status != 1 || !v.Lowered || len(v.LeafNames) != 9 || len(v.Vars) != bits+9 {
				t.Fatalf("source worker: index %d, status %d, %d bits and marks, names %v: %v", index, v.Status, len(v.Vars), v.LeafNames, err)
			}
			seen := make(map[uint32]bool)
			for _, v := range v.Vars {
				seen[v] = true
			}
			for i := range bits {
				if !seen[uint32(i)] {
					t.Fatalf("source worker omitted set bit %d", i)
				}
			}
			for i, name := range v.LeafNames {
				if name != fmt.Sprintf("x%d", i) || !seen[1<<31+uint32(i)] {
					t.Fatalf("source worker omitted or mislabeled leaf %d (%s)", i, name)
				}
			}
		}
	}
}

func TestOakSolverWideCounterexample(t *testing.T) {
	solver, err := oakSolverBinary()
	if err != nil {
		t.Fatal(err)
	}
	checkWideBDDFrames(t, func(frame []byte) string {
		cmd := exec.CommandContext(t.Context(), solver)
		cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=", "OAK_SOLVER_VARIANT=0", "OAK_SOLVER_CANCEL_FD=")
		cmd.Stdin = bytes.NewReader(frame)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("BDD worker: %v: %s", err, out)
		}
		return string(out)
	})
	path := filepath.Join(t.TempDir(), "wide.oak")
	if err := os.WriteFile(path, []byte(wideWitnessLaw(576)), 0600); err != nil {
		t.Fatal(err)
	}
	code, output := oak(t, "prove", "--solver", "self", "--cross", "go", path)
	if code != 1 || !strings.Contains(output, "refuted   wide:") || !strings.Contains(output, "the certificate rung agrees") {
		t.Fatalf("source counterexample: exit %d: %s", code, output)
	}
	for i := range 9 {
		if !strings.Contains(output, fmt.Sprintf("x%d=18446744073709551615", i)) {
			t.Fatalf("missing parameter %d from %s", i, output)
		}
	}
}

func TestOakSolverWitnessBitCapacity(t *testing.T) {
	source := "package main\n" +
		lratSourceRegion(t, oakLoweringSource, "Lower: type", "// State words.") +
		lratSourceRegion(t, oakLoweringSource, "MAX_LEAVES:", "LOOP_BUDGET:") +
		lratSourceRegion(t, oakLoweringSource, "leaf_value:", "term_value:") +
		lratSourceRegion(t, oakLoweringSource, "witness_bits:", "// --- the exhaustive") + `
main: (): i32 {
  lw: Lower
  lw.snap_at = u32(0)
  values: [128]u32
  record: WitnessWords
  assert(len(record.words) >= u32(4) + MAX_LEAVES * u32(66) + u32(3))
  i: u32 = 0
  while i < len(values) { values[i] = u32(0xffffffff); i = i + u32(1) }
  assert(witness_bits(lw, span(&values), MAX_LEAVES, span(&record.words)[0:4097]))
  assert(record.words[0] == u32(4096))
  i = u32(0)
  while i < u32(4096) { assert(record.words[i + u32(1)] == i); i = i + u32(1) }
  assert(!witness_bits(lw, span(&values), MAX_LEAVES, span(&record.words)[0:4096]))
  assert(record.words[0] == u32(0))
  0
}
`
	lratEntryRun(t, solverTestBinary(t, source, ""), nil)
}
