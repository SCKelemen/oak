//go:build darwin || linux

package main

import (
	"bytes"
	_ "embed"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

//go:embed benchmarks/solver/vivification.oak
var vivificationSource string

// Time the same binary with and without the pass. Each measurement includes
// solver startup, proof I/O, parsing, and independent replay against the input.
func BenchmarkOakVivification(b *testing.B) {
	sat, entry := oakSATSource, oakSATEntrySource
	defer func() { oakSATSource, oakSATEntrySource = sat, entry }()
	oakSATSource += "\n" + vivificationSource
	const solve = "status = sat_solve(l, span(&arena))"
	oakSATEntrySource = strings.Replace(entry, solve, `flag: []u8 = c.borrow_string(c_getenv(c.cstr("OAK_BENCH_VIVIFY\0")))
        (len(flag) == u32(1) && flag[u32(0)] == u8(49)) ? { sat_vivify(l, span(&arena)) } | { }
        `+solve, 1)
	if oakSATEntrySource == entry {
		b.Fatal("missing standalone SAT call site")
	}
	solver, err := oakSolverBinary()
	if err != nil {
		b.Fatal(err)
	}
	inputs := map[string]asm.CNF{}
	for _, input := range []struct{ file, name string }{{"layout", "align_up_minimal_8"}, {"lattice", "is_subtype_complete"}, {"extents", "offset_under_bound"}} {
		path := filepath.Join("spec", "oak", input.file+".oak")
		data, err := os.ReadFile(path)
		if err != nil {
			b.Fatal(err)
		}
		model, err := compiler.New().WithSource(path, string(data)).Check().Get()
		if err != nil {
			b.Fatal(err)
		}
		cnf, why, err := prove.CNFFor(model, input.name)
		if err != nil || why != "" || cnf.Text == "" {
			b.Fatal(input.name, why, err)
		}
		inputs[input.name] = cnf
	}
	vars, clauses := pigeonhole(6)
	inputs["pigeonhole-7-into-6"] = cnfOf(vars, clauses)
	inputs["unit-chain"] = cnfOf(1025, unitChain(1025))
	for _, name := range []string{"align_up_minimal_8", "is_subtype_complete", "offset_under_bound", "pigeonhole-7-into-6", "unit-chain"} {
		cnf := inputs[name]
		frame, err := encodeOakSATInput(cnf, OakSATBudget)
		if err != nil {
			b.Fatal(err)
		}
		for _, mode := range []string{"0", "1"} {
			b.Run(name+"/vivify="+mode, func(b *testing.B) {
				var proofBytes, rss int64
				var last []byte
				for b.Loop() {
					run := exec.CommandContext(b.Context(), solver)
					run.Env = append(os.Environ(), "OAK_SOLVER_MODE=sat", "OAK_BENCH_VIVIFY="+mode)
					run.Stdin = bytes.NewReader(frame)
					output, err := run.Output()
					if err != nil {
						b.Fatal(err)
					}
					size, err := replayVivification(cnf.Text, output, name == "unit-chain")
					if err != nil {
						b.Fatal(err)
					}
					proofBytes += int64(size)
					last = output
					rss = max(rss, processPeakBytes(run.ProcessState))
				}
				b.ReportMetric(float64(proofBytes)/float64(b.N), "proof-B/op")
				b.ReportMetric(float64(rss), "solver-peak-B")
				// The benchmark process has already built the compiler obligations.
				// Measure the Go replayer alone in a fresh process after timing.
				dir := b.TempDir()
				if err := os.WriteFile(filepath.Join(dir, "formula"), []byte(cnf.Text), 0600); err != nil {
					b.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(dir, "out"), last, 0600); err != nil {
					b.Fatal(err)
				}
				exe, err := os.Executable()
				if err != nil {
					b.Fatal(err)
				}
				check := exec.CommandContext(b.Context(), exe, "-test.run=^TestVivificationReplayRSS$")
				check.Env = append(os.Environ(), "OAK_BENCH_REPLAY_DIR="+dir, "OAK_BENCH_CASE="+name)
				if out, err := check.CombinedOutput(); err != nil {
					b.Fatalf("%v: %s", err, out)
				}
				b.ReportMetric(float64(processPeakBytes(check.ProcessState)), "replay-peak-B")
			})
		}
	}
}

func processPeakBytes(process *os.ProcessState) int64 {
	peak := int64(process.SysUsage().(*syscall.Rusage).Maxrss)
	if runtime.GOOS == "darwin" {
		return peak
	}
	return peak * 1024
}

func replayVivification(formula string, out []byte, sat bool) (int, error) {
	result, err := prove.ParseSolverOutput(string(out), true)
	if err != nil {
		return 0, err
	}
	if sat {
		ok, err := prove.ModelSatisfies(formula, result.Model)
		if err != nil {
			return 0, err
		}
		if !result.Satisfiable || !ok {
			return 0, fmt.Errorf("invalid model")
		}
		return 0, nil
	}
	if !result.Unsatisfiable {
		return 0, fmt.Errorf("missing UNSAT")
	}
	_, err = prove.CheckLRAT(formula, result.Certificate)
	return len(result.Certificate), err
}

func TestVivificationReplayRSS(t *testing.T) {
	dir := os.Getenv("OAK_BENCH_REPLAY_DIR")
	if dir == "" {
		t.Skip("child process of BenchmarkOakVivification")
	}
	formula, err := os.ReadFile(filepath.Join(dir, "formula"))
	if err != nil {
		t.Fatal(err)
	}
	out, err := os.ReadFile(filepath.Join(dir, "out"))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := replayVivification(string(formula), out, os.Getenv("OAK_BENCH_CASE") == "unit-chain"); err != nil {
		t.Fatal(err)
	}
}
