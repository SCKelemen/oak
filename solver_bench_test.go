package main

import (
	"bytes"
	"context"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/prove"
)

// Compile the real solver package with a fixed set of native candidates.
// Source loading, native search and verification, C compilation and linking
// are all timed. Each iteration gets an empty solver-binary cache.
func BenchmarkOakNativeSolverBuild(b *testing.B) {
	if runtime.GOARCH != "arm64" || (runtime.GOOS != "darwin" && runtime.GOOS != "linux") {
		b.Skip("requires a hosted ARM64 target")
	}
	b.Setenv("OAK_SOLVER_NATIVE", "1")
	b.Setenv("OAK_NATIVE_ONLY", "solver_init,next_pow2,node_count,exceeded,work_tick,scheduled_op,bdd_allocation_words,bdd_allocation_fits,fop_arity")
	b.Setenv("OAK_VERIFY_CACHE", "0")
	b.Setenv("OAKCACHE", "off")
	for b.Loop() {
		b.StopTimer()
		// The solver cache alone, empty: with the proof caches off as well
		// the process would keep its first build (oakSolverBinary).
		b.Setenv("OAKPROOFCACHE", b.TempDir())
		b.StartTimer()
		if _, err := oakSolverBinary(); err != nil {
			b.Fatal(err)
		}
	}
}

// Build outside the timed region. Each iteration includes a fresh process
// and the whole self-hosted proof pipeline, including certificate checks.
func BenchmarkOakShell(b *testing.B) {
	solver, err := oakSolverBinary()
	if err != nil {
		b.Fatal(err)
	}
	for _, name := range []string{"layout.oak", "intrinsics.oak", "extents.oak"} {
		b.Run(name, func(b *testing.B) {
			source, err := filepath.Abs(filepath.Join("spec", "oak", name))
			if err != nil {
				b.Fatal(err)
			}
			for b.Loop() {
				ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
				cmd := exec.CommandContext(ctx, solver)
				cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=prove", "OAK_PROVE_FILE="+source, "OAK_PROVE_CASES=65536")
				output, err := cmd.CombinedOutput()
				cancel()
				if err != nil {
					b.Fatalf("%v: %s", err, output)
				}
			}
		})
	}
}

// Repeated identical laws with alternating good/bad variable orders expose
// head-of-line blocking: each worker is the fast one on every other job.
func alternatingSolverJobs() []oakTheorem {
	problem := func(blocked bool) asm.Problem {
		const width = 16
		words := make([]uint32, 8+2*65+5*8+1)
		words[0], words[1], words[2], words[3] = 5, 2, 1, 65536
		for leaf := 0; leaf < 2; leaf++ {
			at := 8 + leaf*65
			words[at] = width
			for bit := 0; bit < 64; bit++ {
				words[at+1+bit] = ^uint32(0)
			}
			for bit := 0; bit < width; bit++ {
				v := bit*2 + leaf
				if blocked {
					v = leaf*width + bit
				}
				words[at+1+bit] = uint32(v)
			}
		}
		at := 8 + 2*65
		copy(words[at:], []uint32{
			0, 0, width, 0, 0, 0, 0, 0,
			0, 0, width, 1, 0, 0, 0, 0,
			2, 3, width, 0, 1, 0, 0, 0,
			2, 3, width, 1, 0, 0, 0, 0,
			3, 0, 1, 2, 3, 0, 0, 0,
			4,
		})
		return asm.Problem{Words: words, Terms: 5, Leaves: 2}
	}
	good, bad := problem(false), problem(true)
	jobs := make([]oakTheorem, 8)
	for i := range jobs {
		jobs[i] = oakTheorem{Problems: []asm.Problem{good, bad}}
		if i%2 == 0 {
			jobs[i].Problems = []asm.Problem{bad, good}
		}
	}
	return jobs
}

func BenchmarkOakAlternatingOrders(b *testing.B) {
	if _, err := oakSolverBinary(); err != nil {
		b.Fatal(err)
	}
	jobs := alternatingSolverJobs()
	for b.Loop() {
		vs, err := runOakSolver(jobs, nil, 0, 65536)
		if err != nil {
			b.Fatal(err)
		}
		for _, v := range vs {
			if v.Status != 0 {
				b.Fatalf("unexpected verdict %+v", v)
			}
		}
	}
}

// Measure the standalone Oak SAT process, including reading the formula,
// allocating the arena, preprocessing, search and writing the model or LRAT.
// Encoding, binary construction and the independent oracle run outside timing.
func BenchmarkOakSAT(b *testing.B) {
	solver := os.Getenv("OAK_SAT_BENCH_BINARY")
	if solver == "" {
		var err error
		solver, err = oakSolverBinary()
		if err != nil {
			b.Fatal(err)
		}
	}
	benchmarkSAT(b, solver, false)
}

// Time admission through a fresh CNF worker. The single true constant
// keeps solving trivial while every active leaf ID still needs checking.
func BenchmarkOakOrderedVariableMap(b *testing.B) {
	solver := os.Getenv("OAK_SAT_BENCH_BINARY")
	if solver == "" {
		var err error
		solver, err = oakSolverBinary()
		if err != nil {
			b.Fatal(err)
		}
	}
	const leaves = 1024
	for _, direction := range []string{"ascending", "descending"} {
		b.Run(direction, func(b *testing.B) {
			problem := []uint32{1, leaves, 1, 2000000, 0, 0, 0, 0}
			for leaf := range leaves {
				problem = append(problem, 64)
				for bit := range 64 {
					index := leaf*64 + bit
					if direction == "descending" {
						index = leaves*64 - 1 - index
					}
					problem = append(problem, uint32(32768+6001*index))
				}
			}
			problem = append(problem, 1, 0, 1, 0, 0, 0, 1, 0, 0)
			input := encodeSolverTestWords(append([]uint32{uint32(len(problem)), 2000000, 256, 0}, problem...))
			b.SetBytes(int64(len(input)))
			for b.Loop() {
				cmd := exec.CommandContext(b.Context(), solver)
				cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE=")
				cmd.Stdin = bytes.NewReader(input)
				if out, err := cmd.Output(); err != nil || string(out) != "s CONSTANT 1\n" {
					b.Fatalf("CNF worker returned %q, err %v", out, err)
				}
			}
		})
	}
}

// Measure the prebuilt Oak clause engine through the production protocol.
// Check a reference record with both checkers and require identical stdout
// and certificate bytes on every timed run.
func BenchmarkOakClauseEngine(b *testing.B) {
	solver := os.Getenv("OAK_SAT_BENCH_BINARY")
	if solver == "" {
		var err error
		solver, err = oakSolverBinary()
		if err != nil {
			b.Fatal(err)
		}
	}
	for _, tc := range []struct{ file, theorem string }{
		{"layout", "align_up_minimal_8"},
		{"lattice", "is_subtype_complete"},
		{"lattice", "is_subtype_sound"},
		{"extents", "subtraction_under_bounds"},
		{"extents", "offset_under_bound"},
	} {
		b.Run(tc.theorem, func(b *testing.B) {
			path := filepath.Join("spec", "oak", tc.file+".oak")
			source, err := os.ReadFile(path)
			if err != nil {
				b.Fatal(err)
			}
			model, err := compiler.New().WithSource(path, string(source)).SemanticModel().Get()
			if err != nil {
				b.Fatal(err)
			}
			problem, reason, err := prove.ProblemFor(model, tc.theorem, "interleaved", asm.NodeBudget)
			if err != nil || reason != "" {
				b.Fatalf("problem lowering: %v %s", err, reason)
			}
			input := encodeOakClauseProblem(problem, OakSATBudget)
			record := filepath.Join(b.TempDir(), "proof")
			run := func() ([]byte, time.Duration) {
				cmd := exec.CommandContext(b.Context(), solver)
				cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=cnf", "OAK_RECORD_FILE="+record)
				cmd.Stdin = bytes.NewReader(input)
				out, err := cmd.Output()
				if err != nil {
					b.Fatal(err)
				}
				return out, cmd.ProcessState.UserTime() + cmd.ProcessState.SystemTime()
			}
			wantOut, _ := run()
			ref, err := parseOakClauseOutput(wantOut, record)
			if err != nil || !ref.Outcome.Unsatisfiable || !ref.Checked || ref.OakCheck.Status != 0 {
				b.Fatalf("Oak certificate check: %v, verdict %+v", err, ref.OakCheck)
			}
			checked, err := prove.CheckLRATWordsAgainst(ref.Formula, ref.Record)
			if err != nil || checked.Additions != ref.OakCheck.Additions || checked.Deletions != ref.OakCheck.Deletions {
				b.Fatalf("independent certificate check: %v, counts %+v", err, checked)
			}
			wantRecord, err := os.ReadFile(record)
			if err != nil {
				b.Fatal(err)
			}
			var cpu time.Duration
			for b.Loop() {
				b.StopTimer()
				if err := os.Truncate(record, 0); err != nil {
					b.Fatal(err)
				}
				b.StartTimer()
				out, elapsed := run()
				b.StopTimer()
				cpu += elapsed
				got, err := os.ReadFile(record)
				if err != nil || !bytes.Equal(got, wantRecord) || !bytes.Equal(out, wantOut) {
					b.Fatalf("solver output or record changed: %v", err)
				}
				b.StartTimer()
			}
			b.ReportMetric(float64(cpu.Nanoseconds())/float64(b.N), "solver-cpu-ns/op")
		})
	}
}

func BenchmarkCaDiCaLSAT(b *testing.B) {
	solver, err := exec.LookPath("cadical")
	if err != nil {
		b.Skip("CaDiCaL is required for the external comparison")
	}
	benchmarkSAT(b, solver, true)
}

// Include a fresh Node process and WASI instance in each elapsed time.
func BenchmarkWASISAT(b *testing.B) {
	module := os.Getenv("OAK_WASI_SOLVER")
	if module == "" {
		b.Skip("set OAK_WASI_SOLVER to the built WASI command")
	}
	benchmarkSAT(b, "node", false, "--no-warnings", filepath.Join("tools", "solver-wasi", "run.mjs"), module, "sat")
}

// Wide planted formulas make the loading-time subsumption scan a measurable
// part of a complete solve. Each row uses distinct variables.
func plantedWideSAT(width int) [][]int {
	const variables = 768
	rng := rand.New(rand.NewSource(987130 + int64(width)))
	var assignment [variables]bool
	var indices [variables]int
	for v := range indices {
		indices[v] = v
		assignment[v] = rng.Intn(2) != 0
	}
	rows := make([][]int, 10000)
	for r := range rows {
		row := make([]int, width)
		satisfied := false
		for j := range row {
			pick := j + rng.Intn(variables-j)
			indices[j], indices[pick] = indices[pick], indices[j]
			v := indices[j]
			positive := rng.Intn(2) != 0
			row[j] = v + 1
			if !positive {
				row[j] = -row[j]
			}
			satisfied = satisfied || positive == assignment[v]
		}
		if !satisfied {
			row[0] = -row[0]
		}
		rows[r] = row
	}
	return rows
}

func benchmarkSAT(b *testing.B, solver string, cadical bool, commandArgs ...string) {
	chain := unitChain(1025)
	// A satisfiable 3-CNF at about 4.3 clauses per variable. Each clause
	// has three distinct variables and agrees with the planted assignment
	// on at least one literal.
	rng := rand.New(rand.NewSource(20261128))
	var assignment [96]bool
	for i := range assignment {
		assignment[i] = rng.Intn(2) == 1
	}
	planted := make([][]int, 412)
	for i := range planted {
		vars := rng.Perm(96)[:3]
		signs := 1 + rng.Intn(7)
		for j, v := range vars {
			lit := v + 1
			if (signs&(1<<j) != 0) != assignment[v] {
				lit = -lit
			}
			planted[i] = append(planted[i], lit)
		}
	}
	holes, pigeons := pigeonhole(6)
	largerHoles, largerPigeons := pigeonhole(7)
	largestHoles, largestPigeons := pigeonhole(8)
	// An independent block of fixed variables makes the root trail long
	// without adding any antecedents to conflicts in the pigeonhole core.
	const fixed = 4096
	fixedVars, fixedClauses := pigeonhole(7)
	for v := fixedVars + 1; v <= fixedVars+fixed; v++ {
		fixedClauses = append(fixedClauses, []int{v})
	}
	for _, tc := range []struct {
		name    string
		vars    int
		clauses [][]int
		sat     bool
	}{
		{"unit-chain", len(chain), chain, true},
		{"planted-3sat", 96, planted, true},
		{"planted-8sat", 768, plantedWideSAT(8), true},
		{"planted-16sat", 768, plantedWideSAT(16), true},
		{"planted-32sat", 768, plantedWideSAT(32), true},
		{"pigeonhole-7-into-6", holes, pigeons, false},
		{"pigeonhole-8-into-7", largerHoles, largerPigeons, false},
		{"pigeonhole-9-into-8", largestHoles, largestPigeons, false},
		{"pigeonhole-8-into-7-fixed-roots", fixedVars + fixed, fixedClauses, false},
	} {
		b.Run(tc.name, func(b *testing.B) {
			cnf := cnfOf(tc.vars, tc.clauses)
			input, err := encodeOakSATInput(cnf, OakSATBudget)
			if err != nil {
				b.Fatal(err)
			}
			args := commandArgs
			exitCode := 0
			if cadical {
				input = []byte(cnf.Text)
				args = []string{"-q", "--lrat", "--no-binary", "-", "-"}
				exitCode = 20
				if tc.sat {
					exitCode = 10
				}
			}
			run := func() []byte {
				cmd := exec.CommandContext(b.Context(), solver, args...)
				cmd.Env = append(os.Environ(), "OAK_SOLVER_MODE=sat")
				cmd.Stdin = bytes.NewReader(input)
				out, err := cmd.Output()
				if cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != exitCode {
					b.Fatalf("solver process: %v, wanted exit %d", err, exitCode)
				}
				return out
			}
			want := run()
			outcome, err := prove.ParseSolverOutput(string(want), true)
			if err != nil {
				b.Fatal(err)
			}
			if tc.sat {
				if !outcome.Satisfiable || !satisfies(tc.clauses, outcome.Model) {
					b.Fatal("invalid SAT model")
				}
			} else {
				if !outcome.Unsatisfiable {
					b.Fatal("missing UNSAT verdict")
				}
				if _, err := prove.CheckLRAT(cnf.Text, outcome.Certificate); err != nil {
					b.Fatal(err)
				}
			}
			if dir := os.Getenv("OAK_SAT_BENCH_FIXTURES"); dir != "" && !cadical {
				if err := os.MkdirAll(dir, 0o755); err != nil {
					b.Fatal(err)
				}
				for suffix, data := range map[string][]byte{".frame": input, ".out": want} {
					if err := os.WriteFile(filepath.Join(dir, tc.name+suffix), data, 0o644); err != nil {
						b.Fatal(err)
					}
				}
			}
			for b.Loop() {
				if !bytes.Equal(run(), want) {
					b.Fatal("solver output changed between runs")
				}
			}
		})
	}
}
