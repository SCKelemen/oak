package prove

// The certificate rung (docs/spec/125-verification.md §3, §4; the
// direction recorded in docs/notes/provers-2026-09.md): a bit-level
// obligation as clauses (asm.ExportCNF), an untrusted SAT solver run on
// them, and its LRAT certificate checked by internal/lrat/lrat.go (through
// prove's compatibility surface) and by the checker written in Oak
// (prove/solver/lrat.oak). The checkers settle the row; the solver's own
// verdict never does.

import (
	"context"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/childproc"
)

// CNFFor is the named theorem's obligation as clauses, restated for the
// decider as the ladder does. The reason names what refused the lowering.
func CNFFor(model *compiler.SemanticModel, name string) (asm.CNF, string, error) {
	return cnfForVersion(model, name, currentEvidenceVersion)
}

func cnfForVersion(model *compiler.SemanticModel, name string, version int) (asm.CNF, string, error) {
	stated, callees, guards, decls, reason, err := deciderInputs(model, name)
	if err != nil || reason != "" {
		return asm.CNF{}, reason, err
	}
	decls.EvidenceVersion = version
	cnf, reason, ok := asm.ExportCNF(stated, callees, guards, decls)
	if !ok {
		return asm.CNF{}, reason, nil
	}
	return cnf, "", nil
}

// SATOutcome is what one solver run established: the verdict as the solver
// spoke it, the model when satisfiable, and the certificate text when
// unsatisfiable. Nothing here is trusted until the certificate is checked.
type SATOutcome struct {
	Unsatisfiable bool
	Satisfiable   bool
	Model         []int
	Certificate   string
}

// SolverTimeout bounds one solver run.
const SolverTimeout = 5 * time.Minute

// FindSolver locates an external SAT solver when OAK_SAT_SOLVER names one
// (a name on PATH or a path); the empty string means the rung uses the
// solver written in Oak. Only CaDiCaL's LRAT interface is spoken (`--lrat
// --no-binary <cnf> <proof>`). The second result is false when a named
// solver cannot be found, so the rung is skipped by name.
func FindSolver() (string, bool) {
	named := os.Getenv("OAK_SAT_SOLVER")
	if named == "" || named == "oak" {
		return "", true
	}
	if path, err := exec.LookPath(named); err == nil {
		return path, true
	}
	return "", false
}

// RunSolver writes the clauses to a temporary directory, runs the solver
// with an explicit argument list (no shell), and reads back the verdict
// line, the model, and the certificate file. The solver's output is
// untrusted text: it is parsed for the two verdict lines and integer
// model lines and nothing else.
func RunSolver(solver string, cnf asm.CNF, timeout time.Duration) (SATOutcome, error) {
	// Made and recorded in one step, so a signal or a time limit that ends
	// the process cannot fall between the two and leave the directory
	// (docs/spec/115-tooling.md §1, "What an ended command leaves").
	dir, remove, err := childproc.MkdirScratch("", "oak-sat-")
	if err != nil {
		return SATOutcome{}, err
	}
	defer remove()
	cnfPath := filepath.Join(dir, "obligation.cnf")
	proofPath := filepath.Join(dir, "obligation.lrat")
	if err := os.WriteFile(cnfPath, []byte(cnf.Text), 0o600); err != nil {
		return SATOutcome{}, err
	}
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	run := exec.CommandContext(ctx, solver, "--lrat", "--no-binary", cnfPath, proofPath)
	// Redirect to a file so inherited pipe descriptors cannot hold Wait open,
	// and untrusted output never grows an unbounded in-memory buffer.
	outputPath := filepath.Join(dir, "solver.out")
	output, err := os.Create(outputPath)
	if err != nil {
		return SATOutcome{}, err
	}
	run.Stdout = output
	runErr := childproc.Run(run)
	closeErr := output.Close()
	if ctx.Err() != nil {
		return SATOutcome{}, fmt.Errorf("the solver exceeded %s", timeout)
	}
	exit := 0
	if runErr != nil {
		failure, ok := runErr.(*exec.ExitError)
		if !ok || (failure.ExitCode() != 10 && failure.ExitCode() != 20) {
			return SATOutcome{}, fmt.Errorf("the solver failed: %w", runErr)
		}
		exit = failure.ExitCode()
	}
	if closeErr != nil {
		return SATOutcome{}, closeErr
	}
	stdout, err := readSolverFile(outputPath)
	if err != nil {
		return SATOutcome{}, err
	}
	outcome, err := ParseSolverOutput(string(stdout), false)
	if err != nil {
		return SATOutcome{}, err
	}
	if exit == 10 && !outcome.Satisfiable || exit == 20 && !outcome.Unsatisfiable {
		return SATOutcome{}, fmt.Errorf("the solver's exit %d conflicts with its verdict", exit)
	}
	if outcome.Unsatisfiable {
		proof, err := readSolverFile(proofPath)
		if err != nil {
			return SATOutcome{}, fmt.Errorf("reading the solver's certificate: %w", err)
		}
		outcome.Certificate = string(proof)
	}
	return outcome, nil
}

// Copy one bounded, completed regular file. Check the length again at EOF so
// a changing output cannot be silently truncated into an admissible prefix.
func readSolverFile(path string) ([]byte, error) {
	info, err := os.Lstat(path)
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() || info.Size() > lratLimit {
		return nil, fmt.Errorf("the solver's output is not a regular file within %d bytes", lratLimit)
	}
	file, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer file.Close()
	data := make([]byte, int(info.Size()))
	if _, err := io.ReadFull(file, data); err != nil {
		return nil, err
	}
	var extra [1]byte
	if n, err := file.Read(extra[:]); n != 0 || err != io.EOF {
		return nil, fmt.Errorf("the solver's output changed while reading")
	}
	return data, nil
}

// ParseSolverOutput reads a solver's text: the `s` verdict line, `v` model
// lines, and — when inline is set, as the solver written in Oak writes
// them — certificate lines, which begin with a digit. Anything else is
// ignored; a verdict of UNKNOWN or none is an error naming what was said.
func ParseSolverOutput(text string, inline bool) (SATOutcome, error) {
	if len(text) > lratLimit {
		return SATOutcome{}, fmt.Errorf("the solver's output exceeds %d bytes", lratLimit)
	}
	var outcome SATOutcome
	var certificate strings.Builder
	modelSeen, modelEnded := false, false
	for raw := range strings.Lines(text) {
		line := strings.TrimSpace(raw)
		if line == "" {
			continue
		}
		switch line[0] {
		case 's':
			fields := strings.Fields(line)
			if fields[0] != "s" {
				continue
			}
			if outcome.Satisfiable || outcome.Unsatisfiable {
				return SATOutcome{}, fmt.Errorf("the solver gave multiple verdicts")
			}
			if len(fields) >= 2 && fields[1] == "UNKNOWN" {
				return SATOutcome{}, fmt.Errorf("the solver gave up (%s)", line)
			}
			if len(fields) != 2 || fields[1] != "SATISFIABLE" && fields[1] != "UNSATISFIABLE" {
				return SATOutcome{}, fmt.Errorf("unrecognized solver verdict %q", line)
			}
			outcome.Satisfiable = fields[1] == "SATISFIABLE"
			outcome.Unsatisfiable = !outcome.Satisfiable
		case 'v':
			if len(line) > 1 && line[1] != ' ' && line[1] != '	' {
				continue
			}
			modelSeen = true
			for word := range strings.FieldsSeq(line[1:]) {
				lit, err := strconv.Atoi(word)
				if err != nil || modelEnded {
					return SATOutcome{}, fmt.Errorf("invalid literal in solver model: %q", word)
				}
				if lit == 0 {
					modelEnded = true
				} else {
					outcome.Model = append(outcome.Model, lit)
				}
			}
		default:
			if inline && line[0] >= '0' && line[0] <= '9' {
				if modelEnded {
					return SATOutcome{}, fmt.Errorf("unexpected proof data after the solver's complete model")
				}
				certificate.WriteString(line)
				certificate.WriteByte('\n')
			}
		}
	}
	if !outcome.Satisfiable && !outcome.Unsatisfiable {
		return SATOutcome{}, fmt.Errorf("the solver gave no verdict")
	}
	if outcome.Satisfiable && !modelEnded {
		return SATOutcome{}, fmt.Errorf("the solver's SAT verdict requires a terminated model")
	}
	if outcome.Unsatisfiable && modelSeen {
		return SATOutcome{}, fmt.Errorf("the solver gave a model with its UNSAT verdict")
	}
	// CDCL can emit learned clauses before its final SAT model. Only an
	// UNSAT verdict consumes the accumulated LRAT derivation.
	if outcome.Unsatisfiable {
		outcome.Certificate = certificate.String()
	}
	return outcome, nil
}

// ModelSatisfies checks a solver's model against a DIMACS formula clause
// by clause: every clause must hold under the model, unassigned variables
// read as false. It is the confirmation the rung requires before a model
// counts as a counterexample.
func ModelSatisfies(formula string, model []int) (bool, error) {
	variables, clauses, err := ParseDIMACS(formula)
	if err != nil {
		return false, err
	}
	// Complete solver models use contiguous indices. Keep sparse DIMACS
	// declarations proportional to the evidence actually supplied.
	var dense []int8
	var sparse map[int]int8
	if variables <= len(model) && variables < int(^uint(0)>>1) {
		dense = make([]int8, variables+1)
	} else {
		sparse = make(map[int]int8, len(model))
	}
	value := func(v int) int8 {
		if dense != nil {
			return dense[v]
		}
		return sparse[v]
	}
	for _, lit := range model {
		if lit == 0 || lit > variables || lit < -variables {
			return false, fmt.Errorf("model literal %d names no declared variable", lit)
		}
		v, sign := lit, int8(1)
		if lit < 0 {
			v, sign = -lit, -1
		}
		if previous := value(v); previous != 0 && previous != sign {
			return false, fmt.Errorf("model assigns variable %d both truth values", v)
		}
		if dense != nil {
			dense[v] = sign
		} else {
			sparse[v] = sign
		}
	}
	for _, clause := range clauses {
		satisfied := false
		for _, lit := range clause {
			if lit > 0 && value(lit) > 0 || lit < 0 && value(-lit) <= 0 {
				satisfied = true
				break
			}
		}
		if !satisfied {
			return false, nil
		}
	}
	return true, nil
}
