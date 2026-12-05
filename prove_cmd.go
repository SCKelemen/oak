package main

import (
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/prove"
	"github.com/SCKelemen/oak/prove/explore"
	oaktarget "github.com/SCKelemen/oak/target"
)

// proveOptions are the flags of `oak prove`.
type proveOptions struct {
	solverModule                           string
	lean, leanBinary, solver, cnf, cross   string
	synthesize, candidates                 string
	certify, replay, replayTrace, require  string
	check, witness, synthesisJSON, jsonOut bool
	explore, deadlock                      bool
	cases, conflicts, synthesisRounds      int
	maxStates                              int

	// timeout is --timeout: the limit on the whole command's running
	// time, zero for none.
	timeout time.Duration
}

// proveTimeoutStatus is the exit status of `oak prove` when --timeout
// expires before every theorem has a verdict
// (docs/spec/125-verification.md section 4): the status timeout(1) gives
// a command it had to stop, and none of the verdict statuses 0, 1 and 2.
const proveTimeoutStatus = 124

// newProveCommand returns `oak prove` (docs/spec/125-verification.md
// section 4).
func newProveCommand() *clix.Command {
	cmd := clix.NewCommand("prove")
	cmd.Short = "discharge the package's theorems: decided, proved by Lean, refuted, or open"
	cmd.Usage = "oak prove [--json] [--require none|certificate] [--explore [--max-states N] [--deadlock] [--replay-trace PATH]] [--lean out.lean [--check [--lean-binary lean]]] [--cases N] [--witness] [--solver oak|go|sat|self|wasm] [--solver-module FILE] [--cross go|none] [--cnf dir] [--conflicts N] [--certify NAME [--replay evidence.json]] [dir|file.oak]"
	cmd.Long = "The exit status is 0 when every theorem is decided, 1 when one is refuted or open, 2 on usage or compilation errors, 124 when --timeout expires first."
	var o proveOptions
	var target string
	fs := cmd.Flags
	str := func(value *string, name, def, usage string) {
		fs.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Default: def, Value: value})
	}
	integer := func(value *int, name string, def int, usage string) {
		fs.IntVar(clix.IntVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Default: strconv.Itoa(def), Value: value})
	}
	boolean := func(value *bool, name, usage string) {
		fs.BoolVar(clix.BoolVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Value: value})
	}
	str(&o.certify, "certify", "", "<theorem> emit replayable JSON evidence for this theorem in a self-contained source file")
	str(&o.replay, "replay", "", "<file> with --certify, check this evidence file against the named theorem")
	str(&o.require, "require", "none", "<mode> require independently verified proof evidence for every decided row: none or certificate (default none)")
	str(&o.lean, "lean", "", "<file> write the Lean projection of the theorems here")
	boolean(&o.check, "check", "run Lean on the projection (--lean) and report the statements it proves")
	str(&o.leanBinary, "lean-binary", "lean", "<program> the Lean executable --check runs (default lean)")
	integer(&o.cases, "cases", prove.DefaultCases, fmt.Sprintf("<n> largest parameter domain the exhaustive decider enumerates (default %d)", prove.DefaultCases))
	integer(&o.conflicts, "conflicts", OakSATBudget, fmt.Sprintf("<n> conflicts the certificate rung's solver may spend on one obligation (0: 200,000 or 100 per clause, whichever is larger; default %d)", OakSATBudget))
	fs.DurationVar(clix.DurationVarOptions{
		FlagOptions: clix.FlagOptions{Name: "timeout", Usage: fmt.Sprintf("<duration> stop after this long, such as 30s or 5m, with exit status %d and no verdict for what is undecided; the solver and every other program the command started end with it (default: no limit)", proveTimeoutStatus)},
		Value:       &o.timeout,
	})
	str(&o.solver, "solver", "oak", "<name> the decider: oak (the Go ladder with the solver written in Oak, prove/solver), self (frontend-checked source, proof decisions in Oak), wasm (Oak bit-level solver under WASI), go, or sat (the Go ladder, then the certificate rung: an external SAT solver's LRAT certificate checked in Go and in Oak; default oak)")
	str(&o.solverModule, "solver-module", "", "<file> solver.wasm for --solver wasm (default: beside the oak executable)")
	str(&o.cnf, "cnf", "", "<dir> write every bit-level obligation's clauses to this directory as DIMACS, one name.cnf per theorem")
	str(&o.cross, "cross", "go", "<mode> with --solver oak, self or wasm, compare proof decisions with Go (go) or skip comparison (none); source validation always runs (default go)")
	boolean(&o.witness, "witness", "also evaluate the exhaustively decided theorems in the compiled program")
	str(&o.synthesize, "synthesize", "", "<theorem> infer a checked inductive strengthening of this protocol theorem (one source file; --solver go)")
	str(&o.candidates, "candidates", "", "<file> with --synthesize or --certify, read a JSON array of candidate predicate strings")
	integer(&o.synthesisRounds, "synthesis-rounds", 0, "<n> candidate-pruning rounds (0: candidate count plus one; not an execution bound)")
	boolean(&o.synthesisJSON, "synthesis-json", "with --synthesize, print the structured evidence and candidate feedback")
	boolean(&o.jsonOut, "json", "emit structured JSON proof verdicts to stdout")
	boolean(&o.explore, "explore", "explore declared protocols with the compiled packed-state explorer")
	integer(&o.maxStates, "max-states", explore.DefaultMaxStates, fmt.Sprintf("<n> with --explore, maximum reachable states before failing closed as open (0: default %d)", explore.DefaultMaxStates))
	boolean(&o.deadlock, "deadlock", "with --explore, check for reachable deadlock states")
	str(&o.replayTrace, "replay-trace", "", "<path> with --explore, write verified counterexample trace and testrunner replay artifact(s) to this file or directory")
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "package directory or law file (default .)", Positional: true},
		Value:       &target,
	})
	cmd.Run = func(ctx *clix.Context) error {
		// A solver built for this run alone, the solver cache being off or
		// unusable, goes when the run ends (oakSolverBinary).
		defer removeOakSolverPrivateDir()
		return cliapp.Status(proveCommand(o, target, ctx.App.Out, ctx.App.Err))
	}
	return cmd
}

// proveCommand implements `oak prove [--lean out.lean] [--cases N]
// [dir|file.oak]` (docs/spec/125-verification.md section 4): type-check
// the package (target, "" for the working directory), run the discharge
// ladder over its theorems, print one line per theorem, and with --lean
// write the Lean projection of the theorems and what they call. The exit
// status is 0 when every theorem is decided, 1 when one is refuted or
// open, 2 on usage or compilation errors.
func proveCommand(o proveOptions, target string, stdout, stderr io.Writer) int {
	leanOut, check, leanBinary, cases, conflicts := &o.lean, &o.check, &o.leanBinary, &o.cases, &o.conflicts
	solver, cnfDir, cross, witness := &o.solver, &o.cnf, &o.cross, &o.witness
	synthesize, candidates, synthesisRounds, synthesisJSON := &o.synthesize, &o.candidates, &o.synthesisRounds, &o.synthesisJSON
	if o.timeout < 0 {
		fmt.Fprintf(stderr, "oak prove: invalid --timeout value %s; want a duration such as 30s\n", o.timeout)
		return 2
	}
	if o.timeout > 0 {
		// The limit ends the command where it stands, as a signal does
		// (internal/childproc): whatever it is doing, the solver included,
		// stops, and the process exits. No row is printed for a theorem
		// left undecided, because a limit on the clock says nothing about
		// a theorem (docs/spec/125-verification.md section 4).
		limit := time.AfterFunc(o.timeout, func() {
			fmt.Fprintf(stderr, "oak prove: no verdict within %s (--timeout)\n", o.timeout)
			childproc.Exit(proveTimeoutStatus)
		})
		defer limit.Stop()
	}
	// Invalid selectors must not silently choose a different solver or
	// disable comparison. Validate before reading source or producing output.
	switch *solver {
	case "oak", "go", "sat", "self", "wasm":
	default:
		fmt.Fprintf(stderr, "oak prove: invalid --solver value %q; want oak, go, sat, self, or wasm\n", *solver)
		return 2
	}
	if o.solverModule != "" && *solver != "wasm" {
		fmt.Fprintln(stderr, "oak prove: --solver-module requires --solver wasm")
		return 2
	}
	switch *cross {
	case "go", "none":
	default:
		fmt.Fprintf(stderr, "oak prove: invalid --cross value %q; want go or none\n", *cross)
		return 2
	}
	switch o.require {
	case "", "none", "certificate":
	default:
		fmt.Fprintf(stderr, "oak prove: invalid --require value %q; want none or certificate\n", o.require)
		return 2
	}
	if *check && *leanOut == "" {
		fmt.Fprintln(stderr, "usage: oak prove [--lean out.lean [--check [--lean-binary lean]]] [--cases N] [--witness] [--solver oak|go|sat|self|wasm] [--solver-module FILE] [--cross go|none] [--cnf dir] [--conflicts N] [dir|file.oak]")
		return 2
	}
	given := target != ""
	if !given {
		target = "."
	}
	target = filepath.Clean(target)
	if o.maxStates < 0 {
		fmt.Fprintf(stderr, "oak prove: invalid --max-states value %d; must be non-negative\n", o.maxStates)
		return 2
	}
	if !o.explore && (o.deadlock || o.replayTrace != "" || o.maxStates != explore.DefaultMaxStates) {
		fmt.Fprintln(stderr, "oak prove: --max-states, --deadlock, and --replay-trace require --explore")
		return 2
	}
	if o.explore {
		if o.certify != "" || o.replay != "" || *synthesize != "" || *candidates != "" || *synthesisRounds != 0 || *synthesisJSON || *leanOut != "" || *check || *witness || *cnfDir != "" || o.solverModule != "" || *solver != "oak" || *cross != "go" {
			fmt.Fprintln(stderr, "usage: oak prove --explore [--max-states N] [--deadlock] [--replay-trace PATH] [--json] [--timeout DUR] [dir|file.oak]")
			return 2
		}
		return exploreProveCommand(o, target, stdout, stderr)
	}
	if o.certify != "" || o.replay != "" {
		if o.certify == "" || !given || (*solver != "oak" && *solver != "sat") || *cross != "go" || *synthesize != "" || *witness || *leanOut != "" || *cnfDir != "" || *synthesisJSON || o.jsonOut || *synthesisRounds < 0 || (o.replay != "" && (*candidates != "" || *synthesisRounds != 0)) || *cases < 0 || *conflicts < 0 {
			fmt.Fprintln(stderr, "usage: oak prove --certify theorem [--replay evidence.json] [--cases N] file.oak")
			return 2
		}
		return sourceEvidenceCommand(target, o, stdout, stderr)
	}
	if *synthesize == "" && (*candidates != "" || *synthesisRounds != 0 || *synthesisJSON) {
		fmt.Fprintln(stderr, "oak prove: --candidates, --synthesis-rounds, and --synthesis-json require --synthesize")
		return 2
	}
	if *synthesize != "" {
		if !given || *solver != "go" || *cross != "go" || *leanOut != "" || *check || *witness || *cnfDir != "" || o.jsonOut {
			fmt.Fprintln(stderr, "usage: oak prove --solver go --synthesize theorem [--candidates predicates.json] [--synthesis-rounds N] [--synthesis-json] [--cases N] file.oak")
			return 2
		}
		return synthesizeCommand(target, *synthesize, *candidates, *cases, *synthesisRounds, *synthesisJSON, stdout, stderr)
	}
	if *solver == "self" {
		if o.jsonOut {
			fmt.Fprintln(stderr, "oak prove: --json is not supported with --solver self")
			return 2
		}
		if o.require == "certificate" {
			fmt.Fprintln(stderr, "oak prove: --require certificate is not supported with --solver self")
			return 2
		}
		if *cnfDir != "" {
			// The prover written in Oak writes no clauses, and its
			// cross-check runs the rung without a directory: the flag was
			// taken and ignored, and the command exited 0 with nothing
			// written.
			fmt.Fprintln(stderr, "oak prove: --cnf is not supported with --solver self")
			return 2
		}
		// The prover written in Oak (prove/solver/shell.oak): the file to
		// the rows, with the Go ladder as the cross-check when asked.
		return selfProve(target, o, stdout, stderr)
	}
	// Invariant candidates get their base and step obligations generated
	// before checking (prove/protocols.go), and declared operator laws
	// their theorems (prove/laws.go).
	comp := compiler.New().WithSyntaxRewrite(prove.Obligations)
	witnesses := compiledWitnesses
	if info, err := os.Stat(target); err == nil && info.IsDir() {
		// A directory is proved with its *_test.oak files
		// (docs/spec/125-verification.md section 4.2; prove_package.go).
		pkg, err := loadProofPackage(target)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		comp, witnesses = pkg.comp.WithSyntaxRewrite(prove.Obligations), pkg.witnesses
	} else {
		// A file is the root package of one file, as `oak build` and
		// `oak vet` compile it (internal/pkgargs): its nested modules and
		// the packages it imports are part of what its theorems are about.
		file, err := pkgargs.Compilation(target)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		comp = file.WithSyntaxRewrite(prove.Obligations)
	}
	model, err := comp.Check().Get()
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	// What the command read holds every path it writes
	// (internal/outpath), and the paths that are known now are asked about
	// before anything is written: the projection of --lean, and the file a
	// debugging variable of the solver's shell names, which is opened for
	// appending while the solver runs (runOakSolverWorkers). The files of
	// --cnf are named after the theorems and asked about where they are
	// written (certificateRung).
	read := readOfTree(model.Tree)
	for _, out := range []outpath.Output{outpath.Flag("--lean", *leanOut), outpath.Variable("OAK_SOLVER_DUMP", os.Getenv("OAK_SOLVER_DUMP"))} {
		if err := read.Check(out); err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
	}
	results, err := prove.TheoremsWith(model, *cases, (*solver == "oak" || *solver == "wasm"))
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	if len(results) == 0 {
		if o.jsonOut {
			encoded, err := prove.FormatJSON(nil)
			if err != nil {
				fmt.Fprintf(stderr, "oak prove: json: %v\n", err)
				return 2
			}
			_, _ = stdout.Write(encoded)
			return 0
		}
		fmt.Fprintln(stdout, "oak prove: no theorems")
		return 0
	}
	infoOut := stdout
	if o.jsonOut {
		infoOut = stderr
	}
	if *solver == "sat" || *cnfDir != "" {
		// The certificate rung (prove_sat.go): the clauses of every
		// bit-level obligation, a SAT solver when one is installed, and its
		// certificate checked twice before a row changes.
		// A path of --cnf that is one of the command's inputs, and one
		// that cannot be written, end the command here, as a projection
		// of --lean that cannot be written does below.
		var refusal *outpath.Refusal
		results, err = certificateRung(model, results, *solver == "sat", *cnfDir, read, *conflicts, infoOut)
		if errors.As(err, &refusal) {
			fmt.Fprintln(stderr, refusal)
			return 2
		}
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
	}
	if *solver == "oak" || *solver == "wasm" {
		// The Oak solver (prove/solver/bdd.oak) decides the bit-level rung:
		// every pending theorem's variants race in one generated program,
		// and with --cross go the Go decider replays the winning order and
		// must reach the same verdict with the same number of nodes.
		var names []string
		var theorems []oakTheorem
		for _, r := range results {
			if r.Status == prove.Pending {
				names = append(names, r.Name)
				theorems = append(theorems, oakTheorem{Name: r.Name, Problems: r.Problems})
			}
		}
		// The source files go to the parser written in Oak, which finds
		// each pending theorem by name.
		var verdicts []prove.SolverVerdict
		if *solver == "wasm" {
			verdicts, err = runOakWASISolver(o.solverModule, theorems, lawSources(target), *cases, asm.NodeBudget)
		} else {
			verdicts, err = runOakSolver(theorems, lawSources(target), *cases, asm.NodeBudget)
		}
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		byName := map[string]prove.SolverVerdict{}
		for i, name := range names {
			byName[name] = verdicts[i]
		}
		// One setup of the Go checks for every theorem of the file
		// (prove.CrossCheck): per theorem it cost the whole file each time.
		checks := prove.NewCrossCheck(model)
		results = prove.ResolvePending(results, byName, func(name string) (prove.Result, bool) { return checks.Decision(name, "") }, func(name string) (prove.Result, bool) { return checks.Witness(name) })
		if *cross == "go" {
			for i, r := range results {
				if _, oak := byName[r.Name]; !oak || !(strings.Contains(r.Detail, "the Oak solver") || strings.Contains(r.Detail, "decided in Oak") || strings.Contains(r.Detail, "enumerated in Oak")) || (r.Status != prove.Decided && r.Status != prove.Refuted) {
					continue
				}
				loweredInOak := strings.Contains(r.Detail, "lowered and decided in Oak")
				if strings.Contains(r.Detail, "enumerated in Oak") {
					// The exhaustive rung ran in Oak: the Go interpreter's
					// enumeration must agree.
					fromGo, ok := checks.Enumeration(r.Name, *cases)
					switch {
					case !ok:
					case r.Status == fromGo.Status:
						results[i].Detail += "; the Go interpreter agrees"
					default:
						results[i].Status = prove.Open
						results[i].Detail = fmt.Sprintf("the Go interpreter disagrees with the Oak enumeration: Go %s (%s), Oak %s (%s)", fromGo.Status, fromGo.Detail, r.Status, r.Detail)
					}
					continue
				}
				replayOrder := r.Order
				if loweredInOak {
					replayOrder = "" // the Oak lowering's orders are its own; any order of the Go decider's may confirm the verdict
				}
				fromGo, ok := checks.Decision(r.Name, replayOrder)
				if ok && fromGo.Status == prove.Open {
					// The Go lowering does not take the theorem: the Go
					// interpreter's enumeration is the cross-check when the
					// domain is finite, else the verdict stands alone.
					if enumerated, finite := checks.Enumeration(r.Name, *cases); finite {
						if enumerated.Status == r.Status {
							results[i].Detail += "; the Go interpreter agrees"
						} else {
							results[i].Status = prove.Open
							results[i].Detail = fmt.Sprintf("the Go interpreter disagrees with the Oak solver: Go %s (%s), Oak %s (%s)", enumerated.Status, enumerated.Detail, r.Status, r.Detail)
						}
					} else {
						results[i].Detail += "; the Go decider does not take it"
					}
					continue
				}
				switch {
				case !ok:
					continue
				case loweredInOak && r.Status == fromGo.Status:
					// The Oak lowering's terms are its own; the verdict is what
					// the Go lowering and decider must agree on.
					results[i].Detail += fmt.Sprintf("; the Go lowering and decider agree (%d nodes)", fromGo.Nodes)
				case r.Status == prove.Decided && fromGo.Status == prove.Decided && fromGo.Nodes == r.Nodes:
					results[i].Detail += "; the Go decider agrees"
				case r.Status == prove.Refuted && fromGo.Status == prove.Refuted:
					results[i].Detail += "; the Go decider agrees"
				default:
					results[i].Status = prove.Open
					results[i].Detail = fmt.Sprintf("the Go decider disagrees with the Oak solver: Go %s (%s), Oak %s (%s)", fromGo.Status, fromGo.Detail, r.Status, r.Detail)
				}
			}
		}
	}
	if *leanOut != "" {
		// A theorem the extractor cannot state (a recursive callee, a
		// construct outside the subset) stays open with the extractor's
		// reason; the projection carries the rest.
		// One extraction over every theorem is the common case; only when
		// it fails is each theorem tried alone, to name the ones the
		// extractor cannot state.
		var roots []string
		for _, r := range results {
			roots = append(roots, r.Name)
		}
		text, dropped, err := leanProjection(comp, roots)
		for i, r := range results {
			if probe, notProjected := dropped[r.Name]; notProjected && r.Status == prove.Open {
				results[i].Detail += " (not projected: " + probe.Error() + ")"
			}
		}
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: lean: %v\n", err)
			return 2
		}
		if err := read.Check(outpath.Flag("--lean", *leanOut)); err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
		if err := os.WriteFile(*leanOut, []byte(text), 0o644); err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		if *check {
			checked, err := prove.CheckProgramWithLean(model, *leanBinary, *leanOut, text, results)
			if err != nil {
				fmt.Fprintf(stderr, "oak prove: %v\n", err)
				return 2
			}
			results = checked
		}
	}
	if *witness {
		skips, err := witnesses(comp, results, *cases, infoOut, stderr)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: witness: %v\n", err)
			return 2
		}
		if skips != "" {
			fmt.Fprintf(infoOut, "oak prove: witness left to the interpreter: %s\n", skips)
		}
	}
	prove.AttachLocations(results, model)
	certFail := applyCertificatePolicy(model, results, o, stderr)
	exit := 0
	for _, r := range results {
		if !r.Advisory && r.Status != prove.Decided && r.Status != prove.Proved {
			exit = 1
		}
	}
	if certFail {
		exit = 1
	}
	if o.jsonOut {
		encoded, err := prove.FormatJSON(results)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: json: %v\n", err)
			return 2
		}
		_, _ = stdout.Write(encoded)
		return exit
	}
	for _, r := range results {
		fmt.Fprintf(stdout, "%-9s %s: %s\n", r.Status, prove.SourceName(model.Tree.Modules, r.Name), r.Detail)
	}
	fmt.Fprintf(stdout, "oak prove: %s\n", prove.Summary(results))
	if *leanOut != "" {
		fmt.Fprintf(stdout, "oak prove: wrote %s\n", *leanOut)
	}
	return exit
}

// Each process can identify its first failing row through eight exit bits.
// Run later rows again after a failure; only a successful prefix provides
// positive evidence. Ordinary successful programs need one run per batch.
func compiledWitnesses(comp compiler.Compilation, results []prove.Result, cases int, stdout, stderr io.Writer) (string, error) {
	indices := make(map[string]int, len(results))
	var decided []prove.Result
	for i, r := range results {
		if r.Status == prove.Decided && !r.Invariant {
			decided = append(decided, r)
			indices[r.Name] = i
		}
	}
	if len(decided) == 0 {
		return "", nil
	}
	dir, removeDir, err := childproc.MkdirScratch("", "oak-witness-")
	if err != nil {
		return "", err
	}
	defer removeDir()
	binary := filepath.Join(dir, "program")
	host := oaktarget.Host()
	skipped := prove.WitnessPlan{Skipped: map[string]string{}}
	for batch := range slices.Chunk(decided, prove.WitnessBatchSize) {
		for len(batch) > 0 {
			var plan prove.WitnessPlan
			witnessed := comp.WithSyntaxRewrite(prove.WitnessRewriteWithin(batch, cases, &plan))
			if err := compileBinary(witnessed, binary, defaultAsmMode(host), host, ""); err != nil {
				return "", err
			}
			for name, reason := range plan.Skipped {
				skipped.Skipped[name] = reason
			}
			if len(plan.Covered) == 0 {
				break
			}
			run := exec.Command(binary)
			run.Stdout, run.Stderr = stdout, stderr
			status := 0
			if err := childproc.Run(run); err != nil {
				failure, ok := err.(*exec.ExitError)
				if !ok || failure.ExitCode() < 0 {
					return "", err
				}
				status = failure.ExitCode()
			}
			if status > len(plan.Covered) {
				return "", fmt.Errorf("driver returned %d for a batch of %d theorems", status, len(plan.Covered))
			}
			prove.ApplyWitness(results, plan, status)
			if status == 0 {
				break
			}
			batch = nil
			for _, name := range plan.Covered[status:] {
				batch = append(batch, results[indices[name]])
			}
		}
	}
	return prove.WitnessSkips(skipped), nil
}

// leanProjection extracts the named theorems' Lean projection: one
// extraction over every theorem is the common case; only when it fails is
// each theorem tried alone, and the projection carries the ones the
// extractor states, the rest mapped to the extractor's reason.
func leanProjection(comp compiler.Compilation, roots []string) (string, map[string]error, error) {
	text, err := comp.EmitLeanRoots("Oak.Theorems", roots).Get()
	if err == nil {
		return text, nil, nil
	}
	dropped := map[string]error{}
	var kept []string
	for _, name := range roots {
		if _, probe := comp.EmitLeanRoots("Oak.Theorems", []string{name}).Get(); probe != nil {
			dropped[name] = probe
			continue
		}
		kept = append(kept, name)
	}
	text, err = comp.EmitLeanRoots("Oak.Theorems", kept).Get()
	return text, dropped, err
}

// lawSources reads the Oak sources the prover streams to the parser
// written in Oak: the file itself, or every `.oak` file of the package
// directory, in name order.
func lawSources(target string) [][]byte {
	info, err := os.Stat(target)
	if err != nil {
		return nil
	}
	if !info.IsDir() {
		text, err := os.ReadFile(target)
		if err != nil {
			return nil
		}
		return [][]byte{text}
	}
	entries, err := os.ReadDir(target)
	if err != nil {
		return nil
	}
	var sources [][]byte
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".oak") || strings.HasPrefix(name, ".") {
			continue
		}
		if text, err := os.ReadFile(filepath.Join(target, name)); err == nil {
			sources = append(sources, text)
		}
	}
	return sources
}

// selfProve runs the prover written in Oak on one law file: the solver
// program in its shell mode (OAK_SOLVER_MODE=prove) reads an unchanged
// snapshot of the frontend-checked file, decides every theorem, and prints
// the rows and optionally writes the Lean projection (lean.oak). A Go
// cross-check compares the original decisions and projection; --check
// submits the source-bound projection to the kernel after those decisions.
func selfProve(target string, o proveOptions, stdout, stderr io.Writer) int {
	info, err := os.Stat(target)
	if err != nil || info.IsDir() {
		fmt.Fprintf(stderr, "oak prove: --solver self takes one law file, got %s\n", target)
		return 2
	}
	// Language validity is required even when proof-decision comparison is
	// disabled. Check runs the compiler frontend, not the Go proof ladder.
	// Keep the original path for diagnostics and the exact bytes for every
	// later consumer; an editor save must not change what the shell proves.
	source, err := os.ReadFile(target)
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	comp := compiler.New().WithSyntaxRewrite(prove.Obligations).WithSource(target, string(source))
	model, err := comp.Check().Get()
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	// The shell writes the projection of --lean, and this command names
	// the path for it: the law file it read is not that path
	// (internal/outpath). Asked before the solver is built or run.
	if err := readOfTree(model.Tree).Check(outpath.Flag("--lean", o.lean)); err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	absolute, cleanup, err := snapshotLawSource(source)
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	defer cleanup()
	binary, err := oakSolverBinary()
	if err != nil {
		fmt.Fprintf(stderr, "oak prove: %v\n", err)
		return 2
	}
	run := exec.Command(binary)
	run.Env = append(os.Environ(), "OAK_SOLVER_MODE=prove", "OAK_PROVE_FILE="+absolute, fmt.Sprintf("OAK_PROVE_CASES=%d", o.cases), fmt.Sprintf("OAK_PROVE_CONFLICTS=%d", o.conflicts))
	if o.lean != "" {
		leanAbsolute, err := filepath.Abs(o.lean)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		run.Env = append(run.Env, "OAK_PROVE_LEAN="+leanAbsolute)
	}
	if o.witness {
		// The shell writes the witness driver, has this compiler build it,
		// and runs the binary (prove/solver/witness.oak).
		compilerPath, err := os.Executable()
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		dir, removeDir, err := childproc.MkdirScratch("", "oak-witness-")
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		defer removeDir()
		run.Env = append(run.Env, "OAK_PROVE_WITNESS=1", "OAK_PROVE_COMPILER="+compilerPath,
			"OAK_PROVE_WITNESS_SOURCE="+filepath.Join(dir, "witness.oak"), "OAK_PROVE_WITNESS_BINARY="+filepath.Join(dir, "witness"))
	}
	var out strings.Builder
	run.Stdout = &out
	run.Stderr = stderr
	runErr := childproc.Run(run)
	rows := out.String()
	report := stdout
	if o.check {
		var comparison strings.Builder
		report = &comparison
		defer func() { fmt.Fprint(stdout, rows, comparison.String()) }()
	} else {
		fmt.Fprint(stdout, rows)
	}
	code := 0
	if runErr != nil {
		if exit, isExit := runErr.(*exec.ExitError); isExit {
			code = exit.ExitCode()
		} else {
			fmt.Fprintf(stderr, "oak prove: %v\n", runErr)
			return 2
		}
	}
	if o.check && code != 0 && code != 1 {
		return code // A refused source, failed witness or incomplete projection.
	}
	var roots []string
	refuted := map[string]bool{}
	var failed bool
	if o.cross == "go" {
		results, err := prove.Theorems(model, o.cases)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		// Compare the shell's own decisions before any Lean promotion.
		results, _ = certificateRung(model, results, true, "", nil, o.conflicts, io.Discard)
		failed = !compareSelfProveRows(rows, results, report)
		if o.lean != "" {
			for _, r := range results {
				roots = append(roots, r.Name)
				if o.check && r.Status == prove.Refuted {
					refuted[r.Name] = true
				}
			}
		}
	} else if code < 2 {
		// Missing shell rows are an independent failure, even if Lean
		// discharges every row the shell did produce.
		for _, row := range selfMissingRows(rows, model) {
			fmt.Fprintln(report, row)
			failed = true
		}
	}
	if o.lean != "" && (o.cross == "go" || o.check) {
		// Bind the public artifact to the checked source, including when
		// decision comparison is disabled. Extraction alone decides no rows.
		var shell selfShellOutput
		if o.check {
			shell, err = parseSelfOutput(rows)
			if err != nil {
				fmt.Fprintf(stderr, "oak prove: %v\n", err)
				return 2
			}
			if o.cross != "go" {
				// Protocol summaries and reachable-state rows are public
				// projection roots too, even without Go decision comparison.
				for _, r := range shell.results {
					roots = append(roots, r.Name)
				}
			}
		}
		want, _, err := leanProjection(comp, roots)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: lean: %v\n", err)
			return 2
		}
		got, err := os.ReadFile(o.lean)
		if err != nil {
			fmt.Fprintf(stderr, "oak prove: %v\n", err)
			return 2
		}
		if string(got) != want {
			fmt.Fprint(report, leanDifference(string(got), want))
			failed = true
		} else {
			if o.cross == "go" {
				fmt.Fprintf(report, "oak prove: the Lean projection agrees with the Go extractor (%d bytes)\n", len(got))
			}
			if o.check {
				updated, settled, err := shell.checkWithLean(model, o.leanBinary, o.lean, want, refuted)
				if err != nil {
					fmt.Fprintf(stderr, "oak prove: %v\n", err)
					return 2
				}
				rows = updated
				if settled {
					code = 0
				}
			}
		}
	}
	if failed && code == 0 {
		return 1
	}
	return code
}

// The shell's two reasons for leaving open a claim over the NaN of an
// operation (prove/solver/shell.oak), which the cross-check reads
// differently.
//
// selfNaNStoodDown (ap_case_some_nan): the exhaustive rung evaluated each
// case with the NaN leaves unknown (lower.oak tri_case) and found one that
// it leaves to which NaN an operation yields, and none that refutes; or
// the terms were outside that evaluation. That is not a finding that the
// claim depends on the NaN: the Go rung's evaluation may know more (its
// interpreter follows a NaN through a record or an array). Any Go verdict
// agrees with it.
//
// selfNaNFalsifier (ap_some_nan): the diagrams or the clause model of the
// Oak lowering's own terms produced an assignment under which the claim is
// false, which the Oak side does not confirm: with the NaN leaves unknown
// the claim does not fail there whichever NaN the operations yield
// (driver.oak confirm_some_nan), and an assignment of the NaN leaves is
// one lane's choice. A Go refutation or a Go open row agrees
// with that. A Go `decided` does not: the claim then holds for every
// assignment of the Go lowering's terms, NaNs included, and the Oak
// lowering's terms have a falsifier — the two lowerings differ on the
// theorem (asm/floats_nan.go someNaN against lower.oak some_nan, say),
// which is what the cross-check is for.
const (
	selfNaNStoodDown = "a case depends on which NaN an operation yields"
	selfNaNFalsifier = "a failing assignment depends on which NaN an operation yields"
)

// compareSelfProveRows requires one matching shell row for every Go result.
// Comparing only recognizable rows would let truncated output, duplicate rows,
// or rows for a different source pass a requested cross-check.
func compareSelfProveRows(rows string, results []prove.Result, stdout io.Writer) bool {
	goStatus := map[string]prove.Status{}
	valid := true
	for _, r := range results {
		if _, exists := goStatus[r.Name]; exists {
			fmt.Fprintf(stdout, "oak prove: duplicate Go result for %s\n", r.Name)
			valid = false
		}
		goStatus[r.Name] = r.Status
	}
	seen := map[string]bool{}
	agreed := 0
	for _, line := range strings.Split(rows, "\n") {
		fields := strings.Fields(line)
		if len(fields) == 0 || fields[0] == "oak" {
			continue
		}
		// The shell uses a ten-byte status column. Advisory names can
		// contain ': ', so match the longest known name before a delimiter.
		name := ""
		if len(line) >= 10 {
			rest := line[10:]
			for cut := 0; cut < len(rest); cut++ {
				if strings.HasPrefix(rest[cut:], ": ") {
					if _, known := goStatus[rest[:cut]]; known {
						name = rest[:cut]
					}
				}
			}
		}
		if name == "" {
			switch prove.Status(fields[0]) {
			case prove.Decided, prove.Refuted, prove.Open, prove.Pending, prove.Proved:
				fmt.Fprintf(stdout, "oak prove: unrecognized Oak result row: %s\n", line)
				valid = false
			}
			continue // Other shell diagnostics are not result rows.
		}
		if seen[name] {
			fmt.Fprintf(stdout, "oak prove: duplicate Oak result for %s\n", name)
			valid = false
			continue
		}
		seen[name] = true
		status := goStatus[name]
		if fields[0] == string(prove.Open) && strings.Contains(line, selfNaNStoodDown) {
			// The Oak enumeration stood down over NaN leaves and found
			// nothing: whatever the Go decider settled agrees.
			agreed++
			continue
		}
		if fields[0] == string(prove.Open) && strings.Contains(line, selfNaNFalsifier) {
			// The Oak terms have a falsifying assignment, unconfirmed. Go
			// may refute the claim or leave it open; it may not have
			// decided it.
			if status == prove.Refuted || status == prove.Open {
				agreed++
			} else {
				fmt.Fprintf(stdout, "oak prove: the Go ladder disagrees on %s: Go %s, and the Oak lowering's terms have a falsifying assignment (the lowerings differ on the NaN of an operation)\n", name, status)
				valid = false
			}
			continue
		}
		if string(status) == fields[0] && line[:10] == fmt.Sprintf("%-10s", fields[0]) {
			agreed++
		} else {
			fmt.Fprintf(stdout, "oak prove: the Go ladder disagrees on %s: Go %s, Oak %s\n", name, status, fields[0])
			valid = false
		}
	}
	for _, r := range results {
		if !seen[r.Name] {
			fmt.Fprintf(stdout, "oak prove: missing Oak result for %s\n", r.Name)
			valid = false
		}
	}
	fmt.Fprintf(stdout, "oak prove: the Go ladder agrees on %d of %d rows\n", agreed, len(results))
	return valid
}

// selfMissingRows is an open row for each theorem of the checked model that
// the shell's rows do not name, in declaration order. The protocols'
// generated obligations (ProtocolProof) are reported through their
// invariant's and their guards' rows, by the shell as by the ladder, and
// are not asked for.
func selfMissingRows(rows string, model *compiler.SemanticModel) []string {
	named := map[string]bool{}
	for _, line := range strings.Split(rows, "\n") {
		if row, ok := selfShellRow(line); ok {
			named[row.Name] = true
		}
	}
	var missing []string
	for _, stmt := range model.Tree.Root.Statements {
		fn, isFn := stmt.(*ast.FunctionStatement)
		if !isFn || !fn.Theorem || fn.Name == nil || fn.ProtocolProof != nil || named[fn.Name.Value] {
			continue
		}
		reason := "the Oak shell made no row for this theorem"
		if op, isLaw := prove.IsLawObligation(fn.Name.Value); isLaw {
			reason = fmt.Sprintf("a law of %s, whose obligation the Oak shell does not state yet", op)
		}
		missing = append(missing, fmt.Sprintf("%-10s%s: %s", prove.Open, fn.Name.Value, reason))
	}
	return missing
}

// snapshotLawSource gives the self-hosted shell the exact bytes checked by
// the frontend, in a private temporary directory. The caller owns cleanup.
func snapshotLawSource(source []byte) (string, func(), error) {
	dir, cleanup, err := childproc.MkdirScratch("", "oak-prove-source-")
	if err != nil {
		return "", nil, err
	}
	path := filepath.Join(dir, "law.oak")
	if err := os.WriteFile(path, source, 0o600); err != nil {
		cleanup()
		return "", nil, err
	}
	return path, cleanup, nil
}

// leanDifference describes the first line where the projection written in
// Oak departs from the Go extractor's.
func leanDifference(got, want string) string {
	gotLines := strings.Split(got, "\n")
	wantLines := strings.Split(want, "\n")
	for i := 0; i < len(gotLines) || i < len(wantLines); i++ {
		g, w := "<end>", "<end>"
		if i < len(gotLines) {
			g = gotLines[i]
		}
		if i < len(wantLines) {
			w = wantLines[i]
		}
		if g != w {
			return fmt.Sprintf("oak prove: the Lean projection differs from the Go extractor at line %d:\n  oak: %s\n  go:  %s\n", i+1, g, w)
		}
	}
	return "oak prove: the Lean projection differs from the Go extractor\n"
}
