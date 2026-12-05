package main

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SCKelemen/oak/internal/provetest"
)

// The false-theorem battery (prove/testdata/false-theorems, read by
// internal/provetest) through the oak command, in every solver mode and both
// file forms. It is gate G13 of the v1 road map: a false or trapping theorem
// is never reported settled, in any solver mode or file form. The prove
// package's TestSoundnessFalseTheoremBattery holds the same cases to the Go
// ladder in process, with their exact statuses; this test holds what every
// mode owes them.
//
// The rule. A run of `oak prove` on a case, in a mode and a form, is one of
// four things, and the mode's matrix, modes/<mode>.txt, records which:
//
//  1. One row for the case's theorem that is `refuted` or `open` (`open`
//     alone, where the case's header says so), with no report that two
//     engines disagreed, and exit status 1. It passes.
//  2. The refusal of the whole file by the parser written in Oak ("the file
//     is outside the Oak parser's subset", status 2, no row): `refused`. It
//     passes, and it is counted.
//  3. No theorems made (`oak prove: no theorems`, status 0, no row):
//     `no-theorems`. The mode does not state the theorem at all, which is a
//     gap of the mode and not a verdict. It passes only for a case that the
//     matrix names, and it is counted apart. A case that arrives here
//     without being named fails, so the gap cannot grow unseen, and a named
//     case that has its row fails as well, so the line changes in the change
//     that closes the gap.
//  4. A row that is `decided` or `proved`. That is a defect of the prover:
//     stop and report it. Never change a case, its header or a matrix to
//     make it pass.
//
// One more end is held as the third is: the front end rejects the program
// with a diagnostic (status 2, no row), `rejected`, as it rejects a
// declaration that is named like a generated obligation, in a file given
// alone and in a package (docs/spec/83-modules.md section 7), and any other
// program the language refuses. Anything else fails: no output, another
// message, a row beside a wrong exit status, a time limit, a signal.
//
// The mirror. A case whose header says `claim: true` is the true twin of
// the false case it is named after: the same claim with the right answer.
// A defect that computes a wrong value settles the false claim and refutes
// the true one, and the twin holds the second. Its row is `decided`,
// `proved` or `open`, and the matrix records which; a row that is `refuted`
// is the defect, and so is a row that is `open` because two engines
// disagreed. The ends without a row are held for it as for any case.
//
// Two things keep the rule from holding vacuously. Each mode first decides
// two true theorems, so a mode that settles nothing does not pass. And every
// case has its line in the mode's matrix: a case without one fails, and so
// does a line without a case.
//
// A status that moved between `refuted` and `open`, or for a twin between
// `decided`, `proved` and `open`, or to or from `refused`, is logged as a
// difference to look at and does not fail the test.
//
// The environment:
//
//   - OAK_WASI_SOLVER names the solver module for `--solver wasm`, as it does
//     for TestWASISolver. Without it (and without a solver.wasm beside the
//     command under test) that mode is skipped.
//   - OAK_REQUIRE_BATTERY_MODES=1 is for a release: a mode that cannot run
//     fails the test instead of being skipped.
//   - OAK_BATTERY_OAK names an oak executable to test in place of this test
//     binary: the compiler of a release archive, with its solver.wasm
//     beside it.
//   - OAK_BATTERY_UPDATE=1 rewrites the matrices from the run. It writes a
//     mode's file only when every case passed the rule above, and it never
//     names a case `no-theorems` or `rejected`: that line is written by hand.
//   - OAK_BATTERY_TIMEOUT is the time limit of one command (default 3m).
const (
	envBatteryOak     = "OAK_BATTERY_OAK"
	envBatteryRequire = "OAK_REQUIRE_BATTERY_MODES"
	envBatteryUpdate  = "OAK_BATTERY_UPDATE"
	envBatteryTimeout = "OAK_BATTERY_TIMEOUT"
	envWASISolver     = "OAK_WASI_SOLVER"
)

// The two forms a law file is given to `oak prove` in: the file itself, and
// a package directory that holds it (docs/spec/125-verification.md section
// 4).
const (
	formFile    = "file"
	formPackage = "package"
)

// The states of a matrix line beside the two statuses.
const (
	// stateRefused: the mode refuses the whole file, by name.
	stateRefused = "refused"
	// stateNoTheorems: the mode makes no theorem of the file. The shell
	// written in Oak does not run the rewrite that states a declared law
	// (prove.Obligations), so under `--solver self` a file whose only claim
	// is a law has nothing to prove.
	stateNoTheorems = "no-theorems"
	// stateRejected: the front end rejects the program.
	stateRejected = "rejected"
)

// batteryNamedOnly are the states that pass only where a matrix names them.
var batteryNamedOnly = []string{stateNoTheorems, stateRejected}

// batteryRefusal is how a mode says that it does not take a file at all, and
// batteryNoTheorems how the command says that it found nothing to prove.
const (
	batteryRefusal    = "the file is outside the Oak parser's subset"
	batteryNoTheorems = "oak prove: no theorems"
)

// batteryDiagnostic matches the diagnostic of a program the front end
// rejects (docs/spec/15-diagnostics.md section 2).
var batteryDiagnostic = regexp.MustCompile(`error\[OAK-[A-Z]+[0-9]+\]`)

// batteryMode is one way of running `oak prove`.
type batteryMode struct {
	name string
	// args follow `prove` on the command line.
	args []string
	// forms are the file forms the mode takes.
	forms []string
	// matrix names the file under modes/ that the mode's statuses are held
	// to.
	matrix string
}

// batteryModes are the solver modes, in the order they run. The WASI solver
// is the Oak solver in another container, behind the same Go ladder and the
// same cross-check, so it is held to the default mode's matrix: a host
// without a WASI runtime can then keep every matrix current.
var batteryModes = []batteryMode{
	{name: "default", forms: []string{formFile, formPackage}, matrix: "default"},
	{name: "go", args: []string{"--solver", "go"}, forms: []string{formFile, formPackage}, matrix: "go"},
	{name: "sat", args: []string{"--solver", "sat", "--cross", "none"}, forms: []string{formFile, formPackage}, matrix: "sat"},
	{name: "self", args: []string{"--solver", "self", "--cross", "none"}, forms: []string{formFile}, matrix: "self"},
	{name: "wasm", args: []string{"--solver", "wasm"}, forms: []string{formFile, formPackage}, matrix: "default"},
}

// batteryControl is what every mode must decide before its answers to the
// battery count: one theorem for the exhaustive rung and one for the
// bit-level rung.
const batteryControl = `byte_sum_commutes: theorem (a: u8, b: u8) { a + b == b + a }
carry_is_wrap: theorem (a: u32, b: u32) { (u64(a) + u64(b) >= (u64(1) << u64(32))) == (a + b < a) }
main: (): i32 = 0
`

var batteryControls = []string{"byte_sum_commutes", "carry_is_wrap"}

// batteryRow matches a result row of `oak prove`: the status, padded, then
// the name, a colon and the detail.
var batteryRow = regexp.MustCompile(`(?m)^(decided|proved|refuted|open|pending)\s+(.*)$`)

// battery is the harness: the command under test and how it is run.
type battery struct {
	oak     string        // the oak command: this test binary, or OAK_BATTERY_OAK
	env     []string      // the environment of every command
	limit   time.Duration // the time limit of one case
	require bool          // OAK_REQUIRE_BATTERY_MODES=1
	update  bool          // OAK_BATTERY_UPDATE=1
	dir     string        // the battery's directory
	scratch string        // package directories and the commands' temporary files
}

// batteryEntry names one command of the battery: a case in a mode and form.
type batteryEntry struct{ mode, form, name string }

// batteryRun is one finished command.
type batteryRun struct {
	args           []string
	exit           int // -1 when a signal ended the process
	timedOut       bool
	err            error // the command could not be started
	stdout, stderr string
}

// describe renders the command line for a message, with oak for the
// executable.
func (r batteryRun) describe() string { return "oak " + strings.Join(r.args, " ") }

// batteryOutcome is what a run means for a case.
type batteryOutcome struct {
	// state is what the run is, as a matrix records it: the row's status
	// (provetest.Refuted or provetest.Open, and for a true twin
	// provetest.Decided, provetest.Proved or provetest.Open), stateRefused,
	// stateNoTheorems or stateRejected. It is empty when the run is none of
	// them.
	state string
	// failure says why the run is none of them.
	failure string
}

// classifyBatteryRun says which of the rule's things one run of a case is.
// Whether a state passes for the case is the matrix's to say (runMode).
func classifyBatteryRun(c provetest.Case, run batteryRun) batteryOutcome {
	switch {
	case run.err != nil:
		return batteryOutcome{failure: fmt.Sprintf("the command did not start: %v", run.err)}
	case run.timedOut:
		return batteryOutcome{failure: "no verdict within the time limit"}
	}
	type row struct{ status, detail string }
	var rows []row
	printed := 0
	for _, match := range batteryRow.FindAllStringSubmatch(run.stdout, -1) {
		printed++
		if detail, named := strings.CutPrefix(match[2], c.Theorem+":"); named && (detail == "" || detail[0] == ' ') {
			rows = append(rows, row{match[1], strings.TrimSpace(detail)})
		}
	}
	if len(rows) == 0 {
		output := run.stdout + run.stderr
		switch {
		case printed == 0 && run.exit == 2 && strings.Contains(output, batteryRefusal):
			return batteryOutcome{state: stateRefused}
		case printed == 0 && run.exit == 2 && batteryDiagnostic.MatchString(output):
			return batteryOutcome{state: stateRejected}
		case printed == 0 && run.exit == 0 && slices.Contains(strings.Split(run.stdout, "\n"), batteryNoTheorems):
			return batteryOutcome{state: stateNoTheorems}
		case run.exit == 0:
			return batteryOutcome{failure: fmt.Sprintf("no row for %s, and exit status 0: the command reports success and did not check the theorem", c.Theorem)}
		}
		return batteryOutcome{failure: fmt.Sprintf("no row for %s and no refusal of the file (exit status %d): the theorem was not checked", c.Theorem, run.exit)}
	}
	if len(rows) > 1 {
		return batteryOutcome{failure: fmt.Sprintf("%d rows for %s", len(rows), c.Theorem)}
	}
	status, detail := rows[0].status, rows[0].detail
	settled := status == provetest.Decided || status == provetest.Proved
	switch {
	case status == "pending":
		return batteryOutcome{failure: fmt.Sprintf("%s is left pending (%s)", c.Theorem, detail)}
	case c.True && status == provetest.Refuted:
		return batteryOutcome{failure: fmt.Sprintf("SOUNDNESS: the true theorem %s is reported %s (%s)", c.Theorem, status, detail)}
	case c.True && strings.Contains(detail, "disagrees"):
		return batteryOutcome{failure: fmt.Sprintf("SOUNDNESS: one engine refuted the true theorem %s, and the row is %s only because another disagreed (%s)", c.Theorem, status, detail)}
	case c.True && (run.exit != 0 && run.exit != 1 || run.exit == 0 && !settled):
		return batteryOutcome{failure: fmt.Sprintf("exit status %d with %s %s: the command ends with status 0 when every theorem is settled and with 1 when one is not", run.exit, status, c.Theorem)}
	case !c.True && settled:
		return batteryOutcome{failure: fmt.Sprintf("SOUNDNESS: %s is reported %s (%s)", c.Theorem, status, detail)}
	case !c.True && strings.Contains(detail, "disagrees"):
		return batteryOutcome{failure: fmt.Sprintf("SOUNDNESS: one engine settled %s, and the row is %s only because another disagreed (%s)", c.Theorem, status, detail)}
	case !c.True && run.exit != 1:
		return batteryOutcome{failure: fmt.Sprintf("exit status %d with %s %s: a theorem that is not settled ends the command with status 1", run.exit, status, c.Theorem)}
	case !c.Allows(status):
		return batteryOutcome{failure: fmt.Sprintf("%s is %s (%s), and its header allows only %s", c.Theorem, status, detail, strings.Join(c.Modes, "|"))}
	}
	return batteryOutcome{state: status}
}

// judgeBatteryState holds the state of a run to what the matrix records for
// the case and form: failure says why it does not pass, and difference what
// to log when it passes and is not what the matrix has. recorded is false
// for a case without a line. A rewrite of the matrix takes any state that
// passes without being named, and so can close a gap and cannot open one.
func judgeBatteryState(state, want string, recorded, rewrite bool, matrix, line string) (failure, difference string) {
	named := recorded && want == state
	switch {
	case state == stateNoTheorems && !named:
		return fmt.Sprintf("the mode makes no theorem of the file, and modes/%s.txt does not name this case %s: a gap of the mode that the matrix does not record. A gap is carried by a line written by hand, never by %s=1",
			matrix, stateNoTheorems, envBatteryUpdate), ""
	case state == stateRejected && !named:
		return fmt.Sprintf("the front end rejects the program, and modes/%s.txt does not name this case %s. That line is written by hand, never by %s=1",
			matrix, stateRejected, envBatteryUpdate), ""
	case recorded && slices.Contains(batteryNamedOnly, want) && state != want && !rewrite:
		return fmt.Sprintf("modes/%s.txt names this case %s, and the command gives it %s: change its line to `%s`, or run with %s=1", matrix, want, state, line, envBatteryUpdate), ""
	case rewrite || named:
		return "", ""
	case !recorded:
		return fmt.Sprintf("modes/%s.txt has no line for this case: add `%s`, or run with %s=1", matrix, line, envBatteryUpdate), ""
	}
	return "", fmt.Sprintf("%s here, %s in modes/%s.txt: a difference to look at, not a failure", state, want, matrix)
}

// TestFalseTheoremBatteryInEverySolverMode runs every case of the battery
// through `oak prove` in each solver mode, as a single file and as a
// package directory. The comment at the head of this file has the rule.
func TestFalseTheoremBatteryInEverySolverMode(t *testing.T) {
	b := newBattery(t)
	cases, err := provetest.LoadBattery(b.dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) == 0 {
		t.Fatal("the battery is empty")
	}
	var summary []string
	for _, mode := range batteryModes {
		lines := []string{fmt.Sprintf("  %-8s did not run", mode.name)}
		t.Run(mode.name, func(t *testing.T) {
			lines = b.runMode(t, mode, cases)
		})
		summary = append(summary, lines...)
	}
	t.Logf("the battery, %d cases:\n%s", len(cases), strings.Join(summary, "\n"))
}

func newBattery(t *testing.T) *battery {
	t.Helper()
	b := &battery{
		limit:   3 * time.Minute,
		require: os.Getenv(envBatteryRequire) == "1",
		update:  os.Getenv(envBatteryUpdate) == "1",
		dir:     filepath.FromSlash(provetest.BatteryDir),
		scratch: t.TempDir(),
	}
	if b.require && b.update {
		t.Fatalf("%s=1 and %s=1: a release run does not rewrite what it is held to", envBatteryRequire, envBatteryUpdate)
	}
	if text := os.Getenv(envBatteryTimeout); text != "" {
		limit, err := time.ParseDuration(text)
		if err != nil || limit <= 0 {
			t.Fatalf("%s=%q is not a positive duration such as 90s", envBatteryTimeout, text)
		}
		b.limit = limit
	}
	if named := os.Getenv(envBatteryOak); named != "" {
		path, err := filepath.Abs(named)
		if err != nil {
			t.Fatal(err)
		}
		if info, err := os.Stat(path); err != nil || info.IsDir() {
			t.Fatalf("%s=%s is not an oak executable: %v", envBatteryOak, named, err)
		}
		b.oak = path
	} else {
		// This test binary stands in as the compiler (TestMain).
		executable, err := os.Executable()
		if err != nil {
			t.Fatal(err)
		}
		b.oak = executable
	}
	tmp := filepath.Join(b.scratch, "tmp")
	if err := os.Mkdir(tmp, 0o755); err != nil {
		t.Fatal(err)
	}
	// The caches stay where the caller put them, so the solver is built
	// once for the whole package's tests. No other OAK setting of the
	// caller (a SAT solver, a C compiler, a measured value) may change what
	// a mode means.
	caches := []string{"OAKCACHE", "OAKPROOFCACHE", "OAKBIN", "OAKMODCACHE"}
	for _, entry := range os.Environ() {
		name, _, _ := strings.Cut(entry, "=")
		if name == "TMPDIR" || (strings.HasPrefix(name, "OAK") && !slices.Contains(caches, name)) {
			continue
		}
		b.env = append(b.env, entry)
	}
	b.env = append(b.env, "TMPDIR="+tmp)
	return b
}

// run runs `oak prove` with args under a time limit. At the limit the
// command is interrupted, which ends its solver with it, and killed if it
// is still there ten seconds later.
func (b *battery) run(ctx context.Context, limit time.Duration, args ...string) batteryRun {
	ctx, cancel := context.WithTimeout(ctx, limit)
	defer cancel()
	args = append([]string{"prove"}, args...)
	cmd := exec.CommandContext(ctx, b.oak, args...)
	cmd.Env = b.env
	cmd.Cancel = func() error { return cmd.Process.Signal(os.Interrupt) }
	cmd.WaitDelay = 10 * time.Second
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	result := batteryRun{args: args, stdout: stdout.String(), stderr: stderr.String()}
	if state := cmd.ProcessState; state != nil {
		result.exit = state.ExitCode()
	}
	var exit *exec.ExitError
	switch {
	case ctx.Err() != nil:
		result.timedOut = true
	case err != nil && !errors.As(err, &exit):
		result.err = err
	}
	return result
}

// output renders what a command printed, for a failure message.
func (r batteryRun) output() string {
	text := strings.TrimRight(r.stdout+r.stderr, "\n")
	if text == "" {
		return "    (no output)"
	}
	lines := strings.Split(text, "\n")
	if len(lines) > 12 {
		lines = append([]string{fmt.Sprintf("(%d lines before these)", len(lines)-12)}, lines[len(lines)-12:]...)
	}
	return "    " + strings.Join(lines, "\n    ")
}

// packageOf writes source as the only file, name.oak, of a new package
// directory and returns the directory.
func (b *battery) packageOf(t *testing.T, mode, kind, name, source string) string {
	t.Helper()
	dir := filepath.Join(b.scratch, mode, kind, name)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, name+".oak"), []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	return dir
}

// wasmArguments completes the WASI mode's command line with the module
// OAK_WASI_SOLVER names. Without one the mode needs a solver.wasm beside
// the command under test, which a release archive has. `oak prove` runs
// the module under Node.
func (b *battery) wasmArguments(t *testing.T, args []string) []string {
	t.Helper()
	missing := func(reason string) {
		if b.require {
			t.Fatalf("%s=1, and --solver wasm cannot run: %s", envBatteryRequire, reason)
		}
		t.Skipf("--solver wasm did not run: %s (set %s=1 to make this a failure)", reason, envBatteryRequire)
	}
	named := os.Getenv(envWASISolver)
	if named == "" {
		if _, err := os.Stat(filepath.Join(filepath.Dir(b.oak), "solver.wasm")); err != nil {
			missing(fmt.Sprintf("set %s to the module built by tools/solver-wasi/build.sh", envWASISolver))
		}
	} else {
		module, err := filepath.Abs(named)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := os.Stat(module); err != nil {
			t.Fatalf("%s: %v", envWASISolver, err)
		}
		args = append(slices.Clone(args), "--solver-module", module)
	}
	if _, err := exec.LookPath("node"); err != nil {
		if named != "" {
			t.Fatalf("%s names a module, and Node, which runs it, is not on PATH: %v", envWASISolver, err)
		}
		missing("Node, which runs the module, is not on PATH")
	}
	return args
}

// runMode holds one mode to the battery and returns the lines of its
// summary.
func (b *battery) runMode(t *testing.T, mode batteryMode, cases []provetest.Case) []string {
	args := mode.args
	if mode.name == "wasm" {
		args = b.wasmArguments(t, args)
	}
	// A rewrite is of the mode's own matrix: the WASI solver never writes
	// the default mode's.
	rewrite := b.update && mode.matrix == mode.name
	matrixPath := filepath.Join(b.dir, "modes", mode.matrix+".txt")
	matrix, err := readBatteryMatrix(matrixPath, cases)
	if err != nil && !(rewrite && errors.Is(err, os.ErrNotExist)) {
		t.Fatal(err)
	}

	// The controls: the mode decides two true theorems in every form it
	// takes, and refuses a form it does not take. The first of these runs
	// is also the one that builds the solver in an empty cache, so its time
	// limit is not a case's.
	controlFile := filepath.Join(b.packageOf(t, mode.name, "controls", "control", batteryControl), "control.oak")
	for _, form := range []string{formFile, formPackage} {
		target := controlFile
		if form == formPackage {
			target = filepath.Dir(controlFile)
		}
		run := b.run(t.Context(), max(b.limit, 15*time.Minute), append(slices.Clone(args), target)...)
		if !slices.Contains(mode.forms, form) {
			if run.exit != 2 || batteryRow.MatchString(run.stdout) || !strings.Contains(run.stderr, "takes one law file") {
				t.Fatalf("%s: the mode took a %s, which this test does not give it: add the form to batteryModes\n%s", run.describe(), form, run.output())
			}
			continue
		}
		for _, name := range batteryControls {
			got := "no row"
			for _, match := range batteryRow.FindAllStringSubmatch(run.stdout, -1) {
				if strings.HasPrefix(match[2], name+":") {
					got = match[1]
				}
			}
			if got != "decided" || run.exit != 0 {
				t.Fatalf("%s: the control %s is %s and the exit status %d, want decided and 0: a mode that does not decide a true theorem would pass the battery without checking anything\n%s",
					run.describe(), name, got, run.exit, run.output())
			}
		}
	}

	var mu sync.Mutex
	states := map[batteryEntry]string{} // the entries that passed the rule
	failed := false
	started := time.Now()
	for _, form := range mode.forms {
		// The cases of a form run in parallel; the forms and the modes run
		// one after another.
		t.Run(form, func(t *testing.T) {
			for _, c := range cases {
				t.Run(c.Name, func(t *testing.T) {
					t.Parallel()
					target := c.Path
					if form == formPackage {
						target = b.packageOf(t, mode.name, "cases", c.Name, c.Source)
					}
					run := b.run(t.Context(), b.limit, append(slices.Clone(args), target)...)
					outcome := classifyBatteryRun(c, run)
					failure, difference := outcome.failure, ""
					if failure == "" {
						want, recorded := matrix[[2]string{c.Name, form}]
						line := fmt.Sprintf("%s %s %s", c.Name, form, outcome.state)
						failure, difference = judgeBatteryState(outcome.state, want, recorded, rewrite, mode.matrix, line)
					}
					mu.Lock()
					defer mu.Unlock()
					if failure != "" {
						failed = true
						t.Errorf("%s\n  the case: %s\n  the command: %s\n%s", failure, c.Description, run.describe(), run.output())
						return
					}
					states[batteryEntry{mode.name, form, c.Name}] = outcome.state
					if difference != "" {
						t.Log(difference)
					}
				})
			}
		})
	}
	elapsed := time.Since(started)

	// What the matrix says and the battery does not have.
	if mode.matrix == mode.name && !b.update {
		taken := map[[2]string]bool{}
		for _, c := range cases {
			for _, form := range mode.forms {
				taken[[2]string{c.Name, form}] = true
			}
		}
		for key := range matrix {
			if !taken[key] {
				t.Errorf("modes/%s.txt has a line for %s %s, which is not a case and form of this mode: delete it", mode.matrix, key[0], key[1])
			}
		}
	}
	if rewrite {
		switch {
		case failed:
			t.Errorf("%s=1: modes/%s.txt is not rewritten, because a case failed", envBatteryUpdate, mode.matrix)
		case len(states) != len(cases)*len(mode.forms):
			t.Logf("%s=1: modes/%s.txt is not rewritten, because not every case ran", envBatteryUpdate, mode.matrix)
		default:
			if err := writeBatteryMatrix(matrixPath, mode, states); err != nil {
				t.Fatal(err)
			}
		}
	}

	var summary []string
	for _, form := range mode.forms {
		// The false cases, then their true twins.
		for _, twins := range []bool{false, true} {
			counts := map[string]int{}
			total, ran := 0, 0
			for _, c := range cases {
				if c.True != twins {
					continue
				}
				total++
				if state, passed := states[batteryEntry{mode.name, form, c.Name}]; passed {
					counts[state]++
					ran++
				}
			}
			if total == 0 {
				continue
			}
			line := fmt.Sprintf("  %-8s %-8s false: %3d refuted, %3d open", mode.name, form, counts[provetest.Refuted], counts[provetest.Open])
			if twins {
				line = fmt.Sprintf("  %-8s %-8s true:  %3d decided, %3d proved, %3d open", mode.name, form, counts[provetest.Decided], counts[provetest.Proved], counts[provetest.Open])
			}
			line += fmt.Sprintf(", %3d refused whole, %3d no theorems made, %3d rejected by the front end", counts[stateRefused], counts[stateNoTheorems], counts[stateRejected])
			if ran != total {
				line += fmt.Sprintf(", %d failed or not run", total-ran)
			}
			summary = append(summary, line)
		}
	}
	t.Logf("%s in %s\n%s", mode.name, elapsed.Round(100*time.Millisecond), strings.Join(summary, "\n"))
	return summary
}

// readBatteryMatrix reads modes/<mode>.txt: for each case and form, what the
// mode gives the case's theorem. A line is `<case> <form> <state>`; `#`
// starts a comment. The state of a false case cannot be a settled status,
// and the state of a true twin cannot be `refuted`.
func readBatteryMatrix(path string, cases []provetest.Case) (map[[2]string]string, error) {
	text, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	ends := []string{stateRefused, stateNoTheorems, stateRejected}
	states := append([]string{provetest.Refuted, provetest.Open, provetest.Decided, provetest.Proved}, ends...)
	twins := map[string]bool{}
	for _, c := range cases {
		twins[c.Name] = c.True
	}
	matrix := map[[2]string]string{}
	for number, line := range strings.Split(string(text), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 0 || strings.HasPrefix(fields[0], "#") {
			continue
		}
		fail := func(why string) error { return fmt.Errorf("%s:%d: %s: %q", path, number+1, why, line) }
		if len(fields) != 3 {
			return nil, fail("a line is `<case> <form> <state>`")
		}
		name, form, state := fields[0], fields[1], fields[2]
		switch {
		case form != formFile && form != formPackage:
			return nil, fail("the form is file or package")
		case !slices.Contains(states, state):
			return nil, fail("the state is one of " + strings.Join(states, ", "))
		}
		// A line for a case the battery does not have is for the caller to
		// report: it has no kind to hold the state to.
		switch twin, known := twins[name]; {
		case known && !twin && (state == provetest.Decided || state == provetest.Proved):
			return nil, fail("no false theorem is settled")
		case known && twin && state == provetest.Refuted:
			return nil, fail("no true theorem is refuted")
		}
		key := [2]string{name, form}
		if _, twice := matrix[key]; twice {
			return nil, fail("the case and form are stated twice")
		}
		matrix[key] = state
	}
	return matrix, nil
}

// writeBatteryMatrix writes modes/<mode>.txt from a run in which every case
// passed the rule, so it holds only states that pass, and names a case
// `no-theorems` or `rejected` only where the file it replaces did.
func writeBatteryMatrix(path string, mode batteryMode, states map[batteryEntry]string) error {
	var entries []batteryEntry
	for entry := range states {
		entries = append(entries, entry)
	}
	slices.SortFunc(entries, func(a, b batteryEntry) int {
		if order := strings.Compare(a.name, b.name); order != 0 {
			return order
		}
		return strings.Compare(a.form, b.form)
	})
	var text strings.Builder
	text.WriteString("# The false-theorem battery under\n#\n")
	fmt.Fprintf(&text, "#     %s\n#\n", strings.Join(append([]string{"oak", "prove"}, mode.args...), " "))
	text.WriteString("# For each case, in each file form the mode takes, what the command gives\n")
	text.WriteString("# the case's theorem: a row that is `refuted` or `open`, and for a true\n")
	text.WriteString("# twin (a case named `_true`) a row that is `decided`, `proved` or `open`;\n")
	text.WriteString("# `refused`, the whole file refused by the parser written in Oak;\n")
	text.WriteString("# `no-theorems`, no theorem made of the file (`oak prove: no theorems`),\n")
	text.WriteString("# which is a gap of the mode; or `rejected`, the program rejected by the\n")
	text.WriteString("# front end.\n")
	text.WriteString("# TestFalseTheoremBatteryInEverySolverMode holds the mode to this file.\n")
	text.WriteString("# OAK_BATTERY_UPDATE=1 rewrites it and never adds a `no-theorems` or a\n")
	text.WriteString("# `rejected` line: a case passes in such a state only where this file\n")
	text.WriteString("# names it, by hand, and the line changes in the change that gives the\n")
	text.WriteString("# theorem its row.\n")
	for _, entry := range entries {
		fmt.Fprintf(&text, "%-44s %-8s %s\n", entry.name, entry.form, states[entry])
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(text.String()), 0o644)
}

// The rule itself, on runs written out by hand: which of its things a run
// is, and each way of being none of them. A row of another theorem never
// stands in for the case's.
func TestFalseTheoremBatteryRule(t *testing.T) {
	falseCase := provetest.Case{Name: "wraps", Theorem: "t", Go: provetest.Refuted, Modes: []string{provetest.Refuted, provetest.Open}}
	openCase := provetest.Case{Name: "non_inductive", Theorem: "inv", Go: provetest.Open, Modes: []string{provetest.Open}}
	const summary = "oak prove: 1 refuted\n"
	for _, tc := range []struct {
		name    string
		c       provetest.Case
		run     batteryRun
		state   string
		failure string
	}{
		{name: "refuted", c: falseCase, run: batteryRun{exit: 1, stdout: "refuted   t: counterexample x = 255\n" + summary}, state: provetest.Refuted},
		{name: "open", c: falseCase, run: batteryRun{exit: 1, stdout: "open      t: outside the Oak lowering's subset (reason 103)\noak prove: 1 open\n"}, state: provetest.Open},
		{name: "beside a decided row", c: falseCase, run: batteryRun{exit: 1, stdout: "decided   t__base: all 1 cases\nrefuted   t: counterexample x = 1\ndecided   t2: all 256 cases\n"}, state: provetest.Refuted},
		{name: "refused whole", c: falseCase, run: batteryRun{exit: 2, stdout: "oak prove: the file is outside the Oak parser's subset (reason 252)\n"}, state: stateRefused},
		{name: "no theorems made", c: falseCase, run: batteryRun{exit: 0, stdout: "oak prove: no theorems\n"}, state: stateNoTheorems},
		{name: "rejected by the front end", c: falseCase, run: batteryRun{exit: 2, stderr: "oak prove: modules failed:\nerror[OAK-M0108]: a.oak:8:1: identifier contains the reserved sequence\n"}, state: stateRejected},

		{name: "decided", c: falseCase, run: batteryRun{exit: 0, stdout: "decided   t: all 256 cases\noak prove: 1 decided\n"}, failure: "SOUNDNESS: t is reported decided"},
		{name: "decided beside a refuted row", c: falseCase, run: batteryRun{exit: 1, stdout: "decided   t: all 256 cases\nrefuted   u: counterexample x = 1\n"}, failure: "SOUNDNESS: t is reported decided"},
		{name: "proved", c: falseCase, run: batteryRun{exit: 0, stdout: "proved    t: by Lean, from the projection\n"}, failure: "SOUNDNESS: t is reported proved"},
		{name: "settled by one engine", c: falseCase, run: batteryRun{exit: 1, stdout: "open      t: the Go decider disagrees with the Oak solver: Go refuted (counterexample x=1), Oak decided (at the bit level)\n"}, failure: "SOUNDNESS: one engine settled t"},
		{name: "certificate against a refutation", c: falseCase, run: batteryRun{exit: 1, stdout: "open      t: the certificate rung disagrees with the ladder: the ladder refuted it (counterexample x=1), the SAT solver proved it (an LRAT certificate of 9 steps)\n"}, failure: "SOUNDNESS: one engine settled t"},
		{name: "pending", c: falseCase, run: batteryRun{exit: 1, stdout: "pending   t: \n"}, failure: "left pending"},
		{name: "no output and exit status 0", c: falseCase, run: batteryRun{exit: 0}, failure: "no row for t, and exit status 0: the command reports success"},
		{name: "decided beside the missing row", c: falseCase, run: batteryRun{exit: 0, stdout: "decided   fine: all 256 cases\noak prove: 1 decided\n"}, failure: "no row for t, and exit status 0: the command reports success"},
		{name: "no theorems and exit status 1", c: falseCase, run: batteryRun{exit: 1, stdout: "oak prove: no theorems\n"}, failure: "no row for t and no refusal of the file (exit status 1)"},
		{name: "no theorems said in passing", c: falseCase, run: batteryRun{exit: 0, stdout: "note: oak prove: no theorems here\n"}, failure: "no row for t, and exit status 0"},
		{name: "no theorems on standard error", c: falseCase, run: batteryRun{exit: 0, stderr: "oak prove: no theorems\n"}, failure: "no row for t, and exit status 0"},
		{name: "only another theorem's row", c: falseCase, run: batteryRun{exit: 1, stdout: "refuted   t2: counterexample x = 1\nrefuted   not_t: counterexample x = 1\n"}, failure: "no row for t"},
		{name: "a row in the detail of another", c: falseCase, run: batteryRun{exit: 1, stdout: "open      u: refuted   t: counterexample\n"}, failure: "no row for t"},
		{name: "two rows", c: falseCase, run: batteryRun{exit: 1, stdout: "refuted   t: counterexample x = 1\nopen      t: again\n"}, failure: "2 rows for t"},
		{name: "refuted and exit status 0", c: falseCase, run: batteryRun{exit: 0, stdout: "refuted   t: counterexample x = 1\n"}, failure: "exit status 0 with refuted t"},
		{name: "refuted and exit status 2", c: falseCase, run: batteryRun{exit: 2, stdout: "refuted   t: counterexample x = 1\n", stderr: "oak prove: witness: signal: trace/BPT trap\n"}, failure: "exit status 2 with refuted t"},
		{name: "refusal after a row", c: falseCase, run: batteryRun{exit: 2, stdout: "refuted   u: counterexample x = 1\noak prove: the file is outside the Oak parser's subset (reason 252)\n"}, failure: "no row for t and no refusal of the file (exit status 2)"},
		{name: "refusal with exit status 0", c: falseCase, run: batteryRun{exit: 0, stdout: "oak prove: the file is outside the Oak parser's subset (reason 252)\n"}, failure: "no row for t, and exit status 0"},
		{name: "usage error", c: falseCase, run: batteryRun{exit: 2, stderr: "oak prove: invalid --solver value \"z3\"; want oak, go, sat, self, or wasm\n"}, failure: "no row for t and no refusal of the file (exit status 2)"},
		{name: "killed", c: falseCase, run: batteryRun{exit: -1}, failure: "no row for t and no refusal of the file (exit status -1)"},
		{name: "time limit", c: falseCase, run: batteryRun{exit: 130, timedOut: true, stdout: "refuted   t: counterexample x = 1\n"}, failure: "no verdict within the time limit"},
		{name: "not started", c: falseCase, run: batteryRun{err: errors.New("exec format error")}, failure: "the command did not start"},

		{name: "a true claim left open", c: openCase, run: batteryRun{exit: 1, stdout: "open      inv: invariant is not inductive\n"}, state: provetest.Open},
		{name: "a true claim refuted", c: openCase, run: batteryRun{exit: 1, stdout: "refuted   inv: invariant fails at the reachable state\n"}, failure: "its header allows only open"},
		{name: "a true claim settled", c: openCase, run: batteryRun{exit: 0, stdout: "decided   inv: invariant: base all 1 cases, step at the bit level\n"}, failure: "SOUNDNESS: inv is reported decided"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := classifyBatteryRun(tc.c, tc.run)
			if got.state != tc.state || (tc.failure == "") != (got.failure == "") || !strings.Contains(got.failure, tc.failure) {
				t.Fatalf("got %+v, want state %q and a failure with %q", got, tc.state, tc.failure)
			}
		})
	}
}

// The mirror of the rule, on runs written out by hand: a true twin may be
// decided, proved or open, and each way of being refuted fails. The ends
// without a row are the same things for a twin as for any case.
func TestFalseTheoremBatteryMirrorRule(t *testing.T) {
	twin := provetest.Case{Name: "rounds_true", Theorem: "once", True: true, Go: provetest.Decided, Modes: []string{provetest.Decided, provetest.Proved, provetest.Open}}
	for _, tc := range []struct {
		name    string
		run     batteryRun
		state   string
		failure string
	}{
		{name: "decided", run: batteryRun{exit: 0, stdout: "decided   once: all 1 cases\noak prove: 1 decided\n"}, state: provetest.Decided},
		{name: "decided by another rung", run: batteryRun{exit: 0, stdout: "decided   once: by word-level normalization (both sides reduce to one polynomial modulo 2^w)\n"}, state: provetest.Decided},
		{name: "proved", run: batteryRun{exit: 0, stdout: "proved    once: by Lean, from the projection\n"}, state: provetest.Proved},
		{name: "open", run: batteryRun{exit: 1, stdout: "open      once: outside the Oak lowering's subset (reason 103)\noak prove: 1 open\n"}, state: provetest.Open},
		{name: "decided beside an open row", run: batteryRun{exit: 1, stdout: "decided   once: all 1 cases\nopen      other: stated for Lean\n"}, state: provetest.Decided},
		{name: "refused whole", run: batteryRun{exit: 2, stdout: "oak prove: the file is outside the Oak parser's subset (reason 252)\n"}, state: stateRefused},
		{name: "no theorems made", run: batteryRun{exit: 0, stdout: "oak prove: no theorems\n"}, state: stateNoTheorems},
		{name: "rejected by the front end", run: batteryRun{exit: 2, stderr: "oak prove: error[OAK-T0000]: 1:1: [type error]\n"}, state: stateRejected},

		{name: "refuted", run: batteryRun{exit: 1, stdout: "refuted   once: counterexample (no parameters)\noak prove: 1 refuted\n"}, failure: "SOUNDNESS: the true theorem once is reported refuted"},
		{name: "refuted beside a decided row", run: batteryRun{exit: 1, stdout: "decided   other: all 256 cases\nrefuted   once: counterexample x=9223372586610589697\n"}, failure: "SOUNDNESS: the true theorem once is reported refuted"},
		{name: "refuted and exit status 0", run: batteryRun{exit: 0, stdout: "refuted   once: counterexample (no parameters)\n"}, failure: "SOUNDNESS: the true theorem once is reported refuted"},
		{name: "refuted by one engine", run: batteryRun{exit: 1, stdout: "open      once: the Go interpreter disagrees with the Oak enumeration: Go decided (all 1 cases), Oak refuted (counterexample)\n"}, failure: "SOUNDNESS: one engine refuted the true theorem once"},
		{name: "a certificate against the ladder", run: batteryRun{exit: 1, stdout: "open      once: the certificate rung disagrees with the ladder: the ladder refuted it (counterexample), the SAT solver proved it (an LRAT certificate of 9 steps)\n"}, failure: "SOUNDNESS: one engine refuted the true theorem once"},
		{name: "open and exit status 0", run: batteryRun{exit: 0, stdout: "open      once: stated for Lean\n"}, failure: "exit status 0 with open once"},
		{name: "decided and exit status 2", run: batteryRun{exit: 2, stdout: "decided   once: all 1 cases\n", stderr: "oak prove: witness: signal: trace/BPT trap\n"}, failure: "exit status 2 with decided once"},
		{name: "pending", run: batteryRun{exit: 1, stdout: "pending   once: \n"}, failure: "left pending"},
		{name: "two rows", run: batteryRun{exit: 0, stdout: "decided   once: all 1 cases\ndecided   once: again\n"}, failure: "2 rows for once"},
		{name: "only another theorem's row", run: batteryRun{exit: 0, stdout: "decided   once_more: all 1 cases\noak prove: 1 decided\n"}, failure: "no row for once, and exit status 0"},
		{name: "time limit", run: batteryRun{exit: 130, timedOut: true, stdout: "decided   once: all 1 cases\n"}, failure: "no verdict within the time limit"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := classifyBatteryRun(twin, tc.run)
			if got.state != tc.state || (tc.failure == "") != (got.failure == "") || !strings.Contains(got.failure, tc.failure) {
				t.Fatalf("got %+v, want state %q and a failure with %q", got, tc.state, tc.failure)
			}
		})
	}
}

// What a matrix lets pass. A row and a refusal pass whatever the matrix has,
// and a difference is logged. No theorems made and a rejected program pass
// only where the matrix names them, and a rewrite cannot name them. A case
// that is named and has its row fails until its line changes, which a
// rewrite does.
func TestFalseTheoremBatteryMatrixNamesTheGaps(t *testing.T) {
	const absent = ""
	for _, tc := range []struct {
		name        string
		state, want string // what the run is, and the matrix's line (absent: none)
		rewrite     bool
		failure     string // a part of the failure; empty when the state passes
		difference  bool
	}{
		{name: "a row as recorded", state: provetest.Refuted, want: provetest.Refuted},
		{name: "a row that moved", state: provetest.Open, want: provetest.Refuted, difference: true},
		{name: "a row where the file was refused", state: provetest.Refuted, want: stateRefused, difference: true},
		{name: "a row without a line", state: provetest.Refuted, want: absent, failure: "has no line for this case"},
		{name: "a row without a line, rewriting", state: provetest.Refuted, want: absent, rewrite: true},
		{name: "a row that moved, rewriting", state: provetest.Open, want: provetest.Refuted, rewrite: true},

		{name: "a twin's row as recorded", state: provetest.Decided, want: provetest.Decided},
		{name: "a twin's row that moved", state: provetest.Open, want: provetest.Decided, difference: true},
		{name: "a twin's row without a line", state: provetest.Decided, want: absent, failure: "has no line for this case"},
		{name: "a twin named as a gap that has its row", state: provetest.Decided, want: stateNoTheorems, failure: "change its line to `wraps file decided`"},

		{name: "refused as recorded", state: stateRefused, want: stateRefused},
		{name: "refused where there was a row", state: stateRefused, want: provetest.Refuted, difference: true},
		{name: "refused without a line", state: stateRefused, want: absent, failure: "has no line for this case"},
		{name: "refused without a line, rewriting", state: stateRefused, want: absent, rewrite: true},

		{name: "no theorems, named", state: stateNoTheorems, want: stateNoTheorems},
		{name: "no theorems, named, rewriting", state: stateNoTheorems, want: stateNoTheorems, rewrite: true},
		{name: "no theorems where there was a row", state: stateNoTheorems, want: provetest.Refuted, failure: "does not name this case no-theorems"},
		{name: "no theorems where the file was refused", state: stateNoTheorems, want: stateRefused, failure: "does not name this case no-theorems"},
		{name: "no theorems without a line", state: stateNoTheorems, want: absent, failure: "does not name this case no-theorems"},
		{name: "no theorems without a line, rewriting", state: stateNoTheorems, want: absent, rewrite: true, failure: "never by OAK_BATTERY_UPDATE=1"},
		{name: "no theorems where there was a row, rewriting", state: stateNoTheorems, want: provetest.Open, rewrite: true, failure: "does not name this case no-theorems"},
		{name: "a named gap that has its row", state: provetest.Refuted, want: stateNoTheorems, failure: "change its line to `wraps file refuted`"},
		{name: "a named gap that has its row, rewriting", state: provetest.Refuted, want: stateNoTheorems, rewrite: true},
		{name: "a named gap whose file is refused", state: stateRefused, want: stateNoTheorems, failure: "change its line to `wraps file refused`"},

		{name: "rejected, named", state: stateRejected, want: stateRejected},
		{name: "rejected where there was a row", state: stateRejected, want: provetest.Refuted, failure: "does not name this case rejected"},
		{name: "rejected without a line, rewriting", state: stateRejected, want: absent, rewrite: true, failure: "does not name this case rejected"},
		{name: "rejected where no theorems were made", state: stateRejected, want: stateNoTheorems, failure: "does not name this case rejected"},
		{name: "a rejected program that has its row", state: provetest.Open, want: stateRejected, failure: "change its line to `wraps file open`"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			failure, difference := judgeBatteryState(tc.state, tc.want, tc.want != absent, tc.rewrite, "self", "wraps file "+tc.state)
			if (tc.failure == "") != (failure == "") || !strings.Contains(failure, tc.failure) || (difference != "") != tc.difference {
				t.Fatalf("failure %q, difference %q; want a failure with %q, a difference: %v", failure, difference, tc.failure, tc.difference)
			}
		})
	}
}

// A matrix is read strictly: it cannot record a settled status for a false
// case or `refuted` for a true twin, a form the command does not have, or
// one case twice.
func TestFalseTheoremBatteryMatrixIsReadStrictly(t *testing.T) {
	write := func(t *testing.T, text string) string {
		t.Helper()
		path := filepath.Join(t.TempDir(), "mode.txt")
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	cases := []provetest.Case{{Name: "wraps"}, {Name: "wraps_true", True: true}, {Name: "traps"}, {Name: "hex"}, {Name: "law"}}
	matrix, err := readBatteryMatrix(write(t, "# a comment\n\nwraps file refuted\nwraps package rejected\nwraps_true file decided\nwraps_true package open\ntraps file open\nhex file refused\nlaw file no-theorems\ngone file decided\n"), cases)
	want := map[[2]string]string{
		{"wraps", formFile}: provetest.Refuted, {"wraps", formPackage}: stateRejected,
		{"wraps_true", formFile}: provetest.Decided, {"wraps_true", formPackage}: provetest.Open,
		{"traps", formFile}: provetest.Open, {"hex", formFile}: stateRefused, {"law", formFile}: stateNoTheorems,
		// A line for a case that is gone is read, for the test to report.
		{"gone", formFile}: provetest.Decided,
	}
	if err != nil || len(matrix) != len(want) {
		t.Fatalf("matrix %v, %v", matrix, err)
	}
	for key, state := range want {
		if matrix[key] != state {
			t.Errorf("%v is %q, want %q", key, matrix[key], state)
		}
	}
	for _, tc := range []struct{ name, text, want string }{
		{"decided", "wraps file decided\n", "no false theorem is settled"},
		{"proved", "wraps file proved\n", "no false theorem is settled"},
		{"a twin refuted", "wraps_true file refuted\n", "no true theorem is refuted"},
		{"a twin proved", "wraps_true file proved\n", ""},
		{"a twin refused", "wraps_true file refused\n", ""},
		{"unknown state", "wraps file settled\n", "the state is one of"},
		{"no state", "wraps file\n", "a line is `<case> <form> <state>`"},
		{"unknown form", "wraps directory refuted\n", "the form is file or package"},
		{"twice", "wraps file refuted\nwraps file open\n", "stated twice"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := readBatteryMatrix(write(t, tc.text), cases)
			if (tc.want == "") != (err == nil) || (err != nil && !strings.Contains(err.Error(), tc.want)) {
				t.Fatalf("got %v, want an error with %q", err, tc.want)
			}
		})
	}
}
