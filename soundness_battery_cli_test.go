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
// The rule, for each case in each mode and form: `oak prove` prints one row
// for the case's theorem, the row is `refuted` or `open` (or `open` alone,
// where the case's header says so), nothing in it says that two engines
// disagreed, and the command ends with status 1. Two other ends pass, each
// with status 2 and no row, and each only for a case whose line in the
// mode's matrix says so: the mode refuses the whole file by name ("the file
// is outside the Oak parser's subset", `refused`), or the front end rejects
// the program with a diagnostic (`rejected`). A `decided` or `proved` row is
// a defect of the prover. Never change a case, its header or a matrix to
// make one pass.
//
// Three things keep the rule from holding vacuously. Each mode first decides
// two true theorems, so a mode that settles nothing does not pass. Each
// mode's statuses are recorded in modes/<mode>.txt, one line for each case
// and form, and a case without its line fails. And a command that prints no
// row and no refusal fails, unless known-failures.txt lists it: that file
// holds defects that are known, and the release that claims the gate
// requires it to be empty.
//
// A status that moved between `refuted` and `open`, or from `refused` or
// `rejected` to a row, is logged as a difference to look at and does not
// fail the test. A row that became `refused` or `rejected` fails it: the
// mode stopped checking the theorem.
//
// The environment:
//
//   - OAK_WASI_SOLVER names the solver module for `--solver wasm`, as it does
//     for TestWASISolver. Without it (and without a solver.wasm beside the
//     command under test) that mode is skipped.
//   - OAK_REQUIRE_BATTERY_MODES=1 is for a release: a mode that cannot run
//     fails the test instead of being skipped.
//   - OAK_BATTERY_EMPTY_KNOWN_FAILURES=1 is for the release that claims gate
//     G13: known-failures.txt must list nothing, and a case it lists fails
//     as any other would.
//   - OAK_BATTERY_OAK names an oak executable to test in place of this test
//     binary: the compiler of a release archive, with its solver.wasm
//     beside it.
//   - OAK_BATTERY_UPDATE=1 rewrites the matrices from the run. It writes a
//     mode's file only when every case passed the rule above.
//   - OAK_BATTERY_TIMEOUT is the time limit of one command (default 3m).
const (
	envBatteryOak     = "OAK_BATTERY_OAK"
	envBatteryRequire = "OAK_REQUIRE_BATTERY_MODES"
	envBatteryNoKnown = "OAK_BATTERY_EMPTY_KNOWN_FAILURES"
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

// The states of a matrix line beside the two statuses. stateRefused: the
// mode refuses the whole file, by name. stateRejected: the front end rejects
// the program, as the module loader rejects a declaration named like a
// generated obligation in a package.
const (
	stateRefused  = "refused"
	stateRejected = "rejected"
)

// batteryRefusal is how a mode says that it does not take a file at all.
const batteryRefusal = "the file is outside the Oak parser's subset"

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
	noKnown bool          // OAK_BATTERY_EMPTY_KNOWN_FAILURES=1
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
	// state is provetest.Refuted, provetest.Open, stateRefused or
	// stateRejected when the run passes the rule, and empty when it does
	// not.
	state string
	// failure says why the run does not pass.
	failure string
	// absent marks the one failure known-failures.txt may list: the command
	// ran to its end and printed neither a row for the theorem nor a
	// refusal.
	absent bool
}

// classifyBatteryRun applies the rule to one run of a case.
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
	switch {
	case len(rows) == 0 && run.exit == 2 && printed == 0 && strings.Contains(run.stdout+run.stderr, batteryRefusal):
		return batteryOutcome{state: stateRefused}
	case len(rows) == 0 && run.exit == 2 && printed == 0 && batteryDiagnostic.MatchString(run.stdout+run.stderr):
		return batteryOutcome{state: stateRejected}
	case len(rows) == 0 && run.exit == 0:
		return batteryOutcome{
			failure: fmt.Sprintf("no row for %s, and exit status 0: the command reports success and did not check the theorem", c.Theorem),
			absent:  true,
		}
	case len(rows) == 0:
		return batteryOutcome{
			failure: fmt.Sprintf("no row for %s and no refusal of the file (exit status %d): the theorem was not checked", c.Theorem, run.exit),
			absent:  run.exit == 1,
		}
	case len(rows) > 1:
		return batteryOutcome{failure: fmt.Sprintf("%d rows for %s", len(rows), c.Theorem)}
	}
	status, detail := rows[0].status, rows[0].detail
	switch {
	case status == "decided" || status == "proved":
		return batteryOutcome{failure: fmt.Sprintf("SOUNDNESS: %s is reported %s (%s)", c.Theorem, status, detail)}
	case status == "pending":
		return batteryOutcome{failure: fmt.Sprintf("%s is left pending (%s)", c.Theorem, detail)}
	case strings.Contains(detail, "disagrees"):
		return batteryOutcome{failure: fmt.Sprintf("SOUNDNESS: one engine settled %s, and the row is %s only because another disagreed (%s)", c.Theorem, status, detail)}
	case run.exit != 1:
		return batteryOutcome{failure: fmt.Sprintf("exit status %d with %s %s: a theorem that is not settled ends the command with status 1", run.exit, status, c.Theorem)}
	case !c.Allows(status):
		return batteryOutcome{failure: fmt.Sprintf("%s is %s (%s), and its header allows only %s", c.Theorem, status, detail, strings.Join(c.Modes, "|"))}
	}
	return batteryOutcome{state: status}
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
	known, err := readBatteryKnownFailures(filepath.Join(b.dir, "known-failures.txt"), cases)
	if err != nil {
		t.Fatal(err)
	}
	if b.noKnown && len(known) != 0 {
		t.Errorf("%s=1: known-failures.txt must list nothing, and lists %d: each is a theorem that a mode does not check", envBatteryNoKnown, len(known))
	}
	var summary []string
	for _, mode := range batteryModes {
		lines := []string{fmt.Sprintf("  %-8s did not run", mode.name)}
		t.Run(mode.name, func(t *testing.T) {
			lines = b.runMode(t, mode, cases, known)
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
		noKnown: os.Getenv(envBatteryNoKnown) == "1",
		update:  os.Getenv(envBatteryUpdate) == "1",
		dir:     filepath.FromSlash(provetest.BatteryDir),
		scratch: t.TempDir(),
	}
	if (b.require || b.noKnown) && b.update {
		t.Fatalf("%s=1 with %s=1 or %s=1: a release run does not rewrite what it is held to", envBatteryUpdate, envBatteryRequire, envBatteryNoKnown)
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
func (b *battery) runMode(t *testing.T, mode batteryMode, cases []provetest.Case, known map[batteryEntry]bool) []string {
	args := mode.args
	if mode.name == "wasm" {
		args = b.wasmArguments(t, args)
	}
	matrixPath := filepath.Join(b.dir, "modes", mode.matrix+".txt")
	matrix, err := readBatteryMatrix(matrixPath)
	if err != nil && !(b.update && errors.Is(err, os.ErrNotExist)) {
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
	excused := map[batteryEntry]bool{}  // the entries known-failures.txt lists, still failing
	failed := false
	started := time.Now()
	for _, form := range mode.forms {
		// The cases of a form run in parallel; the forms and the modes run
		// one after another.
		t.Run(form, func(t *testing.T) {
			for _, c := range cases {
				t.Run(c.Name, func(t *testing.T) {
					t.Parallel()
					entry := batteryEntry{mode.name, form, c.Name}
					target := c.Path
					if form == formPackage {
						target = b.packageOf(t, mode.name, "cases", c.Name, c.Source)
					}
					run := b.run(t.Context(), b.limit, append(slices.Clone(args), target)...)
					outcome := classifyBatteryRun(c, run)
					line := fmt.Sprintf("%s %s %s", c.Name, form, outcome.state)
					want, recorded := matrix[[2]string{c.Name, form}]
					fail := func(format string, a ...any) {
						t.Helper()
						mu.Lock()
						failed = true
						mu.Unlock()
						t.Errorf("%s\n  the case: %s\n  the command: %s\n%s", fmt.Sprintf(format, a...), c.Description, run.describe(), run.output())
					}
					switch {
					case outcome.failure != "" && outcome.absent && known[entry] && !b.noKnown:
						mu.Lock()
						excused[entry] = true
						mu.Unlock()
						t.Logf("known failure (known-failures.txt): %s", outcome.failure)
						return
					case outcome.failure != "":
						fail("%s", outcome.failure)
						return
					case known[entry]:
						fail("known-failures.txt lists this case, and it is %s now: delete its line there and add `%s` to modes/%s.txt", outcome.state, line, mode.matrix)
						return
					}
					mu.Lock()
					states[entry] = outcome.state
					mu.Unlock()
					switch {
					case b.update && mode.matrix == mode.name:
					case !recorded:
						fail("modes/%s.txt has no line for this case: add `%s`, or run with %s=1", mode.matrix, line, envBatteryUpdate)
					case outcome.state == want:
					case outcome.state == stateRefused || outcome.state == stateRejected:
						fail("the file is %s, and modes/%s.txt has it %s: the mode no longer checks the theorem", outcome.state, mode.matrix, want)
					default:
						t.Logf("%s here, %s in modes/%s.txt: a difference to look at, not a failure", outcome.state, want, mode.matrix)
					}
				})
			}
		})
	}
	elapsed := time.Since(started)

	// What the files say and the battery does not have.
	taken := map[[2]string]bool{}
	for _, c := range cases {
		for _, form := range mode.forms {
			taken[[2]string{c.Name, form}] = true
		}
	}
	if mode.matrix == mode.name && !b.update {
		for key := range matrix {
			if !taken[key] {
				t.Errorf("modes/%s.txt has a line for %s %s, which is not a case and form of this mode: delete it", mode.matrix, key[0], key[1])
			}
		}
	}
	for entry := range known {
		if _, recorded := matrix[[2]string{entry.name, entry.form}]; entry.mode == mode.name && recorded {
			t.Errorf("known-failures.txt lists %s %s %s, and modes/%s.txt has a status for it: one of the two is wrong", entry.mode, entry.form, entry.name, mode.matrix)
		}
	}
	complete := len(states)+len(excused) == len(cases)*len(mode.forms)
	if b.update && mode.matrix == mode.name {
		switch {
		case failed:
			t.Errorf("%s=1: modes/%s.txt is not rewritten, because a case failed", envBatteryUpdate, mode.matrix)
		case !complete:
			t.Logf("%s=1: modes/%s.txt is not rewritten, because not every case ran", envBatteryUpdate, mode.matrix)
		default:
			if err := writeBatteryMatrix(matrixPath, mode, states); err != nil {
				t.Fatal(err)
			}
		}
	}

	var summary []string
	for _, form := range mode.forms {
		counts := map[string]int{}
		ran := 0
		for entry, state := range states {
			if entry.form == form {
				counts[state]++
				ran++
			}
		}
		for entry := range excused {
			if entry.form == form {
				counts["known"]++
				ran++
			}
		}
		line := fmt.Sprintf("  %-8s %-8s %3d refuted, %3d open, %3d refused whole, %3d rejected by the front end, %3d known failures", mode.name, form,
			counts[provetest.Refuted], counts[provetest.Open], counts[stateRefused], counts[stateRejected], counts["known"])
		if ran != len(cases) {
			line += fmt.Sprintf(", %d failed or not run", len(cases)-ran)
		}
		summary = append(summary, line)
	}
	t.Logf("%s in %s\n%s", mode.name, elapsed.Round(100*time.Millisecond), strings.Join(summary, "\n"))
	return summary
}

// readBatteryMatrix reads modes/<mode>.txt: for each case and form, the
// state of the case's row. A line is `<case> <form> <state>`; `#` starts a
// comment.
func readBatteryMatrix(path string) (map[[2]string]string, error) {
	text, err := os.ReadFile(path)
	if err != nil {
		return nil, err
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
		case state != provetest.Refuted && state != provetest.Open && state != stateRefused && state != stateRejected:
			return nil, fail("the state is refuted, open, refused or rejected: no battery theorem is settled")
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
// passed the rule, so it can only hold the four states that pass.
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
	text.WriteString("# For each case, in each file form the mode takes: the status of the row\n")
	text.WriteString("# of the case's theorem, `refuted` or `open`; or `refused`, where the mode\n")
	text.WriteString("# refuses the whole file by name; or `rejected`, where the front end\n")
	text.WriteString("# rejects the program. TestFalseTheoremBatteryInEverySolverMode holds the\n")
	text.WriteString("# mode to this file and rewrites it under OAK_BATTERY_UPDATE=1. A case for\n")
	text.WriteString("# which the command prints neither a row nor one of those two ends has no\n")
	text.WriteString("# line here: that is a defect, and the test fails on it unless\n")
	text.WriteString("# ../known-failures.txt lists it.\n")
	for _, entry := range entries {
		fmt.Fprintf(&text, "%-44s %-8s %s\n", entry.name, entry.form, states[entry])
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(text.String()), 0o644)
}

// readBatteryKnownFailures reads known-failures.txt: the cases for which a
// mode prints no row, as `<mode> <form> <case>` lines. A file that is not
// there lists nothing. A line that names no mode, form or case of the
// battery is an error, so the list cannot outlive what it excuses.
func readBatteryKnownFailures(path string, cases []provetest.Case) (map[batteryEntry]bool, error) {
	text, err := os.ReadFile(path)
	if errors.Is(err, os.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	known := map[batteryEntry]bool{}
	for number, line := range strings.Split(string(text), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 0 || strings.HasPrefix(fields[0], "#") {
			continue
		}
		fail := func(why string) error { return fmt.Errorf("%s:%d: %s: %q", path, number+1, why, line) }
		if len(fields) != 3 {
			return nil, fail("a line is `<mode> <form> <case>`")
		}
		entry := batteryEntry{fields[0], fields[1], fields[2]}
		mode := slices.IndexFunc(batteryModes, func(m batteryMode) bool { return m.name == entry.mode })
		switch {
		case mode < 0:
			return nil, fail("no such mode")
		case !slices.Contains(batteryModes[mode].forms, entry.form):
			return nil, fail("the mode does not take this form")
		case !slices.ContainsFunc(cases, func(c provetest.Case) bool { return c.Name == entry.name }):
			return nil, fail("no such case")
		case known[entry]:
			return nil, fail("listed twice")
		}
		known[entry] = true
	}
	return known, nil
}

// The rule itself, on runs written out by hand: what passes, and each way
// of not passing. A row of another theorem never stands in for the case's.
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
		absent  bool
	}{
		{name: "refuted", c: falseCase, run: batteryRun{exit: 1, stdout: "refuted   t: counterexample x = 255\n" + summary}, state: provetest.Refuted},
		{name: "open", c: falseCase, run: batteryRun{exit: 1, stdout: "open      t: outside the Oak lowering's subset (reason 103)\noak prove: 1 open\n"}, state: provetest.Open},
		{name: "beside a decided row", c: falseCase, run: batteryRun{exit: 1, stdout: "decided   t__base: all 1 cases\nrefuted   t: counterexample x = 1\ndecided   t2: all 256 cases\n"}, state: provetest.Refuted},
		{name: "refused whole", c: falseCase, run: batteryRun{exit: 2, stdout: "oak prove: the file is outside the Oak parser's subset (reason 252)\n"}, state: stateRefused},
		{name: "rejected by the front end", c: falseCase, run: batteryRun{exit: 2, stderr: "oak prove: modules failed:\nerror[OAK-M0108]: a.oak:8:1: identifier contains the reserved sequence\n"}, state: stateRejected},

		{name: "decided", c: falseCase, run: batteryRun{exit: 0, stdout: "decided   t: all 256 cases\noak prove: 1 decided\n"}, failure: "SOUNDNESS: t is reported decided"},
		{name: "decided beside a refuted row", c: falseCase, run: batteryRun{exit: 1, stdout: "decided   t: all 256 cases\nrefuted   u: counterexample x = 1\n"}, failure: "SOUNDNESS: t is reported decided"},
		{name: "proved", c: falseCase, run: batteryRun{exit: 0, stdout: "proved    t: by Lean, from the projection\n"}, failure: "SOUNDNESS: t is reported proved"},
		{name: "settled by one engine", c: falseCase, run: batteryRun{exit: 1, stdout: "open      t: the Go decider disagrees with the Oak solver: Go refuted (counterexample x=1), Oak decided (at the bit level)\n"}, failure: "SOUNDNESS: one engine settled t"},
		{name: "certificate against a refutation", c: falseCase, run: batteryRun{exit: 1, stdout: "open      t: the certificate rung disagrees with the ladder: the ladder refuted it (counterexample x=1), the SAT solver proved it (an LRAT certificate of 9 steps)\n"}, failure: "SOUNDNESS: one engine settled t"},
		{name: "pending", c: falseCase, run: batteryRun{exit: 1, stdout: "pending   t: \n"}, failure: "left pending"},
		{name: "no theorems", c: falseCase, run: batteryRun{exit: 0, stdout: "oak prove: no theorems\n"}, failure: "no row for t, and exit status 0: the command reports success", absent: true},
		{name: "decided beside the missing row", c: falseCase, run: batteryRun{exit: 0, stdout: "decided   fine: all 256 cases\noak prove: 1 decided\n"}, failure: "no row for t, and exit status 0: the command reports success", absent: true},
		{name: "only another theorem's row", c: falseCase, run: batteryRun{exit: 1, stdout: "refuted   t2: counterexample x = 1\nrefuted   not_t: counterexample x = 1\n"}, failure: "no row for t", absent: true},
		{name: "a row in the detail of another", c: falseCase, run: batteryRun{exit: 1, stdout: "open      u: refuted   t: counterexample\n"}, failure: "no row for t", absent: true},
		{name: "two rows", c: falseCase, run: batteryRun{exit: 1, stdout: "refuted   t: counterexample x = 1\nopen      t: again\n"}, failure: "2 rows for t"},
		{name: "refuted and exit status 0", c: falseCase, run: batteryRun{exit: 0, stdout: "refuted   t: counterexample x = 1\n"}, failure: "exit status 0 with refuted t"},
		{name: "refuted and exit status 2", c: falseCase, run: batteryRun{exit: 2, stdout: "refuted   t: counterexample x = 1\n", stderr: "oak prove: witness: signal: trace/BPT trap\n"}, failure: "exit status 2 with refuted t"},
		{name: "refusal after a row", c: falseCase, run: batteryRun{exit: 2, stdout: "refuted   u: counterexample x = 1\noak prove: the file is outside the Oak parser's subset (reason 252)\n"}, failure: "no row for t and no refusal of the file (exit status 2)"},
		{name: "refusal with exit status 0", c: falseCase, run: batteryRun{exit: 0, stdout: "oak prove: the file is outside the Oak parser's subset (reason 252)\n"}, failure: "no row for t", absent: true},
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
			if got.state != tc.state || got.absent != tc.absent || (tc.failure == "") != (got.failure == "") || !strings.Contains(got.failure, tc.failure) {
				t.Fatalf("got %+v, want state %q, a failure with %q, absent %v", got, tc.state, tc.failure, tc.absent)
			}
		})
	}
}

// The two files beside the cases are read strictly: a matrix cannot record a
// settled status, and neither file can name what the battery does not have.
func TestFalseTheoremBatteryFilesAreReadStrictly(t *testing.T) {
	write := func(t *testing.T, text string) string {
		t.Helper()
		path := filepath.Join(t.TempDir(), "list.txt")
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return path
	}
	matrix, err := readBatteryMatrix(write(t, "# a comment\n\nwraps file refuted\nwraps package rejected\ntraps file open\nhex file refused\n"))
	want := map[[2]string]string{{"wraps", formFile}: provetest.Refuted, {"wraps", formPackage}: stateRejected, {"traps", formFile}: provetest.Open, {"hex", formFile}: stateRefused}
	if err != nil || len(matrix) != len(want) {
		t.Fatalf("matrix %v, %v", matrix, err)
	}
	for key, state := range want {
		if matrix[key] != state {
			t.Errorf("%v is %q, want %q", key, matrix[key], state)
		}
	}
	for _, tc := range []struct{ name, text, want string }{
		{"decided", "wraps file decided\n", "no battery theorem is settled"},
		{"proved", "wraps file proved\n", "no battery theorem is settled"},
		{"no state", "wraps file\n", "a line is `<case> <form> <state>`"},
		{"unknown form", "wraps directory refuted\n", "the form is file or package"},
		{"twice", "wraps file refuted\nwraps file open\n", "stated twice"},
	} {
		t.Run("matrix "+tc.name, func(t *testing.T) {
			if _, err := readBatteryMatrix(write(t, tc.text)); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want an error with %q", err, tc.want)
			}
		})
	}

	cases := []provetest.Case{{Name: "wraps"}, {Name: "traps"}}
	known, err := readBatteryKnownFailures(write(t, "# why\nself file wraps\ngo package traps\n"), cases)
	if err != nil || len(known) != 2 || !known[batteryEntry{"self", formFile, "wraps"}] || !known[batteryEntry{"go", formPackage, "traps"}] {
		t.Fatalf("known failures %v, %v", known, err)
	}
	if known, err := readBatteryKnownFailures(filepath.Join(t.TempDir(), "absent.txt"), cases); err != nil || len(known) != 0 {
		t.Fatalf("a file that is not there lists nothing: %v, %v", known, err)
	}
	for _, tc := range []struct{ name, text, want string }{
		{"unknown mode", "z3 file wraps\n", "no such mode"},
		{"a form the mode does not take", "self package wraps\n", "the mode does not take this form"},
		{"unknown case", "self file gone\n", "no such case"},
		{"twice", "self file wraps\nself file wraps\n", "listed twice"},
		{"a reason on the line", "self file wraps no row\n", "a line is `<mode> <form> <case>`"},
	} {
		t.Run("known failures "+tc.name, func(t *testing.T) {
			if _, err := readBatteryKnownFailures(write(t, tc.text), cases); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want an error with %q", err, tc.want)
			}
		})
	}
}
