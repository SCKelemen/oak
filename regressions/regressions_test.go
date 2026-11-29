//go:build unix

// The corpus test drives the `oak` command, a C compiler and the programs
// they build, and tells a trap from an exit status by the signal that ended
// the process, so it runs on Unix hosts: the tier-1 targets are Unix.

package regressions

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
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"
)

// The environment of the corpus test. README.md documents each variable.
const (
	// envOak names an oak executable to test instead of building one.
	envOak = "OAK_REGRESSIONS_OAK"
	// envStrict=1 is the release gate: a ledger entry that passes fails.
	envStrict = "OAK_REGRESSIONS_STRICT"
	// envEmptyLedger=1 requires a ledger with no entries.
	envEmptyLedger = "OAK_REGRESSIONS_EMPTY_LEDGER"
	// envRequireLanes=1 makes a lane that cannot run for want of a tool a
	// failure instead of a skip, so CI never drops a lane silently.
	envRequireLanes = "OAK_REQUIRE_REGRESSION_LANES"
	// envTimeout is the time limit of one case (a Go duration).
	envTimeout = "OAK_REGRESSIONS_TIMEOUT"
	// envKeep names a directory that keeps every case's files.
	envKeep = "OAK_REGRESSIONS_KEEP"
)

const (
	defaultCaseTimeout = 5 * time.Minute
	// programTimeout bounds one run of a built program. Every case
	// finishes in milliseconds; the limit only stops a miscompiled loop.
	programTimeout = 20 * time.Second
	// warmTimeout bounds the one build of the prover's solver.
	warmTimeout = 20 * time.Minute
)

// sanitizerFlags are the review's recipe for the emitted C
// (docs/notes/v1-review-2026-11/verify-redteam.md, "How the runs were
// done"): the driver's own flags (cbuild.go, ccFlags) at -O0 with both
// sanitizers. -fstrict-flex-arrays=3 makes UndefinedBehaviorSanitizer
// check an array that is the last member of a struct, which is how owned
// arrays are emitted; without it the loop-wrap cases (MS-6) run clean.
var sanitizerFlags = []string{
	"-std=c99", "-ffp-contract=off", "-Wno-parentheses-equality", "-w",
	"-g", "-O0", "-fsanitize=address,undefined", "-fstrict-flex-arrays=3",
	"-fno-sanitize-recover=all", "-fno-omit-frame-pointer",
}

// sanitizerEnv detects a use of a dead frame after its function returned
// (the borrow findings) and leaves leak detection off on every host: a
// leak is not undefined behavior, and only some hosts can detect one.
const sanitizerEnv = "ASAN_OPTIONS=detect_stack_use_after_return=1:detect_leaks=0"

var sanitizerReport = regexp.MustCompile(`(?m)^.*(ERROR: \w+Sanitizer|runtime error:|SUMMARY: \w+Sanitizer).*$`)

// sanitizerProbe reads inside an array when run without arguments and past
// it when run with one: the lane exists only where the first run is clean
// and the second is reported.
const sanitizerProbe = `int main(int argc, char **argv) {
  int a[4] = {1, 1, 1, 1};
  volatile int i = argc > 1 ? 6 : 2;
  (void)argv;
  return a[i] - 1;
}
`

// harness is what every case shares: the compiler under test, private
// cache and temporary directories, and the host's tools.
type harness struct {
	oak     string
	root    string
	env     []string
	timeout time.Duration
	mode    Mode

	// noCC and noSanitizer say why a lane cannot run here; empty when it can.
	noCC, noSanitizer string
	clang             string

	warm    sync.Once
	warmErr error

	cpu     atomic.Int64 // CPU time of every command run, in nanoseconds
	mu      sync.Mutex
	results []laneResult
}

type laneResult struct {
	name, lane string
	verdict    Verdict
}

// outcome is what one lane of one case did.
type outcome struct {
	pass bool
	// skip says why the lane could not run on this host.
	skip string
	// got is the observed behavior, in the header's vocabulary.
	got string
	// log is the tool output that explains a failure.
	log string
}

// TestCorpus runs every case of the corpus through the lanes its header
// names and compares each result with the header and the ledger:
//
//   - a lane that is not in the ledger must pass;
//   - a lane that is in the ledger must fail. When it passes instead, the
//     default is to report one line ("now passes; remove from the
//     ledger"), so a fix that lands from another branch does not turn this
//     test red; with OAK_REGRESSIONS_STRICT=1 it fails the test.
//
// The compiler is built once (or named by OAK_REGRESSIONS_OAK); every
// command runs with a private build cache and temporary directory.
func TestCorpus(t *testing.T) {
	cases, err := LoadCases("cases")
	if err != nil {
		t.Fatal(err)
	}
	if len(cases) == 0 {
		t.Fatal("the corpus is empty")
	}
	text, err := os.ReadFile("ledger.txt")
	if err != nil {
		t.Fatal(err)
	}
	ledger, err := ParseLedger(text)
	if err != nil {
		t.Fatal(err)
	}
	for _, err := range ledger.Check(cases) {
		t.Error(err)
	}
	if os.Getenv(envEmptyLedger) == "1" && len(ledger.Entries) != 0 {
		t.Errorf("%s=1: the ledger still lists %d known failures", envEmptyLedger, len(ledger.Entries))
	}

	h := newHarness(t)
	started := time.Now()
	// Cleanup runs after the parallel cases have finished.
	t.Cleanup(func() { h.summarize(t, len(cases), time.Since(started)) })
	for _, c := range cases {
		t.Run(c.Name, func(t *testing.T) {
			t.Parallel()
			h.runCase(t, c, ledger)
		})
	}
}

func newHarness(t *testing.T) *harness {
	t.Helper()
	h := &harness{
		timeout: defaultCaseTimeout,
		mode:    Mode{Strict: os.Getenv(envStrict) == "1", RequireLanes: os.Getenv(envRequireLanes) == "1"},
	}
	if text := os.Getenv(envTimeout); text != "" {
		limit, err := time.ParseDuration(text)
		if err != nil || limit <= 0 {
			t.Fatalf("%s=%q is not a positive duration such as 90s", envTimeout, text)
		}
		h.timeout = limit
	}
	if keep := os.Getenv(envKeep); keep != "" {
		root, err := filepath.Abs(keep)
		if err != nil {
			t.Fatal(err)
		}
		h.root = root
	} else {
		h.root = t.TempDir()
	}
	for _, dir := range []string{"bin", "cache", "tmp", "cases"} {
		if err := os.MkdirAll(filepath.Join(h.root, dir), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	// Nothing a case does may read or write the caller's caches, and no
	// OAK* setting of the caller (an optimization level, a target, a C
	// compiler) may change what "the default build" means.
	for _, entry := range os.Environ() {
		name, _, _ := strings.Cut(entry, "=")
		if strings.HasPrefix(name, "OAK") || name == "TMPDIR" || strings.HasSuffix(name, "SAN_OPTIONS") {
			continue
		}
		h.env = append(h.env, entry)
	}
	h.env = append(h.env,
		"OAKCACHE="+filepath.Join(h.root, "cache"),
		"TMPDIR="+filepath.Join(h.root, "tmp"),
		sanitizerEnv,
	)

	if named := os.Getenv(envOak); named != "" {
		path, err := filepath.Abs(named)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := os.Stat(path); err != nil {
			t.Fatalf("%s (a relative path is read from the package directory): %v", envOak, err)
		}
		h.oak = path
	} else {
		h.oak = filepath.Join(h.root, "bin", "oak")
		started := time.Now()
		build := exec.CommandContext(t.Context(), "go", "build", "-o", h.oak, "github.com/SCKelemen/oak")
		if out, err := build.CombinedOutput(); err != nil {
			t.Fatalf("building the oak command (set %s to test an existing executable): %v\n%s", envOak, err, out)
		}
		t.Logf("built the oak command in %s", time.Since(started).Round(time.Millisecond))
	}

	if _, err := exec.LookPath("cc"); err != nil {
		h.noCC = "no C compiler (cc) on PATH"
	}
	h.clang, h.noSanitizer = h.findSanitizer(t)
	return h
}

// findSanitizer returns a clang whose sanitized programs run and report
// an out-of-bounds read, or the reason there is none.
func (h *harness) findSanitizer(t *testing.T) (clang, missing string) {
	clang, err := exec.LookPath("clang")
	if err != nil {
		return "", "no clang on PATH"
	}
	dir := filepath.Join(h.root, "tmp", "sanitizer-probe")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	source := filepath.Join(dir, "probe.c")
	if err := os.WriteFile(source, []byte(sanitizerProbe), 0o644); err != nil {
		t.Fatal(err)
	}
	binary := filepath.Join(dir, "probe")
	args := append(slices.Clone(sanitizerFlags), "-o", binary, source, "-lm")
	if run := h.command(t.Context(), dir, clang, args...); run.err != nil || run.exit != 0 {
		return "", fmt.Sprintf("%s cannot build with -fsanitize=address,undefined: %s", clang, lastLines(run.output(), 3))
	}
	if run := h.command(t.Context(), dir, binary); run.err != nil || run.exit != 0 || sanitizerReport.MatchString(run.stderr) {
		return "", fmt.Sprintf("a correct program built by %s with the sanitizers does not run clean: %s", clang, lastLines(run.output(), 3))
	}
	if run := h.command(t.Context(), dir, binary, "out-of-bounds"); run.err != nil || !sanitizerReport.MatchString(run.stderr) {
		return "", fmt.Sprintf("the sanitizers of %s do not report an out-of-bounds read", clang)
	}
	return clang, ""
}

// ran is one finished command.
type ran struct {
	exit           int // the exit status; -1 when a signal ended the process
	signal         syscall.Signal
	timedOut       bool
	err            error // the command could not be started
	stdout, stderr string
}

func (r ran) output() string { return r.stdout + r.stderr }

// command runs one program in dir with the harness environment and no
// shell, and adds its CPU time (and its children's) to the total. At the
// time limit it kills the command's whole process group: `oak` starts a C
// compiler, the prover's solver and built programs, and none may outlive
// the case.
func (h *harness) command(ctx context.Context, dir, name string, args ...string) ran {
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir = dir
	cmd.Env = h.env
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
	cmd.WaitDelay = 2 * time.Second // a descendant must not hold the pipes open
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	result := ran{stdout: stdout.String(), stderr: stderr.String()}
	if state := cmd.ProcessState; state != nil {
		h.cpu.Add(int64(state.UserTime() + state.SystemTime()))
		result.exit = state.ExitCode()
		if status, ok := state.Sys().(syscall.WaitStatus); ok && status.Signaled() {
			result.signal = status.Signal()
		}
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

// oakCommand runs the compiler under test.
func (h *harness) oakCommand(ctx context.Context, dir string, args ...string) ran {
	return h.command(ctx, dir, h.oak, args...)
}

func (h *harness) runCase(t *testing.T, c Case, ledger Ledger) {
	dir := filepath.Join(h.root, "cases", filepath.FromSlash(c.Name))
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile(c.Path)
	if err != nil {
		t.Fatal(err)
	}
	// One fixed file name, alone in its directory: a case is one program.
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), source, 0o644); err != nil {
		t.Fatal(err)
	}
	if c.HasLane(LaneProve) && h.noCC == "" {
		// Outside the case's time limit: the first `oak prove` of a
		// compiler builds the solver written in Oak, once for every case.
		h.warm.Do(func() { h.warmErr = h.warmProver(t.Context()) })
	}
	ctx, cancel := context.WithTimeout(t.Context(), h.timeout)
	defer cancel()
	for _, lane := range Lanes {
		if !c.HasLane(lane) {
			continue
		}
		t.Run(lane, func(t *testing.T) {
			var result outcome
			switch lane {
			case LaneFrontend:
				result = h.frontend(ctx, c, dir)
			case LaneBuild:
				result = h.build(ctx, c, dir)
			case LaneSanitize:
				result = h.sanitize(ctx, c, dir)
			case LaneProve:
				result = h.prove(ctx, c, dir)
			}
			h.judge(t, c, lane, ledger, result)
		})
	}
}

// judge compares one lane's outcome with the ledger (Judge has the rules).
func (h *harness) judge(t *testing.T, c Case, lane string, ledger Ledger, result outcome) {
	t.Helper()
	verdict, fails := Judge(result.pass, result.skip != "", ledger.Has(c.Name, lane), h.mode)
	h.mu.Lock()
	h.results = append(h.results, laneResult{c.Name, lane, verdict})
	h.mu.Unlock()
	switch verdict {
	case Skipped:
		if fails {
			t.Fatalf("%s=1, and the %s lane cannot run: %s", envRequireLanes, lane, result.skip)
		}
		t.Skipf("the %s lane did not run: %s (set %s=1 to make this a failure)", lane, result.skip, envRequireLanes)
	case NowPasses:
		// In the default mode the summary reports the line.
		if fails {
			t.Errorf("%s=1: %s %s now passes; remove from the ledger", envStrict, c.Name, lane)
		}
	case KnownFailure:
		t.Logf("known failure (in the ledger): want %s, got %s", c.Expectation(lane), result.got)
	case Regression:
		t.Errorf("%s (%s; roadmap %s)\n  want: %s\n  got:  %s\n%s\nThis lane is not in ledger.txt, so it must pass. A new case for a finding that is still open needs the line\n  %s %s %s",
			c.Title, c.Finding(), c.Roadmap, c.Expectation(lane), result.got, indent(lastLines(result.log, 40)), c.Name, lane, c.Finding())
	}
}

// summarize logs the totals and, in the default mode, one line for every
// ledger entry that now passes.
func (h *harness) summarize(t *testing.T, cases int, wall time.Duration) {
	h.mu.Lock()
	defer h.mu.Unlock()
	counts := map[Verdict]int{}
	var nowPasses []string
	ranCases := map[string]bool{}
	for _, result := range h.results {
		counts[result.verdict]++
		ranCases[result.name] = true
		if result.verdict == NowPasses {
			nowPasses = append(nowPasses, fmt.Sprintf("%s %s: now passes; remove from the ledger", result.name, result.lane))
		}
	}
	slices.Sort(nowPasses)
	for _, line := range nowPasses {
		t.Log(line)
	}
	t.Logf("%d of %d cases, %d lane checks: %d pass, %d known failures, %d now pass, %d regressions, %d skipped; %s wall, %s CPU in the commands run",
		len(ranCases), cases, len(h.results), counts[Pass], counts[KnownFailure], counts[NowPasses], counts[Regression], counts[Skipped],
		wall.Round(100*time.Millisecond), time.Duration(h.cpu.Load()).Round(100*time.Millisecond))
}

// warmProver runs `oak prove` once on a one-line theorem, so the solver
// executable exists before cases prove in parallel.
func (h *harness) warmProver(ctx context.Context) error {
	dir := filepath.Join(h.root, "tmp", "prover-warm")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	source := "warm: theorem (a: u8) { a == a }\n"
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(source), 0o644); err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(ctx, warmTimeout)
	defer cancel()
	run := h.oakCommand(ctx, dir, "prove", "main.oak")
	if run.err != nil || run.timedOut || run.exit != 0 {
		return fmt.Errorf("`oak prove` on a one-line theorem: %s\n%s", describe(run), lastLines(run.output(), 12))
	}
	return nil
}

var errorCode = regexp.MustCompile(`error\[(OAK-[A-Z]+[0-9]+)\]`)

// frontend runs `oak vet`: exit status 0 accepts the program, 1 rejects it
// with the diagnostics printed. Any other end (a usage error, a panic, the
// time limit) is neither.
func (h *harness) frontend(ctx context.Context, c Case, dir string) outcome {
	run := h.oakCommand(ctx, dir, "vet", "main.oak")
	result := outcome{log: run.output()}
	var codes []string
	for _, match := range errorCode.FindAllStringSubmatch(run.output(), -1) {
		if !slices.Contains(codes, match[1]) {
			codes = append(codes, match[1])
		}
	}
	switch {
	case run.err != nil || run.timedOut || run.signal != 0 || run.exit > 1:
		result.got = "`oak vet` did not give a verdict: " + describe(run)
	case run.exit == 0:
		result.got = "accept"
		result.pass = c.Frontend.Accept
	case len(codes) == 0:
		result.got = "reject, with no diagnostic code"
		result.pass = !c.Frontend.Accept && c.Frontend.Code == ""
	default:
		result.got = "reject " + strings.Join(codes, ", ")
		result.pass = !c.Frontend.Accept && (c.Frontend.Code == "" || slices.Contains(codes, c.Frontend.Code))
	}
	return result
}

// build runs `oak build` at its defaults and then the program.
func (h *harness) build(ctx context.Context, c Case, dir string) outcome {
	if h.noCC != "" {
		return outcome{skip: h.noCC}
	}
	binary := filepath.Join(dir, "program")
	run := h.oakCommand(ctx, dir, "build", "-o", binary, "main.oak")
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit != 0 {
		return outcome{got: "`oak build` failed: " + describe(run), log: run.output()}
	}
	return h.execute(ctx, c, dir, binary)
}

// sanitize compiles the C `oak build --emit-c` writes with sanitizerFlags
// and runs it. The lane passes when no sanitizer reports and the program
// gives the result of the build lane.
func (h *harness) sanitize(ctx context.Context, c Case, dir string) outcome {
	if h.noSanitizer != "" {
		return outcome{skip: h.noSanitizer}
	}
	source := filepath.Join(dir, "program.c")
	run := h.oakCommand(ctx, dir, "build", "--emit-c", "-o", source, "main.oak")
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit != 0 {
		return outcome{got: "`oak build --emit-c` failed: " + describe(run), log: run.output()}
	}
	binary := filepath.Join(dir, "program-sanitized")
	args := append(slices.Clone(sanitizerFlags), "-o", binary, source, "-lm")
	if run := h.command(ctx, dir, h.clang, args...); run.err != nil || run.timedOut || run.exit != 0 {
		return outcome{got: "clang rejected the emitted C: " + describe(run), log: run.output()}
	}
	return h.execute(ctx, c, dir, binary)
}

// execute runs a built program and compares it with the header's build
// line. A sanitizer report fails the lane whatever the exit status.
func (h *harness) execute(ctx context.Context, c Case, dir, binary string) outcome {
	ctx, cancel := context.WithTimeout(ctx, programTimeout)
	defer cancel()
	run := h.command(ctx, dir, binary)
	result := outcome{log: run.stderr}
	want := *c.Build
	switch {
	case run.err != nil:
		result.got = "the program did not start: " + run.err.Error()
		return result
	case run.timedOut:
		result.got = "the program did not finish in " + programTimeout.String()
		return result
	}
	if report := sanitizerReport.FindString(run.stderr); report != "" {
		result.got = "sanitizer report: " + strings.TrimSpace(report)
		return result
	}
	switch {
	case run.signal == syscall.SIGTRAP || run.signal == syscall.SIGILL:
		// Oak's trap is __builtin_trap: SIGTRAP on AArch64, SIGILL on x86.
		result.got = "trap"
		result.pass = want.Trap
	case run.signal != 0:
		result.got = "killed by signal: " + run.signal.String()
	default:
		result.got = "exit " + strconv.Itoa(run.exit)
		result.pass = !want.Trap && run.exit == want.Exit
		if want.Stdout != nil {
			result.got += " stdout " + strconv.Quote(run.stdout)
			result.pass = result.pass && run.stdout == *want.Stdout
		}
	}
	return result
}

var proveRow = regexp.MustCompile(`(?m)^(decided|proved|refuted|open)\s+([A-Za-z_][A-Za-z0-9_]*):`)

// prove runs `oak prove` with its default solver and compares the row of
// each theorem the header names. Exit status 0 (all settled) and 1 (a
// theorem refuted or open) both carry rows; 2 is a failure to check.
func (h *harness) prove(ctx context.Context, c Case, dir string) outcome {
	if h.noCC != "" {
		return outcome{skip: h.noCC + " (the prover's solver is compiled Oak)"}
	}
	if h.warmErr != nil {
		return outcome{got: "the prover did not start", log: h.warmErr.Error()}
	}
	run := h.oakCommand(ctx, dir, "prove", "main.oak")
	result := outcome{log: run.output()}
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit > 1 {
		result.got = "`oak prove` gave no verdicts: " + describe(run)
		return result
	}
	rows := map[string][]string{}
	for _, match := range proveRow.FindAllStringSubmatch(run.stdout, -1) {
		rows[match[2]] = append(rows[match[2]], match[1])
	}
	result.pass = true
	var got []string
	for _, theorem := range c.Prove {
		statuses := rows[theorem.Name]
		if len(statuses) == 0 {
			got = append(got, "no row for "+theorem.Name)
			result.pass = false
			continue
		}
		// A theorem reported twice must be acceptable in every row.
		for _, status := range statuses {
			got = append(got, status+" "+theorem.Name)
			if !slices.Contains(theorem.Statuses, status) {
				result.pass = false
			}
		}
	}
	result.got = strings.Join(got, ", ")
	return result
}

// describe says how a command ended.
func describe(run ran) string {
	switch {
	case run.err != nil:
		return run.err.Error()
	case run.timedOut:
		return "stopped at the time limit"
	case run.signal != 0:
		return "killed by signal: " + run.signal.String()
	}
	return "exit status " + strconv.Itoa(run.exit)
}

func lastLines(text string, n int) string {
	lines := strings.Split(strings.TrimRight(text, "\n"), "\n")
	if len(lines) > n {
		lines = append([]string{fmt.Sprintf("... (%d lines omitted)", len(lines)-n)}, lines[len(lines)-n:]...)
	}
	return strings.Join(lines, "\n")
}

func indent(text string) string {
	if text == "" {
		return "  (no output)"
	}
	return "  | " + strings.ReplaceAll(text, "\n", "\n  | ")
}
