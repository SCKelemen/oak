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
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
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
// done"): the driver's own flags (cbuild.go, ccFlags) at -O0, then the
// sanitizer recipe `oak build --sanitize` and `oak test --sanitize` use
// (toolchain.Sanitizers.CompileFlags; docs/spec/115-tooling.md section 1a),
// which includes -fstrict-flex-arrays=3: without it the loop-wrap cases
// (MS-6) run clean, since owned arrays are a struct's last member.
var sanitizerFlags = append([]string{"-std=c99", "-ffp-contract=off", "-Wno-parentheses-equality", "-w", "-g", "-O0"},
	toolchain.DefaultSanitizers.CompileFlags(target.Host())...)

// sanitizerEnv is the runtime options `oak run --sanitize` sets: among them
// detecting a use of a dead frame after its function returned (the borrow
// findings) and leak detection off on every host, since a leak is not
// undefined behavior and only some hosts can detect one.
var sanitizerEnv = toolchain.DefaultSanitizers.Environment(target.Host(), nil)

// firstReport is the first line of a sanitizer report in a program's
// standard error, or "" (toolchain.ReportedBy).
func firstReport(stderr string) string {
	for _, line := range strings.Split(stderr, "\n") {
		if _, reported := toolchain.ReportedBy(line); reported {
			return line
		}
	}
	return ""
}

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

	// noCC and noSanitizer name the tool a lane lacks here, and noNative
	// says why this host has no native lane; each is empty when the lane
	// can run.
	noCC, noSanitizer, noNative string
	clang                       string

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
	// skip says whether the lane ran on this host, and reason why not.
	skip   Skip
	reason string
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
	// The corpus alone compiles under the sanitizers.
	h.clang, h.noSanitizer = h.findSanitizer(t)
	// The native lane runs on AArch64 hosts. On x86-64 `oak build --native`
	// lowers nothing and builds through C alone, so the lane would repeat
	// the build lane and pass where the native backend is wrong. The
	// comparison is in this function, where tools/hosttests looks for one:
	// with ./regressions among its packages it selects this test for the
	// arm64 hosts.
	if runtime.GOARCH != "arm64" {
		h.noNative = fmt.Sprintf("the native backend lowers bodies on an AArch64 host, and this one is %s/%s", runtime.GOOS, runtime.GOARCH)
	}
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
	)
	h.env = append(h.env, sanitizerEnv...)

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
	if run := h.command(t.Context(), dir, binary); run.err != nil || run.exit != 0 || firstReport(run.stderr) != "" {
		return "", fmt.Sprintf("a correct program built by %s with the sanitizers does not run clean: %s", clang, lastLines(run.output(), 3))
	}
	if run := h.command(t.Context(), dir, binary, "out-of-bounds"); run.err != nil || firstReport(run.stderr) == "" {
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
	return h.prepared(ctx, dir, nil, name, args...)
}

// prepared is command for a program that reads its standard input or may
// write without end: prepare sees the command before it starts, and may
// give it an input or take its output from it.
func (h *harness) prepared(ctx context.Context, dir string, prepare func(*exec.Cmd), name string, args ...string) ran {
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir = dir
	cmd.Env = h.env
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
	cmd.WaitDelay = 2 * time.Second // a descendant must not hold the pipes open
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	if prepare != nil {
		prepare(cmd)
	}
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
			case LaneNative:
				result = h.native(ctx, c, dir)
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
	verdict, fails := Judge(result.pass, result.skip, ledger.Has(c.Name, lane), h.mode)
	h.mu.Lock()
	h.results = append(h.results, laneResult{c.Name, lane, verdict})
	h.mu.Unlock()
	switch verdict {
	case Skipped:
		switch {
		case fails:
			t.Fatalf("%s=1, and the %s lane cannot run: %s", envRequireLanes, lane, result.reason)
		case result.skip == MissingTool:
			t.Skipf("the %s lane did not run: %s (set %s=1 to make this a failure)", lane, result.reason, envRequireLanes)
		}
		t.Skipf("the %s lane did not run: %s", lane, result.reason)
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
		return outcome{skip: MissingTool, reason: h.noCC}
	}
	binary := filepath.Join(dir, "program")
	run := h.oakCommand(ctx, dir, "build", "-o", binary, "main.oak")
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit != 0 {
		return outcome{got: "`oak build` failed: " + describe(run), log: run.output()}
	}
	if said := cCompilerSaid(run.output()); said != "" {
		return outcome{got: "the C compiler spoke about a program `oak build` accepted: " + said, log: run.output()}
	}
	return h.execute(ctx, *c.Build, dir, binary)
}

// cDiagnostic is a line a C compiler or linker prints about what it was
// given: "program.c:486:1: warning: expression result unused", "ld:
// warning: ...". Oak's own diagnostics carry their code in brackets
// ("warning[OAK-T0501]: ...") and do not match.
var cDiagnostic = regexp.MustCompile(`(?m)^.*: (?:warning|error|fatal error|note): .*$`)

// cCompilerSaid returns the first line of C compiler output in what a
// successful build printed, or "". The emitted C of a program Oak accepts
// compiles without a diagnostic under the flags `oak build` passes: a
// warning there is a defect of the emitter, or a check the front end lacks
// (road map gate G12), and it reaches the user as a message about a file
// they did not write.
func cCompilerSaid(output string) string {
	return strings.TrimSpace(cDiagnostic.FindString(output))
}

// native runs `oak build --native` and then the program, and compares it
// with the header's native line. The native backend verifies each body it
// lowers against the Oak body and fails the build when the two disagree or
// when it cannot lower one. That refusal is reported as such: it is not a
// wrong result, and not an error of the front end or of the C compiler.
func (h *harness) native(ctx context.Context, c Case, dir string) outcome {
	switch {
	case h.noNative != "":
		return outcome{skip: OtherHost, reason: h.noNative}
	case h.noCC != "":
		return outcome{skip: MissingTool, reason: h.noCC + " (a native build links through it)"}
	}
	binary := filepath.Join(dir, "program-native")
	run := h.oakCommand(ctx, dir, "build", "--native", "-o", binary, "main.oak")
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit != 0 {
		if refusal := nativeRefusal(run.output()); refusal != "" && run.err == nil && !run.timedOut && run.signal == 0 {
			return outcome{got: "the native build refused the program: " + refusal, log: run.output()}
		}
		return outcome{got: "`oak build --native` failed: " + describe(run), log: run.output()}
	}
	if said := cCompilerSaid(run.output()); said != "" {
		return outcome{got: "the C compiler spoke about a program `oak build --native` accepted: " + said, log: run.output()}
	}
	return h.execute(ctx, *c.Native, dir, binary)
}

var nativeFailed = regexp.MustCompile(`(?m)^native failed:?\s*$`)

// nativeRefusal returns the native backend's reason for failing a build,
// or "" when the output is not that of a native refusal. The compiler
// prints the failing phase and then its diagnostics
// (compiler.DiagnosticError): "native failed:" and
// "error[OAK-C0000]: native backend: asm unit f disagrees with ...".
func nativeRefusal(output string) string {
	at := nativeFailed.FindStringIndex(output)
	if at == nil {
		return ""
	}
	for line := range strings.SplitSeq(output[at[1]:], "\n") {
		line = strings.TrimSpace(line)
		if _, message, isError := strings.Cut(line, "]: "); isError && strings.HasPrefix(line, "error[") {
			return strings.TrimPrefix(message, "native backend: ")
		}
	}
	return "it names no diagnostic"
}

// sanitize compiles the C `oak build --emit-c` writes with sanitizerFlags
// and runs it. The lane passes when no sanitizer reports and the program
// gives the result of the build lane.
func (h *harness) sanitize(ctx context.Context, c Case, dir string) outcome {
	if h.noSanitizer != "" {
		return outcome{skip: MissingTool, reason: h.noSanitizer}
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
	return h.execute(ctx, *c.Build, dir, binary)
}

// execute runs a built program and compares it with want, the header's
// line for the lane. A sanitizer report fails the lane whatever the exit
// status.
func (h *harness) execute(ctx context.Context, want Run, dir, binary string) outcome {
	ctx, cancel := context.WithTimeout(ctx, programTimeout)
	defer cancel()
	run := h.command(ctx, dir, binary)
	result := outcome{log: run.stderr}
	switch {
	case run.err != nil:
		result.got = "the program did not start: " + run.err.Error()
		return result
	case run.timedOut:
		result.got = "the program did not finish in " + programTimeout.String()
		return result
	}
	if report := firstReport(run.stderr); report != "" {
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
		return outcome{skip: MissingTool, reason: h.noCC + " (the prover's solver is compiled Oak)"}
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

func TestNativeRefusal(t *testing.T) {
	refused := "native: native backend: main left to the C backend (a local without an initializer)\n" +
		"native failed:\n" +
		"error[OAK-C0000]: native backend: asm unit below disagrees with its Oak body at cells[0]=4294967294: asm yields 1, Oak yields 0\n"
	if got, want := nativeRefusal(refused), "asm unit below disagrees with its Oak body at cells[0]=4294967294: asm yields 1, Oak yields 0"; got != want {
		t.Errorf("refusal %q, want %q", got, want)
	}
	for _, output := range []string{
		"typecheck failed:\nerror[OAK-T1101]: 3:3: expected i32, got Bool\n",
		"program.c:12:3: error: use of undeclared identifier 'oak_int'\noak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1\n",
		"native: native backend: asm unit main: proven equal to its Oak body\nBuilt main.oak -> program\n",
	} {
		if got := nativeRefusal(output); got != "" {
			t.Errorf("not a native refusal, but got %q for:\n%s", got, output)
		}
	}
	if got := nativeRefusal("native failed\n"); got != "it names no diagnostic" {
		t.Errorf("a refusal without diagnostics gave %q", got)
	}
}
