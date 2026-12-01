//go:build unix

package regressions

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
)

const (
	// envDifferential turns the result differential on: 1 compares what
	// the compiler under test does with each program against the expected
	// file, update writes the file again.
	envDifferential = "OAK_REGRESSIONS_DIFFERENTIAL"
	// envJobs is how many programs are built and run at a time.
	envJobs     = "OAK_REGRESSIONS_JOBS"
	defaultJobs = 4
)

// The time limits of a build and of a run, shortest first. A command that
// is stopped at one limit is tried again at the next: on a loaded machine a
// program that builds in a second has taken more than 90, and the first
// start of a new executable more than 5. The machine being slow is never a
// result. A build that is stopped at the last limit has none; a program
// that is still running at the last limit is recorded as EndTimeout.
var (
	buildLimits = []time.Duration{90 * time.Second, 5 * time.Minute, 15 * time.Minute}
	runLimits   = []time.Duration{5 * time.Second, 20 * time.Second, time.Minute}
)

// stderrKept is how much of a built program's standard error is kept for
// the message of a failure.
const stderrKept = 16 << 10

// differential is one run of TestDifferential.
type differential struct {
	h        *harness
	expected Expected
	update   bool
	// slots bounds the programs in work at a time.
	slots chan struct{}

	mu sync.Mutex
	// observed holds the result of every program that gave one.
	observed map[string]Result
	// differs, unrecorded and unresolved count the programs whose result
	// is not the expected one, that have no expected line, and that gave
	// no result.
	differs, unrecorded, unresolved int
	// slowBuild and slowRun are the longest build and the longest run of
	// a program that ended: how far the run was from the time limits.
	slowBuild, slowRun slow
}

// slow is the command that took longest, and how long.
type slow struct {
	program string
	took    time.Duration
}

func (s slow) String() string {
	if s.program == "" {
		return "no time (none ran)"
	}
	return fmt.Sprintf("%s (%s)", s.took.Round(10*time.Millisecond), differentialName(s.program))
}

// slowest keeps the longer of what is recorded and what a program took.
func (d *differential) slowest(record *slow, program string, took time.Duration) {
	d.mu.Lock()
	defer d.mu.Unlock()
	if took > record.took {
		*record = slow{program, took}
	}
}

// TestDifferential builds every program of the differential with the
// compiler under test, runs what was built, and compares the result (built
// or refused, how the program ended, a digest of what it printed) with its
// line of the expected file. It takes minutes, so it runs on request:
//
//	OAK_REGRESSIONS_DIFFERENTIAL=1 go test ./regressions -run TestDifferential -count=1 -timeout 60m
//
// A program whose result differs from its line fails, and so does one that
// has no line. With OAK_REGRESSIONS_DIFFERENTIAL=update neither fails: the
// results are written to the expected file instead. Two things fail in
// both modes, because no expected file can record them: a program the C
// compiler refuses (road map gate G12), and a program that gave no result
// (a build that was stopped at its last time limit, a command that did not
// start).
func TestDifferential(t *testing.T) {
	d := &differential{observed: map[string]Result{}}
	switch mode := os.Getenv(envDifferential); mode {
	case "":
		t.Skipf("the result differential takes minutes and runs on request: set %s=1 (%s/README.md)", envDifferential, DifferentialDir)
	case "1":
	case "update":
		d.update = true
	default:
		t.Fatalf("%s=%q: 1 compares each program with %s, and update writes that file again", envDifferential, mode, ExpectedFile)
	}
	jobs := defaultJobs
	if text := os.Getenv(envJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of programs to build at a time, such as %d", envJobs, text, defaultJobs)
		}
		jobs = n
	}
	d.slots = make(chan struct{}, jobs)

	text, err := os.ReadFile(ExpectedFile)
	if err != nil {
		t.Fatal(err)
	}
	if d.expected, err = ParseExpected(text); err != nil {
		t.Fatal(err)
	}
	programs, err := DifferentialPrograms(".")
	if err != nil {
		t.Fatal(err)
	}
	d.h = newHarness(t)
	d.h.isolateModules(t)
	if d.h.noCC != "" {
		// Every program is built through the C compiler.
		if d.h.mode.RequireLanes {
			t.Fatalf("%s=1, and the differential cannot run: %s", envRequireLanes, d.h.noCC)
		}
		t.Skipf("the differential did not run: %s", d.h.noCC)
	}
	if host := runtime.GOOS + "/" + runtime.GOARCH; host != d.expected.Host {
		t.Logf("%s was recorded on %s and this host is %s: a difference here is not, by itself, a change of the compiler (%s/README.md, \"Another host\")",
			ExpectedFile, d.expected.Host, host, DifferentialDir)
	}
	started := time.Now()
	// Cleanup runs after the parallel programs have finished.
	t.Cleanup(func() { d.finish(t, programs, time.Since(started)) })
	for index, program := range programs {
		t.Run(differentialName(program), func(t *testing.T) {
			t.Parallel()
			d.slots <- struct{}{}
			defer func() { <-d.slots }()
			d.program(t, index, program)
		})
	}
}

// differentialName is the name of a program's subtest: its path without
// the directory every reviewers' program shares and without the suffix, so
// `-run 'TestDifferential/verify-language/bo'` selects a directory and
// `-run 'TestDifferential/cases'` the corpus.
func differentialName(program string) string {
	return strings.TrimSuffix(strings.TrimPrefix(program, DifferentialDir+"/"), ".oak")
}

// program observes one program and holds the result to its expected line.
func (d *differential) program(t *testing.T, index int, program string) {
	want, recorded := d.expected.Result(program)
	// A program that is expected not to end is run once, at the shortest
	// limit, and held to not ending within it; the longer limits are for a
	// program that is expected to end. Nineteen of the reviewers' programs
	// loop on purpose, and at every limit each would cost a minute and a
	// half.
	limits := runLimits
	if recorded && want.Exit == EndTimeout {
		limits = runLimits[:1]
	}
	got, log, err := d.observe(t.Context(), index, program, limits)
	d.mu.Lock()
	switch {
	case err != nil:
		d.unresolved++
	case !recorded:
		d.observed[program] = got
		d.unrecorded++
	default:
		d.observed[program] = got
		if got != want {
			d.differs++
		}
	}
	d.mu.Unlock()

	rerun := fmt.Sprintf("go test ./regressions -run '^TestDifferential$/^%s$' -count=1", strings.ReplaceAll(differentialName(program), "/", "$/^"))
	switch {
	case errors.Is(err, errCompilerFailed):
		t.Fatalf("%v%s\nThe compiler neither built nor refused the program. That is a defect of the compiler under test, and no line of %s can record it.",
			err, shown(log), ExpectedFile)
	case err != nil:
		t.Fatalf("no result: %v%s\nThe machine or the test decided this, not the program, and nothing is recorded for it. Run it again: %s=1 %s",
			err, shown(log), envDifferential, rerun)
	case got.Status == StatusRefusedC:
		t.Errorf("the C compiler refused a program the compiler accepted. That is a leak of road map gate G12 (docs/notes/v1-roadmap-2026-11.md), whatever %s says: the checker refuses the program, or the emitted C compiles.%s",
			ExpectedFile, shown(log))
	case d.update:
		// The new line is written when every program has finished.
	case !recorded:
		t.Errorf("%s has no line for this program, which does this today:\n  %s\nRecord it, and say in the pull request where the program comes from: %s=update %s",
			ExpectedFile, got.Line(), envDifferential, rerun)
	case got != want:
		t.Errorf("the result changed\n  expected: %s\n  got:      %s%s\nIf the change is meant, record it and say why in the pull request (%s/README.md, \"When a line changes\"): %s=update %s",
			want, got, shown(log), DifferentialDir, envDifferential, rerun)
	}
}

// shown renders what a command printed for a message, or nothing when it
// printed nothing.
func shown(log string) string {
	if strings.TrimSpace(log) == "" {
		return ""
	}
	return "\n" + indent(lastLines(log, 40))
}

// errCompilerFailed marks a build that ended in neither an executable nor
// a refusal.
var errCompilerFailed = errors.New("`oak build` gave no verdict")

// observe builds one program with the compiler under test and runs what
// was built, with nothing on its standard input, in an empty directory of
// the program's own. log is what explains the result: the compiler's output
// for a program that was not built, the program's standard error otherwise.
// An error means there is no result: the machine or the test, not the
// program, decided the outcome.
func (d *differential) observe(ctx context.Context, index int, program string, limits []time.Duration) (result Result, log string, err error) {
	result = Result{Path: program, Exit: NotRun, Digest: NotRun}
	work := filepath.Join(d.h.root, "differential", fmt.Sprintf("%04d-%s", index, strings.ReplaceAll(differentialName(program), "/", "__")))
	// OAK_REGRESSIONS_KEEP names a directory that outlives the run, and a
	// program may look at what its directory holds.
	if err := os.RemoveAll(work); err != nil {
		return result, "", err
	}
	if err := os.MkdirAll(work, 0o755); err != nil {
		return result, "", err
	}
	// The program is built where it is: one that is a package of a module
	// is built in that module, with the packages beside it.
	source, err := filepath.Abs(filepath.FromSlash(program))
	if err != nil {
		return result, "", err
	}
	binary := filepath.Join(work, "program")
	var build ran
	if os.Getenv(envKeep) == "" {
		defer os.Remove(binary)
	} else {
		// Kept beside the executable, and written when the program has
		// run: until then its directory is empty.
		defer func() {
			_ = os.WriteFile(filepath.Join(work, "oak-build.txt"), []byte(build.output()), 0o644)
			if result.Status == StatusBuilt {
				_ = os.WriteFile(filepath.Join(work, "stderr.txt"), []byte(log), 0o644)
			}
		}()
	}

	started := time.Now()
	for _, limit := range buildLimits {
		build = d.within(ctx, limit, work, nil, d.h.oak, "build", "-o", binary, source)
		if !stopped(build) || ctx.Err() != nil {
			break
		}
	}
	d.slowest(&d.slowBuild, program, time.Since(started))
	log = build.output()
	switch {
	case ctx.Err() != nil:
		return result, log, fmt.Errorf("the test was stopped during the build: %v", context.Cause(ctx))
	case build.err != nil:
		return result, log, fmt.Errorf("`oak build` did not start: %v", build.err)
	case stopped(build):
		return result, log, fmt.Errorf("`oak build` was stopped at each of its %d time limits, the last of them %s: %s", len(buildLimits), buildLimits[len(buildLimits)-1], describe(build))
	case build.signal != 0 || build.exit > 1:
		// Exit status 1 is a refusal with diagnostics. A signal, a usage
		// error (2) and an internal error (70; docs/spec/15-diagnostics.md
		// section 13.1) are the compiler failing, not a verdict on the
		// program.
		return result, log, fmt.Errorf("%w: %s", errCompilerFailed, describe(build))
	case build.exit == 1:
		result.Status = RefusalStatus(log)
		return result, log, nil
	}
	if _, err := os.Stat(binary); err != nil {
		return result, log, fmt.Errorf("`oak build` exited with status 0 and wrote no executable: %v", err)
	}

	result.Status = StatusBuilt
	var run ran
	var stdout, stderr head
	for _, limit := range limits {
		stdout, stderr = head{limit: DigestBytes}, head{limit: stderrKept}
		started = time.Now()
		run = d.within(ctx, limit, work, func(cmd *exec.Cmd) { cmd.Stdout, cmd.Stderr = &stdout, &stderr }, binary)
		if !run.timedOut || ctx.Err() != nil {
			break
		}
	}
	if !run.timedOut {
		d.slowest(&d.slowRun, program, time.Since(started))
	}
	log = string(stderr.data)
	switch {
	case ctx.Err() != nil:
		return result, log, fmt.Errorf("the test was stopped while the program ran: %v", context.Cause(ctx))
	case run.err != nil:
		return result, log, fmt.Errorf("the built program did not start: %v", run.err)
	case run.timedOut:
		result.Exit = EndTimeout
	case run.signal == syscall.SIGKILL:
		// Nothing in an Oak program ends it this way. Something else on
		// the machine did: its memory limit, its security software.
		return result, log, errors.New("the built program was killed (SIGKILL), and not by this test")
	case run.signal == syscall.SIGTRAP || run.signal == syscall.SIGILL:
		result.Exit = EndTrap
	case run.signal != 0:
		result.Exit = "signal:" + signalName(run.signal)
	default:
		result.Exit = strconv.Itoa(run.exit)
	}
	result.Digest = OutputDigest(stdout.data)
	return result, log, nil
}

// within runs one command in dir with a time limit.
func (d *differential) within(ctx context.Context, limit time.Duration, dir string, prepare func(*exec.Cmd), name string, args ...string) ran {
	ctx, cancel := context.WithTimeout(ctx, limit)
	defer cancel()
	return d.h.prepared(ctx, dir, prepare, name, args...)
}

// stopped reports a command that the time limit ended, or that something
// else on the machine killed: neither says anything about its input.
func stopped(run ran) bool {
	return run.timedOut || run.signal == syscall.SIGKILL
}

// head keeps the first limit bytes written to it and discards the rest, so
// a program that prints in a loop costs the test nothing.
type head struct {
	limit int
	data  []byte
}

func (h *head) Write(p []byte) (int, error) {
	if room := h.limit - len(h.data); room > 0 {
		h.data = append(h.data, p[:min(room, len(p))]...)
	}
	return len(p), nil
}

// signalName spells the signals a miscompiled program dies of the same way
// on every host, and any other by its number.
func signalName(signal syscall.Signal) string {
	switch signal {
	case syscall.SIGABRT:
		return "SIGABRT"
	case syscall.SIGBUS:
		return "SIGBUS"
	case syscall.SIGFPE:
		return "SIGFPE"
	case syscall.SIGPIPE:
		return "SIGPIPE"
	case syscall.SIGSEGV:
		return "SIGSEGV"
	case syscall.SIGSYS:
		return "SIGSYS"
	case syscall.SIGTERM:
		return "SIGTERM"
	}
	return strconv.Itoa(int(signal))
}

// finish reports the run and, with update, writes the expected file.
func (d *differential) finish(t *testing.T, programs []string, wall time.Duration) {
	d.mu.Lock()
	defer d.mu.Unlock()
	counts := map[string]int{}
	for _, result := range d.observed {
		counts[result.Status]++
	}
	t.Logf("%d of %d programs: %d built, %d refused by Oak, %d refused by the C compiler. Not as %s records: %d; without a line there: %d; without a result: %d. %s wall, %s CPU in the commands run; the longest build took %s, and the longest run of a program that ended %s",
		len(d.observed)+d.unresolved, len(programs), counts[StatusBuilt], counts[StatusRefusedOak], counts[StatusRefusedC],
		ExpectedFile, d.differs, d.unrecorded, d.unresolved, wall.Round(100*time.Millisecond), time.Duration(d.h.cpu.Load()).Round(100*time.Millisecond),
		d.slowBuild, d.slowRun)

	// A line whose program is gone records nothing.
	var gone []string
	for _, result := range d.expected.Results {
		if !slices.Contains(programs, result.Path) {
			gone = append(gone, result.Path)
		}
	}
	if !d.update {
		for _, path := range gone {
			t.Errorf("%s has a line for %s, which is not a program of the differential any more; write the file again (%s=update)", ExpectedFile, path, envDifferential)
		}
		return
	}

	// The lines of the programs that ran are replaced, those of the
	// programs a -run pattern left out are kept, and those of programs
	// that are gone are dropped.
	host := runtime.GOOS + "/" + runtime.GOARCH
	if host != d.expected.Host && len(d.observed) != len(programs) {
		t.Errorf("%s was recorded on %s and this host is %s: its lines cannot be replaced a few at a time; record every program here, or none", ExpectedFile, d.expected.Host, host)
		return
	}
	results, added, changed := d.expected.Record(programs, d.observed)
	if added+changed+len(gone) == 0 && host == d.expected.Host {
		t.Logf("%s is up to date", ExpectedFile)
		return
	}
	if err := os.WriteFile(ExpectedFile, FormatExpected(host, results), 0o644); err != nil {
		t.Error(err)
		return
	}
	t.Logf("wrote %s: %d lines, of which %d new and %d changed; %d removed", ExpectedFile, len(results), added, changed, len(gone))
}
