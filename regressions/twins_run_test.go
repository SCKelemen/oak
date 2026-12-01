//go:build unix

package regressions

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
)

// twinRun is one run of TestTwins.
type twinRun struct {
	// d has the commands and the time limits of the result differential,
	// which observes the originals: a twin is observed the same way.
	d        *differential
	expected Expected
	ledger   twinLedger
	findings []twinFinding
	update   bool
	seed     uint64

	mu sync.Mutex
	// made counts the twins of each transformation, and observed holds
	// what each twin that gave a result did, by the key of its line.
	made     map[string]int
	observed map[string]string
	// lines are the twins that did not give what is recorded.
	lines []twinLine
	// unresolved counts the twins that gave no result and stale the
	// programs that do not give their own line.
	unresolved, stale int
	originals         map[string]*twinOriginal
}

// twinOriginal is what a program does when it is observed as its twins
// are, which is asked once, when a twin of it differs.
type twinOriginal struct {
	once    sync.Once
	outcome string
	log     string
	err     error
}

// twinWork is one twin to observe.
type twinWork struct {
	program, source string
	twin            twin
}

// TestTwins rewrites every program the result differential records as
// built in each way the suite has that keeps its meaning
// (twins/README.md), builds each twin with the compiler under test at its
// defaults, runs it, and holds it to the line of the expected file for the
// original. It takes minutes, so it runs on request:
//
//	OAK_REGRESSIONS_TWINS=1 go test ./regressions -run TestTwins -count=1 -timeout 120m
//
// A twin that does not give that line fails unless the ledger has the
// difference, and a line of the ledger whose twin gives the recorded
// result again fails too. With OAK_REGRESSIONS_TWINS=update neither fails:
// the differences are written to the ledger instead. A twin that gave no
// result (a build that was stopped at its last time limit, a command that
// did not start) fails in both modes.
func TestTwins(t *testing.T) {
	r := &twinRun{seed: DefaultTwinSeed, made: map[string]int{}, observed: map[string]string{}, originals: map[string]*twinOriginal{}}
	switch mode := os.Getenv(envTwins); mode {
	case "":
		t.Skipf("the twins take minutes and run on request: set %s=1 (%s/README.md)", envTwins, TwinsDir)
	case "1":
	case "update":
		r.update = true
	default:
		t.Fatalf("%s=%q: 1 holds each twin to %s, and update writes %s again", envTwins, mode, ExpectedFile, TwinLedgerFile)
	}
	if text := os.Getenv(envTwinSeed); text != "" {
		seed, err := strconv.ParseUint(text, 10, 64)
		if err != nil {
			t.Fatalf("%s=%q is not a seed: a number such as %d", envTwinSeed, text, DefaultTwinSeed)
		}
		r.seed = seed
	}
	if r.update && r.seed != DefaultTwinSeed {
		t.Fatalf("%s=update records the twins of the seed %d; a run with %s=%d compares and does not record", envTwins, DefaultTwinSeed, envTwinSeed, r.seed)
	}
	jobs := defaultJobs
	if text := os.Getenv(envJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of programs to build at a time, such as %d", envJobs, text, defaultJobs)
		}
		jobs = n
	}

	read := func(name string) []byte {
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		return text
	}
	var err error
	if r.expected, err = ParseExpected(read(ExpectedFile)); err != nil {
		t.Fatal(err)
	}
	if r.ledger, err = parseTwinLedger(read(TwinLedgerFile)); err != nil {
		t.Fatal(err)
	}
	if r.findings, err = parseTwinFindings(read(TwinFindingsFile)); err != nil {
		t.Fatal(err)
	}
	programs, _, err := twinPrograms(".", r.expected)
	if err != nil {
		t.Fatal(err)
	}

	// The twins are made first: making them needs no compiler executable.
	work := map[string][]twinWork{}
	for _, program := range programs {
		source := string(read(filepath.FromSlash(program)))
		twins, none := makeTwins(program, source, r.seed)
		if why := none[TwinRenameLocals]; strings.HasPrefix(why, twinUnread) {
			t.Errorf("%s is recorded as built, and %s", program, why)
		}
		for _, twin := range twins {
			work[twin.Transformation] = append(work[twin.Transformation], twinWork{program, source, twin})
			r.made[twin.Transformation]++
		}
	}

	h := newHarness(t)
	h.isolateModules(t)
	if h.noCC != "" {
		// Every twin is built through the C compiler.
		if h.mode.RequireLanes {
			t.Fatalf("%s=1, and the twins cannot run: %s", envRequireLanes, h.noCC)
		}
		t.Skipf("the twins did not run: %s", h.noCC)
	}
	r.d = &differential{h: h, slots: make(chan struct{}, jobs)}
	if host := runtime.GOOS + "/" + runtime.GOARCH; host != r.expected.Host {
		t.Logf("%s was recorded on %s and this host is %s: a twin is held to what the original does there (%s/README.md, \"Another host\")",
			ExpectedFile, r.expected.Host, host, TwinsDir)
	}
	t.Logf("the shuffles are drawn from the seed %d", r.seed)
	started := time.Now()
	// Cleanup runs after the parallel twins have finished.
	t.Cleanup(func() { r.finish(t, len(programs), work, time.Since(started)) })
	for _, transformation := range twinTransformations {
		t.Run(transformation.Name, func(t *testing.T) {
			for index, item := range work[transformation.Name] {
				t.Run(differentialName(item.program), func(t *testing.T) {
					t.Parallel()
					r.d.slots <- struct{}{}
					defer func() { <-r.d.slots }()
					r.twin(t, index, item)
				})
			}
		})
	}
}

// twin observes one twin and holds it to the line of its original.
func (r *twinRun) twin(t *testing.T, index int, item twinWork) {
	program, transformation := item.program, item.twin.Transformation
	want, _ := r.expected.Result(program)
	recorded := twinOutcome(want, "")
	name := fmt.Sprintf("%04d-%s", index, strings.ReplaceAll(differentialName(program), "/", "__"))
	gave, log, err := r.observe(t.Context(), filepath.Join(r.d.h.root, "twins", transformation, name), program, item.twin.Source)

	rerun := fmt.Sprintf("go test ./regressions -run '^TestTwins$/^%s$/^%s$' -count=1", transformation, strings.ReplaceAll(differentialName(program), "/", "$/^"))
	if r.seed != DefaultTwinSeed {
		rerun = fmt.Sprintf("%s=%d %s", envTwinSeed, r.seed, rerun)
	}
	if err != nil {
		r.mu.Lock()
		r.unresolved++
		r.mu.Unlock()
		t.Fatalf("no result: %v%s\nThe machine or the test decided this, not the twin, and nothing is recorded for it. Run it again: %s=1 %s",
			err, shown(log), envTwins, rerun)
	}
	key := twinLine{Program: program, Transformation: transformation}.key()
	line, known := r.ledger.line(program, transformation)
	// The shuffles of the ledger are those of its seed.
	held := transformation != TwinShuffle || r.seed == r.ledger.Seed
	if gave == recorded {
		r.mu.Lock()
		r.observed[key] = gave
		r.mu.Unlock()
		if known && held && !r.update {
			t.Errorf("the twin gives what is recorded for the program, and %s has a line that says it gave\n  %s\nA line that no longer differs leaves the ledger, with the finding that claimed it when that was its last (%s): %s=update %s",
				TwinLedgerFile, line.Gave, TwinFindingsFile, envTwins, rerun)
		}
		return
	}

	// The twin differs. That says something of the twin only when the
	// program still does what is recorded for it, observed as the twin was.
	original := r.original(t.Context(), index, item)
	switch {
	case original.err != nil:
		r.mu.Lock()
		r.unresolved++
		r.mu.Unlock()
		t.Fatalf("the twin gave\n  %s\nand the program, observed the same way to compare, gave no result: %v%s\nRun it again: %s=1 %s",
			gave, original.err, shown(original.log), envTwins, rerun)
	case original.outcome != recorded:
		r.mu.Lock()
		r.stale++
		r.mu.Unlock()
		t.Fatalf("the program itself does not give what %s records for it\n  recorded: %s\n  gave:     %s%s\nThat is the result differential's to report (%s/README.md), and nothing is said of the twin, which gave\n  %s",
			ExpectedFile, recorded, original.outcome, shown(original.log), DifferentialDir, gave)
	}
	differs := judgeTwinLine(twinLine{Program: program, Transformation: transformation, Recorded: recorded, Gave: gave}, r.findings)
	r.mu.Lock()
	r.observed[key] = gave
	r.lines = append(r.lines, differs)
	r.mu.Unlock()

	about := twinTransformations[twinTransformationNamed(transformation)]
	account := fmt.Sprintf("  program:  %s\n  recorded: %s\n  the twin: %s\n  %s: %s\n  It keeps the meaning by %s.\n  %s%s",
		program, recorded, gave, transformation, about.Does, about.Keeps, item.twin.Note, shown(log))
	keep := fmt.Sprintf("To have the twin's source, name a directory to keep it in: %s=<dir> %s=1 %s", envKeep, envTwins, rerun)
	switch {
	case r.update:
		// The line is written when every twin has finished.
		t.Logf("differs, and is recorded\n%s", account)
	case !known || !held:
		t.Errorf("a twin does not give what its original is recorded to give\n%s\nEither the transformation does not keep the meaning of this program, and it is the suite that is repaired; or it does, and this is a finding: record it (%s=update %s) and say in %s what the specification gives. %s",
			account, envTwins, rerun, TwinFindingsFile, keep)
	case line.Recorded != recorded || line.Gave != gave:
		t.Errorf("a twin that is known to differ differs another way\n%s\n  %s has: recorded %s, the twin %s (%s)\nIf the change is meant, record it and say why in the pull request: %s=update %s. %s",
			account, TwinLedgerFile, line.Recorded, line.Gave, line.Finding, envTwins, rerun, keep)
	default:
		t.Logf("differs as %s records (%s): %s", TwinLedgerFile, line.Finding, gave)
	}
}

// original observes a program as its twins are observed: its text, in a
// directory of its own. It is asked once for a program.
func (r *twinRun) original(ctx context.Context, index int, item twinWork) *twinOriginal {
	r.mu.Lock()
	original := r.originals[item.program]
	if original == nil {
		original = &twinOriginal{}
		r.originals[item.program] = original
	}
	r.mu.Unlock()
	original.once.Do(func() {
		name := fmt.Sprintf("%s-%04d-%s", item.twin.Transformation, index, strings.ReplaceAll(differentialName(item.program), "/", "__"))
		original.outcome, original.log, original.err = r.observe(ctx, filepath.Join(r.d.h.root, "twins", "original", name), item.program, item.source)
	})
	return original
}

// observe builds a text as the program of the given path with the compiler
// under test and runs what was built, the way the result differential
// observes a program (differential.observe): the same commands, the same
// time limits, the same reading of how each ended. The text is written to
// a file of the program's name in a directory of its own, and what was
// built runs in an empty one beside it. gave is what happened, as
// twinOutcome writes it. log is what explains it: the compiler's output for
// a twin that was not built, the program's standard error otherwise. An
// error means there is no result: the machine or the test, not the text,
// decided the outcome.
//
// One thing is read another way. A compiler that ends with neither an
// executable nor a refusal has no result in the differential, where no
// line could record it. Here it is one, since the original was built.
func (r *twinRun) observe(ctx context.Context, work, program, text string) (gave, log string, err error) {
	d := r.d
	result := Result{Path: program, Exit: NotRun, Digest: NotRun}
	if err := os.RemoveAll(work); err != nil {
		return "", "", err
	}
	source := filepath.Join(work, "source", path.Base(program))
	run := filepath.Join(work, "run")
	for _, dir := range []string{filepath.Dir(source), run} {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return "", "", err
		}
	}
	if err := os.WriteFile(source, []byte(text), 0o644); err != nil {
		return "", "", err
	}
	binary := filepath.Join(run, "program")
	var build ran
	if os.Getenv(envKeep) == "" {
		defer os.RemoveAll(work)
	} else {
		// Kept beside the source and the executable.
		defer func() {
			_ = os.WriteFile(filepath.Join(work, "oak-build.txt"), []byte(build.output()), 0o644)
			if result.Status == StatusBuilt {
				_ = os.WriteFile(filepath.Join(work, "stderr.txt"), []byte(log), 0o644)
			}
		}()
	}

	started := time.Now()
	for _, limit := range buildLimits {
		build = d.within(ctx, limit, run, nil, d.h.oak, "build", "-o", binary, source)
		if !stopped(build) || ctx.Err() != nil {
			break
		}
	}
	d.slowest(&d.slowBuild, program, time.Since(started))
	log = build.output()
	switch {
	case ctx.Err() != nil:
		return "", log, fmt.Errorf("the test was stopped during the build: %v", context.Cause(ctx))
	case build.err != nil:
		return "", log, fmt.Errorf("`oak build` did not start: %v", build.err)
	case stopped(build):
		return "", log, fmt.Errorf("`oak build` was stopped at each of its %d time limits, the last of them %s: %s", len(buildLimits), buildLimits[len(buildLimits)-1], describe(build))
	case build.signal != 0:
		return twinNoVerdict + " signal:" + signalName(build.signal), log, nil
	case build.exit > 1:
		// A usage error (2) and an internal error (70;
		// docs/spec/15-diagnostics.md section 13.1).
		return twinNoVerdict + " exit:" + strconv.Itoa(build.exit), log, nil
	case build.exit == 1:
		result.Status = RefusalStatus(log)
		code := ""
		if match := errorCode.FindStringSubmatch(log); match != nil && result.Status == StatusRefusedOak {
			code = match[1]
		}
		return twinOutcome(result, code), log, nil
	}
	if _, err := os.Stat(binary); err != nil {
		return "", log, fmt.Errorf("`oak build` exited with status 0 and wrote no executable: %v", err)
	}

	result.Status = StatusBuilt
	var ended ran
	var stdout, stderr head
	for _, limit := range runLimits {
		stdout, stderr = head{limit: DigestBytes}, head{limit: stderrKept}
		started = time.Now()
		ended = d.within(ctx, limit, run, func(cmd *exec.Cmd) { cmd.Stdout, cmd.Stderr = &stdout, &stderr }, binary)
		if !ended.timedOut || ctx.Err() != nil {
			break
		}
	}
	if !ended.timedOut {
		d.slowest(&d.slowRun, program, time.Since(started))
	}
	log = string(stderr.data)
	switch {
	case ctx.Err() != nil:
		return "", log, fmt.Errorf("the test was stopped while the program ran: %v", context.Cause(ctx))
	case ended.err != nil:
		return "", log, fmt.Errorf("the built program did not start: %v", ended.err)
	case ended.timedOut:
		result.Exit = EndTimeout
	case ended.signal == syscall.SIGKILL:
		return "", log, errors.New("the built program was killed (SIGKILL), and not by this test")
	case ended.signal == syscall.SIGTRAP || ended.signal == syscall.SIGILL:
		result.Exit = EndTrap
	case ended.signal != 0:
		result.Exit = "signal:" + signalName(ended.signal)
	default:
		result.Exit = strconv.Itoa(ended.exit)
	}
	result.Digest = OutputDigest(stdout.data)
	return twinOutcome(result, ""), log, nil
}

// finish reports the run and, with update, writes the ledger.
func (r *twinRun) finish(t *testing.T, programs int, work map[string][]twinWork, wall time.Duration) {
	r.mu.Lock()
	defer r.mu.Unlock()
	differ := map[string]int{}
	for _, line := range r.lines {
		differ[line.Transformation]++
	}
	total := 0
	var each []string
	for _, transformation := range twinTransformations {
		total += r.made[transformation.Name]
		each = append(each, fmt.Sprintf("%s %d (%d differ)", transformation.Name, r.made[transformation.Name], differ[transformation.Name]))
	}
	t.Logf("seed %d: %d twins of %d programs: %s. Gave a result: %d; differ from %s: %d; without a result: %d; of a program that does not give its own line: %d. %s wall, %s CPU in the commands run; the longest build took %s, and the longest run of a twin that ended %s",
		r.seed, total, programs, strings.Join(each, ", "), len(r.observed), ExpectedFile, len(r.lines), r.unresolved, r.stale,
		wall.Round(100*time.Millisecond), time.Duration(r.d.h.cpu.Load()).Round(100*time.Millisecond), r.d.slowBuild, r.d.slowRun)
	if !r.update {
		return
	}

	// The lines of the twins that gave a result are replaced, those of the
	// twins a -run pattern left out or that gave none are kept, and those
	// of twins that are not made any more are dropped.
	made := map[string]bool{}
	for _, items := range work {
		for _, item := range items {
			made[twinLine{Program: item.program, Transformation: item.twin.Transformation}.key()] = true
		}
	}
	host := runtime.GOOS + "/" + runtime.GOARCH
	if r.ledger.Host != "" && host != r.ledger.Host && len(r.observed) != len(made) {
		t.Errorf("%s was recorded on %s and this host is %s: its lines cannot be replaced a few at a time; record every twin here, or none", TwinLedgerFile, r.ledger.Host, host)
		return
	}
	ledger := twinLedger{Host: host, Seed: r.seed}
	kept, dropped := 0, 0
	for _, line := range r.ledger.Lines {
		_, observed := r.observed[line.key()]
		switch {
		case !made[line.key()]:
			dropped++
		case !observed:
			kept++
			ledger.Lines = append(ledger.Lines, judgeTwinLine(line, r.findings))
		}
	}
	ledger.Lines = append(ledger.Lines, r.lines...)
	text := formatTwinLedger(ledger)
	if was, err := os.ReadFile(TwinLedgerFile); err == nil && bytes.Equal(was, text) {
		t.Logf("%s is up to date", TwinLedgerFile)
		return
	}
	if err := os.WriteFile(TwinLedgerFile, text, 0o644); err != nil {
		t.Error(err)
		return
	}
	t.Logf("wrote %s: %d lines, of which %d observed in this run and %d kept; %d of twins that are not made any more removed", TwinLedgerFile, len(ledger.Lines), len(r.lines), kept, dropped)
}
