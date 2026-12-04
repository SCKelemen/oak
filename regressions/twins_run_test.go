//go:build unix

package regressions

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/SCKelemen/oak/repl"
)

// envTwinSession puts the twins to the session lane too, with 1. The lane
// adds nearly half to the processor time of a pass, so it is asked for.
// Without it the lines of the session lane are neither compared nor
// written again.
const envTwinSession = "OAK_REGRESSIONS_TWINS_SESSION"

// The time limits of a session, shortest first, as for a build: a session
// stopped at one limit is tried again at the next.
var twinSessionLimits = []time.Duration{20 * time.Second, time.Minute, 3 * time.Minute}

// twinSessionCPU is the processor time a session may take for an original
// that is put to the lane. The interpreter takes minutes for a loop the
// built program runs in a second, and a session checks its whole program
// again for each declaration it is given, so a program of a thousand
// functions costs it a million. It is processor time and not time on the
// clock, so that the programs of the lane are the same on a busy machine.
const twinSessionCPU = 5 * time.Second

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
	// session says that the twins are put to the session lane too, and
	// sessionCPU is the processor time its sessions took, in nanoseconds.
	session    bool
	sessionCPU atomic.Int64

	mu sync.Mutex
	// made counts the twins of each transformation, and observed holds
	// what each twin that gave a result did on a lane, by the key of its
	// line.
	made     map[string]int
	observed map[string]string
	// lines are the twins that did not give what their original gives.
	lines []twinLine
	// unresolved counts the observations that gave no result and stale
	// the programs that do not give their own line.
	unresolved, stale int
	// answered counts the twins the session lane compared, and unasked
	// holds the twins it did not, by the key of their line, because the
	// session does not run their program: there is nothing to hold them
	// to.
	answered  int
	unasked   map[string]bool
	originals map[string]*twinOriginal
}

// twinOriginal is what a program does when it is observed as its twins
// are: built in a copy, which is asked once, when a twin of it differs,
// and read by the session, which is asked for the first of its twins that
// the session is given.
type twinOriginal struct {
	built   sync.Once
	outcome string
	log     string
	err     error

	asked  sync.Once
	answer string
	// speaks says that the session runs the program: its answer is a value
	// or a trap, and no diagnostic. slow says that it was given up for the
	// processor time it took, and silent that the session gave no result
	// for it: the machine or the test decided, and not the program.
	speaks, slow, silent bool
}

// twinWork is one twin to observe.
type twinWork struct {
	program, source string
	module          *twinModule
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
// With OAK_REGRESSIONS_TWINS_SESSION=1 a twin that keeps the order of its
// declarations is also read by the session, the interpreter, and held to
// what the session says of the original.
//
// A twin that does not give what its original gives fails unless the
// ledger has the difference, and a line of the ledger whose twin gives the
// original's result again fails too. With OAK_REGRESSIONS_TWINS=update
// neither fails: the differences are written to the ledger instead. A twin
// that gave no result (a build that was stopped at its last time limit, a
// command that did not start) fails in both modes.
func TestTwins(t *testing.T) {
	r := &twinRun{seed: DefaultTwinSeed, made: map[string]int{}, observed: map[string]string{}, unasked: map[string]bool{}, originals: map[string]*twinOriginal{}}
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
	switch text := os.Getenv(envTwinSession); text {
	case "", "0":
	case "1":
		r.session = true
	default:
		t.Fatalf("%s=%q: 1 puts the twins to the session lane too", envTwinSession, text)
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
		module, _, err := twinModuleOf(".", program)
		if err != nil {
			t.Fatal(err)
		}
		twins, none := makeTwins(program, source, r.seed)
		if why := none[TwinRenameLocals]; strings.HasPrefix(why, twinUnread) {
			t.Errorf("%s is recorded as built, and %s", program, why)
		}
		for _, twin := range twins {
			work[twin.Transformation] = append(work[twin.Transformation], twinWork{program, source, module, twin})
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
	t.Logf("the shuffles and the samples are drawn from the seed %d", r.seed)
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

// twinSessionReads reports a transformation whose twins the session can
// read when it reads the original: the session takes its input in order,
// one declaration after the other, so a twin whose declarations stand in
// another order, or in two files, is not for it. Neither is the twin
// that is a directory: the session reads a text, and the text is the
// original's.
func twinSessionReads(transformation string) bool {
	switch transformation {
	case TwinReverse, TwinShuffle, TwinSplit, TwinRenameReorder, TwinAddReorder, TwinDirectory:
		return false
	}
	return true
}

// twin observes one twin and holds it to its original: on the build lane
// to the line of the expected file, on the session lane to what the
// session says of the original.
func (r *twinRun) twin(t *testing.T, index int, item twinWork) {
	want, _ := r.expected.Result(item.program)
	name := fmt.Sprintf("%04d-%s", index, strings.ReplaceAll(differentialName(item.program), "/", "__"))
	work := filepath.Join(r.d.h.root, "twins", item.twin.Transformation, name)

	gave, log, err := r.observe(t.Context(), work, item, item.twin)
	r.hold(t, item, twinLaneBuild, twinOutcome(want, ""), gave, log, err, func() (string, string, error) {
		original := r.original(item)
		original.built.Do(func() {
			original.outcome, original.log, original.err = r.observe(t.Context(), work+"-original", item, twin{Source: item.source})
		})
		return original.outcome, original.log, original.err
	})

	if !r.session || item.module != nil || !twinSessionReads(item.twin.Transformation) {
		return
	}
	original := r.original(item)
	original.asked.Do(func() {
		answer, _, err := r.ask(t.Context(), work+"-original-session", item.source, twinSessionCPU)
		switch {
		case err != nil:
			// Said once, by the first of its twins.
			original.silent = true
			r.mu.Lock()
			r.unresolved++
			r.mu.Unlock()
			t.Errorf("no result on the %s lane for the program itself: %v\nThe machine or the test decided this, not the program. Its twins are not put to the session in this run, and nothing is recorded for them. Run it again: %s=1 %s=1 go test ./regressions -run '^TestTwins$/^%s$/^%s$' -count=1",
				twinLaneSession, err, envTwins, envTwinSession, item.twin.Transformation, strings.ReplaceAll(differentialName(item.program), "/", "$/^"))
		case answer == "":
			original.slow = true
			t.Logf("%s is not put to the %s lane: the session takes more than %s of processor time for it", item.program, twinLaneSession, twinSessionCPU)
		default:
			original.answer = answer
			original.speaks = !strings.HasPrefix(answer, twinSessionRefused) && !strings.Contains(answer, "error[")
			if !original.speaks {
				t.Logf("%s is not put to the %s lane: the session does not run it (%s)", item.program, twinLaneSession, answer)
			}
		}
	})
	if original.silent {
		return
	}
	if !original.speaks {
		// The session does not run the original, or not in the processor
		// time an original is given: it gives nothing to hold a twin to.
		r.mu.Lock()
		r.unasked[twinLine{Program: item.program, Transformation: item.twin.Transformation, Lane: twinLaneSession}.key()] = true
		r.mu.Unlock()
		return
	}
	answer, log, err := r.ask(t.Context(), work+"-session", item.twin.Source, 0)
	r.mu.Lock()
	r.answered++
	r.mu.Unlock()
	r.hold(t, item, twinLaneSession, original.answer, answer, log, err, nil)
}

// original returns the record of a program observed as its twins are.
func (r *twinRun) original(item twinWork) *twinOriginal {
	r.mu.Lock()
	defer r.mu.Unlock()
	original := r.originals[item.program]
	if original == nil {
		original = &twinOriginal{}
		r.originals[item.program] = original
	}
	return original
}

// hold compares what a twin gave on a lane with what its original gives
// there and with the ledger. again, when there is one, observes the
// original the way the twin was observed: a twin that differs says
// something of the twin only when the original still gives what is
// recorded for it.
func (r *twinRun) hold(t *testing.T, item twinWork, lane, recorded, gave, log string, err error, again func() (string, string, error)) {
	program, transformation := item.program, item.twin.Transformation
	rerun := fmt.Sprintf("go test ./regressions -run '^TestTwins$/^%s$/^%s$' -count=1", transformation, strings.ReplaceAll(differentialName(program), "/", "$/^"))
	if r.seed != DefaultTwinSeed {
		rerun = fmt.Sprintf("%s=%d %s", envTwinSeed, r.seed, rerun)
	}
	if lane == twinLaneSession {
		rerun = fmt.Sprintf("%s=1 %s", envTwinSession, rerun)
	}
	if err != nil {
		r.mu.Lock()
		r.unresolved++
		r.mu.Unlock()
		t.Errorf("no result on the %s lane: %v%s\nThe machine or the test decided this, not the twin, and nothing is recorded for it. Run it again: %s=1 %s",
			lane, err, shown(log), envTwins, rerun)
		return
	}
	differs := twinLine{Program: program, Transformation: transformation, Lane: lane, Recorded: recorded, Gave: gave}
	line, known := r.ledger.line(program, transformation, lane)
	// The shuffles and the samples of the ledger are those of its seed.
	held := r.seed == r.ledger.Seed || (transformation != TwinShuffle && twinComposed[transformation] == nil)
	if gave == recorded {
		r.mu.Lock()
		r.observed[differs.key()] = gave
		r.mu.Unlock()
		if known && held && !r.update {
			t.Errorf("on the %s lane the twin gives what its original gives, and %s has a line that says it gave\n  %s\nA line that no longer differs leaves the ledger, with the finding that claimed it when that was its last (%s): %s=update %s",
				lane, TwinLedgerFile, line.Gave, TwinFindingsFile, envTwins, rerun)
		}
		return
	}

	if again != nil {
		outcome, originalLog, err := again()
		switch {
		case err != nil:
			r.mu.Lock()
			r.unresolved++
			r.mu.Unlock()
			t.Errorf("the twin gave\n  %s\nand the program, observed the same way to compare, gave no result: %v%s\nRun it again: %s=1 %s",
				gave, err, shown(originalLog), envTwins, rerun)
			return
		case outcome != recorded:
			r.mu.Lock()
			r.stale++
			r.mu.Unlock()
			t.Errorf("the program itself does not give what %s records for it\n  recorded: %s\n  gave:     %s%s\nThat is the result differential's to report (%s/README.md), and nothing is said of the twin, which gave\n  %s",
				ExpectedFile, recorded, outcome, shown(originalLog), DifferentialDir, gave)
			return
		}
	}
	differs = judgeTwinLine(differs, r.findings)
	r.mu.Lock()
	r.observed[differs.key()] = gave
	r.lines = append(r.lines, differs)
	r.mu.Unlock()

	about := twinTransformations[twinTransformationNamed(transformation)]
	account := fmt.Sprintf("  program:      %s\n  lane:         %s\n  the original: %s\n  the twin:     %s\n  %s: %s\n  It keeps the meaning by %s.\n  %s%s",
		program, lane, recorded, gave, transformation, about.Does, about.Keeps, strings.ReplaceAll(item.twin.Note, "\n", "\n  "), shown(log))
	keep := fmt.Sprintf("To have the twin's source, name a directory to keep it in: %s=<dir> %s=1 %s", envKeep, envTwins, rerun)
	switch {
	case r.update:
		// The line is written when every twin has finished.
		t.Logf("differs, and is recorded\n%s", account)
	case !known || !held:
		t.Errorf("a twin does not give what its original gives\n%s\nEither the transformation does not keep the meaning of this program, and it is the suite that is repaired; or it does, and this is a finding: record it (%s=update %s) and say in %s what the specification gives. %s",
			account, envTwins, rerun, TwinFindingsFile, keep)
	case line.Recorded != recorded || line.Gave != gave:
		t.Errorf("a twin that is known to differ differs another way\n%s\n  %s has: the original %s, the twin %s (%s)\nIf the change is meant, record it and say why in the pull request: %s=update %s. %s",
			account, TwinLedgerFile, line.Recorded, line.Gave, line.Finding, envTwins, rerun, keep)
	default:
		t.Logf("differs on the %s lane as %s records (%s): %s", lane, TwinLedgerFile, line.Finding, gave)
	}
}

// lay writes a twin's files under dir and returns what `oak build` is
// given: the file, for a twin of one file; the directory, for one of two
// and for the twin that is its file's directory. A program that stands in
// a module is laid out in a copy of the module and of the directories its
// manifest replaces dependencies with, beside one another as they are;
// its directory there holds no other source (TestTwinsFiles), so the
// directory is the file's own.
func (r *twinRun) lay(dir string, item twinWork, made twin) (target string, err error) {
	file := filepath.Join(dir, path.Base(item.program))
	if item.module != nil {
		for _, copied := range append([]string{item.module.Root}, item.module.Beside...) {
			if err := copyTree(filepath.FromSlash(copied), filepath.Join(dir, path.Base(copied))); err != nil {
				return "", err
			}
		}
		inside, err := filepath.Rel(filepath.FromSlash(item.module.Root), filepath.FromSlash(item.program))
		if err != nil {
			return "", err
		}
		file = filepath.Join(dir, path.Base(item.module.Root), inside)
	} else if made.Second != "" || made.Directory {
		// A package is a directory.
		file = filepath.Join(dir, strings.TrimSuffix(path.Base(item.program), ".oak"), path.Base(item.program))
	}
	if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
		return "", err
	}
	if made.Directory {
		return filepath.Dir(file), os.WriteFile(file, []byte(made.Source), 0o644)
	}
	if made.Second == "" {
		return file, os.WriteFile(file, []byte(made.Source), 0o644)
	}
	// Two files of one package, read in the order of their names.
	if err := os.Remove(file); err != nil && !os.IsNotExist(err) {
		return "", err
	}
	stem := strings.TrimSuffix(file, ".oak")
	for i, text := range []string{made.Source, made.Second} {
		if err := os.WriteFile(fmt.Sprintf("%s_%d.oak", stem, i+1), []byte(text), 0o644); err != nil {
			return "", err
		}
	}
	return filepath.Dir(file), nil
}

// copyTree copies the files of a directory, and of the directories under
// it, to another.
func copyTree(from, to string) error {
	return filepath.WalkDir(from, func(file string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		inside, err := filepath.Rel(from, file)
		if err != nil {
			return err
		}
		if entry.IsDir() {
			return os.MkdirAll(filepath.Join(to, inside), 0o755)
		}
		content, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(to, inside), content, 0o644)
	})
}

// observe builds a twin with the compiler under test and runs what was
// built, the way the result differential observes a program
// (differential.observe): the same commands, the same time limits, the
// same reading of how each ended. The twin is written to a directory of
// its own, and what was built runs in an empty one beside it. gave is what
// happened, as twinOutcome writes it. log is what explains it: the
// compiler's output for a twin that was not built, the program's standard
// error otherwise. An error means there is no result: the machine or the
// test, not the twin, decided the outcome.
//
// One thing is read another way. A compiler that ends with neither an
// executable nor a refusal has no result in the differential, where no
// line could record it. Here it is one, since the original was built.
func (r *twinRun) observe(ctx context.Context, work string, item twinWork, made twin) (gave, log string, err error) {
	d := r.d
	result := Result{Path: item.program, Exit: NotRun, Digest: NotRun}
	if err := os.RemoveAll(work); err != nil {
		return "", "", err
	}
	run := filepath.Join(work, "run")
	if err := os.MkdirAll(run, 0o755); err != nil {
		return "", "", err
	}
	source, err := r.lay(filepath.Join(work, "source"), item, made)
	if err != nil {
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
	d.slowest(&d.slowBuild, item.program, time.Since(started))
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
		d.slowest(&d.slowRun, item.program, time.Since(started))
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

// ask gives a program to the session, `oak repl`, on its standard input,
// one declaration after the other as the file has them, and then `main()`.
// It returns what the session answered (twinAnswer), and the session's
// words for a declaration it did not take. The session is the interpreter
// that also decides theorems, so its answer is the interpreter's value of
// the program. With a bound on its processor time, a session that takes
// more gives no answer and no error: the program is not one for the lane.
func (r *twinRun) ask(ctx context.Context, work, text string, cpu time.Duration) (answer, log string, err error) {
	if err := os.RemoveAll(work); err != nil {
		return "", "", err
	}
	if err := os.MkdirAll(work, 0o755); err != nil {
		return "", "", err
	}
	defer os.RemoveAll(work)
	input := strings.TrimRight(text, "\n") + "\n\nmain()\n"
	// Values go to standard output and errors to standard error: one
	// stream keeps them in order.
	var output head
	var session ran
	for _, limit := range twinSessionLimits {
		output = head{limit: 1 << 20}
		var started *exec.Cmd
		session = r.d.within(ctx, limit, work, func(cmd *exec.Cmd) {
			started = cmd
			cmd.Stdin = strings.NewReader(input)
			cmd.Stdout, cmd.Stderr = &output, &output
		}, r.d.h.oak, "repl")
		var took time.Duration
		if started != nil && started.ProcessState != nil {
			took = started.ProcessState.UserTime() + started.ProcessState.SystemTime()
			r.sessionCPU.Add(int64(took))
		}
		if cpu > 0 && took > cpu {
			// Whether it ended or was stopped at the limit.
			return "", "", nil
		}
		if !stopped(session) || ctx.Err() != nil {
			break
		}
	}
	switch {
	case ctx.Err() != nil:
		return "", "", fmt.Errorf("the test was stopped during the session: %v", context.Cause(ctx))
	case session.err != nil:
		return "", "", fmt.Errorf("`oak repl` did not start: %v", session.err)
	case session.timedOut:
		// A slow machine is not an answer.
		return "", "", fmt.Errorf("`oak repl` was stopped at each of its %d time limits, the last of them %s", len(twinSessionLimits), twinSessionLimits[len(twinSessionLimits)-1])
	case session.signal == syscall.SIGKILL:
		return "", "", errors.New("`oak repl` was killed (SIGKILL), and not by this test")
	case session.signal != 0:
		return "ends on " + signalName(session.signal), "", nil
	}
	answer, log = twinAnswer(string(output.data))
	return answer, log, nil
}

// twinAnswer reads what a session printed. The session prompts for each
// input and answers it before the next prompt, so the answer to the last
// input, `main()`, stands between the last two prompts: it is returned on
// one line, no longer than a line of the ledger can well hold. A
// declaration the session did not take comes first: the function it
// declares is unknown from then on, and what the session says of `main()`
// is about that, so the first code it reported is returned instead
// (twinSessionRefused), with the session's words as the log.
func twinAnswer(transcript string) (answer, log string) {
	parts := strings.Split(transcript, repl.PROMPT)
	if len(parts) < 3 {
		return "says nothing", ""
	}
	for _, declared := range parts[1 : len(parts)-2] {
		if code := errorCode.FindStringSubmatch(declared); code != nil {
			return twinSessionRefused + " " + code[1], strings.TrimSpace(strings.ReplaceAll(declared, repl.CONTINUATION_PROMPT, ""))
		}
	}
	answer = strings.Join(strings.Fields(parts[len(parts)-2]), " ")
	if answer == "" {
		return "says nothing", ""
	}
	if len(answer) > 160 {
		answer = answer[:160] + "..."
	}
	return "says " + answer, ""
}

// finish reports the run and, with update, writes the ledger.
func (r *twinRun) finish(t *testing.T, programs int, work map[string][]twinWork, wall time.Duration) {
	r.mu.Lock()
	defer r.mu.Unlock()
	differ := map[string]int{}
	lanes := map[string]int{}
	for _, line := range r.lines {
		differ[line.Transformation]++
		lanes[line.Lane]++
	}
	total := 0
	var each []string
	for _, transformation := range twinTransformations {
		total += r.made[transformation.Name]
		each = append(each, fmt.Sprintf("%s %d (%d differ)", transformation.Name, r.made[transformation.Name], differ[transformation.Name]))
	}
	session := fmt.Sprintf("the session lane was not asked for (%s=1)", envTwinSession)
	if r.session {
		refuses, slow := 0, 0
		for _, original := range r.originals {
			switch {
			case original.slow:
				slow++
			case original.answer != "" && !original.speaks:
				refuses++
			}
		}
		session = fmt.Sprintf("on the session lane, which compared %d twins in %s of processor time and left out %d, those of %d programs the session does not run and of %d it takes more than %s of processor time for: %d",
			r.answered, time.Duration(r.sessionCPU.Load()).Round(100*time.Millisecond), len(r.unasked), refuses, slow, twinSessionCPU, lanes[twinLaneSession])
	}
	t.Logf("seed %d: %d twins of %d programs: %s. Differ on the build lane: %d; %s; observations without a result: %d; of a program that does not give its own line: %d. %s wall, %s CPU in the commands run; the longest build took %s, and the longest run of a twin that ended %s",
		r.seed, total, programs, strings.Join(each, ", "), lanes[twinLaneBuild], session, r.unresolved, r.stale,
		wall.Round(100*time.Millisecond), time.Duration(r.d.h.cpu.Load()).Round(100*time.Millisecond), r.d.slowBuild, r.d.slowRun)
	if !r.update {
		return
	}

	// The lines of the twins that gave a result are replaced, those of the
	// twins a -run pattern left out or that gave none are kept, as are
	// those of a lane that did not run, and those of twins that are not
	// made any more, or whose program the session does not run any more,
	// are dropped.
	made := map[string]bool{}
	twins := 0
	for _, items := range work {
		for _, item := range items {
			twins++
			for _, lane := range []string{twinLaneBuild, twinLaneSession} {
				made[twinLine{Program: item.program, Transformation: item.twin.Transformation, Lane: lane}.key()] = true
			}
		}
	}
	host := runtime.GOOS + "/" + runtime.GOARCH
	built := 0
	for key := range r.observed {
		if strings.HasSuffix(key, "\t"+twinLaneBuild) {
			built++
		}
	}
	if r.ledger.Host != "" && host != r.ledger.Host && built != twins {
		t.Errorf("%s was recorded on %s and this host is %s: its lines cannot be replaced a few at a time; record every twin here, or none", TwinLedgerFile, r.ledger.Host, host)
		return
	}
	ledger := twinLedger{Host: host, Seed: r.seed}
	kept, dropped := 0, 0
	for _, line := range r.ledger.Lines {
		_, observed := r.observed[line.key()]
		switch {
		case !made[line.key()] || r.unasked[line.key()]:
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
	t.Logf("wrote %s: %d lines, of which %d observed in this run and %d kept; %d removed, of twins that are not made any more or whose program the session does not run", TwinLedgerFile, len(ledger.Lines), len(r.lines), kept, dropped)
}

// TestTwinAnswer holds the reading of what a session printed: the answer
// to the last input stands between the last two prompts.
func TestTwinAnswer(t *testing.T) {
	for transcript, want := range map[string]string{
		repl.PROMPT + ": fn(u32) -> u32\n" + repl.PROMPT + repl.PROMPT + "42\n" + repl.PROMPT + "\nGoodbye!\n":                                       "says 42",
		repl.PROMPT + ": fn() -> i32\n" + repl.PROMPT + "ERROR: assertion failed\n" + repl.PROMPT + "\nGoodbye!\n":                                   "says ERROR: assertion failed",
		repl.PROMPT + "typecheck failed:\n\terror[OAK-T1001]: repl.oak:3:19: [type error] undefined variable: main\n" + repl.PROMPT + "\nGoodbye!\n": "says typecheck failed: error[OAK-T1001]: repl.oak:3:19: [type error] undefined variable: main",
		// A declaration that was not taken is what is read, not the answer
		// that follows from it.
		repl.PROMPT + repl.CONTINUATION_PROMPT + "syntax failed:\n\terror[OAK-P1001]: 4:9: expected next token to be '{', received 'i'\n\terror[OAK-P1004]: 1:15: missing closing brace\n" +
			repl.PROMPT + "typecheck failed:\n\terror[OAK-T1001]: repl.oak:1:19: [type error] undefined variable: main\n" + repl.PROMPT + "\nGoodbye!\n": "refused-session OAK-P1001",
		repl.PROMPT + ": fn() -> u32\n" + repl.PROMPT + "typecheck failed:\n\terror[OAK-T1101]: repl.oak:1:1: [type error] function pick: expected return type u32, got ()\n" +
			repl.PROMPT + "7\n" + repl.PROMPT + "\nGoodbye!\n": "refused-session OAK-T1101",
		repl.PROMPT + repl.PROMPT + "\nGoodbye!\n": "says nothing",
		"": "says nothing",
	} {
		if got, _ := twinAnswer(transcript); got != want {
			t.Errorf("the answer read from %q is %q, want %q", transcript, got, want)
		}
	}
}

// TestTwinLay holds the writing of a twin to what `oak build` is then
// given: a file, the directory of two files, and for a program in a module
// the file or the directory in a copy of the module and of what stands
// beside it.
func TestTwinLay(t *testing.T) {
	tree := t.TempDir()
	for file, content := range map[string]string{
		"p/app/oak.mod":       "module example.com/app\nreplace example.com/lib => ../lib\n",
		"p/app/main.oak":      "the original\n",
		"p/app/geom/geom.oak": "package geom\n",
		"p/lib/oak.mod":       "module example.com/lib\n",
		"p/lib/lib.oak":       "package lib\n",
	} {
		if err := os.MkdirAll(filepath.Dir(filepath.Join(tree, file)), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(tree, file), []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(tree)
	r := &twinRun{}
	holds := func(dir string, want map[string]string) {
		t.Helper()
		got := map[string]string{}
		err := filepath.WalkDir(dir, func(file string, entry fs.DirEntry, err error) error {
			if err != nil || entry.IsDir() {
				return err
			}
			content, err := os.ReadFile(file)
			inside, _ := filepath.Rel(dir, file)
			got[filepath.ToSlash(inside)] = string(content)
			return err
		})
		if err != nil {
			t.Fatal(err)
		}
		if len(got) != len(want) {
			t.Errorf("%s holds %v, want %v", dir, got, want)
			return
		}
		for file, content := range want {
			if got[file] != content {
				t.Errorf("%s holds %q in %s, want %q", dir, got[file], file, content)
			}
		}
	}
	plain := twinWork{program: "cases/a/one.oak"}
	inModule := twinWork{program: "p/app/main.oak", module: &twinModule{Root: "p/app", Beside: []string{"p/lib"}}}
	rest := map[string]string{"app/oak.mod": "module example.com/app\nreplace example.com/lib => ../lib\n", "app/geom/geom.oak": "package geom\n", "lib/oak.mod": "module example.com/lib\n", "lib/lib.oak": "package lib\n"}
	with := func(files map[string]string) map[string]string {
		all := map[string]string{}
		for file, content := range rest {
			all[file] = content
		}
		for file, content := range files {
			all[file] = content
		}
		return all
	}
	for _, c := range []struct {
		name   string
		item   twinWork
		made   twin
		target string
		want   map[string]string
	}{
		{"one file", plain, twin{Source: "a twin\n"}, "one.oak", map[string]string{"one.oak": "a twin\n"}},
		{"two files", plain, twin{Source: "first\n", Second: "second\n"}, "one", map[string]string{"one/one_1.oak": "first\n", "one/one_2.oak": "second\n"}},
		{"one file in a module", inModule, twin{Source: "a twin\n"}, "app/main.oak", with(map[string]string{"app/main.oak": "a twin\n"})},
		{"two files in a module", inModule, twin{Source: "first\n", Second: "second\n"}, "app", with(map[string]string{"app/main_1.oak": "first\n", "app/main_2.oak": "second\n"})},
	} {
		dir := filepath.Join(t.TempDir(), "source")
		target, err := r.lay(dir, c.item, c.made)
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		if inside, _ := filepath.Rel(dir, target); filepath.ToSlash(inside) != c.target {
			t.Errorf("%s: `oak build` is given %s, want %s", c.name, inside, c.target)
		}
		holds(dir, c.want)
	}
}
