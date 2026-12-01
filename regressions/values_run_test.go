//go:build unix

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
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/SCKelemen/oak/repl"
)

// The time limits of the commands of a part, shortest first; a command
// that is stopped at one is tried again at the next, as the result
// differential does it: the machine being slow is never a result. A native
// build checks every body it lowers, which is why a build has the longest.
var (
	valueBuildLimits   = []time.Duration{5 * time.Minute, 20 * time.Minute}
	valueRunLimits     = []time.Duration{20 * time.Second, 2 * time.Minute}
	valueSessionLimits = []time.Duration{5 * time.Minute, 20 * time.Minute}
	valueProveLimits   = []time.Duration{3 * time.Minute, 15 * time.Minute}
)

// valueProveRows is how many rows one theorem file of the default mode
// states, and valueProveRowsFast how many one of the other two modes. Each
// row is two theorems. `oak prove` in its default mode takes time that
// grows with the square of the theorems of a file (2,000 take a hundred
// times what 200 take), so its files are small. `--solver self` reports
// the first 4,096 theorems of a file and says nothing of the rest, so no
// file comes near that.
const (
	valueProveRows     = 50
	valueProveRowsFast = 400
)

// valueRun is one run of TestValues.
type valueRun struct {
	h        *harness
	update   bool
	seed     uint64
	slots    chan struct{}
	ledger   valueLedger
	coverage valueCoverage
	findings []valueFinding

	mu sync.Mutex
	// results holds what every part that ran gave.
	results []*valuePartResult
}

// valuePartResult is what the lanes gave for the rows of a part.
type valuePartResult struct {
	part valuePart
	// outcomes holds, for each lane that ran, the outcome of every row.
	outcomes map[string][]valueOutcome
	// said holds what a lane printed about a row, for a message: the
	// interpreter's error, the reason an initializer did not fold.
	said map[string]map[int]string
	// reason holds, for a lane and an operation, why the lane has nothing
	// to say about the operation's rows.
	reason map[string]map[int]string
	// failed names the lanes that gave no result, with why.
	failed map[string]error
	// lines are the rows on which the lanes disagree, as the ledger holds
	// one, and coverage what each lane does not give of each operation.
	lines    []valueLine
	coverage valueCoverage
}

func (r *valuePartResult) say(lane string, row int, text string) {
	if r.said[lane] == nil {
		r.said[lane] = map[int]string{}
	}
	r.said[lane][row] = text
}

func (r *valuePartResult) because(lane string, op int, reason string) {
	if r.reason[lane] == nil {
		r.reason[lane] = map[int]string{}
	}
	r.reason[lane][op] = reason
}

// TestValues runs every builtin operation on scalars, at the inputs of its
// classes, through every lane, and holds the lanes to each other: a row on
// which two lanes give different outcomes is a disagreement, and it is a
// line of the ledger or a failure. It takes minutes, so it runs on request:
//
//	OAK_REGRESSIONS_VALUES=1 go test ./regressions -run TestValues -count=1 -timeout 90m
//
// It fails for a disagreement the ledger does not hold, for a line of the
// ledger whose row no longer disagrees or disagrees otherwise, and for an
// operation a lane no longer runs or decides as values/coverage.tsv says.
// With OAK_REGRESSIONS_VALUES=update none of those fails: the two files
// are written again. A lane that gave no result (a generated program that
// did not build, a command stopped at its last time limit) fails in both
// modes.
func TestValues(t *testing.T) {
	v := &valueRun{seed: DefaultValueSeed}
	switch mode := os.Getenv(envValues); mode {
	case "":
		t.Skipf("the value differential takes minutes and runs on request: set %s=1 (%s/README.md)", envValues, ValuesDir)
	case "1":
	case "update":
		v.update = true
	default:
		t.Fatalf("%s=%q: 1 compares the lanes and holds them to %s, and update writes that file and %s again", envValues, mode, ValueLedgerFile, ValueCoverageFile)
	}
	if text := os.Getenv(envValueSeed); text != "" {
		seed, err := strconv.ParseUint(text, 10, 64)
		if err != nil {
			t.Fatalf("%s=%q is not a seed: a number such as %d", envValueSeed, text, DefaultValueSeed)
		}
		v.seed = seed
	}
	if v.update && v.seed != DefaultValueSeed {
		t.Fatalf("%s=update records the rows of the seed %d; a run with %s=%d compares and does not record", envValues, DefaultValueSeed, envValueSeed, v.seed)
	}
	jobs := defaultJobs
	if text := os.Getenv(envJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of parts to run at a time, such as %d", envJobs, text, defaultJobs)
		}
		jobs = n
	}
	v.slots = make(chan struct{}, jobs)
	v.ledger, v.coverage, v.findings = readValueRecords(t)

	ops, _ := valueOperationsOfTheChecker(t)
	parts := valueParts(ops, func(op valueOperation) []valueRow { return v.rows(t, op) })
	rows := 0
	for _, part := range parts {
		rows += part.count()
	}
	t.Logf("%d operations and %d rows in %d parts; the seed of the random rows is %d (%s)", len(ops), rows, len(parts), v.seed, envValueSeed)

	v.h = newHarness(t)
	v.h.isolateModules(t)
	if v.h.noCC != "" {
		if v.h.mode.RequireLanes {
			t.Fatalf("%s=1, and the value differential cannot run: %s", envRequireLanes, v.h.noCC)
		}
		t.Skipf("the value differential did not run: %s", v.h.noCC)
	}
	if host := runtime.GOOS + "/" + runtime.GOARCH; v.ledger.Host != "" && host != v.ledger.Host {
		t.Logf("%s was recorded on %s and this host is %s: a difference here is not, by itself, a change of the compiler (%s/README.md, \"Another host\")", ValueLedgerFile, v.ledger.Host, host, ValuesDir)
	}
	// The first `oak prove` of a compiler builds the solver written in
	// Oak, once, before the parts prove at the same time.
	v.h.warm.Do(func() { v.h.warmErr = v.h.warmProver(t.Context()) })
	if v.h.warmErr != nil {
		t.Fatalf("the prover did not start: %v", v.h.warmErr)
	}

	started := time.Now()
	// Cleanup runs after the parallel parts have finished.
	t.Cleanup(func() { v.finish(t, ops, time.Since(started)) })
	for _, part := range parts {
		t.Run(part.Name(), func(t *testing.T) {
			t.Parallel()
			v.slots <- struct{}{}
			defer func() { <-v.slots }()
			v.part(t, part)
		})
	}
}

// readValueRecords reads the recorded files and the findings.
func readValueRecords(t testing.TB) (valueLedger, valueCoverage, []valueFinding) {
	t.Helper()
	read := func(name string) []byte {
		text, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		return text
	}
	ledger, err := parseValueLedger(read(ValueLedgerFile))
	if err != nil {
		t.Fatal(err)
	}
	coverage, err := parseValueCoverage(read(ValueCoverageFile))
	if err != nil {
		t.Fatal(err)
	}
	findings, err := parseValueFindings(read(ValueFindingsFile))
	if err != nil {
		t.Fatal(err)
	}
	return ledger, coverage, findings
}

// rows are the rows of an operation in this run: those of its classes and
// of the seed, and the inputs the ledger names for it.
func (v *valueRun) rows(t testing.TB, op valueOperation) []valueRow {
	rows := valueRows(op, v.seed)
	var recorded []valueRow
	for _, line := range v.ledger.Lines {
		if line.Operation != op.Name() {
			continue
		}
		row, err := parseValueInput(op, line.Input)
		if err != nil {
			t.Fatalf("%s: %v", ValueLedgerFile, err)
		}
		recorded = append(recorded, row)
	}
	return addValueRows(op, rows, recorded)
}

// part runs the lanes over one part and judges its rows.
func (v *valueRun) part(t *testing.T, part valuePart) {
	result := &valuePartResult{
		part:     part,
		outcomes: map[string][]valueOutcome{},
		said:     map[string]map[int]string{},
		reason:   map[string]map[int]string{},
		failed:   map[string]error{},
	}
	dir := filepath.Join(v.h.root, "values", filepath.FromSlash(part.Name()))
	// OAK_REGRESSIONS_KEEP names a directory that outlives the run.
	if err := os.RemoveAll(dir); err != nil {
		t.Fatal(err)
	}
	ctx := t.Context()
	lane := func(name string, run func(dir string) error) {
		laneDir := filepath.Join(dir, name)
		if err := os.MkdirAll(laneDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := run(laneDir); err != nil {
			result.failed[name] = err
			delete(result.outcomes, name)
			t.Errorf("the lane %s gave no result: %v\nThe machine or the test decided this, not an operation, and nothing is recorded for the part. Run it again alone: %s=1 go test ./regressions -run '^TestValues$/^%s$' -count=1",
				name, err, envValues, strings.ReplaceAll(part.Name(), "/", "$/^"))
		}
	}
	lane(laneBuild, func(dir string) error { return v.compiled(ctx, result, dir, laneBuild) })
	lane(laneBuildOpt0, func(dir string) error { return v.compiled(ctx, result, dir, laneBuildOpt0, "--opt", "0") })
	lane(laneBuildOpt2, func(dir string) error { return v.compiled(ctx, result, dir, laneBuildOpt2, "--opt", "2") })
	if runtime.GOARCH == "arm64" {
		// The native backend lowers bodies on an AArch64 host; elsewhere
		// `--native` builds through C alone and would repeat the build
		// lane (the corpus's native lane, README.md).
		lane(laneNative, func(dir string) error { return v.compiled(ctx, result, dir, laneNative, "--native") })
	}
	lane(laneRepl, func(dir string) error { return v.session(ctx, result, dir) })
	lane(laneConstant, func(dir string) error { return v.constant(ctx, result, dir) })
	theorems := filepath.Join(dir, "theorems")
	if err := os.MkdirAll(theorems, 0o755); err != nil {
		t.Fatal(err)
	}
	lane(laneProve, func(string) error { return v.prove(ctx, result, theorems, laneProve, valueProveRows) })
	lane(laneProveGo, func(string) error { return v.prove(ctx, result, theorems, laneProveGo, valueProveRowsFast, "--solver", "go") })
	lane(laneProveSelf, func(string) error {
		return v.prove(ctx, result, theorems, laneProveSelf, valueProveRowsFast, "--solver", "self", "--cross", "none")
	})
	if os.Getenv(envKeep) == "" {
		_ = os.RemoveAll(dir)
	}

	v.mu.Lock()
	v.results = append(v.results, result)
	v.mu.Unlock()
	if len(result.failed) != 0 {
		return
	}
	v.judge(t, result)
}

// within runs one command with each of the time limits in turn until one
// is long enough.
func (v *valueRun) within(ctx context.Context, limits []time.Duration, dir string, prepare func(*exec.Cmd), name string, args ...string) ran {
	var run ran
	for _, limit := range limits {
		limited, cancel := context.WithTimeout(ctx, limit)
		run = v.h.prepared(limited, dir, prepare, name, args...)
		cancel()
		if !stopped(run) || ctx.Err() != nil {
			break
		}
	}
	return run
}

// The lines a native build prints about a function of the program: that it
// lowered the body, that it left the body to the C backend, and that its
// check of the lowered body against the Oak body failed.
var (
	nativeLowered   = regexp.MustCompile(`asm unit op([0-9]+):`)
	nativeLeft      = regexp.MustCompile(`native backend: op([0-9]+) left to the C backend \(([^\n]*)\)`)
	nativeDisagrees = regexp.MustCompile(`asm unit op([0-9]+) (disagrees[^\n]*)`)
)

// compiled builds the part's program with the flags of a lane and runs it:
// the three C lanes and the native lane. A program that stops in Oak's
// trap is run again from the row after the one it stopped at.
func (v *valueRun) compiled(ctx context.Context, result *valuePartResult, dir, lane string, flags ...string) error {
	part := result.part
	without := map[int]bool{}
	binary := filepath.Join(dir, "program")
	var build ran
	for {
		if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(part.runtimeProgram(without)), 0o644); err != nil {
			return err
		}
		args := append(append([]string{"build"}, flags...), "-o", binary, "main.oak")
		build = v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, args...)
		if build.err == nil && !stopped(build) && build.signal == 0 && build.exit == 0 {
			break
		}
		// The native backend checks each body it lowers against the Oak
		// body and fails the build when the two differ. That is a
		// finding about the operation, and the others still run.
		refused := nativeDisagrees.FindAllStringSubmatch(build.output(), -1)
		if lane != laneNative || len(refused) == 0 || stopped(build) {
			return fmt.Errorf("`oak %s` of the part's program: %s\n%s", strings.Join(args, " "), describe(build), indent(lastLines(build.output(), 30)))
		}
		for _, match := range refused {
			k, _ := strconv.Atoi(match[1])
			if k >= len(part.Ops) || without[k] {
				return fmt.Errorf("the native build refuses a function the program does not have: %s", match[0])
			}
			without[k] = true
			result.because(lane, k, coverageRefused)
			result.say(lane, part.base(k), match[2])
		}
	}
	if said := cCompilerSaid(build.output()); said != "" {
		return fmt.Errorf("the C compiler spoke about the part's program, which `oak build` accepted (road map gate G12): %s", said)
	}
	if lane == laneNative {
		lowered := map[int]bool{}
		for _, match := range nativeLowered.FindAllStringSubmatch(build.output(), -1) {
			k, _ := strconv.Atoi(match[1])
			lowered[k] = true
		}
		for k := range part.Ops {
			if !lowered[k] && !without[k] {
				result.because(lane, k, coverageLeftToC)
			}
		}
		for _, match := range nativeLeft.FindAllStringSubmatch(build.output(), -1) {
			k, _ := strconv.Atoi(match[1])
			result.say(lane, part.base(k), match[2])
		}
	}

	total := part.count()
	outcomes := make([]valueOutcome, total)
	// skip moves a row number past the operations that are left out.
	skip := func(row int) int {
		for row < total {
			if k, _ := part.at(row); !without[k] {
				break
			}
			row++
		}
		return row
	}
	next := skip(0)
	for next < total {
		run := v.within(ctx, valueRunLimits, dir, nil, binary, strconv.Itoa(next))
		if run.err != nil || stopped(run) {
			return fmt.Errorf("the program, started at row %d: %s", next, describe(run))
		}
		for _, line := range strings.Split(strings.TrimRight(run.stdout, "\n"), "\n") {
			if line == "" {
				continue
			}
			var row, first, second uint64
			if _, err := fmt.Sscanf(line, "%16x %16x %16x", &row, &first, &second); err != nil || len(line) != 50 {
				return fmt.Errorf("the program printed %q, which is not a row", line)
			}
			if row != uint64(next) {
				return fmt.Errorf("the program printed row %d where row %d comes next", row, next)
			}
			k, _ := part.at(next)
			outcomes[next] = part.Ops[k].canonical([2]uint64{first, second})
			next = skip(next + 1)
		}
		switch {
		case run.signal == syscall.SIGTRAP || run.signal == syscall.SIGILL:
			// Oak's trap is __builtin_trap: SIGTRAP on AArch64, SIGILL
			// on x86. The row after the last line is the one that
			// trapped: a line is written before the next row starts.
			if next >= total {
				return fmt.Errorf("the program trapped after its last row:\n%s", indent(lastLines(run.stderr, 5)))
			}
			outcomes[next] = valueOutcome{Kind: outcomeTrap}
			if said := strings.TrimSpace(lastLines(run.stderr, 1)); said != "" {
				result.say(lane, next, said)
			}
			next = skip(next + 1)
		case run.signal != 0 || run.exit != 0:
			return fmt.Errorf("the program, started at row %d, ended at row %d: %s\n%s", next, next, describe(run), indent(lastLines(run.stderr, 5)))
		case next < total:
			return fmt.Errorf("the program ended with status 0 before row %d of %d", next, total)
		}
	}
	// A lane has nothing to say about an operation it did not run itself.
	for k := range part.Ops {
		if result.reason[lane][k] == "" {
			continue
		}
		for i := range part.Rows[k] {
			outcomes[part.base(k)+i] = valueOutcome{}
		}
	}
	result.outcomes[lane] = outcomes
	return nil
}

// session gives the rows to the REPL, one expression for each word, and
// reads what it answers after each prompt: a number, or the error the
// interpreter stopped with, which is its trap.
func (v *valueRun) session(ctx context.Context, result *valuePartResult, dir string) error {
	part := result.part
	rows := make([]int, part.count())
	for i := range rows {
		rows[i] = i
	}
	input, declarations, expressions := part.sessionInput(rows)
	if err := os.WriteFile(filepath.Join(dir, "session.txt"), []byte(input), 0o644); err != nil {
		return err
	}
	// Values go to standard output and errors to standard error: one
	// stream keeps them in order.
	var output bytes.Buffer
	run := v.within(ctx, valueSessionLimits, dir, func(cmd *exec.Cmd) {
		output.Reset()
		cmd.Stdin = strings.NewReader(input)
		cmd.Stdout, cmd.Stderr = &output, &output
	}, v.h.oak, "repl")
	if run.err != nil || stopped(run) || run.signal != 0 {
		return fmt.Errorf("`oak repl`: %s", describe(run))
	}
	_ = os.WriteFile(filepath.Join(dir, "session.out"), output.Bytes(), 0o644)
	// One prompt before each input and one at the end of the input.
	answers := strings.Split(output.String(), repl.PROMPT)
	if want := declarations + len(expressions) + 2; len(answers) != want {
		return fmt.Errorf("`oak repl` printed %d prompts for %d inputs", len(answers)-1, want-2)
	}
	answers = answers[1+declarations : len(answers)-1]
	outcomes := make([]valueOutcome, part.count())
	var words [2]uint64
	for i, row := range expressions {
		answer := strings.TrimSpace(answers[i])
		word := 0
		if i > 0 && expressions[i-1] == row {
			word = 1
		}
		k, _ := part.at(row)
		switch value, err := strconv.ParseUint(answer, 10, 64); {
		case err == nil:
			words[word] = value
			if word == 0 {
				words[1] = 0
			}
			if outcomes[row].Kind != outcomeTrap {
				outcomes[row] = part.Ops[k].canonical(words)
			}
		case strings.HasPrefix(answer, "ERROR:"):
			outcomes[row] = valueOutcome{Kind: outcomeTrap}
			result.say(laneRepl, row, strings.TrimSpace(strings.TrimPrefix(answer, "ERROR:")))
		default:
			_, at := part.at(row)
			return fmt.Errorf("`oak repl` did not evaluate %s at %s:\n%s", part.Ops[k].Name(), part.Rows[k][at].key(part.Ops[k]), indent(lastLines(answer, 6)))
		}
	}
	result.outcomes[laneRepl] = outcomes
	return nil
}

// notConstant matches the checker's report that an initializer is not a
// compile-time constant, and its line.
var notConstant = regexp.MustCompile(`(?m)^warning\[OAK-T0501\]: ([0-9]+):`)

// constantEnd is how the build of a constant program ended.
type constantEnd uint8

const (
	constantBuilt constantEnd = iota
	// constantUnfolded: the compiler evaluated an initializer and the
	// evaluation stopped ("does not fold"), which is its trap.
	constantUnfolded
	// constantRefusedByCC: the compiler wrote C for the initializers and
	// the C compiler refused it.
	constantRefusedByCC
)

var unfolded = regexp.MustCompile(`does not fold: ([^\n]*)`)

// constant runs the lane of constant initializers: each row is a global
// whose initializer is the operation at literal operands.
//
// The compiler stops at the first initializer it cannot evaluate and says
// neither which global nor which line, so a row that traps cannot stand in
// the program of the others. The rows on which the build lane trapped are
// built one program each; the others are one program, and when that does
// not build the rows at fault are found by halving.
func (v *valueRun) constant(ctx context.Context, result *valuePartResult, dir string) error {
	part := result.part
	expected, ran := result.outcomes[laneBuild]
	if !ran {
		return errors.New("it takes the rows that trap from the build lane, which gave no result")
	}
	every := make([]int, part.count())
	for i := range every {
		every[i] = i
	}
	source, lines := part.constantProgram(every)
	if err := os.WriteFile(filepath.Join(dir, "every.oak"), []byte(source), 0o644); err != nil {
		return err
	}
	vet := v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, "vet", "every.oak")
	if vet.err != nil || stopped(vet) || vet.signal != 0 || vet.exit != 0 {
		return fmt.Errorf("`oak vet` of the program of every row: %s\n%s", describe(vet), indent(lastLines(vet.output(), 20)))
	}
	outcomes := make([]valueOutcome, part.count())
	constant := make([]bool, part.count())
	for i := range constant {
		constant[i] = true
	}
	for _, match := range notConstant.FindAllStringSubmatch(vet.output(), -1) {
		line, _ := strconv.Atoi(match[1])
		row, isRow := lines[line]
		if !isRow {
			return fmt.Errorf("`oak vet` reports line %d, which is not a row's:\n%s", line, indent(lastLines(vet.output(), 10)))
		}
		constant[row] = false
	}
	var together, alone []int
	for row := range every {
		switch {
		case !constant[row]:
		case expected[row].Kind == outcomeTrap:
			alone = append(alone, row)
		default:
			together = append(together, row)
		}
	}
	for k := range part.Ops {
		for i := range part.Rows[k] {
			if !constant[part.base(k)+i] {
				result.because(laneConstant, k, coverageNotConstant)
			}
		}
	}

	// The rows that are expected to have a value. When their program does
	// not build, the rows the compiler refuses by themselves are taken out
	// first: an operation it cannot evaluate in an initializer fails on
	// every row, and asking for the C alone costs little.
	binary, end, said, err := v.buildConstant(ctx, part, dir, "together", together, false)
	if err != nil {
		return err
	}
	if end != constantBuilt {
		var kept []int
		for start := 0; start < len(together); {
			k, _ := part.at(together[start])
			stop := start
			for stop < len(together) && together[stop] < part.base(k)+len(part.Rows[k]) {
				stop++
			}
			rows := together[start:stop]
			start = stop
			if _, end, _, err := v.buildConstant(ctx, part, dir, "operation", rows, true); err != nil {
				return err
			} else if end == constantBuilt {
				kept = append(kept, rows...)
				continue
			}
			for _, row := range rows {
				_, end, said, err := v.buildConstant(ctx, part, dir, "alone", []int{row}, true)
				switch {
				case err != nil:
					return err
				case end == constantBuilt:
					kept = append(kept, row)
				default:
					outcomes[row] = valueOutcome{Kind: outcomeTrap}
					result.say(laneConstant, row, said)
				}
			}
		}
		together = kept
		if binary, end, _, err = v.buildConstant(ctx, part, dir, "together", together, false); err != nil {
			return err
		}
	}
	if end != constantBuilt {
		// What is left is refused by the C compiler, or only together.
		bad, err := v.isolate(ctx, part, dir, together)
		if err != nil {
			return err
		}
		kept := together[:0]
		for _, row := range together {
			if _, isBad := bad[row]; isBad {
				alone = append(alone, row)
			} else {
				kept = append(kept, row)
			}
		}
		together = kept
		if binary, end, said, err = v.buildConstant(ctx, part, dir, "together", together, false); err != nil {
			return err
		} else if end != constantBuilt {
			return fmt.Errorf("the program of the rows that build alone does not build: %s", said)
		}
	}
	if len(together) != 0 {
		if err := v.readConstants(ctx, part, dir, binary, together, outcomes); err != nil {
			return err
		}
	}
	// The rows that are expected to trap, and those the C compiler refused.
	slices.Sort(alone)
	for _, row := range alone {
		// The C alone first: a row that does not fold ends there.
		_, end, said, err := v.buildConstant(ctx, part, dir, "alone", []int{row}, true)
		if err == nil && end == constantBuilt {
			binary, end, said, err = v.buildConstant(ctx, part, dir, "alone", []int{row}, false)
		}
		switch {
		case err != nil:
			return err
		case end == constantUnfolded:
			outcomes[row] = valueOutcome{Kind: outcomeTrap}
			result.say(laneConstant, row, said)
		case end == constantRefusedByCC:
			outcomes[row] = valueOutcome{Kind: outcomeRefused}
			result.say(laneConstant, row, said)
		default:
			if err := v.readConstants(ctx, part, dir, binary, []int{row}, outcomes); err != nil {
				return err
			}
		}
	}
	result.outcomes[laneConstant] = outcomes
	return nil
}

// buildConstant builds the constant program of some rows, or with onlyC
// asks the compiler for its C and stops there: that is where an initializer
// folds or does not.
func (v *valueRun) buildConstant(ctx context.Context, part valuePart, dir, name string, rows []int, onlyC bool) (binary string, end constantEnd, said string, err error) {
	if len(rows) == 0 {
		return "", constantBuilt, "", nil
	}
	source, _ := part.constantProgram(rows)
	if err := os.WriteFile(filepath.Join(dir, name+".oak"), []byte(source), 0o644); err != nil {
		return "", 0, "", err
	}
	binary = filepath.Join(dir, name)
	args := []string{"build", "-o", binary, name + ".oak"}
	if onlyC {
		args = []string{"build", "--emit-c", "-o", binary + ".c", name + ".oak"}
	}
	build := v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, args...)
	output := build.output()
	switch {
	case build.err != nil || stopped(build) || build.signal != 0 || build.exit > 1:
		return "", 0, "", fmt.Errorf("`oak build` of a constant program: %s\n%s", describe(build), indent(lastLines(output, 20)))
	case build.exit == 0:
		if spoke := cCompilerSaid(output); spoke != "" {
			return "", constantRefusedByCC, spoke, nil
		}
		return binary, constantBuilt, "", nil
	}
	if match := unfolded.FindStringSubmatch(output); match != nil {
		return "", constantUnfolded, match[1], nil
	}
	if RefusalStatus(output) == StatusRefusedC {
		return "", constantRefusedByCC, strings.TrimSpace(cDiagnostic.FindString(output)), nil
	}
	return "", 0, "", fmt.Errorf("`oak build` refuses a constant program that `oak vet` accepts:\n%s", indent(lastLines(output, 20)))
}

// isolate finds the rows whose initializers keep the program of rows from
// building, by halving.
func (v *valueRun) isolate(ctx context.Context, part valuePart, dir string, rows []int) (map[int]constantEnd, error) {
	_, end, _, err := v.buildConstant(ctx, part, dir, "half", rows, false)
	switch {
	case err != nil:
		return nil, err
	case end == constantBuilt:
		return nil, nil
	case len(rows) == 1:
		return map[int]constantEnd{rows[0]: end}, nil
	}
	bad := map[int]constantEnd{}
	for _, half := range [][]int{rows[:len(rows)/2], rows[len(rows)/2:]} {
		found, err := v.isolate(ctx, part, dir, half)
		if err != nil {
			return nil, err
		}
		for row, end := range found {
			bad[row] = end
		}
	}
	if len(bad) == 0 {
		return nil, fmt.Errorf("a constant program of %d rows does not build, and each half of it does", len(rows))
	}
	return bad, nil
}

// readConstants runs a constant program and reads the rows it prints.
func (v *valueRun) readConstants(ctx context.Context, part valuePart, dir, binary string, rows []int, outcomes []valueOutcome) error {
	run := v.within(ctx, valueRunLimits, dir, nil, binary)
	switch {
	case run.err != nil || stopped(run):
		return fmt.Errorf("a constant program: %s", describe(run))
	case run.signal == syscall.SIGTRAP || run.signal == syscall.SIGILL:
		if len(rows) != 1 {
			return fmt.Errorf("the constant program of %d rows trapped", len(rows))
		}
		outcomes[rows[0]] = valueOutcome{Kind: outcomeTrap}
		return nil
	case run.signal != 0 || run.exit != 0:
		return fmt.Errorf("a constant program: %s\n%s", describe(run), indent(lastLines(run.stderr, 5)))
	}
	printed := strings.Split(strings.TrimRight(run.stdout, "\n"), "\n")
	if len(printed) != len(rows) {
		return fmt.Errorf("a constant program printed %d lines for %d rows", len(printed), len(rows))
	}
	for i, line := range printed {
		var row, first, second uint64
		if _, err := fmt.Sscanf(line, "%16x %16x %16x", &row, &first, &second); err != nil || row != uint64(rows[i]) {
			return fmt.Errorf("a constant program printed %q where row %d comes next", line, rows[i])
		}
		k, _ := part.at(rows[i])
		outcomes[rows[i]] = part.Ops[k].canonical([2]uint64{first, second})
	}
	return nil
}

// proveRow matches a result row of `oak prove` for a theorem of a theorem
// file: its status, its name and what the prover says about it.
var valueProveRow = regexp.MustCompile(`(?m)^(decided|proved|refuted|open)\s+([tn][0-9]+):[ \t]*([^\n]*)$`)

// trapSaid matches what a prover says of a theorem whose body traps.
var trapSaid = regexp.MustCompile(`traps|evaluation failed`)

// prove runs one mode of `oak prove` over the rows. A row is stated once
// for each outcome the lanes that compute gave it, and each statement is
// also denied; what the prover does with the pairs is its outcome for the
// row (proverOutcome).
func (v *valueRun) prove(ctx context.Context, result *valuePartResult, dir, lane string, rowsPerFile int, flags ...string) error {
	part := result.part
	candidates := func(row int) []valueOutcome { return result.candidates(row) }
	outcomes := make([]valueOutcome, part.count())
	for start, file := 0, 0; start < part.count(); start, file = start+rowsPerFile, file+1 {
		rows := make([]int, 0, rowsPerFile)
		for row := start; row < min(start+rowsPerFile, part.count()); row++ {
			rows = append(rows, row)
		}
		source, theorems := part.theoremFile(rows, candidates)
		name := fmt.Sprintf("%s-%03d.oak", lane, file)
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0o644); err != nil {
			return err
		}
		args := append(append([]string{"prove"}, flags...), name)
		run := v.within(ctx, valueProveLimits, dir, nil, v.h.oak, args...)
		// Status 0 is every theorem settled and 1 a theorem refuted or
		// open; both carry rows. Each row is stated and denied, so a
		// run never ends with 0.
		if run.err != nil || stopped(run) || run.signal != 0 || run.exit > 1 {
			return fmt.Errorf("`oak %s`: %s\n%s", strings.Join(args, " "), describe(run), indent(lastLines(run.output(), 20)))
		}
		verdicts := make([]proverVerdict, len(theorems))
		for _, match := range valueProveRow.FindAllStringSubmatch(run.stdout, -1) {
			index, _ := strconv.Atoi(match[2][1:])
			if index >= len(theorems) || (match[2][0] == 'n') != theorems[index].Negation {
				return fmt.Errorf("`oak %s` reports %s, which is not a theorem of the file", strings.Join(args, " "), match[2])
			}
			// A theorem reported twice is settled if either row says so.
			if verdict := (proverVerdict{status: match[1], said: match[3]}); verdicts[index].status == "" || verdict.settled() {
				verdicts[index] = verdict
			}
		}
		for index := 0; index < len(theorems); {
			row := theorems[index].Row
			end := index
			for end < len(theorems) && theorems[end].Row == row {
				end++
			}
			for i := index; i < end; i++ {
				if verdicts[i].status == "" {
					return fmt.Errorf("`oak %s` has no row for the theorem %d of %d:\n%s", strings.Join(args, " "), i, len(theorems), indent(lastLines(run.output(), 10)))
				}
			}
			outcome, said := proverOutcome(theorems[index:end], verdicts[index:end])
			outcomes[row] = outcome
			if said != "" {
				result.say(lane, row, said)
			}
			index = end
		}
	}
	result.outcomes[lane] = outcomes
	return nil
}

// proverVerdict is the row `oak prove` printed for a theorem.
type proverVerdict struct{ status, said string }

func (verdict proverVerdict) settled() bool {
	return verdict.status == "decided" || verdict.status == "proved"
}

// proverOutcome reads a prover's outcome for a row from what it did with
// the row's theorems: for each stated outcome, the statement and then its
// negation.
//
//   - It settles one statement and not that one's negation: the row has
//     that value for it. The negation should be refuted; left open, the
//     prover has still said which value it holds.
//   - It settles a statement and its negation, or two statements, or
//     refutes a statement and its negation without saying that the body
//     traps: inconsistent, which no lane may be.
//   - It settles no statement and every negation: it computes a value that
//     no other lane gave.
//   - It settles nothing and says that the body traps: a trap. A theorem
//     whose body traps is never settled (road map decision Q2), so a
//     statement about a row that traps everywhere, which states zero, has
//     this outcome.
//   - Otherwise it left the row open, and has nothing to say about it.
func proverOutcome(theorems []valueTheorem, verdicts []proverVerdict) (outcome valueOutcome, said string) {
	var held []valueOutcome
	denied, trapped, refutedBoth := 0, false, false
	for i := 0; i < len(theorems); i += 2 {
		statement, negation := verdicts[i], verdicts[i+1]
		for _, verdict := range []proverVerdict{statement, negation} {
			if trapSaid.MatchString(verdict.said) {
				trapped = true
				said = verdict.said
			}
		}
		switch {
		case statement.settled() && negation.settled():
			return valueOutcome{Kind: outcomeInconsistent}, "it settles a statement and its negation: " + statement.said + "; " + negation.said
		case statement.settled():
			held = append(held, theorems[i].Outcome)
		case negation.settled():
			denied++
		case statement.status == "refuted" && negation.status == "refuted":
			refutedBoth = true
		}
	}
	switch {
	case len(held) > 1:
		return valueOutcome{Kind: outcomeInconsistent}, "it settles two statements that exclude each other"
	case len(held) == 1:
		return held[0], said
	case denied == len(theorems)/2:
		return valueOutcome{Kind: outcomeOther}, said
	case trapped:
		return valueOutcome{Kind: outcomeTrap}, said
	case refutedBoth:
		return valueOutcome{Kind: outcomeInconsistent}, "it refutes a statement and its negation, and does not say that the body traps"
	}
	return valueOutcome{}, verdicts[0].said
}

// The lanes that compute a value, in the order their outcomes are stated
// to the provers.
var computingLanes = []string{laneBuild, laneBuildOpt0, laneBuildOpt2, laneNative, laneConstant, laneRepl}

// values are the distinct values the computing lanes gave for a row.
func (r *valuePartResult) values(row int) []valueOutcome {
	var values []valueOutcome
	for _, lane := range computingLanes {
		outcomes, ran := r.outcomes[lane]
		if !ran || (outcomes[row].Kind != outcomeValue && outcomes[row].Kind != outcomeNaN) {
			continue
		}
		if !slices.Contains(values, outcomes[row]) {
			values = append(values, outcomes[row])
		}
	}
	return values
}

// candidates are the outcomes a prover is asked about for a row: the
// values the computing lanes gave, or zero when none gave a value.
func (r *valuePartResult) candidates(row int) []valueOutcome {
	if values := r.values(row); len(values) != 0 {
		return values
	}
	return []valueOutcome{{Kind: outcomeValue}}
}

// shown bounds how many rows of one kind a part's failure prints in full.
const valueRowsShown = 8

// judge compares the lanes row by row, and holds the rows to the ledger
// and the operations to the coverage file.
func (v *valueRun) judge(t *testing.T, result *valuePartResult) {
	part := result.part
	result.coverage = valueCoverage{}
	var unrecorded, changed, stale []string
	for k, op := range part.Ops {
		silent := map[string]int{}
		for i, row := range part.Rows[k] {
			number := part.base(k) + i
			outcomes := map[string]valueOutcome{}
			for lane, all := range result.outcomes {
				outcomes[lane] = all[number]
				if all[number].Kind == outcomeNone {
					silent[lane]++
				}
			}
			lanes, distinct := lanesText(op, outcomes)
			recorded, isRecorded := v.ledger.line(op.Name(), row.key(op))
			if distinct > 1 {
				result.lines = append(result.lines, valueLine{Operation: op.Name(), Input: row.key(op), Lanes: lanes})
			}
			describe := func() string {
				text := fmt.Sprintf("%s at %s (%s)\n      %s", op.Name(), row.key(op), row.From, lanes)
				for _, lane := range valueLanes {
					if said := result.said[lane][number]; said != "" {
						text += fmt.Sprintf("\n      %s: %s", lane, said)
					}
				}
				return text
			}
			switch {
			case distinct > 1 && !isRecorded:
				unrecorded = append(unrecorded, describe())
			case distinct > 1 && recorded.Lanes != lanes:
				changed = append(changed, describe()+"\n      recorded: "+recorded.Lanes)
			case distinct <= 1 && isRecorded:
				stale = append(stale, describe()+"\n      recorded: "+recorded.Lanes)
			}
		}
		for lane, rows := range silent {
			reason := result.reason[lane][k]
			if reason == "" {
				reason = coverageOpen
			}
			if result.coverage[lane] == nil {
				result.coverage[lane] = map[string]string{}
			}
			result.coverage[lane][op.Name()] = fmt.Sprintf("%s %d/%d", reason, rows, len(part.Rows[k]))
		}
	}
	if v.update {
		return
	}
	list := func(rows []string) string {
		shown := rows[:min(len(rows), valueRowsShown)]
		text := "    " + strings.Join(shown, "\n    ")
		if more := len(rows) - len(shown); more != 0 {
			text += fmt.Sprintf("\n    and %d more", more)
		}
		return text
	}
	rerun := fmt.Sprintf("go test ./regressions -run '^TestValues$/^%s$' -count=1", strings.ReplaceAll(part.Name(), "/", "$/^"))
	if len(unrecorded) != 0 {
		t.Errorf("the lanes disagree on %d rows that %s does not hold:\n%s\nA disagreement is a finding, and no lane is repaired to make one go: say what the specification gives for it in %s, and record the rows (%s/README.md, \"When the lanes disagree\"): %s=update %s",
			len(unrecorded), ValueLedgerFile, list(unrecorded), ValueFindingsFile, ValuesDir, envValues, rerun)
	}
	if len(changed) != 0 {
		t.Errorf("the lanes disagree on %d rows otherwise than %s records:\n%s\nIf the change is meant, record it and say why in the pull request: %s=update %s",
			len(changed), ValueLedgerFile, list(changed), envValues, rerun)
	}
	if len(stale) != 0 {
		t.Errorf("the lanes agree on %d rows that %s holds:\n%s\nA disagreement that is repaired leaves the ledger in the change that repairs it: %s=update %s",
			len(stale), ValueLedgerFile, list(stale), envValues, rerun)
	}
	if v.seed != DefaultValueSeed {
		// The counts of the coverage file are those of the recorded seed.
		return
	}
	var moved []string
	for _, lane := range valueLanes {
		if _, ran := result.outcomes[lane]; !ran {
			continue
		}
		for _, op := range part.Ops {
			if got, want := result.coverage[lane][op.Name()], v.coverage[lane][op.Name()]; got != want {
				moved = append(moved, fmt.Sprintf("%s, %s: %s, recorded as %s", lane, op.Name(), orEvery(got), orEvery(want)))
			}
		}
	}
	if len(moved) != 0 {
		t.Errorf("%d operations are not run or decided as %s records:\n%s\nIf the change is meant, record it and say why in the pull request: %s=update %s",
			len(moved), ValueCoverageFile, list(moved), envValues, rerun)
	}
}

// orEvery spells a coverage entry, or the absence of one.
func orEvery(entry string) string {
	if entry == "" {
		return "every row has an outcome"
	}
	return entry
}

// finish reports the run and, with update, writes the recorded files.
func (v *valueRun) finish(t *testing.T, ops []valueOperation, wall time.Duration) {
	v.mu.Lock()
	defer v.mu.Unlock()
	ran := map[string]bool{} // the operations whose part gave every lane's result
	rows, incomplete := 0, 0
	gave := map[string]int{}
	var lines []valueLine
	coverage := valueCoverage{}
	for _, result := range v.results {
		if len(result.failed) != 0 {
			incomplete++
			continue
		}
		rows += result.part.count()
		for _, op := range result.part.Ops {
			ran[op.Name()] = true
		}
		for lane, outcomes := range result.outcomes {
			for _, outcome := range outcomes {
				if outcome.Kind != outcomeNone {
					gave[lane]++
				}
			}
		}
		lines = append(lines, result.lines...)
		for lane, entries := range result.coverage {
			if coverage[lane] == nil {
				coverage[lane] = map[string]string{}
			}
			for operation, entry := range entries {
				coverage[lane][operation] = entry
			}
		}
	}
	var perLane []string
	for _, lane := range valueLanes {
		perLane = append(perLane, fmt.Sprintf("%s %d", lane, gave[lane]))
	}
	known := 0
	for _, line := range lines {
		if recorded, isRecorded := v.ledger.line(line.Operation, line.Input); isRecorded && recorded.Lanes == line.Lanes {
			known++
		}
	}
	t.Logf("%d of %d operations and %d rows in %d parts (%d parts without a result). Rows with an outcome: %s. The lanes disagree on %d rows, %d of them as %s records. %s wall, %s CPU in the commands run",
		len(ran), len(ops), rows, len(v.results), incomplete, strings.Join(perLane, ", "), len(lines), known, ValueLedgerFile,
		wall.Round(100*time.Millisecond), time.Duration(v.h.cpu.Load()).Round(100*time.Millisecond))
	if !v.update {
		return
	}

	// The lines and the entries of the operations that ran are replaced,
	// and those of the operations a -run pattern left out are kept.
	host := runtime.GOOS + "/" + runtime.GOARCH
	if v.ledger.Host != "" && host != v.ledger.Host && len(ran) != len(ops) {
		t.Errorf("%s was recorded on %s and this host is %s: its lines cannot be replaced a few at a time; record every operation here, or none", ValueLedgerFile, v.ledger.Host, host)
		return
	}
	ledger := valueLedger{Host: host, Seed: DefaultValueSeed}
	for _, line := range v.ledger.Lines {
		if !ran[line.Operation] {
			ledger.Lines = append(ledger.Lines, line)
		}
	}
	for _, line := range lines {
		ledger.Lines = append(ledger.Lines, judgeValueLine(line, v.findings))
	}
	for lane, entries := range v.coverage {
		for operation, entry := range entries {
			if !ran[operation] {
				if coverage[lane] == nil {
					coverage[lane] = map[string]string{}
				}
				coverage[lane][operation] = entry
			}
		}
	}
	write := func(name string, text []byte) {
		if old, err := os.ReadFile(name); err == nil && bytes.Equal(old, text) {
			t.Logf("%s is up to date", name)
			return
		}
		if err := os.WriteFile(name, text, 0o644); err != nil {
			t.Error(err)
			return
		}
		t.Logf("wrote %s", name)
	}
	write(ValueLedgerFile, formatValueLedger(ledger))
	write(ValueCoverageFile, formatValueCoverage(coverage))
	unjudgedLines := 0
	for _, line := range ledger.Lines {
		if line.Finding == unjudged {
			unjudgedLines++
		}
	}
	if unjudgedLines != 0 {
		t.Errorf("%d lines of %s are claimed by no finding: say in %s what the specification gives for them, and record again", unjudgedLines, ValueLedgerFile, ValueFindingsFile)
	}
}
