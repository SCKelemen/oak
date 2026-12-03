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
// row is two theorems. When the suite was written, `oak prove` in its
// default mode took time that grew with the square of the theorems of a
// file (2,000 took a hundred times what 200 took), so its files are
// small, and `--solver self` reported the first 4,096 theorems of a file
// and said nothing of the rest, so no file comes near that.
const (
	valueProveRows     = 50
	valueProveRowsFast = 400
)

// valueProvers are the modes of `oak prove`, each a lane (valueProverLanes):
// its flags, and how many rows one of its theorem files states.
var valueProvers = []struct {
	lane  string
	rows  int
	flags []string
}{
	{laneProve, valueProveRows, nil},
	{laneProveGo, valueProveRowsFast, []string{"--solver", "go"}},
	{laneProveSelf, valueProveRowsFast, []string{"--solver", "self", "--cross", "none"}},
}

// valueRun is one run of TestValues.
type valueRun struct {
	h        *harness
	update   bool
	seed     uint64
	slots    chan struct{}
	ledger   valueLedger
	coverage valueCoverage
	findings []valueFinding
	// claims are the claims of the open claims file.
	claims []string

	// noWasi says what the wasip1 lane lacks on this host, or is empty;
	// wasiRunner is the script that runs its modules under Node.
	noWasi, wasiRunner string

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
	// remarks holds, for each of lines, what the lanes said about the row.
	remarks []string
	// refusedByCC holds the operations whose emitted C a C compiler
	// refuses, with what it said: the host's ("cc") and the one that
	// compiles for WASI ("wasi").
	refusedByCC map[string]map[int]string
	// allowed holds, for a row on which a lane that computes gave one of
	// several results the specification allows (some NaN of an operation,
	// a result that reads one), the distinct words those lanes gave, in
	// the order of the lanes.
	allowed map[int][][2]uint64
}

// observed is the outcome of a lane that computed the words on a row, and
// keeps the words where the outcome stands for more results than they.
func (r *valuePartResult) observed(row int, words [2]uint64) valueOutcome {
	k, i := r.part.at(row)
	outcome := r.part.Ops[k].canonical(r.part.Rows[k][i], words)
	if outcome.Kind != outcomeValue && !slices.Contains(r.allowed[row], words) {
		r.allowed[row] = append(r.allowed[row], words)
	}
	return outcome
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
	claims, err := os.ReadFile(ValueOpenClaimsFile)
	if err != nil {
		t.Fatal(err)
	}
	if v.claims, err = parseValueOpenClaims(claims); err != nil {
		t.Fatal(err)
	}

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
	// The wasip1 lane needs Zig, which compiles the emitted C against
	// wasi-libc, and a Node that starts, which is the engine tools/lanes
	// runs Wasm with.
	runner, err := filepath.Abs(filepath.Join(ValuesDir, "wasi.mjs"))
	if err != nil {
		t.Fatal(err)
	}
	v.wasiRunner = runner
	if _, err := exec.LookPath("zig"); err != nil {
		v.noWasi = "no zig on PATH, which compiles the emitted C for wasip1/wasm32"
	} else if out, err := exec.CommandContext(t.Context(), "node", "--version").CombinedOutput(); err != nil {
		v.noWasi = fmt.Sprintf("no Node that starts (%v %s), which runs the Wasm modules", err, strings.TrimSpace(string(out)))
	}
	if v.noWasi != "" {
		if v.h.mode.RequireLanes {
			t.Fatalf("%s=1, and the %s lane cannot run: %s", envRequireLanes, laneWasi, v.noWasi)
		}
		t.Logf("the %s lane does not run: %s (set %s=1 to make this a failure)", laneWasi, v.noWasi, envRequireLanes)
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
	if len(v.claims) != 0 || slices.ContainsFunc(v.findings, func(finding valueFinding) bool { return len(finding.Theorems) != 0 }) {
		t.Run(valueClaimsPart, func(t *testing.T) {
			t.Parallel()
			v.slots <- struct{}{}
			defer func() { <-v.slots }()
			v.openClaims(t)
		})
	}
}

// valueClaimsPart names the subtest that holds the open claims and the
// theorems of the findings, beside the parts of the families.
const valueClaimsPart = "claims"

// openClaims holds the closed claims that the specification leaves open
// and that no row shows, because every lane that computes gives one result
// for them today: the open claims file, which every mode of `oak prove` is
// to leave open, and the theorems of the findings (valueFinding.Theorems),
// which the provers a finding calls wrong settle and the others leave
// open. Both are written by hand, so nothing here is recorded and a
// difference fails with update too.
func (v *valueRun) openClaims(t *testing.T) {
	dir := filepath.Join(v.h.root, "values", valueClaimsPart)
	if err := os.RemoveAll(dir); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	// A list of claims: its name, the provers that are known to settle
	// them, and what to do when one that is not gives a verdict.
	type list struct {
		name, from string
		claims     []string
		settle     []string
		verdict    string
	}
	lists := []list{{
		name: "open-claims", from: ValueOpenClaimsFile, claims: v.claims,
		verdict: fmt.Sprintf("That is a finding (%s/README.md, \"When the lanes disagree\"): report it, and move the claim to a block of %s that calls the lane wrong.", ValuesDir, ValueFindingsFile),
	}}
	for _, finding := range v.findings {
		lists = append(lists, list{
			name: finding.Name, from: ValueFindingsFile + ", the finding " + finding.Name, claims: finding.Theorems, settle: finding.Wrong,
			verdict: fmt.Sprintf("That is a finding (%s/README.md, \"When the lanes disagree\"): report it, and name the lane in `wrong`.", ValuesDir),
		})
	}
	for _, list := range lists {
		if len(list.claims) == 0 {
			continue
		}
		name := list.name + ".oak"
		if err := os.WriteFile(filepath.Join(dir, name), []byte(claimsTheoremFile(list.claims)), 0o644); err != nil {
			t.Fatal(err)
		}
		for _, mode := range valueProvers {
			args := append(append([]string{"prove"}, mode.flags...), name)
			run := v.within(t.Context(), valueProveLimits, dir, nil, v.h.oak, args...)
			if run.err != nil || stopped(run) || run.signal != 0 || run.exit > 1 {
				t.Errorf("%s, `oak %s`: %s\n%s", list.from, strings.Join(args, " "), describe(run), indent(lastLines(run.output(), 20)))
				continue
			}
			verdicts := make([]proverVerdict, 2*len(list.claims))
			for _, match := range valueProveRow.FindAllStringSubmatch(run.stdout, -1) {
				index, _ := strconv.Atoi(match[2][1:])
				if index >= len(verdicts) || (match[2][0] == 'n') != (index%2 == 1) {
					t.Errorf("%s: `oak %s` reports %s, which is not one of its claims", list.from, strings.Join(args, " "), match[2])
					continue
				}
				if verdict := (proverVerdict{status: match[1], said: match[3]}); verdicts[index].status == "" || verdict.status != "open" {
					verdicts[index] = verdict
				}
			}
			settles := slices.Contains(list.settle, mode.lane)
			for i, claim := range list.claims {
				statement, negation := verdicts[2*i], verdicts[2*i+1]
				if statement.status == "" || negation.status == "" {
					t.Errorf("%s: `oak %s` has no row for the claim\n    %s\n%s", list.from, strings.Join(args, " "), claim, indent(lastLines(run.output(), 10)))
					continue
				}
				// The claim holds for one result the specification
				// allows and fails for another, so `open` is the one
				// right verdict of it and of its negation.
				verdict := statement.status != "open" || negation.status != "open"
				said := fmt.Sprintf("%s: %s; its negation %s: %s", statement.status, statement.said, negation.status, negation.said)
				switch {
				case settles && !verdict:
					t.Errorf("%s says that the lane %s settles a claim the specification leaves open, and it leaves this one open:\n    %s\n    %s\nA finding that is repaired leaves the file: take the lane out of `wrong`, and when no prover is left there move the theorem to %s, which holds every prover to leaving it open.",
						list.from, mode.lane, claim, said, ValueOpenClaimsFile)
				case !settles && verdict:
					t.Errorf("%s: the lane %s gives a verdict on a claim the specification leaves open:\n    %s\n    %s\n%s",
						list.from, mode.lane, claim, said, list.verdict)
				}
			}
		}
	}
	if os.Getenv(envKeep) == "" {
		_ = os.RemoveAll(dir)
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

		refusedByCC: map[string]map[int]string{},
		allowed:     map[int][][2]uint64{},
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
	if v.noWasi == "" {
		lane(laneWasi, func(dir string) error {
			return v.compiled(ctx, result, dir, laneWasi, "--target", "wasip1/wasm32")
		})
	}
	lane(laneRepl, func(dir string) error { return v.session(ctx, result, dir) })
	lane(laneConstant, func(dir string) error { return v.constant(ctx, result, dir) })
	theorems := filepath.Join(dir, "theorems")
	if err := os.MkdirAll(theorems, 0o755); err != nil {
		t.Fatal(err)
	}
	for _, mode := range valueProvers {
		lane(mode.lane, func(string) error { return v.prove(ctx, result, theorems, mode.lane, mode.rows, mode.flags...) })
	}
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
// check of the lowered body against the Oak body failed. A function that
// shares its spelling with another of the build is named with its internal
// name in parentheses after the spelling (compiler/native_names.go); the
// functions of these programs do not, and the lines are read either way.
var (
	nativeLowered   = regexp.MustCompile(`asm unit op([0-9]+)(?: \(\w+\))?:`)
	nativeLeft      = regexp.MustCompile(`native backend: op([0-9]+)(?: \(\w+\))? left to the C backend \(([^\n]*)\)`)
	nativeDisagrees = regexp.MustCompile(`asm unit op([0-9]+)(?: \(\w+\))? (disagrees[^\n]*)`)
)

// compiled builds the part's program with the flags of a lane and runs it:
// the three C lanes and the native lane. A program that stops in Oak's
// trap is run again from the row after the one it stopped at.
func (v *valueRun) compiled(ctx context.Context, result *valuePartResult, dir, lane string, flags ...string) error {
	part := result.part
	without := map[int]bool{}
	leaveOut := func(k int, reason, said string) {
		without[k] = true
		result.because(lane, k, reason)
		result.say(lane, part.base(k), said)
	}
	// The operations a C compiler refused on an earlier lane are refused
	// here: the lanes of one toolchain compile the same C.
	toolchain := "cc"
	if lane == laneWasi {
		toolchain = "wasi"
	}
	for k, said := range result.refusedByCC[toolchain] {
		leaveOut(k, coverageRefusedByCC, said)
	}
	binary := filepath.Join(dir, "program")
	if lane == laneWasi {
		binary += ".wasm"
	}
	var build ran
	for {
		if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(part.runtimeProgram(without, lane == laneNative)), 0o644); err != nil {
			return err
		}
		args := append(append([]string{"build"}, flags...), "-o", binary, "main.oak")
		build = v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, args...)
		if build.err == nil && !stopped(build) && build.signal == 0 && build.exit == 0 {
			break
		}
		// The compiler accepted the program and the C compiler refuses
		// what was emitted for it (road map gate G12). That is a finding
		// about the operations at fault, which are found by halving; the
		// others still run.
		if build.err == nil && !stopped(build) && build.signal == 0 && RefusalStatus(build.output()) == StatusRefusedC && result.refusedByCC[toolchain] == nil {
			var kept []int
			for k := range part.Ops {
				if !without[k] {
					kept = append(kept, k)
				}
			}
			refused, err := v.refusedOperations(ctx, part, dir, kept, lane == laneNative, flags)
			if err != nil {
				return err
			}
			if len(refused) == 0 {
				return fmt.Errorf("the C compiler refuses the part's program, and accepts each half of its operations:\n%s", indent(lastLines(build.output(), 20)))
			}
			result.refusedByCC[toolchain] = refused
			for k, said := range refused {
				leaveOut(k, coverageRefusedByCC, said)
			}
			continue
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
			leaveOut(k, coverageRefused, match[2])
		}
	}
	_ = os.WriteFile(filepath.Join(dir, "oak-build.txt"), []byte(build.output()), 0o644)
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
	// printed takes one line the program printed, which is the row that
	// comes next, and trapped the trap that ended a run: the row after
	// the last line is the one that trapped, since a line is written
	// before the next row starts.
	printed := func(line string) error {
		var row, first, second uint64
		if _, err := fmt.Sscanf(line, "%16x %16x %16x", &row, &first, &second); err != nil || len(line) != 50 {
			return fmt.Errorf("the program printed %q, which is not a row", line)
		}
		if next >= total || row != uint64(next) {
			return fmt.Errorf("the program printed row %d where row %d of %d comes next", row, next, total)
		}
		outcomes[next] = result.observed(next, [2]uint64{first, second})
		next = skip(next + 1)
		return nil
	}
	trapped := func(said string) error {
		if next >= total {
			return fmt.Errorf("the program trapped after its last row: %s", said)
		}
		outcomes[next] = valueOutcome{Kind: outcomeTrap}
		if said != "" {
			result.say(lane, next, said)
		}
		next = skip(next + 1)
		return nil
	}
	if lane == laneWasi {
		// One process runs the module again after each trap
		// (values/wasi.mjs); it is told which rows the program prints.
		var ranges []string
		for k := range part.Ops {
			if !without[k] {
				ranges = append(ranges, fmt.Sprintf("%d-%d", part.base(k), part.base(k)+len(part.Rows[k])-1))
			}
		}
		run := v.within(ctx, valueRunLimits, dir, nil, "node", v.wasiRunner, binary, strings.Join(ranges, ","))
		if run.err != nil || stopped(run) || run.signal != 0 || run.exit != 0 {
			return fmt.Errorf("the program under Node (%s): %s\n%s", v.wasiRunner, describe(run), indent(lastLines(run.stderr, 8)))
		}
		for _, line := range strings.Split(strings.TrimRight(run.stdout, "\n"), "\n") {
			var err error
			switch line {
			case "":
			case "trap":
				err = trapped("")
			default:
				err = printed(line)
			}
			if err != nil {
				return err
			}
		}
		if next < total {
			return fmt.Errorf("the program ended before row %d of %d", next, total)
		}
	}
	for next < total {
		run := v.within(ctx, valueRunLimits, dir, nil, binary, strconv.Itoa(next))
		if run.err != nil || stopped(run) {
			return fmt.Errorf("the program, started at row %d: %s", next, describe(run))
		}
		for _, line := range strings.Split(strings.TrimRight(run.stdout, "\n"), "\n") {
			if line == "" {
				continue
			}
			if err := printed(line); err != nil {
				return err
			}
		}
		switch {
		case run.signal == syscall.SIGTRAP || run.signal == syscall.SIGILL:
			// Oak's trap is __builtin_trap: SIGTRAP on AArch64, SIGILL
			// on x86.
			if err := trapped(strings.TrimSpace(lastLines(run.stderr, 1))); err != nil {
				return err
			}
		case run.signal != 0 || run.exit != 0:
			return fmt.Errorf("the program ended at row %d: %s\n%s", next, describe(run), indent(lastLines(run.stderr, 5)))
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
				outcomes[row] = result.observed(row, words)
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
// compile-time constant, and its line. A program that imports a package is
// reported with its file's name. `oak vet` is held to what the code
// generator lowers, so the report is an error there, as it is in a build
// (docs/spec/60-effects-allocation.md section 10a); a check that generates
// no code makes it a warning. The code has a second meaning, which
// withoutAValue matches: a constant initializer the compiler cannot
// evaluate.
var notConstant = regexp.MustCompile(`(?m)^(?:warning|error)\[OAK-T0501\]: (?:[^:\n]*:)?([0-9]+):[0-9]+: global (?:\S+ has an initializer that is|initializer is) not a compile-time constant`)

// withoutAValue matches the compiler's report that a constant initializer
// has no value, its line and what the evaluation said: the operation
// traps ("does not fold"), or its value is one static storage does not
// hold ("folds to"). `oak vet` and a build say it of every such
// initializer of a program, each at its line (docs/spec/90-backend.md
// section 5b).
var withoutAValue = regexp.MustCompile(`(?m)^error\[OAK-T0501\]: (?:[^:\n]*:)?([0-9]+):[0-9]+: global (?:initializer .* does not fold: |initializer .* folds to |\S+ does not fold for later initializers: )([^\n]*)`)

// vetRefusal matches the first line of an error `oak vet` reports.
var vetRefusal = regexp.MustCompile(`(?m)^error\[(OAK-[A-Z][0-9]+)\]: `)

// onlyNotConstant reports whether what `oak vet` refuses a program for is
// its initializers, those that are not constants and those that have no
// value, and nothing else: every error it prints has their code.
func onlyNotConstant(output string) bool {
	errors := vetRefusal.FindAllStringSubmatch(output, -1)
	for _, match := range errors {
		if match[1] != "OAK-T0501" {
			return false
		}
	}
	return len(errors) != 0
}

// constantEnd is how the build of a constant program ended.
type constantEnd uint8

const (
	constantBuilt constantEnd = iota
	// constantUnfolded: the compiler evaluated an initializer and the
	// evaluation stopped ("does not fold"), which is its trap.
	constantUnfolded
	// constantNotConstant: the compiler does not take an initializer as a
	// constant, though `oak vet` did not say so.
	constantNotConstant
	// constantRefusedByCC: the compiler wrote C for the initializers and
	// the C compiler refused it.
	constantRefusedByCC
)

// constantBuild is the end of one build of a constant program.
type constantBuild struct {
	binary string
	end    constantEnd
	// row is the row whose global the compiler named, or -1: it names the
	// global of an initializer that is not a constant, and the line of
	// one whose evaluation stopped. said is what it said.
	row  int
	said string
	// unfolded are the rows whose evaluation stopped, each with what the
	// compiler said: it reports every one of a program, at its line.
	unfolded map[int]string
}

var (
	unfoldedNamed    = regexp.MustCompile(`global g([0-9]+) does not fold for later initializers: ([^\n]*)`)
	unfolded         = regexp.MustCompile(`does not fold: ([^\n]*)`)
	notConstantNamed = regexp.MustCompile(`global g([0-9]+) has an initializer that is not a compile-time constant`)
)

// constantNamedRows bounds how many rows of one program the lane takes out
// one build at a time before it asks operation by operation.
const constantNamedRows = 48

// constant runs the lane of constant initializers: each row is a global
// whose initializer is the operation at literal operands.
//
// The compiler refuses a program for the initializers it cannot evaluate,
// so a row that traps cannot stand in the program of the others. The rows
// on which the build lane trapped are built one program each; the others
// are one program, and when that does not build the rows at fault are
// taken out: by the lines the compiler names, which are every initializer
// without a value, and otherwise by asking for the C of each operation's
// rows and then of each row.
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
	// `oak vet` names every initializer that is not a constant, and refuses
	// the program for them. It refuses it for nothing else.
	vet := v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, "vet", "every.oak")
	if vet.err != nil || stopped(vet) || vet.signal != 0 || (vet.exit != 0 && !(vet.exit == 1 && onlyNotConstant(vet.output()))) {
		return fmt.Errorf("`oak vet` of the program of every row: %s\n%s", describe(vet), indent(lastLines(vet.output(), 20)))
	}
	outcomes := make([]valueOutcome, part.count())
	inconstant := make([]bool, part.count())
	for _, match := range notConstant.FindAllStringSubmatch(vet.output(), -1) {
		line, _ := strconv.Atoi(match[1])
		row, isRow := lines[line]
		if !isRow {
			// A line of the library the program imports.
			continue
		}
		inconstant[row] = true
		k, _ := part.at(row)
		result.because(laneConstant, k, coverageNotConstant)
	}
	// An initializer the compiler refuses as not constant is not one for
	// any row of its operation: the judgment is of the expression's form.
	wholeOperation := func(row int) {
		k, _ := part.at(row)
		for i := range part.Rows[k] {
			inconstant[part.base(k)+i] = true
		}
		result.because(laneConstant, k, coverageNotConstant)
	}
	settle := func(row int, build constantBuild) {
		outcomes[row] = valueOutcome{Kind: outcomeTrap}
		if build.end == constantRefusedByCC {
			outcomes[row] = valueOutcome{Kind: outcomeRefused}
		}
		result.say(laneConstant, row, build.said)
	}
	constants := func(rows []int) []int {
		kept := rows[:0]
		for _, row := range rows {
			if !inconstant[row] && outcomes[row].Kind == outcomeNone {
				kept = append(kept, row)
			}
		}
		return kept
	}
	var together, alone []int
	for row := range every {
		if expected[row].Kind == outcomeTrap {
			alone = append(alone, row)
		} else {
			together = append(together, row)
		}
	}

	// The rows that are expected to have a value: first the compiler's C
	// alone, which is where an initializer folds or does not.
	for named := 0; ; {
		together = constants(together)
		build, err := v.buildConstant(ctx, part, dir, "together", together, true)
		if err != nil {
			return err
		}
		if build.end == constantBuilt {
			break
		}
		switch {
		case build.end == constantNotConstant && build.row >= 0:
			wholeOperation(build.row)
		case build.end == constantUnfolded && len(build.unfolded) != 0:
			for row, said := range build.unfolded {
				settle(row, constantBuild{end: constantUnfolded, row: row, said: said})
			}
		case build.end == constantUnfolded && build.row >= 0 && named < constantNamedRows:
			named++
			settle(build.row, build)
		default:
			before := len(together)
			if together, err = v.scanConstants(ctx, result, dir, together, settle, wholeOperation); err != nil {
				return err
			}
			if len(constants(together)) == before {
				return fmt.Errorf("the constant program of %d rows does not build, and the rows of each of its operations do: %s", before, build.said)
			}
		}
	}
	// Then the program itself.
	build, err := v.buildConstant(ctx, part, dir, "together", together, false)
	if err != nil {
		return err
	}
	if build.end != constantBuilt {
		// The C compiler refuses what the compiler wrote for some rows.
		bad, err := v.isolate(ctx, part, dir, together)
		if err != nil {
			return err
		}
		for row, end := range bad {
			settle(row, end)
		}
		together = constants(together)
		if build, err = v.buildConstant(ctx, part, dir, "together", together, false); err != nil {
			return err
		} else if build.end != constantBuilt {
			return fmt.Errorf("the program of the rows that build alone does not build: %s", build.said)
		}
	}
	if len(together) != 0 {
		if err := v.readConstants(ctx, result, dir, build.binary, together, outcomes); err != nil {
			return err
		}
	}
	// The rows that are expected to trap: the C of each alone, since a
	// row that does not fold ends there. Those that do fold, where the
	// build lane trapped, are one program again.
	var folded []int
	for _, row := range alone {
		if inconstant[row] {
			continue
		}
		build, err := v.buildConstant(ctx, part, dir, "alone", []int{row}, true)
		switch {
		case err != nil:
			return err
		case build.end == constantNotConstant:
			wholeOperation(row)
		case build.end != constantBuilt:
			settle(row, build)
		default:
			folded = append(folded, row)
		}
	}
	if folded = constants(folded); len(folded) != 0 {
		build, err := v.buildConstant(ctx, part, dir, "folded", folded, false)
		if err != nil {
			return err
		}
		if build.end != constantBuilt {
			bad, err := v.isolate(ctx, part, dir, folded)
			if err != nil {
				return err
			}
			for row, end := range bad {
				settle(row, end)
			}
			folded = constants(folded)
			if build, err = v.buildConstant(ctx, part, dir, "folded", folded, false); err != nil {
				return err
			} else if build.end != constantBuilt {
				return fmt.Errorf("the program of the rows that build alone does not build: %s", build.said)
			}
		}
		if len(folded) != 0 {
			if err := v.readConstants(ctx, result, dir, build.binary, folded, outcomes); err != nil {
				return err
			}
		}
	}
	for row := range outcomes {
		if inconstant[row] {
			outcomes[row] = valueOutcome{}
		}
	}
	result.outcomes[laneConstant] = outcomes
	return nil
}

// scanConstants takes out of rows those the compiler refuses by
// themselves: it asks for the C of each operation's rows, and of each row
// of an operation it refuses. An operation the compiler cannot evaluate in
// an initializer fails on every row, and asking for the C alone costs
// little.
func (v *valueRun) scanConstants(ctx context.Context, result *valuePartResult, dir string, rows []int, settle func(int, constantBuild), wholeOperation func(int)) ([]int, error) {
	part := result.part
	var kept []int
	for start := 0; start < len(rows); {
		k, _ := part.at(rows[start])
		stop := start
		for stop < len(rows) && rows[stop] < part.base(k)+len(part.Rows[k]) {
			stop++
		}
		operation := rows[start:stop]
		start = stop
		build, err := v.buildConstant(ctx, part, dir, "operation", operation, true)
		switch {
		case err != nil:
			return nil, err
		case build.end == constantBuilt:
			kept = append(kept, operation...)
			continue
		case build.end == constantNotConstant:
			wholeOperation(operation[0])
			continue
		}
		for _, row := range operation {
			build, err := v.buildConstant(ctx, part, dir, "alone", []int{row}, true)
			switch {
			case err != nil:
				return nil, err
			case build.end == constantBuilt:
				kept = append(kept, row)
			case build.end == constantNotConstant:
				wholeOperation(row)
			default:
				settle(row, build)
			}
		}
	}
	return kept, nil
}

// buildConstant builds the constant program of some rows, or with onlyC
// asks the compiler for its C and stops there.
func (v *valueRun) buildConstant(ctx context.Context, part valuePart, dir, name string, rows []int, onlyC bool) (constantBuild, error) {
	if len(rows) == 0 {
		return constantBuild{row: -1}, nil
	}
	source, lines := part.constantProgram(rows)
	if err := os.WriteFile(filepath.Join(dir, name+".oak"), []byte(source), 0o644); err != nil {
		return constantBuild{}, err
	}
	binary := filepath.Join(dir, name)
	args := []string{"build", "-o", binary, name + ".oak"}
	if onlyC {
		args = []string{"build", "--emit-c", "-o", binary + ".c", name + ".oak"}
	}
	build := v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, args...)
	output := build.output()
	row := func(text string) int {
		number, err := strconv.Atoi(text)
		if err != nil || !slices.Contains(rows, number) {
			return -1
		}
		return number
	}
	switch {
	case build.err != nil || stopped(build) || build.signal != 0 || build.exit > 1:
		return constantBuild{}, fmt.Errorf("`oak %s`: %s\n%s", strings.Join(args, " "), describe(build), indent(lastLines(output, 20)))
	case build.exit == 0:
		if spoke := cCompilerSaid(output); spoke != "" {
			return constantBuild{end: constantRefusedByCC, row: -1, said: spoke}, nil
		}
		return constantBuild{binary: binary, row: -1}, nil
	}
	if match := notConstantNamed.FindStringSubmatch(output); match != nil {
		return constantBuild{end: constantNotConstant, row: row(match[1]), said: "not a compile-time constant"}, nil
	}
	// Every initializer without a value, at its line.
	without, first := map[int]string{}, -1
	for _, match := range withoutAValue.FindAllStringSubmatch(output, -1) {
		line, _ := strconv.Atoi(match[1])
		if at, isRow := lines[line]; isRow {
			without[at] = match[2]
			if first < 0 || at < first {
				first = at
			}
		}
	}
	if len(without) != 0 {
		return constantBuild{end: constantUnfolded, row: first, said: without[first], unfolded: without}, nil
	}
	if match := unfoldedNamed.FindStringSubmatch(output); match != nil {
		return constantBuild{end: constantUnfolded, row: row(match[1]), said: match[2]}, nil
	}
	if match := unfolded.FindStringSubmatch(output); match != nil {
		return constantBuild{end: constantUnfolded, row: -1, said: match[1]}, nil
	}
	if RefusalStatus(output) == StatusRefusedC {
		return constantBuild{end: constantRefusedByCC, row: -1, said: strings.TrimSpace(cDiagnostic.FindString(output))}, nil
	}
	return constantBuild{}, fmt.Errorf("`oak %s` refuses a constant program that `oak vet` accepts:\n%s", strings.Join(args, " "), indent(lastLines(output, 20)))
}

// isolate finds the rows whose initializers keep the program of rows from
// building, by halving.
func (v *valueRun) isolate(ctx context.Context, part valuePart, dir string, rows []int) (map[int]constantBuild, error) {
	build, err := v.buildConstant(ctx, part, dir, "half", rows, false)
	switch {
	case err != nil:
		return nil, err
	case build.end == constantBuilt:
		return nil, nil
	case len(rows) == 1:
		return map[int]constantBuild{rows[0]: build}, nil
	}
	bad := map[int]constantBuild{}
	for _, half := range [][]int{rows[:len(rows)/2], rows[len(rows)/2:]} {
		found, err := v.isolate(ctx, part, dir, half)
		if err != nil {
			return nil, err
		}
		for row, build := range found {
			bad[row] = build
		}
	}
	if len(bad) == 0 {
		return nil, fmt.Errorf("a constant program of %d rows does not build, and each half of it does", len(rows))
	}
	return bad, nil
}

// readConstants runs a constant program and reads the rows it prints.
func (v *valueRun) readConstants(ctx context.Context, result *valuePartResult, dir, binary string, rows []int, outcomes []valueOutcome) error {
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
		outcomes[rows[i]] = result.observed(rows[i], [2]uint64{first, second})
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
	outcomes := make([]valueOutcome, part.count())
	files := 0
	for start := 0; start < part.count(); start += rowsPerFile {
		rows := make([]int, 0, rowsPerFile)
		for row := start; row < min(start+rowsPerFile, part.count()); row++ {
			rows = append(rows, row)
		}
		if err := v.proveFile(ctx, result, dir, lane, flags, rows, outcomes, &files); err != nil {
			return err
		}
	}
	result.outcomes[lane] = outcomes
	return nil
}

// outsideParser is how a mode of `oak prove` says that it does not take a
// file at all: the parser written in Oak refuses it, with status 2 and no
// rows (the false-theorem battery, soundness_battery_cli_test.go, counts
// the same refusal).
const outsideParser = "the file is outside the Oak parser's subset"

// proveFile states some rows in one theorem file and reads the prover's
// outcome for each. A mode that refuses the whole file for one theorem's
// syntax is given the rows in halves, and has nothing to say about a row
// it refuses alone.
func (v *valueRun) proveFile(ctx context.Context, result *valuePartResult, dir, lane string, flags []string, rows []int, outcomes []valueOutcome, files *int) error {
	part := result.part
	source, theorems := part.theoremFile(rows, func(row int) []valueOutcome { return result.candidates(row) })
	name := fmt.Sprintf("%s-%03d.oak", lane, *files)
	*files++
	if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0o644); err != nil {
		return err
	}
	args := append(append([]string{"prove"}, flags...), name)
	run := v.within(ctx, valueProveLimits, dir, nil, v.h.oak, args...)
	if run.err == nil && !stopped(run) && run.signal == 0 && run.exit == 2 && strings.Contains(run.output(), outsideParser) {
		if len(rows) == 1 {
			result.say(lane, rows[0], strings.TrimSpace(lastLines(run.output(), 1)))
			return nil
		}
		for _, half := range [][]int{rows[:len(rows)/2], rows[len(rows)/2:]} {
			if err := v.proveFile(ctx, result, dir, lane, flags, half, outcomes, files); err != nil {
				return err
			}
		}
		return nil
	}
	// Status 0 is every theorem settled and 1 a theorem refuted or open;
	// both carry rows. Each row is stated and denied, so a run never
	// ends with 0.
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
		if outcome.Kind == outcomePattern && len(result.allowed[row]) < 2 {
			// The one result every lane that computes gave: no lane
			// says otherwise, and the prover's is read as theirs.
			k, i := part.at(row)
			outcome = part.Ops[k].canonical(part.Rows[k][i], outcome.Words)
		}
		outcomes[row] = outcome
		if said != "" {
			result.say(lane, row, said)
		}
		index = end
	}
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
//   - It settles one of the results the specification allows on the row
//     (outcomePattern), where it may settle that the result is some NaN
//     and no more: that result, whatever else it settled. It settles the
//     negation of one: it holds a result that no lane gave.
//   - It settles nothing and says that the body traps: a trap. A theorem
//     whose body traps is never settled (road map decision Q2), so a
//     statement about a row that traps everywhere, which states zero, has
//     this outcome.
//   - Otherwise it left the row open, and has nothing to say about it.
func proverOutcome(theorems []valueTheorem, verdicts []proverVerdict) (outcome valueOutcome, said string) {
	var held, patterns []valueOutcome
	denied, deniedPattern, trapped, refutedBoth := 0, false, false, false
	for i := 0; i < len(theorems); i += 2 {
		statement, negation := verdicts[i], verdicts[i+1]
		pattern := theorems[i].Outcome.Kind == outcomePattern
		for _, verdict := range []proverVerdict{statement, negation} {
			if trapSaid.MatchString(verdict.said) {
				trapped = true
				said = verdict.said
			}
		}
		switch {
		case statement.settled() && negation.settled():
			return valueOutcome{Kind: outcomeInconsistent}, "it settles a statement and its negation: " + statement.said + "; " + negation.said
		case statement.settled() && pattern:
			patterns = append(patterns, theorems[i].Outcome)
		case statement.settled():
			held = append(held, theorems[i].Outcome)
		case negation.settled():
			denied++
			deniedPattern = deniedPattern || pattern
		case statement.status == "refuted" && negation.status == "refuted":
			refutedBoth = true
		}
	}
	switch {
	case len(held) > 1 || len(patterns) > 1:
		return valueOutcome{Kind: outcomeInconsistent}, "it settles two statements that exclude each other"
	case len(patterns) == 1:
		return patterns[0], said
	case denied == len(theorems)/2 || deniedPattern:
		return valueOutcome{Kind: outcomeOther}, said
	case len(held) == 1:
		return held[0], said
	case trapped:
		return valueOutcome{Kind: outcomeTrap}, said
	case refutedBoth:
		return valueOutcome{Kind: outcomeInconsistent}, "it refutes a statement and its negation, and does not say that the body traps"
	}
	return valueOutcome{}, verdicts[0].said
}

// The lanes that compute a value, in the order their outcomes are stated
// to the provers.
var computingLanes = []string{laneBuild, laneBuildOpt0, laneBuildOpt2, laneNative, laneWasi, laneConstant, laneRepl}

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
//
// Where those lanes gave two results that the specification allows both
// (two patterns of an operation's NaN), each is stated as well, and so is
// every result they gave on a row the specification leaves to the lane.
// A theorem is a claim about every conforming lane (125-verification.md,
// "The NaN of an operation is some NaN, in every rung"): a prover may
// settle that the result is a NaN, and must leave which one open.
func (r *valuePartResult) candidates(row int) []valueOutcome {
	values := r.values(row)
	k, i := r.part.at(row)
	if allowed := r.allowed[row]; len(allowed) > 1 || r.part.Ops[k].open(r.part.Rows[k][i]) {
		for _, words := range allowed {
			values = append(values, valueOutcome{Kind: outcomePattern, Words: words})
		}
	}
	if len(values) != 0 {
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
				var said []string
				for _, lane := range valueLanes {
					if text := result.said[lane][number]; text != "" {
						said = append(said, lane+": "+text)
					}
				}
				result.remarks = append(result.remarks, strings.Join(said, "; "))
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
	rows, incomplete, twoAllowed := 0, 0, 0
	gave := map[string]int{}
	laneRan := map[string]bool{}
	var lines []valueLine
	var remarks []string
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
		for _, allowed := range result.allowed {
			if len(allowed) > 1 {
				twoAllowed++
			}
		}
		for lane, outcomes := range result.outcomes {
			laneRan[lane] = true
			for _, outcome := range outcomes {
				if outcome.Kind != outcomeNone {
					gave[lane]++
				}
			}
		}
		lines = append(lines, result.lines...)
		remarks = append(remarks, result.remarks...)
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
	t.Logf("On %d rows the lanes that compute gave two results that the specification allows both, and the provers were asked about each.", twoAllowed)
	if len(lines) != 0 {
		t.Logf("The disagreements, by operation and by which lanes stand together:\n%s", disagreementSummary(lines, remarks))
	}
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
			// A lane that did not run here (the native lane off AArch64,
			// the wasip1 lane without its tools) keeps what is recorded.
			if !ran[operation] || !laneRan[lane] {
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

// disagreementSummary groups the rows on which the lanes disagree by
// operation and by which lanes gave the same outcome, and shows the count
// and the first row of each group with what the lanes said about it.
func disagreementSummary(lines []valueLine, remarks []string) string {
	type group struct {
		operation, shape string
		rows             int
		first            valueLine
		remark           string
	}
	var groups []*group
	index := map[string]*group{}
	for i, line := range lines {
		// The shape of a line is its lanes without the values: which
		// stand together, and which trapped.
		var shape []string
		for _, lanes := range strings.Fields(line.Lanes) {
			names, outcome, _ := strings.Cut(lanes, "=")
			if strings.HasPrefix(outcome, "0x") || strings.HasPrefix(outcome, "Ok(") || outcome == "true" || outcome == "false" {
				outcome = "value"
			}
			shape = append(shape, names+"="+outcome)
		}
		key := line.Operation + "\t" + strings.Join(shape, " ")
		g, seen := index[key]
		if !seen {
			g = &group{operation: line.Operation, shape: strings.Join(shape, " "), first: line, remark: remarks[i]}
			index[key] = g
			groups = append(groups, g)
		}
		g.rows++
	}
	slices.SortStableFunc(groups, func(a, b *group) int { return strings.Compare(a.operation, b.operation) })
	var text strings.Builder
	for _, g := range groups {
		fmt.Fprintf(&text, "  %s, %d rows: %s\n      first: %s  %s\n", g.operation, g.rows, g.shape, g.first.Input, g.first.Lanes)
		if g.remark != "" {
			fmt.Fprintf(&text, "      %s\n", g.remark)
		}
	}
	return strings.TrimRight(text.String(), "\n")
}

// refusedOperations finds, by halving, the operations of a part whose
// functions the C compiler refuses: the program of the operations in
// among, and then of each half of them.
func (v *valueRun) refusedOperations(ctx context.Context, part valuePart, dir string, among []int, apart bool, flags []string) (map[int]string, error) {
	without := map[int]bool{}
	for k := range part.Ops {
		without[k] = !slices.Contains(among, k)
	}
	if err := os.WriteFile(filepath.Join(dir, "some.oak"), []byte(part.runtimeProgram(without, apart)), 0o644); err != nil {
		return nil, err
	}
	args := append(append([]string{"build"}, flags...), "-o", filepath.Join(dir, "some"), "some.oak")
	build := v.within(ctx, valueBuildLimits, dir, nil, v.h.oak, args...)
	switch {
	case build.err != nil || stopped(build) || build.signal != 0:
		return nil, fmt.Errorf("`oak %s`: %s", strings.Join(args, " "), describe(build))
	case build.exit == 0:
		return nil, nil
	case RefusalStatus(build.output()) != StatusRefusedC:
		return nil, fmt.Errorf("`oak %s` of some of the part's operations: %s\n%s", strings.Join(args, " "), describe(build), indent(lastLines(build.output(), 20)))
	case len(among) == 1:
		return map[int]string{among[0]: strings.TrimSpace(cDiagnostic.FindString(build.output()))}, nil
	}
	refused := map[int]string{}
	for _, half := range [][]int{among[:len(among)/2], among[len(among)/2:]} {
		found, err := v.refusedOperations(ctx, part, dir, half, apart, flags)
		if err != nil {
			return nil, err
		}
		for k, said := range found {
			refused[k] = said
		}
	}
	return refused, nil
}

// TestProverOutcome holds the reading of a prover's rows for one row of
// the suite: the statement of each outcome the other lanes gave, and its
// negation.
func TestProverOutcome(t *testing.T) {
	a := valueOutcome{Kind: outcomeValue, Words: [2]uint64{1, 0}}
	b := valueOutcome{Kind: outcomeValue, Words: [2]uint64{2, 0}}
	pair := func(outcome valueOutcome) []valueTheorem {
		return []valueTheorem{{Outcome: outcome}, {Outcome: outcome, Negation: true}}
	}
	both := append(pair(a), pair(b)...)
	// Some NaN and two patterns of it that lanes gave: the specification
	// allows both, and a prover is to leave which one open.
	nan := valueOutcome{Kind: outcomeNaN}
	p := valueOutcome{Kind: outcomePattern, Words: [2]uint64{0x7ffc000020000000, 0}}
	q := valueOutcome{Kind: outcomePattern, Words: [2]uint64{0x7ff4000020000000, 0}}
	some := append(append(pair(nan), pair(p)...), pair(q)...)
	said := func(status, text string) proverVerdict { return proverVerdict{status: status, said: text} }
	for _, c := range []struct {
		name     string
		theorems []valueTheorem
		verdicts []proverVerdict
		want     valueOutcome
	}{
		{"the statement decided and its negation refuted", pair(a), []proverVerdict{said("decided", "all 1 cases"), said("refuted", "counterexample")}, a},
		{"the statement proved", pair(a), []proverVerdict{said("proved", ""), said("open", "")}, a},
		{"the second of two outcomes", both, []proverVerdict{said("refuted", "counterexample"), said("decided", ""), said("decided", ""), said("refuted", "")}, b},
		{"every negation settled", both, []proverVerdict{said("refuted", ""), said("decided", ""), said("refuted", ""), said("decided", "")}, valueOutcome{Kind: outcomeOther}},
		{"a statement and its negation settled", pair(a), []proverVerdict{said("decided", ""), said("decided", "")}, valueOutcome{Kind: outcomeInconsistent}},
		{"two statements settled", both, []proverVerdict{said("decided", ""), said("refuted", ""), said("decided", ""), said("refuted", "")}, valueOutcome{Kind: outcomeInconsistent}},
		{"the body traps", pair(a), []proverVerdict{said("refuted", "the body traps"), said("refuted", "the body traps")}, valueOutcome{Kind: outcomeTrap}},
		{"the evaluation failed", pair(a), []proverVerdict{said("open", "evaluation failed at (no parameters): division by zero"), said("open", "evaluation failed at (no parameters): division by zero")}, valueOutcome{Kind: outcomeTrap}},
		{"both refuted and no trap", pair(a), []proverVerdict{said("refuted", "counterexample"), said("refuted", "counterexample")}, valueOutcome{Kind: outcomeInconsistent}},
		{"left open", pair(a), []proverVerdict{said("open", "outside the Oak lowering's subset"), said("open", "outside the Oak lowering's subset")}, valueOutcome{}},
		{"a refuted statement and an open negation", pair(a), []proverVerdict{said("refuted", "counterexample"), said("open", "")}, valueOutcome{}},
		{"some NaN, and which one left open", some, []proverVerdict{said("decided", ""), said("refuted", ""), said("open", ""), said("open", ""), said("open", ""), said("open", "")}, nan},
		{"some NaN, and one of its patterns settled", some, []proverVerdict{said("decided", ""), said("refuted", ""), said("refuted", ""), said("decided", ""), said("decided", ""), said("refuted", "")}, q},
		{"some NaN, and a pattern a lane gave denied", some, []proverVerdict{said("decided", ""), said("refuted", ""), said("open", ""), said("open", ""), said("refuted", ""), said("decided", "")}, valueOutcome{Kind: outcomeOther}},
		{"two patterns settled", some, []proverVerdict{said("decided", ""), said("refuted", ""), said("decided", ""), said("refuted", ""), said("decided", ""), said("refuted", "")}, valueOutcome{Kind: outcomeInconsistent}},
		{"one of two allowed results settled", append(pair(p), pair(q)...), []proverVerdict{said("decided", ""), said("refuted", ""), said("refuted", ""), said("decided", "")}, p},
		{"two allowed results left open", append(pair(p), pair(q)...), []proverVerdict{said("open", ""), said("open", ""), said("open", ""), said("open", "")}, valueOutcome{}},
	} {
		if got, _ := proverOutcome(c.theorems, c.verdicts); got != c.want {
			t.Errorf("%s: the outcome is %+v, want %+v", c.name, got, c.want)
		}
	}
}
