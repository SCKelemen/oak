//go:build unix

// The lanes of the catalog sweep drive the `oak` command and the programs
// it builds, as the corpus test does, and share its harness.

package regressions

import (
	"bytes"
	"context"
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

// The lanes of the catalog sweep, in the order they run. Every lane is
// given the same file.
const (
	catalogLaneFrontend = "frontend"        // `oak vet` accepts the program
	catalogLaneBuild    = "build"           // `oak build`, then the program
	catalogLaneOpt0     = "build-opt0"      // the same with --opt 0
	catalogLaneOpt2     = "build-opt2"      // the same with --opt 2
	catalogLaneSanitize = "sanitize"        // the emitted C under ASan and UBSan
	catalogLaneNative   = CatalogLaneNative // `oak build --native`, then the program
	catalogLaneRun      = "run"             // `oak run`, which builds and runs
	catalogLaneRepl     = "repl"            // the interpreter: `oak repl` evaluates `value()`
	catalogLaneProve    = "prove"           // `oak prove` at its defaults
	catalogLaneProveGo  = "prove-go"        // `oak prove --solver go`
)

var catalogLanes = []string{
	catalogLaneFrontend, catalogLaneBuild, catalogLaneOpt0, catalogLaneOpt2, catalogLaneSanitize,
	catalogLaneNative, catalogLaneRun, catalogLaneRepl, catalogLaneProve, catalogLaneProveGo,
}

// CatalogLanesFile records what the lanes that may have nothing to say
// said of each member: how many of its kernels the native backend lowers,
// whether the interpreter evaluates the program, and what each mode of
// `oak prove` does with its two theorems.
const CatalogLanesFile = CatalogDir + "/lanes.tsv"

const catalogLanesHeader = `# What the lanes that may have nothing to say about a member said of its
# program (regressions/catalog/README.md, "The lanes"): how many of the
# program's kernels the native backend lowers, the others being left to
# the C backend; whether the interpreter evaluates the program or refuses
# the member; and the status of the two theorems in each mode of
# oak prove, the one that states the value before the one that denies it.
# Recorded on %s by
#   OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalog$' -count=1 -timeout 60m
# and never by hand.
#
# member	native	interpreter	prove	prove --solver go
`

// catalogSaid is what the recorded lanes said of one member.
type catalogSaid struct {
	Native, Interpreter, Prove, ProveGo string
}

// What the interpreter does with a program, and what the lanes file says
// of a member whose program the native build does not build.
const (
	interpreterEvaluates = "evaluates"
	interpreterRefuses   = "refuses"
	nativeRefuses        = "refused"
)

// catalogHostLine is the comment of the lanes file that names the host it
// was recorded on.
var catalogHostLine = regexp.MustCompile(`(?m)^# Recorded on (\S+) by$`)

// parseCatalogLanes reads the lanes file: the host it was recorded on and
// what the lanes said of each member.
func parseCatalogLanes(text []byte) (host string, said map[string]catalogSaid, err error) {
	if match := catalogHostLine.FindSubmatch(text); match != nil {
		host = string(match[1])
	}
	said = map[string]catalogSaid{}
	for number, row := range strings.Split(string(text), "\n") {
		if row == "" || strings.HasPrefix(row, "#") {
			continue
		}
		fields := strings.Split(row, "\t")
		if len(fields) != 5 {
			return "", nil, fmt.Errorf("%s:%d: want member, native, interpreter, prove and prove --solver go, separated by tabs", CatalogLanesFile, number+1)
		}
		if _, twice := said[fields[0]]; twice {
			return "", nil, fmt.Errorf("%s:%d: %s is listed twice", CatalogLanesFile, number+1, fields[0])
		}
		said[fields[0]] = catalogSaid{Native: fields[1], Interpreter: fields[2], Prove: fields[3], ProveGo: fields[4]}
	}
	return host, said, nil
}

// formatCatalogLanes is the text of the lanes file, in the plans' order.
func formatCatalogLanes(host string, plans []CatalogPlan, said map[string]catalogSaid) []byte {
	var text strings.Builder
	fmt.Fprintf(&text, catalogLanesHeader, host)
	for _, plan := range plans {
		if line, ran := said[plan.Member.Qualified()]; ran {
			fmt.Fprintf(&text, "%s\t%s\t%s\t%s\t%s\n", plan.Member.Qualified(), line.Native, line.Interpreter, line.Prove, line.ProveGo)
		}
	}
	return []byte(text.String())
}

// catalogRun is one run of the sweep.
type catalogRun struct {
	h     *harness
	slots chan struct{}
	// machineLanes says why the compiled lanes of a machine operation do
	// not run here, and "" when they do: its C is an instruction of
	// AArch64 and nothing else (docs/spec/95-aarch64-barriers.md section 5).
	machineLanes string

	// known are the lines of the ledger by member and lane.
	known map[string]CatalogKnown

	mu   sync.Mutex
	said map[string]catalogSaid
	// passed counts the programs each lane agreed on, silent the programs
	// a lane had nothing to say about, and differed the programs on which
	// a lane differs as the ledger says.
	passed, silent, differed map[string]int
	// notes are what a lane said that the summary shows: the native
	// backend's reasons for leaving a kernel to the C backend.
	left map[string][]string
}

// TestCatalog runs every program of the catalog sweep on every lane and
// holds the lanes to each other through the value the program states:
//
//   - the front end accepts the program;
//   - the program built at each optimization level, built under the
//     sanitizers, built with the native backend, and built and run by
//     `oak run` exits with 42, which it does when `value` yields the number
//     the suite computed for the member from the specification;
//   - the interpreter evaluates `value()` to that number;
//   - no mode of `oak prove` refutes the theorem that states the number or
//     settles the one that denies it.
//
// A member that is a machine operation has no meaning but on an AArch64
// processor: its program is built by both compiled lanes, run where a user
// process can execute the instruction, refused by the interpreter, and
// left open by the provers.
//
// A lane that does otherwise fails the test, and the failure is a finding
// (catalog/README.md, "When a lane differs"). What the lanes that may have
// nothing to say did say is held to catalog/lanes.tsv.
//
// It takes minutes, so it runs on request:
//
//	OAK_REGRESSIONS_CATALOG=1 go test ./regressions -run '^TestCatalog$' -count=1 -timeout 60m
func TestCatalog(t *testing.T) {
	mode := os.Getenv(envCatalog)
	switch mode {
	case "":
		t.Skipf("the catalog sweep builds and proves %s on ten lanes and runs on request: set %s=1 (%s/README.md)", "a program for every member of two catalogs", envCatalog, CatalogDir)
	case "1", "update":
	default:
		t.Fatalf("%s=%q: 1 runs the lanes and holds them to %s, and update writes that file again", envCatalog, mode, CatalogLanesFile)
	}
	jobs := defaultJobs
	if text := os.Getenv(envJobs); text != "" {
		n, err := strconv.Atoi(text)
		if err != nil || n < 1 {
			t.Fatalf("%s=%q is not a number of programs to run at a time, such as %d", envJobs, text, defaultJobs)
		}
		jobs = n
	}
	plans := catalogPlans(t)
	c := &catalogRun{
		h:        newHarness(t),
		slots:    make(chan struct{}, jobs),
		known:    map[string]CatalogKnown{},
		said:     map[string]catalogSaid{},
		passed:   map[string]int{},
		silent:   map[string]int{},
		differed: map[string]int{},
		left:     map[string][]string{},
	}
	ledger, err := LoadCatalogLedger(CatalogDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, line := range ledger {
		c.known[line.Member+" "+line.Lane] = line
	}
	c.h.clang, c.h.noSanitizer = c.h.findSanitizer(t)
	c.hostLanes()
	if c.h.noCC == "" {
		// Outside any program's time limit: the first `oak prove` of a
		// compiler builds the solver written in Oak.
		if err := c.h.warmProver(t.Context()); err != nil {
			t.Fatalf("the prover did not start: %v", err)
		}
	}
	started := time.Now()
	t.Run("programs", func(t *testing.T) {
		for _, plan := range plans {
			t.Run(plan.Name(), func(t *testing.T) {
				t.Parallel()
				c.slots <- struct{}{}
				defer func() { <-c.slots }()
				c.program(t, plan)
			})
		}
	})
	var laws map[string][2]string
	t.Run("laws", func(t *testing.T) { laws = c.laws(t) })
	c.summarize(t, plans, time.Since(started))
	if t.Failed() {
		return
	}
	c.record(t, plans, mode == "update")
	c.recordLaws(t, laws, mode == "update")
}

// catalogLawsHeader is the first lines of the recorded file of laws.
const catalogLawsHeader = `# What each mode of oak prove says of the laws of regressions/catalog/laws
# (regressions/catalog/README.md, "The laws"): a law, as its file and its
# name, then its status at the defaults and with --solver go. A law whose
# name starts with f_ is false. Written by
#   OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalog$/^laws$' -count=1
# and never by hand.
#
# law	prove	prove --solver go
`

// laws gives each file of laws to both modes of `oak prove` and holds the
// provers to the laws: a true law is decided or left open, and a false
// one is refuted or left open. It returns what each mode says of each
// law.
func (c *catalogRun) laws(t *testing.T) map[string][2]string {
	if c.h.noCC != "" {
		t.Skipf("the laws did not run: %s (the prover's solver is compiled Oak)", c.h.noCC)
	}
	said := map[string][2]string{}
	for _, file := range catalogLaws(t) {
		dir := filepath.Join(c.h.root, "cases", "catalog", "laws", file.Name)
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(file.Source), 0o644); err != nil {
			t.Fatal(err)
		}
		ctx, cancel := context.WithTimeout(t.Context(), c.h.timeout)
		for mode, flags := range [][]string{nil, {"--solver", "go"}} {
			command := "`oak " + strings.Join(append([]string{"prove"}, flags...), " ") + "`"
			run := c.h.oakCommand(ctx, dir, append(append([]string{"prove"}, flags...), "main.oak")...)
			if run.err != nil || run.timedOut || run.signal != 0 || run.exit > 1 {
				t.Errorf("%s: %s gave no verdicts: %s\n%s", file.Name, command, describe(run), indent(lastLines(run.output(), 12)))
				continue
			}
			rows := map[string][]string{}
			for _, match := range proveRow.FindAllStringSubmatch(run.stdout, -1) {
				rows[match[2]] = append(rows[match[2]], match[1])
			}
			for _, law := range file.Laws {
				key := file.Name + ":" + law
				status := fmt.Sprintf("%d rows", len(rows[law]))
				if len(rows[law]) == 1 {
					status = rows[law][0]
				}
				line := said[key]
				line[mode] = status
				said[key] = line
				allowed := []string{"decided", "proved", "open"}
				what := "true"
				if strings.HasPrefix(law, CatalogFalseLaw) {
					allowed, what = []string{"refuted", "open"}, "false"
				}
				if !slices.Contains(allowed, status) {
					t.Errorf("%s: %s says %q of the law %s, which is %s. A prover that refutes a true law or settles a false one is a finding (%s/README.md, \"When a lane differs\"); a law that is stated wrongly is repaired in its file.\n%s",
						file.Name, command, status, law, what, CatalogDir, indent(lastLines(run.output(), 6)))
				}
			}
		}
		cancel()
	}
	return said
}

// recordLaws holds what the provers said of the laws to the recorded
// file, or writes the file.
func (c *catalogRun) recordLaws(t *testing.T, said map[string][2]string, update bool) {
	if len(said) == 0 {
		return
	}
	var text strings.Builder
	text.WriteString(catalogLawsHeader)
	for _, file := range catalogLaws(t) {
		for _, law := range file.Laws {
			key := file.Name + ":" + law
			fmt.Fprintf(&text, "%s\t%s\t%s\n", key, said[key][0], said[key][1])
		}
	}
	recorded, err := os.ReadFile(CatalogLawsFile)
	switch {
	case err == nil && string(recorded) == text.String():
	case update:
		if err := os.WriteFile(CatalogLawsFile, []byte(text.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("wrote %s", CatalogLawsFile)
	case err != nil:
		t.Fatal(err)
	default:
		was := map[string]string{}
		for _, row := range strings.Split(string(recorded), "\n") {
			if law, statuses, isRow := strings.Cut(row, "\t"); isRow && !strings.HasPrefix(row, "#") {
				was[law] = statuses
			}
		}
		for key, line := range said {
			if got := line[0] + "\t" + line[1]; was[key] != got {
				t.Errorf("%s: the provers say %s, and %s records %s", key, strings.ReplaceAll(got, "\t", " and "), CatalogLawsFile, strings.ReplaceAll(was[key], "\t", " and "))
			}
		}
		t.Errorf("what a prover says of a law changed: a law it decides now, or leaves open now. Record it and say in the pull request why it changed (%s/README.md, \"When a line changes\"):\n  %s=update go test ./regressions -run '^TestCatalog$/^laws$' -count=1", CatalogDir, envCatalog)
	}
}

// hostLanes says which lanes this host lacks: the native backend lowers
// bodies on an AArch64 host, and the C of a machine operation compiles for
// one. The comparison stands in a method and not in the test: the test
// runs on request, and tools/hosttests takes a test that compares the
// host itself for one that every arm64 host is to run.
func (c *catalogRun) hostLanes() {
	if runtime.GOARCH != "arm64" {
		c.h.noNative = fmt.Sprintf("the native backend lowers bodies on an AArch64 host, and this one is %s/%s", runtime.GOOS, runtime.GOARCH)
		c.machineLanes = fmt.Sprintf("a machine operation of arm64 compiles for AArch64, and this host is %s/%s", runtime.GOOS, runtime.GOARCH)
	}
}

// program runs one program on every lane.
func (c *catalogRun) program(t *testing.T, plan CatalogPlan) {
	h := c.h
	dir := filepath.Join(h.root, "cases", "catalog", filepath.FromSlash(plan.Name()))
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.oak"), []byte(plan.Source), 0o644); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), h.timeout)
	defer cancel()
	var said catalogSaid
	for _, lane := range catalogLanes {
		t.Run(lane, func(t *testing.T) {
			var result catalogOutcome
			switch lane {
			case catalogLaneFrontend:
				result = c.frontend(ctx, dir)
			case catalogLaneBuild:
				result = c.compiled(ctx, plan, dir, "program")
			case catalogLaneOpt0:
				result = c.compiled(ctx, plan, dir, "program-opt0", "--opt", "0")
			case catalogLaneOpt2:
				result = c.compiled(ctx, plan, dir, "program-opt2", "--opt", "2")
			case catalogLaneSanitize:
				result = c.sanitized(ctx, plan, dir)
			case catalogLaneNative:
				result = c.native(ctx, plan, dir)
				said.Native = result.said
			case catalogLaneRun:
				result = c.runs(ctx, plan, dir)
			case catalogLaneRepl:
				result = c.interpreted(ctx, plan, dir)
				said.Interpreter = result.said
			case catalogLaneProve:
				result = c.proved(ctx, plan, dir)
				said.Prove = result.said
			case catalogLaneProveGo:
				result = c.proved(ctx, plan, dir, "--solver", "go")
				said.ProveGo = result.said
			}
			known, listed := c.known[plan.Member.Qualified()+" "+lane]
			asListed := listed && result.wrong != "" && strings.HasPrefix(result.wrong, known.Says)
			c.mu.Lock()
			switch {
			case result.skip != "":
			case asListed:
				c.differed[lane]++
			case result.wrong == "" && result.silent:
				c.silent[lane]++
			case result.wrong == "":
				c.passed[lane]++
			}
			if len(result.left) != 0 {
				c.left[plan.Member.Qualified()] = result.left
			}
			c.mu.Unlock()
			switch {
			case result.skip != "" && h.mode.RequireLanes && result.missing:
				t.Fatalf("%s=1, and the %s lane cannot run: %s", envRequireLanes, lane, result.skip)
			case result.skip != "":
				t.Skipf("the %s lane did not run: %s", lane, result.skip)
			case asListed:
				t.Logf("known difference (in the ledger, finding %s): %s", known.Finding, result.wrong)
			case listed && result.wrong == "":
				t.Errorf("%s: the %s lane agrees now, and %s lists it as differing (%s). When the change is the repair, take the line out of the ledger, and the finding's block out of %s when it has no line left (%s/README.md, \"The ledger\").",
					plan.Member.Qualified(), lane, CatalogLedgerFile, known.Says, CatalogFindingsFile, CatalogDir)
			case listed:
				t.Errorf("%s: the %s lane differs otherwise than %s says.\n  the ledger: %s\n  the lane: %s\n%s",
					plan.Member.Qualified(), lane, CatalogLedgerFile, known.Says, result.wrong, indent(lastLines(result.log, 30)))
			case result.wrong != "":
				t.Errorf("%s (%s, %s): the %s lane differs.\n  the program states: value() == %#x\n  the lane: %s\n%s\nEvery lane is given %s. A lane that differs from the others on a member is a finding: keep the program, say in the pull request what each lane gave, and change neither a lane nor the suite to make them agree (%s/README.md, \"When a lane differs\").",
					plan.Member.Qualified(), plan.Member.Signature(), plan.Kind, lane, plan.Value, result.wrong, indent(lastLines(result.log, 30)), filepath.Join(CatalogProgramsDir, plan.Name()+".oak"), CatalogDir)
			}
		})
	}
	c.mu.Lock()
	c.said[plan.Member.Qualified()] = said
	c.mu.Unlock()
}

// catalogOutcome is what one lane did with one program.
type catalogOutcome struct {
	// wrong says how the lane differs, and is "" when it agrees or has
	// nothing to say.
	wrong string
	// silent marks a lane that had nothing to say: a build that is not
	// run, a prover that left the theorems open.
	silent bool
	// said is what a recorded lane said, as the lanes file holds it.
	said string
	// skip says why the lane did not run here, and missing that a tool is
	// what it lacks.
	skip    string
	missing bool
	// left are the native backend's reasons for the kernels it left to the
	// C backend.
	left []string
	log  string
}

// frontend runs `oak vet`, which is to accept the program.
func (c *catalogRun) frontend(ctx context.Context, dir string) catalogOutcome {
	run := c.h.oakCommand(ctx, dir, "vet", "main.oak")
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit != 0 {
		return catalogOutcome{wrong: "`oak vet` does not accept the program: " + describe(run), log: run.output()}
	}
	return catalogOutcome{}
}

// machineSkip is why a compiled lane does not run a machine operation on
// this host, and "" when it does.
func (c *catalogRun) machineSkip(plan CatalogPlan) string {
	if plan.Machine {
		return c.machineLanes
	}
	return ""
}

// built builds the program with `oak build` and the flags given.
func (c *catalogRun) built(ctx context.Context, dir, binary string, flags ...string) (ran, catalogOutcome) {
	args := append(append([]string{"build"}, flags...), "-o", binary, "main.oak")
	run := c.h.oakCommand(ctx, dir, args...)
	command := "`oak " + strings.Join(args[:len(args)-3], " ") + "`"
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit != 0 {
		if refusal := nativeRefusal(run.output()); refusal != "" && run.err == nil && !run.timedOut && run.signal == 0 {
			return run, catalogOutcome{wrong: "the native build refused the program: " + refusal, log: run.output()}
		}
		return run, catalogOutcome{wrong: command + " failed: " + describe(run), log: run.output()}
	}
	if said := cCompilerSaid(run.output()); said != "" {
		return run, catalogOutcome{wrong: "the C compiler spoke about a program " + command + " accepted: " + said, log: run.output()}
	}
	return run, catalogOutcome{}
}

// executed runs a built program, which is to exit with catalogExit. When
// it exits with another status its `value` did not yield the number the
// program states, and the lane's own number is asked for: the program is
// built again, the same way, with a `main` that prints it.
func (c *catalogRun) executed(ctx context.Context, plan CatalogPlan, dir, binary string, rebuild func(dir, binary string) bool) catalogOutcome {
	if plan.NotRun != "" {
		return catalogOutcome{silent: true}
	}
	limit, cancel := context.WithTimeout(ctx, programTimeout)
	defer cancel()
	run := c.h.command(limit, dir, binary)
	switch {
	case run.err != nil:
		return catalogOutcome{wrong: "the program did not start: " + run.err.Error()}
	case run.timedOut:
		return catalogOutcome{wrong: "the program did not finish in " + programTimeout.String()}
	case run.signal == syscall.SIGTRAP || run.signal == syscall.SIGILL:
		return catalogOutcome{wrong: "the program stops in a trap (" + run.signal.String() + ")", log: run.stderr}
	case run.signal != 0:
		return catalogOutcome{wrong: "the program is killed by a signal: " + run.signal.String(), log: run.stderr}
	case run.exit == catalogExit:
		return catalogOutcome{}
	}
	wrong := fmt.Sprintf("the program exits with %d: its value() is not the number", run.exit)
	if rebuild != nil && !plan.Machine {
		printing := filepath.Join(dir, "printing-"+filepath.Base(binary))
		if err := os.MkdirAll(printing, 0o755); err == nil {
			if err := os.WriteFile(filepath.Join(printing, "main.oak"), []byte(catalogPrinting(plan)), 0o644); err == nil && rebuild(printing, filepath.Join(printing, "program")) {
				if shown := c.h.command(limit, printing, filepath.Join(printing, "program")); shown.err == nil && shown.exit == 0 {
					wrong += "; the lane's value() is 0x" + strings.TrimSpace(shown.stdout)
				}
			}
		}
	}
	return catalogOutcome{wrong: wrong, log: run.stderr}
}

// catalogPrinting is a program with another `main`: one that prints what
// `value` yields, as sixteen hexadecimal digits.
func catalogPrinting(plan CatalogPlan) string {
	body, _, _ := strings.Cut(plan.Source, "\nmain: ")
	return "import(\"host\")\n\n" + body + `
hex_digit: (digit: u64): u8 = digit < u64(10) ? u8_trunc_u64(digit) + u8(48) | u8_trunc_u64(digit) + u8(87)

main: (): i32 effects { Host.Write } {
  line: [17]u8
  yielded: u64 = value()
  at: u32 = u32(0)
  while at < u32(16) {
    line[at] = hex_digit((yielded >> u64(u32(60) - u32(4) * at)) & u64(15))
    at = at + u32(1)
  }
  line[16] = u8(10)
  _ = host.host_write_all(host.host_stdout(), view(&line))
  0
}
`
}

// compiled builds the program through the C backend with the flags given,
// and runs it.
func (c *catalogRun) compiled(ctx context.Context, plan CatalogPlan, dir, name string, flags ...string) catalogOutcome {
	switch {
	case c.h.noCC != "":
		return catalogOutcome{skip: c.h.noCC, missing: true}
	case c.machineSkip(plan) != "":
		return catalogOutcome{skip: c.machineSkip(plan)}
	}
	binary := filepath.Join(dir, name)
	if _, failed := c.built(ctx, dir, binary, flags...); failed.wrong != "" {
		return failed
	}
	return c.executed(ctx, plan, dir, binary, func(dir, binary string) bool {
		_, failed := c.built(ctx, dir, binary, flags...)
		return failed.wrong == ""
	})
}

// Two lines of what a native build says of a function: that it lowered
// the body, and that it left it to the C backend, with its reason. A
// function that shares its spelling with another of the build is named
// with its internal name in parentheses after the spelling
// (compiler/native_names.go); the lines are read either way.
var (
	catalogLowered = regexp.MustCompile(`(?m)^native: native backend: asm unit ([A-Za-z0-9_]+)(?: \(\w+\))?: `)
	catalogLeft    = regexp.MustCompile(`(?m)^native: native backend: ([A-Za-z0-9_]+)(?: \(\w+\))? left to the C backend \((.*)\)$`)
)

// vectorEntry is what the native backend adds to the name of a function
// whose signature carries a vector (docs/spec/93-simd.md section 1.4).
const vectorEntry = "_neon_abi"

// native builds the program with the native backend and runs it. What it
// says of the kernels is the lane's word for the lanes file: how many of
// them it lowered, the others being left to the C backend.
func (c *catalogRun) native(ctx context.Context, plan CatalogPlan, dir string) catalogOutcome {
	switch {
	case c.h.noNative != "":
		return catalogOutcome{skip: c.h.noNative}
	case c.h.noCC != "":
		return catalogOutcome{skip: c.h.noCC + " (a native build links through it)", missing: true}
	}
	binary := filepath.Join(dir, "program-native")
	run, failed := c.built(ctx, dir, binary, "--native")
	if failed.wrong != "" {
		// What the lane says of the member when it builds no program.
		failed.said = nativeRefuses
		return failed
	}
	lowered := map[string]bool{}
	for _, match := range catalogLowered.FindAllStringSubmatch(run.output(), -1) {
		lowered[strings.TrimSuffix(match[1], vectorEntry)] = true
	}
	reasons := map[string]string{}
	for _, match := range catalogLeft.FindAllStringSubmatch(run.output(), -1) {
		reasons[match[1]] = match[2]
	}
	count := 0
	var left []string
	for _, kernel := range plan.Kernels {
		switch reason, isLeft := reasons[kernel]; {
		case lowered[kernel]:
			count++
		case isLeft:
			left = append(left, kernel+": "+reason)
		default:
			return catalogOutcome{wrong: "the native build says nothing of the kernel " + kernel + ": neither that it lowered the body nor that it left it to the C backend", log: run.output()}
		}
	}
	result := c.executed(ctx, plan, dir, binary, func(dir, binary string) bool {
		_, failed := c.built(ctx, dir, binary, "--native")
		return failed.wrong == ""
	})
	result.said = fmt.Sprintf("%d/%d", count, len(plan.Kernels))
	result.left = left
	return result
}

// sanitized compiles the C `oak build --emit-c` writes under the
// sanitizers, as the corpus's lane does, and runs it.
func (c *catalogRun) sanitized(ctx context.Context, plan CatalogPlan, dir string) catalogOutcome {
	switch {
	case c.h.noSanitizer != "":
		return catalogOutcome{skip: c.h.noSanitizer, missing: true}
	case c.machineSkip(plan) != "":
		return catalogOutcome{skip: c.machineSkip(plan)}
	case plan.NotRun != "":
		// The lane is about what the program does when it runs.
		return catalogOutcome{silent: true}
	}
	exit := catalogExit
	result := c.h.sanitize(ctx, Case{Build: &Run{Exit: exit}, Sanitize: true}, dir)
	if !result.pass {
		return catalogOutcome{wrong: result.got, log: result.log}
	}
	return catalogOutcome{}
}

// runs builds and runs the program with `oak run`, which gives the
// program's exit status.
func (c *catalogRun) runs(ctx context.Context, plan CatalogPlan, dir string) catalogOutcome {
	switch {
	case c.h.noCC != "":
		return catalogOutcome{skip: c.h.noCC, missing: true}
	case c.machineSkip(plan) != "":
		return catalogOutcome{skip: c.machineSkip(plan)}
	case plan.NotRun != "":
		return catalogOutcome{silent: true}
	}
	run := c.h.oakCommand(ctx, dir, "run", "main.oak")
	switch {
	case run.err != nil || run.timedOut:
		return catalogOutcome{wrong: "`oak run` did not finish: " + describe(run), log: run.output()}
	case run.exit != catalogExit:
		return catalogOutcome{wrong: "`oak run` ends with " + describe(run), log: run.output()}
	}
	return catalogOutcome{}
}

// interpreted gives the program and then `value()` to the REPL, which
// answers after its last prompt but one: the number, or the error the
// interpreter stopped with. A machine operation has no meaning in the
// interpreter, which is to say so
// (docs/spec/95-aarch64-barriers.md section 6).
func (c *catalogRun) interpreted(ctx context.Context, plan CatalogPlan, dir string) catalogOutcome {
	input := plan.Source + "\nvalue()\n"
	// Values go to standard output and errors to standard error: one
	// stream keeps them in order.
	var output bytes.Buffer
	run := c.h.prepared(ctx, dir, func(cmd *exec.Cmd) {
		cmd.Stdin = strings.NewReader(input)
		cmd.Stdout, cmd.Stderr = &output, &output
	}, c.h.oak, "repl")
	if run.err != nil || run.timedOut || run.signal != 0 {
		return catalogOutcome{wrong: "`oak repl` did not finish: " + describe(run), log: output.String()}
	}
	answers := strings.Split(output.String(), repl.PROMPT)
	if len(answers) < 3 {
		return catalogOutcome{wrong: "`oak repl` printed no prompt for the program", log: output.String()}
	}
	// What follows the last prompt is the session's end and, when the
	// interpreter stopped, its error.
	answer, end := strings.TrimSpace(answers[len(answers)-2]), strings.TrimSpace(answers[len(answers)-1])
	refusal := ""
	for _, line := range strings.Split(answer+"\n"+end, "\n") {
		if strings.HasPrefix(line, "ERROR:") {
			refusal = strings.TrimSpace(strings.TrimPrefix(line, "ERROR:"))
		}
	}
	value, err := strconv.ParseUint(answer, 10, 64)
	switch {
	case plan.Machine && refusal != "" && strings.Contains(refusal, plan.Member.Qualified()) && strings.Contains(refusal, "requires the native AArch64 backend"):
		return catalogOutcome{said: interpreterRefuses}
	case plan.Machine:
		return catalogOutcome{wrong: "the interpreter does not refuse the machine operation: it answers " + strconv.Quote(answer) + " " + strconv.Quote(refusal), log: output.String()}
	case refusal != "":
		return catalogOutcome{wrong: "the interpreter stops: " + refusal, log: output.String()}
	case err != nil:
		return catalogOutcome{wrong: "the interpreter answers " + strconv.Quote(answer) + ", which is no number", log: output.String()}
	case value != plan.Value:
		return catalogOutcome{wrong: fmt.Sprintf("the interpreter's value() is %#x", value), log: lastLines(output.String(), 4)}
	}
	return catalogOutcome{said: interpreterEvaluates}
}

// The two theorems of a program.
const (
	theoremAgrees  = "agrees"
	theoremDiffers = "differs"
)

// proved runs `oak prove` in one mode. The theorem that states the
// program's value is true, so a prover may decide it or leave it open and
// is wrong when it refutes it; the one that denies the value is false, so
// a prover may refute it or leave it open and is wrong when it settles it.
func (c *catalogRun) proved(ctx context.Context, plan CatalogPlan, dir string, flags ...string) catalogOutcome {
	if c.h.noCC != "" {
		return catalogOutcome{skip: c.h.noCC + " (the prover's solver is compiled Oak)", missing: true}
	}
	run := c.h.oakCommand(ctx, dir, append(append([]string{"prove"}, flags...), "main.oak")...)
	if run.err != nil || run.timedOut || run.signal != 0 || run.exit > 1 {
		return catalogOutcome{wrong: "`oak prove` gave no verdicts: " + describe(run), log: run.output()}
	}
	rows := map[string][]string{}
	for _, match := range proveRow.FindAllStringSubmatch(run.stdout, -1) {
		rows[match[2]] = append(rows[match[2]], match[1])
	}
	status := func(theorem string) string {
		if len(rows[theorem]) != 1 {
			return fmt.Sprintf("%d rows", len(rows[theorem]))
		}
		return rows[theorem][0]
	}
	agrees, differs := status(theoremAgrees), status(theoremDiffers)
	result := catalogOutcome{said: agrees + "/" + differs, log: run.output()}
	switch {
	case !slices.Contains([]string{"decided", "proved", "open"}, agrees):
		result.wrong = fmt.Sprintf("the prover says %q of the theorem that states the value, which is true: %s", agrees, theoremAgrees)
	case !slices.Contains([]string{"refuted", "open"}, differs):
		result.wrong = fmt.Sprintf("the prover says %q of the theorem that denies the value, which is false: %s", differs, theoremDiffers)
	case agrees == "open" || differs == "open":
		result.silent = true
	}
	return result
}

// summarize logs what the lanes did with the programs that ran.
func (c *catalogRun) summarize(t *testing.T, plans []CatalogPlan, wall time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.said) == 0 {
		return
	}
	var lanes []string
	for _, lane := range catalogLanes {
		lanes = append(lanes, fmt.Sprintf("%s %d", lane, c.passed[lane]))
		var beside []string
		if c.silent[lane] != 0 {
			beside = append(beside, fmt.Sprintf("nothing to say about %d", c.silent[lane]))
		}
		if c.differed[lane] != 0 {
			beside = append(beside, fmt.Sprintf("%d known differences", c.differed[lane]))
		}
		if len(beside) != 0 {
			lanes[len(lanes)-1] += " (" + strings.Join(beside, ", ") + ")"
		}
	}
	run := 0
	for _, plan := range plans {
		if _, ran := c.said[plan.Member.Qualified()]; ran && plan.NotRun == "" {
			run++
		}
	}
	t.Logf("%d programs, %d of them run; the programs each lane agrees on: %s; %s wall, %s CPU in the commands run",
		len(c.said), run, strings.Join(lanes, ", "), wall.Round(100*time.Millisecond), time.Duration(c.h.cpu.Load()).Round(100*time.Millisecond))
	// The reasons the native backend gives, the commonest first.
	reasons := map[string][]string{}
	for member, left := range c.left {
		for _, line := range left {
			_, reason, _ := strings.Cut(line, ": ")
			// A reason may name the member: what is before the name is
			// what the members share.
			reason, _, _ = strings.Cut(reason, " (")
			reasons[reason] = append(reasons[reason], member)
		}
	}
	kinds := make([]string, 0, len(reasons))
	for reason := range reasons {
		kinds = append(kinds, reason)
	}
	slices.SortFunc(kinds, func(a, b string) int {
		if len(reasons[a]) != len(reasons[b]) {
			return len(reasons[b]) - len(reasons[a])
		}
		return strings.Compare(a, b)
	})
	for _, reason := range kinds {
		members := slices.Compact(slices.Sorted(slices.Values(reasons[reason])))
		t.Logf("the native backend leaves a kernel of %d members to the C backend for: %s (%s)", len(members), reason, strings.Join(members, " "))
	}
}

// record holds what the recorded lanes said to the lanes file, or writes
// the file.
func (c *catalogRun) record(t *testing.T, plans []CatalogPlan, update bool) {
	host := runtime.GOOS + "/" + runtime.GOARCH
	text, err := os.ReadFile(CatalogLanesFile)
	if err != nil && !update {
		t.Fatal(err)
	}
	recordedHost, recorded, err := parseCatalogLanes(text)
	if err != nil {
		t.Fatal(err)
	}
	if update {
		// A run of some programs replaces their lines and keeps the
		// others.
		if len(c.said) != len(plans) {
			if recordedHost != host {
				t.Fatalf("%s was recorded on %s and this host is %s: its lines cannot be replaced a few at a time; record every program here, or none", CatalogLanesFile, recordedHost, host)
			}
			for member, line := range recorded {
				if _, ran := c.said[member]; !ran {
					c.said[member] = line
				}
			}
		}
		again := formatCatalogLanes(host, plans, c.said)
		if bytes.Equal(again, text) {
			t.Logf("%s is up to date", CatalogLanesFile)
			return
		}
		if err := os.WriteFile(CatalogLanesFile, again, 0o644); err != nil {
			t.Fatal(err)
		}
		t.Logf("wrote %s", CatalogLanesFile)
		return
	}
	for _, plan := range plans {
		member := plan.Member.Qualified()
		said, ran := c.said[member]
		if !ran {
			continue
		}
		was, listed := recorded[member]
		if !listed {
			t.Errorf("%s has no line in %s", member, CatalogLanesFile)
			continue
		}
		differs := func(lane, got, want string) {
			if got != "" && got != want {
				t.Errorf("%s: the %s lane says %s, and %s records %s", member, lane, got, CatalogLanesFile, want)
			}
		}
		if recordedHost == host {
			// How many kernels the native backend lowers is a host's:
			// there is no native lane off AArch64.
			differs(catalogLaneNative, said.Native, was.Native)
		}
		differs(catalogLaneRepl, said.Interpreter, was.Interpreter)
		differs(catalogLaneProve, said.Prove, was.Prove)
		differs(catalogLaneProveGo, said.ProveGo, was.ProveGo)
	}
	if t.Failed() {
		t.Errorf("what a lane has to say about a member changed: a body the native backend lowers now or no longer lowers, a theorem a prover decides now or leaves open now. Record it and say in the pull request, member by member, why it changed (%s/README.md, \"When a line changes\"):\n  %s=update go test ./regressions -run '^TestCatalog$' -count=1 -timeout 60m", CatalogDir, envCatalog)
	}
}
