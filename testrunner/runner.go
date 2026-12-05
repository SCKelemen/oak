package testrunner

import (
	"context"
	"encoding/json"
	"fmt"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/modelcheck"
	"io"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/ice"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

type Config struct {
	Adapter  string
	EmitFuzz string
	CC       string
	Profile  string // discipline profile: "", "default", or "strict"
	// Target and CPU select the build target of the test binaries
	// (`--target os/arch`, `--cpu`; docs/spec/90-backend.md section 2a). The
	// empty target is the host, resolved as `oak build` resolves it
	// (OAKOS/OAKARCH, else the host). A foreign hosted target is built
	// through its cross toolchain and every test is reported "built", not
	// run; a freestanding target has no test harness and is refused.
	Target, CPU                         string
	target                              target.Target
	Runs, MaxBytes, Shrink, MaxDiscards int
	replayHarnessMaxBytes               int
	// Preemptions is a concurrent test's preemption bound: how many times
	// an execution may switch away from a thread that could continue
	// (package modelcheck). StaleReads is its stale-read bound: how many
	// loads of an execution may read a store older than the latest one.
	Preemptions, StaleReads              int
	Seed                                 uint64
	Timeout, BuildTimeout, ShrinkTimeout time.Duration
	// TimeoutRetries is how many times an execution that reached Timeout
	// having consumed almost no processor time is executed again, alone,
	// before the timeout is reported (docs/spec/110-testing.md, "Timeouts
	// and starvation"); 0 reports every timeout at once.
	TimeoutRetries int
	// starve and observe are test hooks (nativeProgram.starve, observe).
	starve                        func(index int) bool
	observe                       func(out outcome)
	Run, Fuzz, Sim, Replay        string
	JSON, List, Verbose, Sanitize bool
	// Sanitizers is --sanitize's set (docs/spec/115-tooling.md section
	// 1a); Sanitize with an empty set means toolchain.DefaultSanitizers.
	Sanitizers     toolchain.Sanitizers
	TraceProcesses bool // full compiler/test launch diagnostics on stderr
	processTrace   *processTracer
	// Device replays recorded kernel launches on this machine's GPU and
	// compares them with the host's run (docs/spec/110-testing.md, "Launch
	// targets"); off, launches are recorded and counted but not replayed.
	Device bool
	// Resident runs the cases of a package through resident harness
	// processes that fork once per case (the same fresh state as a new
	// process, without paying its start-up and the sanitizer runtime's
	// initialization each time); off, every case is its own process.
	Resident bool
	Cover    string
	Workers  int
	Campaign string
}

func Defaults() Config {
	return Config{CC: "cc", Runs: 100, MaxBytes: 256, Shrink: 200, Seed: 1, Preemptions: 2, StaleReads: 1, Timeout: 2 * time.Second, BuildTimeout: time.Minute, ShrinkTimeout: 10 * time.Second, MaxDiscards: 1000, Workers: 1, Device: true, Resident: true, TimeoutRetries: 2}
}

type Result struct {
	Test
	Commands       []Command    `json:"commands,omitempty"`
	Trace          []TraceEvent `json:"trace,omitempty"`
	TraceText      []string     `json:"trace_text,omitempty"`
	TraceTruncated bool         `json:"trace_truncated,omitempty"`
	// Divergence is set when a strict replay reproduced the failure signature
	// but not the recorded semantic trace.
	Divergence *TraceDivergence `json:"trace_divergence,omitempty"`
	Package    string           `json:"package"`
	Status     string           `json:"status"`
	// Row names the failing row of a table target (docs/spec/110-testing.md,
	// "Table targets"): the file under testdata/oak/<Test>/rows.
	Row string `json:"row,omitempty"`
	// Launches counts the kernel launches a launch target recorded, and
	// Device names the GPU they were replayed on, or says why they were
	// skipped (docs/spec/110-testing.md, "Launch targets").
	Launches int    `json:"launches,omitempty"`
	Device   string `json:"device,omitempty"`
	Cases    int    `json:"cases"`
	Discards int    `json:"discards"`
	Seed     uint64 `json:"seed"`
	Failure  string `json:"failure,omitempty"`
	// TimeoutRetries counts the re-executions the runner performed for this
	// test because an execution reached the case timeout having consumed
	// almost no processor time (docs/spec/110-testing.md, "Timeouts and
	// starvation"). A passing test with a nonzero count ran on a machine
	// that did not schedule one of its cases in time, or has a case that
	// blocks only sometimes. TimeoutCPUNanos is, for a reported timeout,
	// the processor time the timed-out execution had consumed; absent when
	// the runner could not measure it.
	TimeoutRetries  int    `json:"timeout_retries,omitempty"`
	TimeoutCPUNanos *int64 `json:"timeout_cpu_nanos,omitempty"`
	// Class names what kind of failure this is (110-testing.md, "Failure
	// classes"): "correctness" for a violated invariant, "liveness" for a
	// failed liveness check or a timeout, "crash" for a trap or signal,
	// "harness" for the runner's own trouble. Absent when the test passed.
	Class string `json:"class,omitempty"`
	// Got and Want are the two values a test_check_eq_*/test_check_ne_*
	// failure reported, spelled in the operand's type (110-testing.md,
	// "Isolation, outcomes, and reporting"); WantNot marks the "not equal"
	// form. Absent for every other failure.
	Got      string         `json:"got,omitempty"`
	Want     string         `json:"want,omitempty"`
	WantNot  bool           `json:"want_not,omitempty"`
	Artifact string         `json:"artifact,omitempty"`
	Output   string         `json:"output,omitempty"`
	Classes  map[uint32]int `json:"classes,omitempty"`
	// Attempts is how far the deterministic attempt sequence was consumed,
	// including attempts carried over from a resumed campaign.
	Attempts int `json:"attempts,omitempty"`
	schema   *TraceSchema
}

// setTrace records a trace with its decoded text when the package has a schema.
func (r *Result) setTrace(trace []TraceEvent, truncated bool) {
	r.Trace, r.TraceTruncated = trace, truncated
	r.TraceText = r.schema.describeAll(trace)
}

// setTimeout records the processor time of a timed-out execution.
func (r *Result) setTimeout(out outcome) {
	if out.timedOut && out.cpuKnown {
		nanos := int64(out.cpu)
		r.TimeoutCPUNanos = &nanos
	}
}

// setValues carries a value-reporting failure's two operands into the result
// and spells them after the signature in the failure text, so the terminal
// line reads `invariant:7 (got 5, want 4)` while the signature the shrinker
// and replay compare stays the id alone.
func (r *Result) setValues(out outcome) {
	if out.got == "" && out.want == "" {
		return
	}
	r.Got, r.Want, r.WantNot = out.got, out.want, out.wantNot
	if r.Failure == out.signature {
		if out.wantNot {
			r.Failure = fmt.Sprintf("%s (got %s, want anything but %s)", out.signature, out.got, out.want)
		} else {
			r.Failure = fmt.Sprintf("%s (got %s, want %s)", out.signature, out.got, out.want)
		}
	}
}

// Run runs the tests selected by paths with cfg, writes the report to stdout
// and diagnostics to stderr, and returns the exit status of `oak test`: 0 when every selected
// test passes, 1 when one fails, 2 on an invalid configuration or a build
// error. NewCommand is the command line that fills cfg.
func Run(cfg Config, paths []string, stdout, stderr io.Writer) int {
	if cfg.TraceProcesses {
		cfg.processTrace = &processTracer{out: stderr}
	}
	if cfg.Workers < 1 || cfg.Workers > 64 || cfg.Preemptions < 0 || cfg.Preemptions > 16 || cfg.StaleReads < 0 || cfg.StaleReads > 16 || cfg.Campaign != "" && cfg.Replay != "" || cfg.Runs < 1 || cfg.Runs > 1000000 || cfg.MaxBytes < 0 || cfg.MaxBytes > 1<<20 || cfg.Shrink < 0 || cfg.MaxDiscards < 0 || cfg.Timeout <= 0 || cfg.TimeoutRetries < 0 || cfg.TimeoutRetries > 16 || cfg.BuildTimeout <= 0 || cfg.ShrinkTimeout <= 0 || cfg.Fuzz != "" && cfg.Sim != "" || cfg.Replay != "" && (cfg.Fuzz != "" || cfg.Sim != "" || cfg.Run != "" || cfg.List || cfg.Cover != "") {
		fmt.Fprintln(stderr, "invalid test configuration")
		return 2
	}
	if cfg.Profile != "" && cfg.Profile != "default" && cfg.Profile != "strict" {
		fmt.Fprintf(stderr, "unknown profile %q (default or strict; docs/spec/85-discipline.md section 1)\n", cfg.Profile)
		return 2
	}
	tgt, err := target.FromEnv(cfg.Target, nil)
	if err != nil {
		fmt.Fprintf(stderr, "oak test: %v\n", err)
		return 2
	}
	cfg.target = tgt
	if !tgt.IsHost() {
		// The test harness is hosted C (it opens the report file, allocates
		// the case bytes, prints the verdict), so a freestanding target has
		// nothing to link it against; and a foreign hosted binary cannot run
		// here, so the modes that need a run are refused up front.
		if tgt.Freestanding() {
			fmt.Fprintf(stderr, "oak test --target %s: freestanding targets have no test harness; build the package with oak build --target instead\n", tgt)
			return 2
		}
		if cfg.Replay != "" || cfg.Fuzz != "" || cfg.EmitFuzz != "" || cfg.Campaign != "" || cfg.Sanitize {
			fmt.Fprintf(stderr, "oak test --target %s builds the tests without running them; --replay, --fuzz, --emit-fuzz-harness, --campaign and --sanitize need the host target\n", tgt)
			return 2
		}
	}
	if err := cfg.sanitizers().Check(tgt); err != nil {
		fmt.Fprintf(stderr, "oak test: --sanitize: %v\n", err)
		return 2
	}
	if cfg.EmitFuzz != "" && (cfg.Fuzz == "" || cfg.Replay != "" || cfg.List) {
		fmt.Fprintln(stderr, "--emit-fuzz-harness requires --fuzz and cannot combine with replay/list")
		return 2
	}
	run, err := regexp.Compile(cfg.Run)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	fuzz, err := regexp.Compile(cfg.Fuzz)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	sim, err := regexp.Compile(cfg.Sim)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	cover, err := parseCover(cfg.Cover)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	var replay *Artifact
	if cfg.Replay != "" {
		a, err := readArtifact(cfg.Replay, 1<<20)
		if err != nil {
			fmt.Fprintln(stderr, err)
			return 2
		}
		cfg.Timeout = time.Duration(a.TimeoutNanos)
		cfg.MaxBytes = a.MaxBytes
		cfg.replayHarnessMaxBytes = a.HarnessMaxBytes
		cfg.Sanitize, cfg.Sanitizers = a.Sanitize, nil
		if a.Sanitizers != "" {
			if cfg.Sanitizers, err = toolchain.ParseSanitizers(a.Sanitizers); err != nil {
				fmt.Fprintf(stderr, "%s: %v\n", cfg.Replay, err)
				return 2
			}
		}
		replay = &a
	}
	packages, err := Discover(paths)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	// Theorems in test files (docs/spec/110-testing.md, "Theorems in test
	// files"): `--list` shows them beside the tests, narrowed by `--run` like
	// every kind (`--fuzz` and `--sim` select tests); any other run ends by
	// naming how many a package's test files declare and the command that
	// checks them, so that it does not pass over one silently. The theorems
	// of the nested modules of test files are listed and counted with the
	// others. Every run, a listing too, then names each declaration that
	// reads as a test and is not registered ("What a run does not
	// register"). Standard output carries only results under `--json`, so
	// the lines go to standard error there.
	listed := func(pkg Package) []Test {
		if !cfg.List || cfg.Fuzz != "" || cfg.Sim != "" {
			return nil
		}
		var theorems []Test
		for _, declared := range [][]Test{pkg.Theorems, pkg.NestedTheorems} {
			for _, theorem := range declared {
				if run.MatchString(theorem.Name) {
					theorems = append(theorems, theorem)
				}
			}
		}
		return theorems
	}
	defer func() {
		notes := stdout
		if cfg.JSON {
			notes = stderr
		}
		for _, pkg := range packages {
			switch count := len(pkg.Theorems) + len(pkg.NestedTheorems); {
			case cfg.List:
			case count == 1:
				fmt.Fprintf(notes, "oak test: 1 theorem in test files is not checked by oak test; run: oak prove %q\n", pkg.Dir)
			case count > 1:
				fmt.Fprintf(notes, "oak test: %d theorems in test files are not checked by oak test; run: oak prove %q\n", count, pkg.Dir)
			}
			for _, declaration := range pkg.NotRun {
				fmt.Fprintln(notes, declaration.line(pkg.Dir))
			}
		}
	}()
	matched := 0
	for i := range packages {
		packages[i].Profile = cfg.Profile
		packages[i].Target = cfg.target
		packages[i].CPU = cfg.CPU
		var selected []Test
		for _, test := range packages[i].Tests {
			if !run.MatchString(test.Name) || cfg.Fuzz != "" && (test.Kind != "fuzz" || !fuzz.MatchString(test.Name)) || cfg.Sim != "" && (test.Kind != "simulation" || !sim.MatchString(test.Name)) {
				continue
			}
			if replay != nil && (test.Name != replay.Test || test.Kind != replay.Kind) {
				continue
			}
			selected = append(selected, test)
			matched++
		}
		packages[i].Tests = selected
		matched += len(listed(packages[i]))
	}
	if matched == 0 {
		fmt.Fprintln(stderr, "no matching Oak tests")
		return 2
	}
	if replay != nil && matched != 1 {
		fmt.Fprintln(stderr, "replay requires exactly one matching test; select its package directory")
		return 2
	}
	if cfg.EmitFuzz != "" {
		if matched != 1 {
			fmt.Fprintln(stderr, "fuzz export requires exactly one matching target")
			return 2
		}
		for _, pkg := range packages {
			if len(pkg.Tests) == 1 {
				adapter, err := loadAdapter(cfg.Adapter)
				content := ""
				if err == nil {
					content, err = emitFuzzHarness(pkg, pkg.Tests[0], cfg.MaxBytes, adapter)
				}
				if err == nil {
					err = writeHarness(cfg.EmitFuzz, content)
				}
				if err != nil {
					fmt.Fprintln(stderr, err)
					return 2
				}
				if cfg.JSON {
					if err := json.NewEncoder(stdout).Encode(map[string]string{"status": "exported", "path": cfg.EmitFuzz}); err != nil {
						return 2
					}
				} else {
					fmt.Fprintln(stdout, "Exported "+cfg.EmitFuzz)
				}
			}
		}
		return 0
	}
	code := 0
	emit := func(result Result) {
		if cfg.JSON {
			if err := json.NewEncoder(stdout).Encode(result); err != nil {
				fmt.Fprintln(stderr, err)
				code = 2
			}
		} else if result.Status == "list" && result.Kind == "theorem" {
			fmt.Fprintf(stdout, "LIST %s/%s (theorem, checked by oak prove)\n", result.Package, result.Name)
		} else {
			launches := ""
			if result.Launches > 0 {
				switch {
				case result.Device == "":
					launches = fmt.Sprintf(", %d launches", result.Launches)
				case strings.HasPrefix(result.Device, "skipped"):
					launches = fmt.Sprintf(", %d launches, device %s", result.Launches, result.Device)
				default:
					launches = fmt.Sprintf(", %d launches on %s", result.Launches, result.Device)
				}
			}
			retried := ""
			if result.TimeoutRetries > 0 {
				retried = fmt.Sprintf(", %d timeout retries", result.TimeoutRetries)
			}
			if result.Kind == "concurrent" {
				executions := "executions"
				if result.Cases == 1 {
					executions = "execution"
				}
				fmt.Fprintf(stdout, "%s %s/%s (%d %s, %d threads, preemption bound %d, stale-read bound %d)\n", strings.ToUpper(result.Status), result.Package, result.Name, result.Cases, executions, result.Threads, cfg.Preemptions, cfg.StaleReads)
			} else {
				fmt.Fprintf(stdout, "%s %s/%s (%d cases, %d discarded, seed %d%s%s)\n", strings.ToUpper(result.Status), result.Package, result.Name, result.Cases, result.Discards, result.Seed, launches, retried)
			}
			if result.Failure != "" {
				if result.Class != "" {
					fmt.Fprintln(stdout, "  "+result.Class+": "+result.Failure)
				} else {
					fmt.Fprintln(stdout, "  "+result.Failure)
				}
			}
			if result.TimeoutCPUNanos != nil {
				fmt.Fprintf(stdout, "  timeout: %s of processor time in %s\n", time.Duration(*result.TimeoutCPUNanos), cfg.Timeout)
			}
			if result.Artifact != "" {
				adapterFlag := ""
				if cfg.Adapter != "" {
					adapterFlag = fmt.Sprintf(" --adapter %q", cfg.Adapter)
				}
				fmt.Fprintf(stdout, "  replay: oak test%s --replay %q %q\n", adapterFlag, result.Artifact, result.Package)
			}
			if result.Output != "" {
				fmt.Fprintln(stdout, result.Output)
			}
			for i, c := range result.Commands {
				fmt.Fprintf(stdout, "  command[%d] kind=%d target=%d value=%d\n", i, c.Kind, c.Target, c.Value)
			}
			start := len(result.Trace) - 8
			if start < 0 {
				start = 0
			}
			for i := start; i < len(result.Trace); i++ {
				fmt.Fprintf(stdout, "  trace[%d] %s\n", i, result.schema.Describe(result.Trace[i]))
			}
			if d := result.Divergence; d != nil {
				recorded, observed := "trace ended", "trace ended"
				if d.Recorded != nil {
					recorded = result.schema.Describe(*d.Recorded)
				}
				if d.Observed != nil {
					observed = result.schema.Describe(*d.Observed)
				}
				fmt.Fprintf(stdout, "  diverged at trace[%d]: recorded %s; observed %s\n", d.Index, recorded, observed)
			}
			if result.TraceTruncated {
				fmt.Fprintln(stdout, "  trace truncated after 256 events; later events were not recorded")
			}
		}
	}
	// The test program of the package whose tests are running. Its build
	// directory and its resident workers are released when the tests are
	// done, and by these deferred calls when a panic ends them early (an
	// internal error, docs/spec/15-diagnostics.md §13.1) or a signal does
	// (docs/spec/115-tooling.md section 1, "Signals"). They are two calls
	// because the first does not return once the command is ending: the
	// workers are then ended by internal/childproc, which ends this
	// goroutine where it asks for one to be killed.
	var running *nativeProgram
	defer func() {
		if running != nil {
			running.remove()
		}
	}()
	defer func() {
		if running != nil {
			running.close()
		}
	}()
	for _, pkg := range packages {
		if cfg.List {
			for _, test := range pkg.Tests {
				emit(Result{Test: test, Package: pkg.Dir, Status: "list", Seed: cfg.Seed})
			}
			for _, theorem := range listed(pkg) {
				emit(Result{Test: theorem, Package: pkg.Dir, Status: "list", Seed: cfg.Seed})
			}
			continue
		}
		if len(pkg.Tests) == 0 {
			continue
		}
		// Concurrent tests run on the checked interpreter; the rest in the
		// native harness, which a package of concurrent tests alone does
		// not build.
		var concurrent, compiled []Test
		for _, test := range pkg.Tests {
			if test.Kind == "concurrent" {
				concurrent = append(concurrent, test)
			} else {
				compiled = append(compiled, test)
			}
		}
		if len(concurrent) != 0 {
			model, modelErr := semanticModel(pkg)
			for _, test := range concurrent {
				result := runConcurrent(pkg, test, model, modelErr, cfg)
				if result.Status == "error" {
					code = 2
				}
				if result.Status != "pass" && code == 0 {
					code = 1
				}
				emit(result)
			}
		}
		if len(compiled) == 0 {
			continue
		}
		pkg.Tests = compiled
		native, err := buildNative(pkg, cfg)
		if err != nil {
			emit(Result{Package: pkg.Dir, Status: "error", Failure: err.Error(), Seed: cfg.Seed})
			code = 2
			continue
		}
		running = native
		if !cfg.target.IsHost() {
			// A foreign Linux target runs under the emulator `oak run
			// --target` would use (qemu-<arch>, or OAK_EMULATOR with
			// OAK_EMULATOR_ARGS: `-cpu max` gives the emulated processor
			// every feature, so a dispatched function's realization is
			// selected and its claim checked from a test on any host,
			// docs/spec/93-simd.md section 6.2). Without one the build is
			// the verdict (docs/spec/90-backend.md section 2a).
			emulator, err := toolchain.ResolveEmulator(cfg.target, nil, nil)
			if err != nil || emulator == nil {
				for _, test := range pkg.Tests {
					emit(Result{Test: test, Package: pkg.Dir, Status: "built", Output: "  built for " + cfg.target.String() + ", not run (" + err.Error() + ")", Seed: cfg.Seed})
				}
				native.close()
				native.remove()
				running = nil
				continue
			}
			native.emulator = append([]string{emulator.Path}, emulator.Args...)
		}
		outer := ice.Enter(ice.RunTests)
		for _, test := range pkg.Tests {
			index := 0
			for i, registered := range pkg.Registry {
				if registered.Name == test.Name {
					index = i
					break
				}
			}
			retried := native.retried.Load()
			result := runTest(pkg, test, index, native, cfg, cover, replay)
			result.TimeoutRetries = int(native.retried.Load() - retried)
			if result.Status == "error" {
				code = 2
			}
			if result.Status != "pass" && code == 0 {
				code = 1
			}
			emit(result)
		}
		ice.Resume(outer)
		native.close()
		native.remove()
		running = nil
	}
	return code
}

func parseCover(raw string) (map[uint32]int, error) {
	result := map[uint32]int{}
	if raw == "" {
		return result, nil
	}
	for _, item := range strings.Split(raw, ",") {
		parts := strings.Split(item, ":")
		if len(parts) != 2 {
			return nil, fmt.Errorf("invalid coverage requirement %q", item)
		}
		id, err := strconv.ParseUint(parts[0], 10, 32)
		if err != nil {
			return nil, err
		}
		count, err := strconv.Atoi(parts[1])
		if err != nil || count < 1 {
			return nil, fmt.Errorf("coverage count must be positive")
		}
		result[uint32(id)] = count
	}
	return result, nil
}

func runTest(pkg Package, test Test, index int, native *nativeProgram, cfg Config, cover map[uint32]int, replay *Artifact) Result {
	result := Result{Test: test, Package: pkg.Dir, Status: "pass", Seed: cfg.Seed, Classes: map[uint32]int{}, schema: pkg.Schema}
	format := ""
	generator := -1
	if test.Generator != "" {
		format = commandFormat
		for i, t := range pkg.Registry {
			if t.Name == test.Generator {
				generator = i
				break
			}
		}
		if generator < 0 {
			result.Status, result.Failure = "error", "missing command generator"
			return result
		}
	}
	if replay != nil {
		if replay.InputFormat != format {
			result.Status, result.Failure = "error", "replay input format mismatch"
			return result
		}
		result.Seed = replay.Seed
		if replay.Build != native.build {
			result.Status = "error"
			result.Failure = "replay build mismatch: use the original source, toolchain and configuration; ordinary oak test reruns corpus inputs across builds"
			return result
		}
		out := native.run(index, replay.Input)
		result.Cases = 1
		result.Output = out.output
		result.setTrace(out.trace, out.traceTruncated)
		result.setValues(out)
		result.setTimeout(out)
		if format != "" {
			result.Commands = decodeCommands(replay.Input)
		}
		if out.status == "fail" && out.signature == replay.Signature {
			result.Status = "fail"
			result.Failure = "reproduced " + out.signature
			result.Class = FailureClass(out.signature)
			if replay.TraceVersion == traceVersion && !sameTrace(out, outcome{trace: replay.Trace, traceTruncated: replay.TraceTruncated}) {
				result.Status = "error"
				result.Divergence = divergence(replay.Trace, out.trace)
				if result.Divergence != nil {
					result.Failure = fmt.Sprintf("replay trace diverged at event %d despite matching failure signature", result.Divergence.Index)
				} else {
					result.Failure = "replay trace truncation flag diverged despite matching failure signature"
				}
			}
		} else {
			result.Status = "error"
			result.Failure = fmt.Sprintf("replay diverged: expected %s, got %s %s", replay.Signature, out.status, out.signature)
		}
		return result
	}
	// A table target's inputs are its rows, executed once each in name
	// order; the failure corpus is not replayed for it (the rows are the
	// corpus) and rows are never minimized (a row is its own identity).
	var corpus [][]byte
	var rows []tableRow
	var err error
	if test.Kind == "table" {
		rows, err = loadRows(pkg, test, tableRowLimit(pkg, test, cfg.MaxBytes))
	} else {
		corpus, err = loadCorpus(pkg, test, cfg.MaxBytes)
	}
	if err != nil {
		result.Status = "error"
		result.Failure = err.Error()
		return result
	}
	// consume records one executed case in attempt order; execute runs and
	// consumes sequentially (unit tests, corpus). Generated attempts are
	// prepared by workers and consumed in order, so the reported outcome,
	// counts and minimized failure are the same for every worker count.
	consume := func(input []byte, out outcome, attempt int) bool {
		if out.status == "discard" {
			result.Discards++
			if test.Kind == "unit" || test.Kind == "launch" || result.Discards > cfg.MaxDiscards {
				result.Status = "fail"
				result.Failure = "discard budget exhausted; rejected inputs are not passing tests"
				return false
			}
			return true
		}
		result.Cases++
		if out.status == "pass" && len(out.launches) > 0 {
			// The host ran the launches; the device must agree with it.
			result.Launches += len(out.launches)
			if cfg.Device {
				device, failure, err := replayLaunches(context.Background(), native.metal, out.launches)
				result.Device = device
				if err != nil {
					result.Status, result.Failure = "error", err.Error()
					return false
				}
				if failure != "" {
					result.Status, result.Failure = "fail", "device divergence: "+failure
					return false
				}
			} else {
				result.Device = "skipped: --device=false"
			}
		}
		if out.status == "pass" {
			for id := range out.classes {
				result.Classes[id]++
			}
			if cfg.Verbose && len(result.Output) < outputLimit {
				result.Output += out.output
			}
			return true
		}
		// A report file that could not be created is the runner's failure,
		// not the case's: nothing ran. Report it as an error and stop
		// instead of saving an unreproducible artifact.
		if out.signature == "harness:report-file" {
			result.Status, result.Failure = "error", "cannot create report file: "+out.output
			return false
		}
		result.Status = "fail"
		result.Failure = out.signature
		result.Class = FailureClass(out.signature)
		result.Output = out.output
		result.setTimeout(out)
		best := input
		// Timeouts and infrastructure failures are not stable shrink predicates.
		if test.Kind != "unit" && test.Kind != "launch" && test.Kind != "table" && cfg.Shrink > 0 && out.signature != "timeout" && !strings.HasPrefix(out.signature, "harness:") {
			confirmation := native.run(index, input)
			if confirmation.status != "fail" || confirmation.signature != out.signature || !sameTrace(confirmation, out) {
				result.Failure = "non-reproducible failure: " + out.signature
			} else {
				ctx, cancel := context.WithTimeout(context.Background(), cfg.ShrinkTimeout)
				bestOutcome := confirmation
				minimize := Minimize
				if format != "" {
					minimize = MinimizeCommands
				}
				best = minimize(ctx, input, cfg.Shrink, func(candidate []byte) bool {
					// A candidate is executed once: one that times out is
					// rejected whatever the reason, which can only leave
					// the failure less reduced.
					r := native.runOnce(index, candidate)
					matches := r.status == "fail" && r.signature == out.signature
					if matches {
						bestOutcome = r
					}
					return matches
				})
				cancel()
				final := native.run(index, best)
				if final.status == "fail" && final.signature == out.signature && sameTrace(final, bestOutcome) {
					out = final
				} else {
					best = input
					result.Failure = "non-reproducible minimized failure: " + out.signature
				}
			}
		}
		result.setTrace(out.trace, out.traceTruncated)
		result.Output = out.output
		result.setValues(out)
		if format != "" {
			result.Commands = decodeCommands(best)
		}
		artifact := Artifact{TimeoutNanos: int64(cfg.Timeout), Version: 1, Engine: engineVersion, Test: test.Name, Kind: test.Kind, Build: native.build, Seed: cfg.Seed, Attempt: attempt, MaxBytes: cfg.MaxBytes, Sanitize: cfg.Sanitize, Sanitizers: sanitizerRecord(cfg.sanitizers()), Signature: out.signature, Input: best, Row: result.Row}
		artifact.InputFormat = format
		if native.maxBytes > cfg.MaxBytes {
			artifact.HarnessMaxBytes = native.maxBytes
		}
		artifact.TraceVersion, artifact.Trace, artifact.TraceTruncated = traceVersion, out.trace, out.traceTruncated
		path, err := saveArtifact(pkg, test, artifact)
		if err != nil {
			result.Failure += "; cannot save failure: " + err.Error()
		} else {
			result.Artifact = path
		}
		return false
	}
	execute := func(input []byte, attempt int) bool {
		if format != "" && (len(input)%commandWidth != 0 || len(input)/commandWidth > commandLimit) {
			result.Status, result.Failure = "error", "invalid concrete command corpus: expected at most 256 complete 12-byte commands"
			return false
		}
		return consume(input, native.run(index, input), attempt)
	}
	if test.Kind == "unit" || test.Kind == "launch" {
		execute(nil, 0)
		return result
	}
	if test.Kind == "table" {
		for i, row := range rows {
			result.Row = row.name
			if !execute(row.data, i) {
				result.Failure = "row " + row.name + ": " + result.Failure
				return result
			}
		}
		result.Row = ""
		return result
	}
	// Regression corpus is always run before new inputs. Build identities are
	// intentionally not enforced here: regressions should survive source edits.
	for i, input := range corpus {
		if !execute(input, -1-i) {
			return result
		}
	}
	seeds := append([][]byte{}, corpus...)
	for i := 0; i < 4; i++ {
		r := randomFor(cfg.Seed, test.Name, i)
		seeds = append(seeds, generate(&r, i, cfg.MaxBytes))
	}
	if test.Kind == "fuzz" && cfg.Fuzz == "" {
		for i, input := range seeds[len(corpus):] {
			if !execute(input, i) {
				return result
			}
		}
	} else {
		type prepared struct {
			input     []byte
			out       outcome
			generated *outcome
		}
		prepare := func(attempt int) prepared {
			r := randomFor(cfg.Seed, test.Name, attempt)
			input := generate(&r, attempt, cfg.MaxBytes)
			if generator >= 0 {
				generated := native.run(generator, input)
				if generated.status != "pass" {
					return prepared{generated: &generated}
				}
				input = encodeCommands(generated.commands)
			}
			if test.Kind == "fuzz" && attempt >= len(seeds) {
				input = mutate(&r, seeds, cfg.MaxBytes)
			} else if test.Kind == "fuzz" {
				input = seeds[attempt]
			}
			return prepared{input: input, out: native.run(index, input)}
		}
		accepted := 0
		attempt := 0
		state := campaignState{Version: 1, Engine: engineVersion, Build: native.build, Test: test.Name, Kind: test.Kind, Seed: cfg.Seed, MaxBytes: cfg.MaxBytes, Sanitize: cfg.Sanitize, Sanitizers: sanitizerRecord(cfg.sanitizers())}
		statePath := ""
		if cfg.Campaign != "" {
			statePath = campaignPath(cfg.Campaign, pkg, test)
			saved, err := loadCampaign(statePath, state)
			if err != nil {
				result.Status, result.Failure = "error", err.Error()
				return result
			}
			if saved != nil {
				attempt, accepted = saved.NextAttempt, saved.Accepted
				result.Cases, result.Discards = saved.Cases, saved.Discards
				for key, count := range saved.Classes {
					id, _ := strconv.ParseUint(key, 10, 32)
					result.Classes[uint32(id)] += count
				}
			}
		}
		checkpoint := func() {
			result.Attempts = attempt
			if statePath == "" {
				return
			}
			state.NextAttempt, state.Accepted, state.Cases, state.Discards = attempt, accepted, result.Cases, result.Discards
			state.Classes = map[string]int{}
			for id, count := range result.Classes {
				state.Classes[strconv.FormatUint(uint64(id), 10)] = count
			}
			if err := saveCampaign(statePath, state); err != nil {
				result.Status, result.Failure = "error", "cannot save campaign state: "+err.Error()
			}
		}
		for accepted < cfg.Runs && result.Status != "error" {
			batch := make([]prepared, cfg.Workers)
			var wg sync.WaitGroup
			// A worker's panic continues on this goroutine once the batch is
			// done, where the command reports it (internal/ice).
			var crash ice.Relay
			for i := range batch {
				wg.Add(1)
				go func(i int) {
					defer wg.Done()
					defer crash.Catch(nil)
					batch[i] = prepare(attempt + i)
				}(i)
			}
			wg.Wait()
			// A signal that ends the command ends the goroutines above
			// where they start or collect a process, and they leave no
			// result behind: the batch is not one to judge, and the command
			// ends here too (internal/childproc).
			childproc.Checkpoint()
			crash.Rethrow()
			stop := false
			for i := range batch {
				if accepted >= cfg.Runs {
					break
				}
				item := batch[i]
				attempt++
				if item.generated != nil {
					if item.generated.status == "discard" {
						result.Discards++
						if result.Discards > cfg.MaxDiscards {
							result.Status, result.Failure = "fail", "generator discard budget exhausted"
							stop = true
							break
						}
						continue
					}
					result.Status, result.Failure, result.Output = "error", "command generator failed: "+item.generated.signature, item.generated.output
					result.setTrace(item.generated.trace, item.generated.traceTruncated)
					stop = true
					break
				}
				before := result.Cases
				if !consume(item.input, item.out, attempt-1) {
					stop = true
					break
				}
				if result.Cases > before {
					accepted++
				}
			}
			checkpoint()
			if stop {
				return result
			}
		}
		result.Attempts = attempt
	}
	if result.Cases == 0 {
		result.Status = "fail"
		result.Failure = "no accepted cases"
	}
	for id, min := range cover {
		if result.Classes[id] < min {
			result.Status = "fail"
			result.Failure += fmt.Sprintf(" class %d covered by %d cases, require %d;", id, result.Classes[id], min)
		}
	}
	return result
}

// FailureClass names the class of a failure signature (110-testing.md,
// "Failure classes"; TigerBeetle's crash/liveness/correctness exit codes):
// a violated invariant is a correctness failure — something false was
// observed; a failed liveness check or a timeout is a liveness failure —
// something true never arrived; a trap, an abnormal exit, or a signal is a
// crash — the program died before saying either; the runner's own trouble
// is the harness class. Triage and corpus routing differ by class, so the
// result names it beside the signature.
func FailureClass(signature string) string {
	switch {
	case strings.HasPrefix(signature, "invariant:"), strings.HasPrefix(signature, "dispatch:"):
		// A dispatch realization disagreeing with its body is something
		// false observed too (docs/spec/93-simd.md section 6.2).
		return "correctness"
	case strings.HasPrefix(signature, "liveness:"), signature == "timeout":
		return "liveness"
	case strings.HasPrefix(signature, "exit:"):
		return "crash"
	case strings.HasPrefix(signature, "harness:"):
		return "harness"
	}
	return ""
}

// sanitizers is the set the test build instruments with: --sanitize's
// list, or the default set for a Config that only sets Sanitize.
func (cfg Config) sanitizers() toolchain.Sanitizers {
	if len(cfg.Sanitizers) > 0 {
		return cfg.Sanitizers
	}
	if cfg.Sanitize {
		return toolchain.DefaultSanitizers
	}
	return nil
}

// sanitizerRecord is the set an artifact or campaign records: empty for no
// sanitizers and for the default set, which `sanitize: true` alone has
// always meant, so those files keep their form.
func sanitizerRecord(set toolchain.Sanitizers) string {
	if set.String() == toolchain.DefaultSanitizers.String() {
		return ""
	}
	return set.String()
}

// semanticModel is the checked program of a package's test build, which
// its concurrent tests run on.
func semanticModel(pkg Package) (*compiler.SemanticModel, error) {
	comp, err := pkg.Compilation()
	if err != nil {
		return nil, err
	}
	return comp.SemanticModel().Get()
}

// runConcurrent explores a concurrent test's interleavings on the checked
// interpreter (package modelcheck; docs/spec/110-testing.md, "Concurrent
// tests"): every execution within the preemption and stale-read bounds,
// each checked for data races, the threads' assertions and the check
// clause.
func runConcurrent(pkg Package, test Test, model *compiler.SemanticModel, modelErr error, cfg Config) Result {
	result := Result{Test: test, Package: pkg.Dir, Seed: cfg.Seed}
	if modelErr != nil {
		result.Status, result.Failure = "error", modelErr.Error()
		return result
	}
	setup, threads, check := compiler.ConcurrentFunctions(test.Name, test.Threads)
	// modelcheck reads a zero bound as its default and a negative one as
	// none.
	none := func(bound int) int {
		if bound == 0 {
			return -1
		}
		return bound
	}
	opts := modelcheck.Options{Threads: threads, PreemptionBound: none(cfg.Preemptions), StaleReadBound: none(cfg.StaleReads)}
	if test.Setup {
		opts.Setup = setup
	}
	if test.Check {
		opts.Check = check
	}
	report, err := modelcheck.Explore(model, opts)
	if err != nil {
		result.Status, result.Failure = "error", err.Error()
		return result
	}
	result.Cases = report.Executions
	if report.Failure != nil {
		result.Status = "fail"
		text := demangleConcurrent(report.Failure.Error(), test)
		if !pkg.Module {
			text = sourcePositions(text, pkg.Source)
		}
		result.Failure = strings.ReplaceAll(text, "\n", "\n  ")
		return result
	}
	result.Status = "pass"
	if !report.Complete {
		explored := "not every sequentially consistent execution was explored"
		switch n := report.StaleReadsExplored; {
		case n == 0:
			explored = "every sequentially consistent execution was explored, not every one with a stale read"
		case n > 0:
			explored = fmt.Sprintf("every execution with at most %d stale reads was explored, not every one within the bound", n)
		}
		result.Output = fmt.Sprintf("  stopped after %d executions, the bound on executions: %s", report.Executions, explored)
	}
	return result
}

// demangleConcurrent spells the functions a concurrent test became by the
// clause they came from.
func demangleConcurrent(text string, test Test) string {
	setup, threads, check := compiler.ConcurrentFunctions(test.Name, test.Threads)
	replacements := []string{setup, "setup", check, "check"}
	for i, thread := range threads {
		replacements = append(replacements, thread, fmt.Sprintf("thread %d", i))
	}
	return strings.NewReplacer(replacements...).Replace(text)
}

// sourcePositions spells the positions of a bootstrap package's report in
// its files: Load assembles the package by concatenation, each file after a
// `// oak test source: NAME` line, so a line of the assembled source is a
// line of the file the last such marker names.
func sourcePositions(text, source string) string {
	type start struct {
		line int
		file string
	}
	var starts []start
	for i, line := range strings.Split(source, "\n") {
		if name, ok := strings.CutPrefix(line, "// oak test source: "); ok {
			starts = append(starts, start{line: i + 1, file: name})
		}
	}
	return assembledPosition.ReplaceAllStringFunc(text, func(match string) string {
		parts := assembledPosition.FindStringSubmatch(match)
		line, _ := strconv.Atoi(parts[1])
		for i := len(starts) - 1; i >= 0; i-- {
			if starts[i].line < line {
				return fmt.Sprintf("at %s:%d:%s", starts[i].file, line-starts[i].line, parts[2])
			}
		}
		return match
	})
}

var assembledPosition = regexp.MustCompile(`at (\d+):(\d+)`)
