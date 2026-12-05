package testrunner

import (
	"bytes"
	"context"
	"crypto/sha256"
	"debug/buildinfo"
	"encoding/hex"
	"fmt"
	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/codegen/metal"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

const engineVersion = "oak-test-v1-splitmix64-choice-bytes"
const outputLimit = 64 * 1024

type limitedBuffer struct {
	bytes.Buffer
	truncated bool
}

func (b *limitedBuffer) Write(p []byte) (int, error) {
	n := len(p)
	room := outputLimit - b.Len()
	if len(p) > room {
		b.truncated = true
		p = p[:room]
	}
	_, _ = b.Buffer.Write(p)
	return n, nil
}
func (b *limitedBuffer) text() string {
	s := b.String()
	if b.truncated {
		s += "\n[output truncated]"
	}
	return s
}

type nativeProgram struct {
	bin, dir, build string
	maxBytes        int
	timeout         time.Duration
	packageDir      string
	testNames       []string
	processTrace    *processTracer
	// wasi marks a wasip1/wasm32 test harness: the report file is passed as a
	// basename relative to p.dir (which the WASI runtime preopens as `.`).
	wasi bool
	// remove removes dir, the build directory, and takes it off the
	// command's record of scratch (buildNative).
	remove func()
	// emulator runs a foreign target's binary: the emulator's argv prefix
	// (`oak run --target`'s user-mode QEMU or OAK_EMULATOR), empty on the
	// host. Under `qemu-aarch64 -cpu max` the probe finds every feature the
	// emulated processor has, so a realization is selected — and its claim
	// checked — from a test on any host (docs/spec/93-simd.md section 6.2).
	emulator []string
	// env is the cases' environment: nil inherits the runner's; a
	// sanitized build adds the runtime option defaults the user did not
	// set (toolchain.Sanitizers.Environment).
	env []string
	// resident runs cases through resident harness workers (nativeServe);
	// idle holds the workers not running a case, workers every one alive.
	resident bool
	mu       sync.Mutex
	idle     []*residentWorker
	workers  map[*residentWorker]bool
	// metal is the program's kernels as Metal source and launch descriptors
	// (docs/spec/56-kernels.md section 5), nil when it declares none; the
	// runner replays recorded launches on the device with it.
	metal *metal.Result
	// retries is how often a timed-out execution suspected of starvation is
	// re-executed (--timeout-retries); retried counts the re-executions.
	// alone serializes them: every execution holds it shared, a
	// re-execution exclusively, so it runs with no other case of this
	// runner beside it (docs/spec/110-testing.md, "Timeouts and starvation").
	retries int
	retried atomic.Int64
	// used is the processor time at which a timed-out execution counts as
	// having used its budget (usedBudget).
	used  time.Duration
	alone sync.RWMutex
	// starve is a test hook: asked once per execution with the registry
	// index, a true answer stops the execution's process before it can run
	// the case, which simulates a machine that does not schedule it.
	starve func(index int) bool
	// observe is a test hook: called with the outcome of every execution
	// that run starts, the first and each re-execution, in order.
	observe func(out outcome)
}
type outcome struct {
	status, signature, output string
	classes                   map[uint32]bool
	trace                     []TraceEvent
	traceTruncated            bool
	commands                  []Command
	// launches are the kernel launches the case recorded through
	// test_launch (docs/spec/110-testing.md, "Launch targets").
	launches []launchRecord
	// got and want are the values a test_check_eq_*/test_check_ne_* failure
	// reported, spelled in the operand type; wantNot marks the "not equal"
	// form. Empty for every other outcome.
	got, want string
	wantNot   bool
	// timedOut marks an execution the watchdog ended. cpu is the processor
	// time (user plus system) its process had consumed by then, meaningful
	// when cpuKnown; retries is how many re-executions preceded this one.
	timedOut bool
	cpu      time.Duration
	cpuKnown bool
	retries  int
}

// starvedShare is the classification threshold of a timed-out execution in
// a plain build
// (docs/spec/110-testing.md, "Timeouts and starvation"): one that consumed
// less than timeout/starvedShare of processor time is suspected of having
// been starved. A case that was not scheduled, or that blocks, has used a
// millisecond or less; a spinning case on a 16-core machine at a load
// average of 110 to 170 still received 135 to 330 ms of a 2 s budget. A
// sixty-fourth of the budget (31.25 ms of 2 s) lies between the two.
const starvedShare = 64

// sanitizedStartup is the least processor time that counts as a used
// budget in a sanitized build. A sanitizer runtime costs processor time
// before the case's first instruction — measured on darwin/arm64 for a
// case that only blocks: 20 to 24 ms in a fork of an AddressSanitizer
// worker and 50 to 70 ms in a process of its own, 80 to 245 ms in a fork
// of a ThreadSanitizer worker — so a case that never ran would pass the
// plain threshold. Half a second is twice the largest of those. A
// spinning case under a short --timeout may receive less; it is then
// executed again, which costs time and changes no verdict.
const sanitizedStartup = 500 * time.Millisecond

// usedBudget is the classification threshold of a timed-out execution
// under timeout: a sixty-fourth of it, and in a sanitized build at least
// sanitizedStartup.
func usedBudget(timeout time.Duration, sanitized bool) time.Duration {
	used := timeout / starvedShare
	if sanitized {
		used = max(used, sanitizedStartup)
	}
	return used
}

// suspectedStarved reports whether a timed-out execution may have been
// denied the processor rather than have used its budget, which is `used`
// of processor time (usedBudget). An unknown processor time is suspected
// too: the worker that would have reported it was itself not scheduled in
// time. The answer never decides the verdict alone; it only selects the
// executions worth running again.
func suspectedStarved(out outcome, used time.Duration) bool {
	return out.timedOut && (!out.cpuKnown || out.cpu < used)
}

// run executes one case and applies the starvation rule to a timeout
// (docs/spec/110-testing.md, "Timeouts and starvation"). An execution the
// watchdog ended after it consumed its share of processor time is a
// timeout at once. One that consumed almost none was either not scheduled
// or is blocked by its own doing, and the processor time cannot tell the
// two apart; the same input is therefore executed again, alone, under the
// same budget, at most p.retries times. A re-execution that completes is
// the case's outcome, whatever it is; if every one times out, so does the
// case. A hang that depends only on the input times out every time, so it
// is never reported as anything else.
func (p *nativeProgram) run(index int, input []byte) outcome {
	out := p.runOnce(index, input)
	if p.observe != nil {
		p.observe(out)
	}
	if p.retries <= 0 || !suspectedStarved(out, p.used) {
		return out
	}
	p.alone.Lock()
	defer p.alone.Unlock()
	for retry := 1; retry <= p.retries; retry++ {
		p.retried.Add(1)
		out = p.execute(index, input)
		out.retries = retry
		if p.observe != nil {
			p.observe(out)
		}
		if !suspectedStarved(out, p.used) {
			break
		}
	}
	return out
}

// runOnce executes one case once, beside whatever other cases are running.
func (p *nativeProgram) runOnce(index int, input []byte) outcome {
	p.alone.RLock()
	defer p.alone.RUnlock()
	return p.execute(index, input)
}

// failureValues spells the two 64-bit values a fail-values report carries in
// the operand's own type: kind bit 2 reads them as signed, bit 4 as Bool,
// otherwise unsigned; bit 1 marks a "not equal" check.
func failureValues(got, want uint64, kind uint64) (gotText, wantText string, wantNot bool) {
	spell := func(v uint64) string {
		switch {
		case kind&4 != 0:
			if v != 0 {
				return "true"
			}
			return "false"
		case kind&2 != 0:
			return strconv.FormatInt(int64(v), 10)
		default:
			return strconv.FormatUint(v, 10)
		}
	}
	return spell(got), spell(want), kind&1 != 0
}

func buildNative(pkg Package, cfg Config) (*nativeProgram, error) {
	// The build directory is scratch, and so is everything in it: the
	// test program and the report file of each case. Recorded where it is
	// made, it goes with the command even when a signal ends the command
	// where no function returns to remove it (internal/childproc).
	dir, remove, err := childproc.MkdirScratch("", "oak-test-*")
	if err != nil {
		return nil, err
	}
	keep := false
	defer func() {
		if !keep {
			remove()
		}
	}()
	adapter, err := loadAdapter(cfg.Adapter)
	if err != nil {
		return nil, err
	}
	// The harness links its own C main and renames the application's entry
	// wrapper, which is compiled all the same: main is optional, and a
	// parameterless main needs a result the wrapper returns
	// (docs/spec/90-backend.md §3a).
	compilation := packageCompilation(pkg, adapter).WithEntryWrapper()
	if cfg.sanitizers().Has(toolchain.Elision) {
		// Every check the checker proved unnecessary stays in the test
		// build (docs/spec/115-tooling.md section 1a).
		compilation = compilation.WithElisionAudit()
	}
	sanitized := len(cfg.sanitizers().Runtime()) > 0
	if sanitized {
		// A report names Oak lines: absolute line directives, read from the
		// debug information the harness's -g writes.
		compilation = compilation.WithDebugInfo()
	}
	var kernels *metal.Result
	if emitted, err := compilation.EmitMetal().Get(); err == nil && emitted != nil && len(emitted.Kernels) > 0 {
		kernels = emitted
	}
	// The harness and the program share one C file, and the harness calls
	// the host by name (fork, poll, waitpid). An export may not define a
	// function the harness calls, so the compilation is handed the file's
	// text without the unit (compiler.WithHarness; docs/spec/92-ffi.md
	// section 2.9.3). nativeSource writes the file around the unit it is
	// given, so the text that is read is the text that is compiled.
	inputLimit := packageInputLimit(pkg, cfg.MaxBytes)
	if cfg.replayHarnessMaxBytes != 0 {
		inputLimit = cfg.replayHarnessMaxBytes
	}
	nativeSource := func(generated string) string {
		var source strings.Builder
		fmt.Fprintf(&source, "#define OAK_COMMAND_LIMIT %d\n#define OAK_MAX_BYTES %d\n#define OAK_OUTPUT_LIMIT %d\n", min(commandLimit, cfg.MaxBytes/commandWidth), inputLimit, outputLimit)
		source.WriteString(nativePreamble)
		source.WriteString("\n#define main oak_test_application_entry\n")
		source.WriteString(generated)
		source.WriteString("\n#undef main\n")
		source.WriteString(`
static int oak_test_case(long index, const char *report_path, unsigned char *data, size_t size) {
 oak_test_report_path = report_path;
 oak_test_report = fopen(report_path, "w");
 if (!oak_test_report) return 121;
 switch (index) {
`)
		for i, test := range pkg.Registry {
			fmt.Fprintf(&source, "case %d: oak_test_generating = %d; %s(", i, map[bool]int{true: 1, false: 0}[test.Kind == "generator"], pkg.symbol(test.Name))
			if test.Kind != "unit" && test.Kind != "launch" {
				source.WriteString("(oak_view_u8){data, (u32)size}")
			}
			source.WriteString("); break;\n")
		}
		source.WriteString("default: return 124;\n}\nfputs(\"pass\\n\", oak_test_report);\nfclose(oak_test_report);\nreturn 0;\n}\n")
		source.WriteString(nativeServe)
		source.WriteString(`
int main(int argc, char **argv) {
#if !defined(_WIN32) && !defined(__wasi__)
 if (argc == 2 && strcmp(argv[1], "serve") == 0) return oak_test_serve();
#endif
 if (argc != 3) return 120;
 unsigned char *data = calloc(OAK_MAX_BYTES + 1u, 1u);
 if (!data) return 122;
 size_t size = fread(data, 1, OAK_MAX_BYTES + 1u, stdin);
 if (ferror(stdin) || size > OAK_MAX_BYTES) return 123;
 int code = oak_test_case(strtol(argv[1], NULL, 10), argv[2], data, size);
 free(data);
 return code;
}
`)
		return source.String()
	}
	generated, err := compilation.WithHarness(nativeSource("")).EmitC().Get()
	if err != nil {
		return nil, err
	}
	// The manifests' native inputs (`link`, `framework`; docs/spec/83-modules.md
	// section 4.6) link into the test binary exactly as into `oak build`'s.
	inputs, err := compilation.LinkInputs()
	if err != nil {
		return nil, err
	}
	linkTarget := pkg.Target
	if linkTarget.OS == "" {
		linkTarget = target.Host()
	}
	inputs, err = compiler.ResolveSDKLinks(inputs, linkTarget)
	if err != nil {
		return nil, err
	}
	linkArgs, linkIdentity, err := linkArguments(inputs, dir, linkTarget)
	if err != nil {
		return nil, err
	}
	source := nativeSource(generated)
	cpath := filepath.Join(dir, "test.c")
	if err := os.WriteFile(cpath, []byte(source), 0600); err != nil {
		return nil, err
	}
	cc, err := exec.LookPath(cfg.CC)
	if err != nil {
		return nil, err
	}
	// What the C means is the C lane's one dialect, the list `oak build`
	// passes (toolchain.SemanticFlags; docs/spec/90-backend.md section 2b),
	// so a test exercises the program that ships. The harness's own flags
	// follow it and change no meaning: the optimization level `oak build`
	// defaults to, debug information, and OAK_CHECK_DISPATCH, under which a
	// dispatched function compares its realization with its meaning
	// (docs/spec/93-simd.md section 6.2).
	flags := append(toolchain.SemanticFlags(), "-O1", "-g", "-DOAK_CHECK_DISPATCH=1")
	versionArgs := []string{"--version"}
	// The host's compiler is --cc's word, and what it is is not known.
	kind := "explicit"
	if pkg.Target.OS != "" && !pkg.Target.IsHost() {
		// A foreign target compiles through the toolchain `oak build --target`
		// resolves — zig cc, a cross clang, a GNU cross compiler — with the
		// driver's target arguments before the compilation's own; --cc is the
		// host's compiler and does not apply.
		drv, err := toolchain.Resolve(pkg.Target, toolchain.Options{CPU: cfg.CPU}, nil, nil)
		if err != nil {
			return nil, fmt.Errorf("oak test --target %s: %w", pkg.Target, err)
		}
		cc, kind = drv.Path, drv.Kind
		flags = append(append([]string{}, drv.Args...), flags...)
		// `zig cc --version`, not `zig --version`: the identity query goes
		// through the driver's own arguments.
		versionArgs = append(append([]string{}, drv.Args...), "--version")
		if drv.Static {
			flags = append(flags, "-static")
		}
	} else {
		// The host's harness is compiled by --cc, not by a resolved driver,
		// so it asks for stack probes itself, where Resolve puts them for
		// every driver it returns (toolchain.StackProbeFlags;
		// docs/spec/90-backend.md section 2c): a test runs the frames the
		// built program has.
		flags = append(toolchain.StackProbeFlags(linkTarget), flags...)
	}
	flags = append(flags, cfg.sanitizers().CompileFlags(linkTarget)...)
	args := append(append([]string{}, flags...), "-o", filepath.Join(dir, "test"), cpath)
	args = append(args, linkArgs...)
	args = append(args, "-lm")
	adapterIdentity := ""
	if adapter != nil {
		adapterIdentity = adapter.identity
		for i, data := range adapter.objects {
			path := filepath.Join(dir, fmt.Sprintf("adapter-%d%s", i, filepath.Ext(adapter.manifest.Objects[i].Path)))
			if err := os.WriteFile(path, data, 0600); err != nil {
				return nil, err
			}
			args = append(args, path)
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), cfg.BuildTimeout)
	defer cancel()
	version := exec.CommandContext(ctx, cc, versionArgs...)
	version.Dir = dir // any stray output a driver writes lands in the build directory
	var versionOutput limitedBuffer
	version.Stdout, version.Stderr = &versionOutput, &versionOutput
	cfg.processTrace.command("compiler-identity", pkg.Dir, version)
	// The compiler is a child of the command: a signal to the command
	// ends it, and what it started, with the command
	// (docs/spec/115-tooling.md section 1, "Signals").
	if err := childproc.Run(version); err != nil {
		return nil, fmt.Errorf("C compiler identity: %w", err)
	}
	// Generated C captures compiler/lowering changes; flags and compiler identity
	// prevent replay under a silently different native build.
	hash := sha256.Sum256([]byte(engineVersion + "\n" + source + "\n" + strings.Join(flags, " ") + "\n" + versionOutput.String() + "\nadapter-v1:" + adapterIdentity + "\nlink-v1:" + linkIdentity))
	// The same identity keys the build cache (docs/spec/115-tooling.md
	// section 3): an unchanged test binary is copied, not recompiled.
	binary := filepath.Join(dir, "test")
	cacheKey := ""
	// On macOS the debug map a sanitizer symbolizes from is the .dSYM
	// bundle beside the executable, which the cache does not hold, so a
	// sanitized build there compiles (as an `oak build --debug` does).
	cacheable := !(sanitized && runtime.GOOS == "darwin")
	if identity, err := buildcache.CompilerIdentity(cc); err == nil && cacheable {
		// As a build's key, this one holds the variables the compiler reads
		// from its environment (toolchain.EnvironmentIdentity;
		// docs/spec/115-tooling.md section 3.1).
		cacheKey = buildcache.Key("oak-test-v2", hex.EncodeToString(hash[:]), identity, toolchain.EnvironmentIdentity(kind, os.Environ()))
	}
	cached := false
	if cacheKey != "" {
		if entry, ok := buildcache.Lookup(cacheKey); ok {
			cached = buildcache.Copy(entry, binary) == nil
		}
	}
	if !cached {
		var output limitedBuffer
		cmd := exec.CommandContext(ctx, cc, args...)
		cmd.Dir = dir
		cmd.Stdout, cmd.Stderr = &output, &output
		cfg.processTrace.command("compile", pkg.Dir, cmd)
		if err := childproc.Run(cmd); err != nil {
			// A name of the program that a header of the file defines as
			// a macro stops the C compiler at the name's stop line. The
			// runner says so as the C stage of a build does, with
			// OAK-C0601 at the name's declaration, and not in the C
			// compiler's words about test.c (docs/spec/90-backend.md,
			// "C identifier mangling").
			if names := compiler.StoppedAtHeaderNames(output.text(), filepath.Base(cpath), source, linkTarget.String(), func() ([]byte, error) {
				listing := exec.CommandContext(ctx, cc, append(append([]string{}, flags...), "-E", "-dD", cpath)...)
				listing.Dir = dir
				cfg.processTrace.command("preprocess", pkg.Dir, listing)
				return childproc.Output(listing)
			}); names != nil {
				return nil, compilation.RefuseHeaderNames(names)
			}
			return nil, fmt.Errorf("C compilation: %w\n%s", err, output.text())
		}
		if cacheKey != "" {
			_ = buildcache.Store(cacheKey, binary)
		}
	}
	keep = true
	// Resident workers fork per case, which the host's own harness supports
	// everywhere but Windows; a cross-built harness runs one process per
	// case as before.
	resident := cfg.Resident && residentSupported && (pkg.Target.OS == "" || pkg.Target.IsHost())
	// A linked Go runtime starts its own threads before main. A forked
	// child loses those threads. Inspect the finished executable so unused
	// archives and ordinary native libraries keep the fast worker path.
	if resident && len(inputs) != 0 {
		if _, err := buildinfo.ReadFile(binary); err == nil {
			resident = false
		}
	}
	names := make([]string, len(pkg.Registry))
	for i, test := range pkg.Registry {
		names[i] = test.Name
	}
	return &nativeProgram{bin: filepath.Join(dir, "test"), dir: dir, remove: remove, build: hex.EncodeToString(hash[:]), maxBytes: inputLimit, timeout: cfg.Timeout, retries: cfg.TimeoutRetries, used: usedBudget(cfg.Timeout, sanitized), starve: cfg.starve, observe: cfg.observe, metal: kernels, resident: resident, wasi: linkTarget.WASI(), workers: map[*residentWorker]bool{}, packageDir: pkg.Dir, testNames: names, processTrace: cfg.processTrace, env: sanitizerEnvironment(cfg)}, nil
}

// linkArguments spells the manifests' native inputs as C compiler arguments
// and returns an identity covering each object's bytes and each framework's
// name for the build fingerprint (docs/spec/83-modules.md section 4.6). A
// `framework` line links only on macOS and is skipped elsewhere.
func linkArguments(inputs []compiler.LinkInput, dir string, linkTarget target.Target) ([]string, string, error) {
	var args []string
	var identity strings.Builder
	for _, input := range inputs {
		switch input.Kind {
		case "source":
			// A library realization's C shim (stdlib.NativeShims), written
			// beside the harness and compiled with it.
			path := filepath.Join(dir, filepath.Base(input.Path))
			if err := os.WriteFile(path, []byte(input.Source), 0o600); err != nil {
				return nil, "", fmt.Errorf("link %s: %w", input.Path, err)
			}
			sum := sha256.Sum256([]byte(input.Source))
			fmt.Fprintf(&identity, "source %s %x\n", input.Path, sum)
			args = append(args, path)
		case "object":
			data, err := os.ReadFile(input.Path)
			if err != nil {
				return nil, "", fmt.Errorf("link %s: %w", input.Path, err)
			}
			sum := sha256.Sum256(data)
			fmt.Fprintf(&identity, "object %s %x\n", input.Path, sum)
			args = append(args, input.Path)
		case "framework":
			fmt.Fprintf(&identity, "framework %s\n", input.Path)
			if linkTarget.MachO() {
				args = append(args, "-framework", input.Path)
			}
		}
	}
	return args, identity.String(), nil
}

const nativePreamble = `
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static FILE *oak_test_report;
static const char *oak_test_report_path;
static unsigned oak_test_generating, oak_test_emitted_count;
/* Recorded kernel launches (docs/spec/110-testing.md, "Launch targets"):
   a binary sidecar beside the report, one record per test_launch — the
   kernel and grid, each argument's bytes before the run, each span's
   bytes after — which the runner replays on the device. */
static FILE *oak_test_launches;
static void oak_test_launch_file(void) {
 if (oak_test_launches || !oak_test_report_path) return;
 char path[4096];
 snprintf(path, sizeof path, "%s.launches", oak_test_report_path);
 oak_test_launches = fopen(path, "wb");
}
void oak_test_host_launch_begin(const char *kernel, uint32_t grid) {
 oak_test_launch_file();
 if (oak_test_launches) fprintf(oak_test_launches, "launch %s %u\n", kernel, (unsigned)grid);
}
static void oak_test_launch_bytes(const void *base, uint32_t bytes) {
 if (bytes) fwrite(base, 1, bytes, oak_test_launches);
 fputc('\n', oak_test_launches);
}
void oak_test_host_launch_arg(const char *name, const char *kind, const char *element, const void *base, uint32_t bytes) {
 if (!oak_test_launches) return;
 fprintf(oak_test_launches, "arg %s %s %s %u\n", name, kind, element, (unsigned)bytes);
 oak_test_launch_bytes(base, bytes);
}
void oak_test_host_launch_out(const char *name, const void *base, uint32_t bytes) {
 if (!oak_test_launches) return;
 fprintf(oak_test_launches, "out %s %u\n", name, (unsigned)bytes);
 oak_test_launch_bytes(base, bytes);
}
void oak_test_host_launch_end(void) {
 if (oak_test_launches) { fputs("end\n", oak_test_launches); fflush(oak_test_launches); }
}
uint32_t oak_test_host_command_limit(void) { return OAK_COMMAND_LIMIT; }
void oak_test_host_command(uint32_t kind, uint32_t target, uint32_t value) {
 if (!oak_test_report) exit(125);
 if (!oak_test_generating || oak_test_emitted_count >= OAK_COMMAND_LIMIT) {
  fputs("error command-mode-or-limit\n", oak_test_report); fflush(oak_test_report); exit(125);
 }
 fprintf(oak_test_report, "command %u %u %u\n", (unsigned)kind, (unsigned)target, (unsigned)value);
 oak_test_emitted_count++;
}
static unsigned oak_test_trace_count;
void oak_test_host_trace(uint32_t id, uint64_t a, uint64_t b) {
 if (!oak_test_report) return;
 if (oak_test_trace_count < 256) {
  fprintf(oak_test_report, "trace %u %llu %llu\n", (unsigned)id, (unsigned long long)a, (unsigned long long)b);
  oak_test_trace_count++;
 } else if (oak_test_trace_count == 256) {
  fputs("trace-truncated\n", oak_test_report);
  oak_test_trace_count++;
 }
 fflush(oak_test_report);
}
void oak_test_host_fail(uint32_t id) {
 if (oak_test_report) { fprintf(oak_test_report, "fail %u\n", (unsigned)id); fflush(oak_test_report); }
 exit(101);
}
void oak_test_host_fail_values(uint32_t id, uint64_t got, uint64_t want, uint32_t kind) {
 if (oak_test_report) {
  fprintf(oak_test_report, "fail-values %u %llu %llu %u\n", (unsigned)id, (unsigned long long)got, (unsigned long long)want, (unsigned)kind);
  fflush(oak_test_report);
 }
 exit(101);
}
void oak_test_host_liveness(uint32_t id) {
 if (oak_test_report) { fprintf(oak_test_report, "liveness %u\n", (unsigned)id); fflush(oak_test_report); }
 exit(101);
}
void oak_test_host_discard(void) {
 if (oak_test_report) { fputs("discard\n", oak_test_report); fflush(oak_test_report); }
 exit(102);
}
void oak_test_host_classify(uint32_t id) {
 if (oak_test_report) { fprintf(oak_test_report, "class %u\n", (unsigned)id); fflush(oak_test_report); }
}
void oak_test_host_dispatch_divergence(const char *function, const char *feature) {
 if (oak_test_report) { fprintf(oak_test_report, "dispatch %s %s\n", function, feature); fflush(oak_test_report); }
 exit(101);
}
`

// nativeServe is the harness's resident mode (docs/spec/110-testing.md,
// "Resident workers"): started once as `test serve`, the process reads case
// records from stdin — index, report path and input bytes, each length
// checked before it is read — and runs every case in a fresh fork of
// itself, so a case sees exactly the state a new process would, while the
// process start-up and the sanitizer runtime's initialization are paid
// once per worker instead of once per case. The child's output is drained
// into the same bound the per-process path applies; the reply carries the
// wait status, the output, whether it was truncated, and the processor
// time the child consumed. The parent uses read and write, never stdio, so
// the child inherits no buffered bytes.
//
// The case deadline (docs/spec/110-testing.md, "Timeouts and starvation")
// reaches the worker as the end of its stdin: while a case runs the worker
// waits on both the child's output and its own stdin, and when the runner
// closes stdin it kills the child, reaps it, and still replies, so that the
// runner learns how much processor time the killed case had used. The
// worker kills only a child it has not reaped, so the pid is its own. The
// harness is compiled as strict C99, under which the C library declares
// kill only on request; the declaration below is the POSIX one.
const nativeServe = `
#include <string.h>
#if !defined(_WIN32) && !defined(__wasi__)
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <unistd.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
extern int kill(pid_t, int);
/* Processor time, user plus system, of every child reaped so far. */
static uint64_t oak_test_children_micros(void) {
 struct rusage usage;
 if (getrusage(RUSAGE_CHILDREN, &usage) != 0) return 0;
 return ((uint64_t)usage.ru_utime.tv_sec + (uint64_t)usage.ru_stime.tv_sec) * 1000000u
  + (uint64_t)usage.ru_utime.tv_usec + (uint64_t)usage.ru_stime.tv_usec;
}
static int oak_test_read_exact(int fd, void *buf, size_t n) {
 unsigned char *p = (unsigned char *)buf;
 while (n) {
  ssize_t r = read(fd, p, n);
  if (r < 0) { if (errno == EINTR) continue; return 0; }
  if (r == 0) return 0;
  p += r; n -= (size_t)r;
 }
 return 1;
}
static int oak_test_write_all(int fd, const void *buf, size_t n) {
 const unsigned char *p = (const unsigned char *)buf;
 while (n) {
  ssize_t w = write(fd, p, n);
  if (w < 0) { if (errno == EINTR) continue; return 0; }
  p += w; n -= (size_t)w;
 }
 return 1;
}
static int oak_test_serve(void) {
 unsigned char *out = malloc(OAK_OUTPUT_LIMIT);
 unsigned char *data = malloc(OAK_MAX_BYTES + 1u);
 char *path = malloc(4097);
 if (!out || !data || !path) return 122;
 for (;;) {
  uint32_t header[3];
  if (!oak_test_read_exact(0, header, sizeof header)) return 0;
  if (header[1] == 0 || header[1] > 4096 || header[2] > OAK_MAX_BYTES) return 123;
  if (!oak_test_read_exact(0, path, header[1])) return 123;
  path[header[1]] = 0;
  if (header[2] && !oak_test_read_exact(0, data, header[2])) return 123;
  int pipefd[2];
  if (pipe(pipefd) != 0) return 126;
  fflush(NULL);
  pid_t pid = fork();
  if (pid < 0) return 126;
  if (pid == 0) {
   close(pipefd[0]);
   if (dup2(pipefd[1], 1) < 0 || dup2(pipefd[1], 2) < 0) _exit(126);
   close(pipefd[1]);
   int devnull = open("/dev/null", O_RDONLY);
   if (devnull < 0 || dup2(devnull, 0) < 0) _exit(126);
   close(devnull);
   exit(oak_test_case((long)header[0], path, data, header[2]));
  }
  close(pipefd[1]);
  size_t got = 0;
  uint32_t flags = 0;
  uint64_t before = oak_test_children_micros();
  int expired = 0;
  for (;;) {
   unsigned char sink[4096];
   if (!expired) {
    /* Wait for output or for the deadline: the runner sends nothing
       during a case, so stdin turns ready only when it is closed. */
    struct pollfd ready[2];
    ready[0].fd = 0; ready[0].events = POLLIN; ready[0].revents = 0;
    ready[1].fd = pipefd[0]; ready[1].events = POLLIN; ready[1].revents = 0;
    if (poll(ready, 2, -1) < 0) { if (errno == EINTR) continue; break; }
    if (ready[0].revents) { expired = 1; kill(pid, SIGKILL); }
    if (!ready[1].revents) continue;
   }
   ssize_t r = read(pipefd[0], sink, sizeof sink);
   if (r < 0) { if (errno == EINTR) continue; break; }
   if (r == 0) break;
   size_t room = OAK_OUTPUT_LIMIT - got;
   if ((size_t)r > room) { memcpy(out + got, sink, room); got += room; flags |= 1u; }
   else { memcpy(out + got, sink, (size_t)r); got += (size_t)r; }
  }
  close(pipefd[0]);
  int status = 0;
  while (waitpid(pid, &status, 0) < 0) { if (errno != EINTR) return 126; }
  uint64_t micros = oak_test_children_micros() - before;
  uint32_t reply[6];
  reply[0] = WIFSIGNALED(status) ? 1u : 0u;
  reply[1] = WIFSIGNALED(status) ? (uint32_t)WTERMSIG(status) : (uint32_t)WEXITSTATUS(status);
  reply[2] = (uint32_t)got;
#ifdef WCOREDUMP
  if (WIFSIGNALED(status) && WCOREDUMP(status)) flags |= 2u;
#endif
  reply[3] = flags;
  reply[4] = (uint32_t)micros;
  reply[5] = (uint32_t)(micros >> 32);
  if (!oak_test_write_all(1, reply, sizeof reply) || (got && !oak_test_write_all(1, out, got))) return 126;
 }
}
#endif
`

func (p *nativeProgram) execute(index int, input []byte) (result outcome) {
	result = outcome{status: "fail", classes: map[uint32]bool{}}
	if len(input) > p.maxBytes {
		result.signature = "harness:input-too-large"
		return result
	}
	// One report file per execution: workers run cases concurrently.
	reportFile, err := os.CreateTemp(p.dir, "report-*")
	if err != nil {
		result.signature = "harness:report-file"
		result.output = err.Error()
		return result
	}
	reportPath := reportFile.Name()
	_ = reportFile.Close()
	defer os.Remove(reportPath)
	defer os.Remove(reportPath + ".launches")
	var status exitStatus
	var timedOut bool
	starve := p.starve != nil && p.starve(index)
	if p.resident {
		ran := p.runResident(index, input, reportPath, starve)
		status, result.output, timedOut = ran.status, ran.output, ran.timedOut
		result.cpu, result.cpuKnown = ran.cpu, ran.cpuKnown
	} else {
		ctx, cancel := context.WithTimeout(context.Background(), p.timeout)
		defer cancel()
		reportArg := reportPath
		if p.wasi {
			reportArg = filepath.Base(reportPath)
		}
		argv := append(append([]string{}, p.emulator...), p.bin, strconv.Itoa(index), reportArg)
		cmd := exec.CommandContext(ctx, argv[0], argv[1:]...)
		if p.wasi {
			cmd.Dir = p.dir
		}
		cmd.Env = p.env
		cmd.Stdin = bytes.NewReader(input)
		if starve {
			// The harness reads its input to the end before it runs the
			// case, so stopping the process when the input is first asked
			// for stops it before the case.
			cmd.Stdin = &stoppingReader{cmd: cmd, input: cmd.Stdin}
		}
		var output limitedBuffer
		cmd.Stdout, cmd.Stderr = &output, &output
		// Bound pipe draining too: a descendant must not keep the runner waiting.
		cmd.WaitDelay = 100 * time.Millisecond
		p.traceCase("exec", p.processTrace.context(cmd), index, reportPath, len(input), 0)
		// The case's process is a child of the command, in a session of
		// its own: it ends with the command (internal/childproc).
		status = statusOf(childproc.Run(cmd))
		result.output = output.text()
		timedOut = ctx.Err() != nil
		// The processor time of the process the runner started: the test
		// binary, or the emulator that ran a foreign one.
		if state := cmd.ProcessState; state != nil {
			result.cpu, result.cpuKnown = state.UserTime()+state.SystemTime(), true
		}
	}
	// Read the flushed prefix even when a watchdog killed the process. A
	// partial final report line must not hide the original timeout outcome.
	defer func() {
		if timedOut {
			result.status, result.signature, result.timedOut = "fail", "timeout", true
		}
	}()
	var report []byte
	if f, openErr := os.Open(reportPath); openErr == nil {
		report, _ = io.ReadAll(io.LimitReader(f, outputLimit+1))
		_ = f.Close()
	}
	if len(report) > outputLimit {
		result.signature = "harness:report-limit"
		return result
	}
	if launches, launchErr := readLaunches(reportPath + ".launches"); launchErr != nil {
		result.signature = "harness:bad-launch-record"
		result.output += launchErr.Error()
		return result
	} else {
		result.launches = launches
	}
	terminal := ""
	for _, line := range strings.Split(strings.TrimSpace(string(report)), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 0 {
			continue
		}
		if len(fields) == 2 && fields[0] == "error" {
			result.signature = "harness:" + fields[1]
			return result
		} else if len(fields) == 4 && fields[0] == "command" {
			kind, e1 := strconv.ParseUint(fields[1], 10, 32)
			target, e2 := strconv.ParseUint(fields[2], 10, 32)
			value, e3 := strconv.ParseUint(fields[3], 10, 32)
			if e1 != nil || e2 != nil || e3 != nil || len(result.commands) >= min(commandLimit, p.maxBytes/commandWidth) {
				result.signature = "harness:bad-command-report"
				return result
			}
			result.commands = append(result.commands, Command{Kind: uint32(kind), Target: uint32(target), Value: uint32(value)})
		} else if len(fields) == 4 && fields[0] == "trace" {
			id, e1 := strconv.ParseUint(fields[1], 10, 32)
			a, e2 := strconv.ParseUint(fields[2], 10, 64)
			b, e3 := strconv.ParseUint(fields[3], 10, 64)
			if e1 != nil || e2 != nil || e3 != nil || len(result.trace) >= traceLimit || result.traceTruncated {
				result.signature = "harness:bad-report"
				return result
			}
			result.trace = append(result.trace, TraceEvent{ID: uint32(id), A: a, B: b})
		} else if len(fields) == 1 && fields[0] == "trace-truncated" {
			if len(result.trace) != traceLimit || result.traceTruncated {
				result.signature = "harness:bad-report"
				return result
			}
			result.traceTruncated = true
		} else if len(fields) == 5 && fields[0] == "fail-values" {
			_, e1 := strconv.ParseUint(fields[1], 10, 32)
			got, e2 := strconv.ParseUint(fields[2], 10, 64)
			want, e3 := strconv.ParseUint(fields[3], 10, 64)
			kind, e4 := strconv.ParseUint(fields[4], 10, 32)
			if e1 != nil || e2 != nil || e3 != nil || e4 != nil || kind > 7 {
				result.signature = "harness:bad-report"
				return result
			}
			terminal = "fail"
			result.signature = "invariant:" + fields[1]
			result.got, result.want, result.wantNot = failureValues(got, want, kind)
		} else if len(fields) == 2 && (fields[0] == "class" || fields[0] == "fail" || fields[0] == "liveness") {
			id, e := strconv.ParseUint(fields[1], 10, 32)
			if e != nil {
				result.signature = "harness:bad-report"
				return result
			}
			switch fields[0] {
			case "class":
				result.classes[uint32(id)] = true
			case "fail":
				terminal = "fail"
				result.signature = "invariant:" + fields[1]
			default:
				// A liveness check failed: the run ends like a failed
				// invariant, under its own signature and class.
				terminal = "fail"
				result.signature = "liveness:" + fields[1]
			}
		} else if len(fields) == 3 && fields[0] == "dispatch" {
			// A realization disagreed with its meaning (docs/spec/93-simd.md
			// section 6.2): the signature names the function and feature.
			if !identifierLike(fields[1]) || !identifierLike(fields[2]) {
				result.signature = "harness:bad-report"
				return result
			}
			terminal = "fail"
			result.signature = "dispatch:" + fields[1] + ":" + fields[2]
		} else if len(fields) == 1 && (fields[0] == "pass" || fields[0] == "discard") {
			terminal = fields[0]
		} else {
			result.signature = "harness:bad-report"
			return result
		}
	}
	if status.passed() && terminal == "pass" {
		result.status = "pass"
		return result
	}
	if status.ran && !status.passed() {
		if status.exited && status.code == 102 && terminal == "discard" {
			result.status = "discard"
			return result
		}
		if status.exited && status.code == 101 && terminal == "fail" {
			return result
		}
		result.signature = "exit:" + status.String()
		return result
	}
	result.signature = "harness:missing-result"
	// A timed-out case has no result because the watchdog killed it: the
	// error left behind is the runner's own (a resident worker's closed
	// pipe), not something the test wrote, and the outcome is "timeout".
	if status.err != nil && !timedOut {
		result.output += "\n" + status.err.Error()
	}
	return result
}

// stoppingReader stops cmd's process the first time its input is read (the
// starve test hook). os/exec copies a non-file Stdin from a goroutine it
// starts after the process, so cmd.Process is set by then.
type stoppingReader struct {
	cmd   *exec.Cmd
	input io.Reader
	once  sync.Once
}

func (r *stoppingReader) Read(p []byte) (int, error) {
	r.once.Do(func() { stopProcess(r.cmd) })
	return r.input.Read(p)
}

// exitStatus is how a case's process ended, the same for a process the
// runner started and for a fork a resident worker reported.
type exitStatus struct {
	ran    bool // the process ran to an end: exited or killed by a signal
	exited bool
	code   int
	signal syscall.Signal
	core   bool
	err    error // when !ran: why it did not
}

func (s exitStatus) passed() bool { return s.ran && s.exited && s.code == 0 }

// String spells the status as os.ProcessState does, so signatures are the
// same on both paths.
func (s exitStatus) String() string {
	text := ""
	switch {
	case s.exited:
		text = "exit status " + strconv.Itoa(s.code)
	default:
		text = "signal: " + s.signal.String()
	}
	if s.core {
		text += " (core dumped)"
	}
	return text
}

// statusOf reads a finished exec.Cmd's error.
func statusOf(err error) exitStatus {
	if err == nil {
		return exitStatus{ran: true, exited: true}
	}
	exit, ok := err.(*exec.ExitError)
	if !ok {
		return exitStatus{err: err}
	}
	ws, ok := exit.Sys().(syscall.WaitStatus)
	if !ok {
		return exitStatus{ran: true, exited: true, code: exit.ExitCode()}
	}
	if ws.Signaled() {
		return exitStatus{ran: true, signal: ws.Signal(), core: ws.CoreDump()}
	}
	return exitStatus{ran: true, exited: true, code: ws.ExitStatus()}
}

// identifierLike accepts the names a dispatch report line carries: letters,
// digits, and underscores, as an Oak or internal function name spells them.
func identifierLike(name string) bool {
	if name == "" || len(name) > 256 {
		return false
	}
	for _, r := range name {
		if !(r == '_' || (r >= '0' && r <= '9') || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z')) {
			return false
		}
	}
	return true
}

// sanitizerEnvironment is the environment of a sanitized test build's
// cases, or nil (inherit) without sanitizers.
func sanitizerEnvironment(cfg Config) []string {
	set := cfg.sanitizers()
	if len(set) == 0 {
		return nil
	}
	return set.Environment(target.Host(), os.Environ())
}
