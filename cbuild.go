package main

// Turning a compilation into an executable with the target's C toolchain
// (docs/spec/90-backend.md): shared by `oak build`, `oak run`, `oak
// install`, and the prover's compiled witness and solver. External
// programs are invoked with fixed argument lists and no shell.

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/codegen"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// asmVerdicts prints the assembler's verification verdicts
// (docs/spec/94-assembler.md §8) — proven, witness-checked, or trusted —
// which never reject a build but are the reader's evidence that an asm
// unit matches its Oak fallback body. Mismatches are errors and arrive
// through the compilation's error instead.
func asmVerdicts(stderr io.Writer) func(*diagnostic.Diagnostic) {
	return func(d *diagnostic.Diagnostic) {
		if (d.Source == "asm" || d.Source == "native") && d.Severity == diagnostic.SeverityInformation {
			fmt.Fprintf(stderr, "%s: %s\n", d.Source, d.Message)
		}
	}
}

// buildReports is the diagnostic sink of a build (`oak build`, `oak run`,
// `oak install`). Besides the assembler's verdicts, a build says which tail
// calls it left as calls. A tail-only cycle the backend does not lower is
// recorded as OAK-D0102 (docs/spec/85-discipline.md section 2): the calls
// stay calls, and the stack the program uses then depends on the C compiler
// eliminating them, which it does not do at `--opt 0`. `oak vet` lists the
// record among the recorded assumptions; the build that leaves the calls
// prints the same lines, once for each record however often it ran the
// gates, when it has succeeded. A build that fails prints its errors alone,
// and a strict profile's rejection of the record is one of them.
type buildReports struct {
	stderr   io.Writer
	verdicts func(*diagnostic.Diagnostic)
	recorded []string
}

func newBuildReports(stderr io.Writer) *buildReports {
	return &buildReports{stderr: stderr, verdicts: asmVerdicts(stderr)}
}

func (r *buildReports) sink(d *diagnostic.Diagnostic) {
	r.verdicts(d)
	if d.Code != string(discipline.CodeTailRecursionObligation) || d.Severity != diagnostic.SeverityWarning {
		return
	}
	if text := d.Rendered(modules.DemangleText); !slices.Contains(r.recorded, text) {
		r.recorded = append(r.recorded, text)
	}
}

// flush prints the records of a build that has succeeded.
func (r *buildReports) flush() {
	for _, text := range r.recorded {
		fmt.Fprintln(r.stderr, text)
	}
	r.recorded = nil
}

// defaultAsmMode: asm units are encoded by the Oak assembler on AArch64
// hosts (where `oak run` executes them) and assembled by the C toolchain
// elsewhere, since the companion object must match the running machine.
func defaultAsmMode(tgt target.Target) string {
	if tgt.AsmArch() != "" && !tgt.Freestanding() {
		return "native"
	}
	return "c"
}

// emitFor emits the C and, in native mode, the asm units' companion
// object in the target's object format.
func emitFor(comp compiler.Compilation, asmMode string, tgt target.Target, cpu string) (compiler.CBuildOutput, error) {
	comp = comp.WithTarget(tgt).WithCPU(cpu).WithLockedAtomicsAccepted(toolchain.AcceptsLockedAtomics(nil))
	if asmMode == "native" {
		comp = comp.WithNativeAsm()
	}
	return comp.EmitCBuild().Get()
}

// compileBinary emits C for the package (and, in native asm mode, the asm
// units' companion object) and compiles it with the target's C compiler
// into binary, the C compiler's output on this process's streams.
func compileBinary(comp compiler.Compilation, binary, asmMode string, tgt target.Target, cpu string) error {
	return compileBinaryTo(os.Stdout, os.Stderr, comp, binary, asmMode, tgt, cpu)
}

// compileBinaryTo is compileBinary with the C compiler's output on stdout
// and stderr.
func compileBinaryTo(stdout, stderr io.Writer, comp compiler.Compilation, binary, asmMode string, tgt target.Target, cpu string) error {
	return compileBinaryChecked(stdout, stderr, comp, binary, asmMode, tgt, cpu, nil)
}

// compileBinaryChecked is compileBinaryTo for a binary at a path the build
// does not own (oak install): once the C is emitted and before the C
// compiler runs, allowed is asked whether the binary may be written, with
// what the emission read (internal/outpath), and its refusal is the
// result.
func compileBinaryChecked(stdout, stderr io.Writer, comp compiler.Compilation, binary, asmMode string, tgt target.Target, cpu string, allowed func(read *outpath.Inputs) error) error {
	// Every caller builds an executable (oak install, the Oak solver, the
	// compiled witness): native lowering covers what main reaches.
	comp = comp.WithTarget(tgt).WithCPU(cpu).WithEntryReachable()
	out, err := emitFor(comp, asmMode, tgt, cpu)
	if err != nil {
		return err
	}
	if allowed != nil {
		if err := allowed(readOfBuild(out.Inputs)); err != nil {
			return err
		}
	}
	drv, err := toolchain.Resolve(tgt, toolchain.Options{CPU: cpu}, nil, nil)
	if err != nil {
		return err
	}
	resume := phaseMark()
	_, err = compileC(stdout, stderr, tgt, drv, out.C, out.Object, out.Inputs.Links, binary)
	resume()
	// A name of the program the C compiler stopped at is reported where
	// the program declares it (compiler/header_names.go).
	return out.RefuseHeaderNames(err)
}

// ccFlags are the fixed C compiler flags for executables: the C lane's one
// dialect, which decides what the C means and which `oak test` passes too
// (toolchain.SemanticFlags; docs/spec/90-backend.md section 2b), then the
// build's own, which silences clang's warning about the parenthesized
// comparisons the emitter writes. -lm links the C99 math library the float
// intrinsics lower to. The optimization level is cOptLevel's (`--opt`,
// OAKOPT; default 1).
var ccFlags = append(toolchain.SemanticFlags(), "-Wno-parentheses-equality")

// cOptLevel is the C compiler's optimization level for executables, 0..3
// (docs/spec/05-ergonomics-and-cost.md, "The mechanical backend"): the
// -O0 versus -O2 delta on a hot loop measures what the C compiler expressed
// and Oak did not. Set by `--opt`, else OAKOPT, else 1 — the level the
// build has always used.
var cOptLevel = defaultOptLevel()

func defaultOptLevel() int {
	if level, ok := parseOptLevel(os.Getenv("OAKOPT")); ok {
		return level
	}
	return 1
}

// parseOptLevel reads an optimization level: one of "0", "1", "2", "3".
func parseOptLevel(text string) (int, bool) {
	switch text {
	case "0", "1", "2", "3":
		return int(text[0] - '0'), true
	}
	return 0, false
}

// applyOptLevel installs the optimization level of one build: the value of
// `--opt` (which clix fills from OAKOPT when the flag is absent), or the
// default when it is empty, so one build's level never carries into the
// next run of the same process.
func applyOptLevel(flag string) error {
	if flag == "" {
		cOptLevel = defaultOptLevel()
		return nil
	}
	level, ok := parseOptLevel(flag)
	if !ok {
		return fmt.Errorf("--opt: expected an optimization level 0, 1, 2, or 3, got %q", flag)
	}
	cOptLevel = level
	return nil
}

// cDebugInfo makes the C compiler write DWARF (-g) from the #line
// directives of a --debug build (docs/spec/90-backend.md section 10). The
// build command sets it with applyDebugInfo and clears it on return, so it
// never carries into another command run by the same process.
var cDebugInfo bool

func applyDebugInfo(enabled bool) { cDebugInfo = enabled }

// cSanitizers are the sanitizers of a --sanitize build
// (docs/spec/115-tooling.md section 1a). Like cDebugInfo, the command sets
// them with applySanitizers and clears them on return.
var cSanitizers toolchain.Sanitizers

func applySanitizers(set toolchain.Sanitizers) { cSanitizers = set }

// ccArgs is the flag list for one compile: the fixed flags, the level, and
// -g for a debug build.
func ccArgs() []string {
	args := append(append([]string{}, ccFlags...), fmt.Sprintf("-O%d", cOptLevel))
	if cDebugInfo {
		args = append(args, "-g")
	}
	return args
}

// compileCFlags returns the full flag list passed to the C driver for one
// build, shared by compileStaged and the front-end cache key so they cannot
// drift apart.
func compileCFlags(tgt target.Target, drv toolchain.Driver) []string {
	flags := append(append([]string{}, drv.Args...), ccArgs()...)
	flags = append(flags, cSanitizers.CompileFlags(tgt)...)
	if cDebugInfo {
		// A WASI driver strips debug sections at link (package toolchain);
		// a debug build keeps them.
		flags = slices.DeleteFunc(flags, func(flag string) bool { return flag == "-Wl,--strip-debug" })
	}
	if drv.Static {
		flags = append(flags, "-static")
	}
	if drv.Object {
		flags = append(flags, "-c")
		if tgt.OS != target.OSDarwin {
			flags = append(flags, "-ffunction-sections", "-fdata-sections")
		}
	} else {
		if tgt.OS == target.OSDarwin {
			flags = append(flags, "-Wl,-dead_strip")
		} else {
			flags = append(flags, "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections")
		}
	}
	return flags
}

// compileStaged turns emitted C (and an optional asm companion object) into the
// executable at binary — or, for a freestanding target, the relocatable
// object — through the build cache: a hit copies the cached output, a miss
// compiles with a fixed argument list and stores the result. The driver is
// the target's resolved C compiler (package toolchain): its path and
// arguments, the target, and the exact flag list are part of the cache
// identity, so the same C built for two targets never shares an entry, and
// so is the environment the compiler reads, so a build under one SDKROOT
// is not served under another.
// The manifests' native inputs (`link`, `framework`; docs/spec/83-modules.md
// section 4.6) follow the program on the command line, objects by path and
// frameworks as `-framework Name` for Darwin targets; their contents are
// part of the cache identity, so a rebuilt library invalidates the cached
// executable. The C compiler's own output goes to stdout and stderr, while
// linkNotes receives link-time notes such as non-Darwin framework notices. It
// reports whether the output came from the cache and the artifact cache key
// when a valid cache entry backs binary. binary is compileC's staging file,
// never a path a user named (cbuild_staging.go).
func compileStaged(stdout, stderr, linkNotes io.Writer, tgt target.Target, drv toolchain.Driver, code string, object []byte, inputs []compiler.LinkInput, binary string) (bool, string, error) {
	work, removeWork, err := childproc.MkdirScratch("", "oak-build-")
	if err != nil {
		return false, "", err
	}
	defer removeWork()
	linkArgs, linkIdentity, err := linkArguments(tgt, inputs, work, linkNotes)
	if err != nil {
		return false, "", err
	}
	flags := compileCFlags(tgt, drv)
	enterCCompile()
	key := ""
	// On macOS the debug map is a .dSYM bundle beside the executable,
	// which the cache does not hold, so a debug build there compiles.
	cacheable := !(cDebugInfo && tgt.OS == target.OSDarwin)
	if identity, err := buildcache.CompilerIdentity(drv.Path); err == nil && cacheable {
		// What the key covers (docs/spec/115-tooling.md §3.1): the target;
		// the emitted C and the asm companion object; the driver, by its
		// resolved path and the content of that file; the flag list, which
		// holds the driver's target arguments and OAK_CFLAGS; the native
		// link inputs; and the variables the compiler reads from its
		// environment (toolchain.EnvironmentIdentity), an unset one told
		// apart from an empty one. Not covered: headers and libraries, the
		// tools the driver starts, and the compiler behind a launcher (on
		// macOS /usr/bin/cc is one, and its own content is what is hashed).
		key = buildcache.Key("oak-exe-v3", tgt.String(), code, string(object), identity, strings.Join(flags, " "), linkIdentity, toolchain.EnvironmentIdentity(drv.Kind, os.Environ()))
		if cached, ok := buildcache.Lookup(key); ok {
			if err := buildcache.Copy(cached, binary); err == nil {
				return true, key, nil
			}
		}
	}
	cPath := filepath.Join(work, "program.c")
	if err := os.WriteFile(cPath, []byte(code), 0o600); err != nil {
		return false, "", err
	}
	ccArgs := append(append([]string{}, flags...), "-o", binary, cPath)
	if object != nil {
		objPath := filepath.Join(work, "asm.o")
		if err := os.WriteFile(objPath, object, 0o600); err != nil {
			return false, "", err
		}
		if drv.Object {
			// A freestanding module with a companion object: the C compiles
			// to its own object, and the driver's partial link (`-r`) joins
			// the two into the one relocatable object the build promises,
			// so the pilot links one file as before
			// (docs/spec/94-assembler.md §9).
			cObject := filepath.Join(work, "program_c.o")
			compileArgs := append(append([]string{}, flags...), "-o", cObject, cPath)
			compile := exec.Command(drv.Path, compileArgs...)
			compile.Stdout = stdout
			if _, err := runCCompiler(compile, stderr, tgt, drv, flags, cPath, code); err != nil {
				return false, "", err
			}
			mergeArgs := append(append([]string{}, drv.Args...), "-nostdlib", "-r", "-o", binary, cObject, objPath)
			merge := exec.Command(drv.Path, mergeArgs...)
			merge.Stdout, merge.Stderr = stdout, stderr
			if err := childproc.Run(merge); err != nil {
				return false, "", fmt.Errorf("partial link for %s failed (%s -r): %v", tgt, drv.Command(), err)
			}
			if key != "" {
				if err := buildcache.Store(key, binary); err != nil {
					key = ""
				}
			}
			return false, key, nil
		}
		ccArgs = append(ccArgs, objPath)
	}
	if !drv.Object {
		ccArgs = append(ccArgs, linkArgs...)
		ccArgs = append(ccArgs, "-lm")
		if tgt.WASI() && drv.Kind == "clang" {
			ccArgs = append(ccArgs, "-Wl,--fatal-warnings")
		}
	}
	build := exec.Command(drv.Path, ccArgs...)
	build.Stdout = stdout
	words, err := runCCompiler(build, stderr, tgt, drv, flags, cPath, code)
	if err != nil {
		return false, "", err
	}
	if tgt.WASI() && !drv.Object && strings.Contains(words, "function signature mismatch") {
		return false, "", fmt.Errorf("WASI link for %s reported a function signature mismatch; update the c.extern signature to match wasi-libc", tgt)
	}
	if key != "" {
		// A failed store is a miss next time, never a failed build.
		if err := buildcache.Store(key, binary); err != nil {
			key = ""
		}
	}
	return false, key, nil
}

// runCCompiler runs the C compiler over the unit at cPath, whose text is
// code, and returns what it wrote to standard error. The words are held
// until the compiler ends. Where it stopped at a name of the program that
// a header of the unit defines as a macro (codegen.StoppedNames), the
// result is that finding, compiler.HeaderNames, and the words are not
// printed: they are about a file the program's author never saw, and the
// caller reports the names as diagnostics of the program
// (docs/spec/90-backend.md, "C identifier mangling"). Any other failure is
// the C compiler's own to explain: its words go to stderr as it wrote
// them, as do the warnings of a compile that succeeds.
func runCCompiler(command *exec.Cmd, stderr io.Writer, tgt target.Target, drv toolchain.Driver, flags []string, cPath, code string) (string, error) {
	var words bytes.Buffer
	command.Stderr = &words
	err := childproc.Run(command)
	if err != nil {
		if names := headerNames(tgt, drv, flags, cPath, code, words.String()); names != nil {
			return words.String(), names
		}
	}
	if _, writeErr := stderr.Write(words.Bytes()); writeErr != nil && err == nil {
		err = writeErr
	}
	if err != nil {
		return words.String(), fmt.Errorf("C compilation for %s failed (%s): %v", tgt, drv.Command(), err)
	}
	return words.String(), nil
}

// headerNames reads the C compiler's words about a unit for the names of
// the program it stopped at, and asks the preprocessor, once, what each of
// them is defined as and where: `-E -dD` writes the unit with every
// `#define` in its place, under the line marker of the header that has it.
// A preprocessor that does not answer leaves the names without their
// definitions.
func headerNames(tgt target.Target, drv toolchain.Driver, flags []string, cPath, code, words string) *compiler.HeaderNames {
	names := codegen.StoppedNames(words, filepath.Base(cPath), code)
	if len(names) == 0 {
		return nil
	}
	macros := map[string]compiler.HeaderMacro{}
	preprocess := exec.Command(drv.Path, append(append([]string{}, flags...), "-E", "-dD", cPath)...)
	if listed, err := childproc.Output(preprocess); err == nil {
		macros = compiler.ReadHeaderMacros(bytes.NewReader(listed), names)
	}
	return &compiler.HeaderNames{Target: tgt.String(), Macros: compiler.SortedHeaderMacros(macros, names)}
}

// printCStageError prints the error of a C stage. A name of the program
// that the C compiler stopped at is a refusal of the program and is
// printed as one, its diagnostics placed in the program out was emitted
// from (compiler.CBuildOutput.RefuseHeaderNames); any other error is the
// command's.
func printCStageError(stderr io.Writer, command string, out compiler.CBuildOutput, err error) {
	if refusal := out.RefuseHeaderNames(err); refusal != err {
		fmt.Fprintf(stderr, "%v\n", refusal)
		return
	}
	fmt.Fprintf(stderr, "%s: %v\n", command, err)
}

// linkArguments spells the manifests' native inputs as C compiler arguments
// (argv, never a shell) and returns an identity string covering each
// object's bytes, each framework's name, and each shim's text, for
// build-cache keys; "source" inputs are written into work first. On hosts
// without frameworks a `framework` line is skipped with one note on notes.
func linkArguments(tgt target.Target, inputs []compiler.LinkInput, work string, notes io.Writer) ([]string, string, error) {
	enterLink()
	inputs, err := compiler.ResolveSDKLinks(inputs, tgt)
	if err != nil {
		return nil, "", err
	}
	var args []string
	var identity strings.Builder
	noted := false
	for _, input := range inputs {
		switch input.Kind {
		case "source":
			// A library realization's C shim (stdlib.NativeShims): written
			// beside the program and compiled with it; its text is part of
			// the identity.
			path := filepath.Join(work, filepath.Base(input.Path))
			if err := os.WriteFile(path, []byte(input.Source), 0o600); err != nil {
				return nil, "", fmt.Errorf("link %s: %v", input.Path, err)
			}
			sum := sha256.Sum256([]byte(input.Source))
			fmt.Fprintf(&identity, "source %s %x\n", input.Path, sum)
			args = append(args, path)
		case "object":
			data, err := os.ReadFile(input.Path)
			if err != nil {
				return nil, "", fmt.Errorf("link %s: %v", input.Path, err)
			}
			sum := sha256.Sum256(data)
			fmt.Fprintf(&identity, "object %s %x\n", input.Path, sum)
			args = append(args, input.Path)
		case "framework":
			fmt.Fprintf(&identity, "framework %s\n", input.Path)
			if tgt.MachO() {
				args = append(args, "-framework", input.Path)
			} else if !noted && notes != nil {
				fmt.Fprintf(notes, "note: framework directives apply on macOS only; %s not linked for %s\n", input.Path, tgt)
				noted = true
			}
		}
	}
	return args, identity.String(), nil
}

// executableName names a package's executable: the last segment of the root
// package's import path, or of the module path when the root is the
// clause-less `main`, or of the directory outside any module. The name must
// be a valid package name.
func executableName(dir string) (string, error) {
	name := ""
	if tree, err := compiler.New().WithPackageDir(dir).Parse().Get(); err == nil && tree.Modules != nil {
		name = modules.LastSegment(tree.Modules.RootPackage)
		if (name == "main" || name == "") && tree.Modules.RootModule != "" {
			name = modules.LastSegment(tree.Modules.RootModule)
		}
	}
	if name == "" || name == "main" {
		abs, err := filepath.Abs(dir)
		if err != nil {
			return "", err
		}
		name = filepath.Base(abs)
	}
	if !modules.ValidPackageName(name) {
		return "", fmt.Errorf("%q is not a package name; build with --output instead", name)
	}
	return name, nil
}

// frontendCacheHits and frontendCompiles record fast-path hits versus full
// front-end invocations in `oak build` and `oak run`, used by tests to assert
// deterministically that warm builds skip the front end.
var (
	frontendCacheHits atomic.Int64
	frontendCompiles  atomic.Int64
)

// frontendTrackedEnvNames lists the Oak environment variables that influence
// front-end loading, asm verification, or C driver resolution on the cached
// C-link build path. Every variable is recorded by presence and value so an
// unset variable is distinct from an empty one.
var frontendTrackedEnvNames = []string{
	"OAKARCH",
	"OAKCPU",
	"OAKMODCACHE",
	"OAKOPT",
	"OAKOS",
	"OAK_CC",
	"OAK_CC_ENV",
	"OAK_CFLAGS",
	"OAK_SYSROOT",
	"OAK_VERIFY_BUDGET",
	"OAK_VERIFY_OFF",
	"OAK_VERIFY_ONLY",
}

// frontendCacheBlockedByEnv reports whether any diagnostic/trace or fresh
// verification switch is set in the environment, bypassing the front-end cache
// so requested trace output or fresh verification is never suppressed.
func frontendCacheBlockedByEnv() bool {
	if os.Getenv("OAK_OPT_REPORT") != "" || os.Getenv("OAK_VERIFY_CACHE") == "0" {
		return true
	}
	for _, name := range []string{
		"OAK_VERIFY_TRACE",
		"OAK_VERIFY_TRACE_TRAPS",
		"OAK_CHECK_TRACE",
		"OAK_VERIFY_OBLIGATION_DUMP",
		"OAK_VERIFY_CONJUNCT_DUMP",
		"OAK_VERIFY_CULPRIT_DUMP",
		"OAK_VERIFY_DIAGNOSE",
		"OAK_VERIFY_REFUTATION_TRACE",
		"OAK_VERIFY_PREMISE_PROBE",
	} {
		if os.Getenv(name) != "" {
			return true
		}
	}
	return false
}

func effectiveCPU(flag string) string {
	if flag != "" {
		return flag
	}
	return os.Getenv("OAKCPU")
}

// frontendBuildSpec captures every build option that affects the front-end
// cache key for `oak build` and `oak run`.
type frontendBuildSpec struct {
	input        string
	target       target.Target
	cpu          string
	optLevel     int
	debug        bool
	lines        bool
	sanitize     toolchain.Sanitizers
	profile      string
	entry        string
	asmMode      string
	objectOutput bool
}

// frontendLookupState carries the resolved key and entry digest from lookup to
// store so a cold build does not recompute them and detects mid-build edits.
type frontendLookupState struct {
	eligible    bool
	key         string
	isDir       bool
	entryDigest string
	spec        frontendBuildSpec
	drv         toolchain.Driver
}

// frontendHit is a verified front-end cache hit ready to deliver.
type frontendHit struct {
	binary        string
	defaultOutput string
	stderr        string
	drvObject     bool
	// read is what the recorded build read: the sources, the manifests and
	// the linked objects of the manifest, each verified unchanged. The
	// output is held to it before the artifact is delivered
	// (internal/outpath).
	read *outpath.Inputs
}

func formatEnvForKey(entries []buildcache.FrontendEnv) string {
	var b strings.Builder
	for _, e := range entries {
		b.WriteString(e.Name)
		if e.Set {
			b.WriteByte('=')
			b.WriteString(strconv.Quote(e.Value))
		}
		b.WriteByte('\n')
	}
	return b.String()
}

func frontendCacheKey(spec frontendBuildSpec, drv toolchain.Driver) (key string, isDir bool, entryDigest string, err error) {
	exeDigest, err := buildcache.CachedExecutableDigest()
	if err != nil {
		return "", false, "", err
	}
	ccIdentity, err := buildcache.CompilerIdentity(drv.Path)
	if err != nil {
		return "", false, "", err
	}
	absInput, err := filepath.Abs(spec.input)
	if err != nil {
		return "", false, "", err
	}
	realInput, err := filepath.EvalSymlinks(absInput)
	if err != nil {
		return "", false, "", err
	}
	info, err := os.Stat(absInput)
	if err != nil {
		return "", false, "", err
	}
	kind := "file"
	if info.IsDir() {
		kind = "dir"
		isDir = true
	} else if info.Mode().IsRegular() {
		entryDigest, err = buildcache.FileDigest(absInput)
		if err != nil {
			return "", false, "", err
		}
	} else {
		return "", false, "", errors.New("input is neither a regular file nor a directory")
	}
	compileFlags := compileCFlags(spec.target, drv)
	oakEnv := buildcache.CaptureEnv(frontendTrackedEnvNames)
	measuredEnv := buildcache.CaptureEnvPrefix("OAK_MEASURED_")
	ccEnv := toolchain.EnvironmentIdentity(drv.Kind, os.Environ())

	key = buildcache.Key(
		"oak-frontend-v1",
		exeDigest,
		spec.target.String(),
		spec.cpu,
		strconv.Itoa(spec.optLevel),
		strconv.FormatBool(spec.debug),
		strconv.FormatBool(spec.lines),
		spec.sanitize.String(),
		spec.profile,
		spec.entry,
		spec.asmMode,
		strconv.FormatBool(spec.objectOutput),
		strconv.FormatBool(toolchain.AcceptsLockedAtomics(nil)),
		ccIdentity,
		drv.Kind,
		drv.Command(),
		strconv.FormatBool(drv.Static),
		strconv.FormatBool(drv.Object),
		strings.Join(compileFlags, "\x00"),
		ccEnv,
		formatEnvForKey(oakEnv),
		formatEnvForKey(measuredEnv),
		kind,
		absInput,
		realInput,
		entryDigest,
	)
	return key, isDir, entryDigest, nil
}

func verifyFrontendCachedModule(cm buildcache.FrontendCachedModule) bool {
	if cm.Dir == "" || cm.TreeHash == "" {
		return false
	}
	recordPath := filepath.Join(cm.Dir, modules.RecordFile)
	if cm.RecordDigest != "" || cm.PinnedDigest != "" {
		digest, err := buildcache.FileDigest(recordPath)
		if err != nil || digest != cm.RecordDigest {
			return false
		}
		if state, _ := modules.VerifyCachedEntry(cm.Dir, cm.PinnedDigest); state != "ok" {
			return false
		}
		tree, err := modules.TreeHash(cm.Dir)
		return err == nil && tree == cm.TreeHash
	}
	if _, err := os.Lstat(recordPath); !errors.Is(err, fs.ErrNotExist) {
		return false
	}
	tree, err := modules.TreeHash(cm.Dir)
	return err == nil && tree == cm.TreeHash
}

// lookupFrontendBuild attempts to satisfy a build from the front-end cache.
// Any error or mismatch fails closed to a miss and returns state for storing
// after the full compilation succeeds.
func lookupFrontendBuild(spec frontendBuildSpec) (frontendHit, frontendLookupState, bool) {
	if frontendCacheBlockedByEnv() || (spec.debug && spec.target.OS == target.OSDarwin) {
		return frontendHit{}, frontendLookupState{}, false
	}
	if _, err := buildcache.Dir(); err != nil {
		return frontendHit{}, frontendLookupState{}, false
	}
	drv, err := toolchain.Resolve(spec.target, toolchain.Options{CPU: spec.cpu}, nil, nil)
	if err != nil {
		return frontendHit{}, frontendLookupState{}, false
	}
	if spec.objectOutput {
		drv.Object = true
	}
	key, isDir, entryDigest, err := frontendCacheKey(spec, drv)
	if err != nil {
		return frontendHit{}, frontendLookupState{}, false
	}
	state := frontendLookupState{
		eligible:    true,
		key:         key,
		isDir:       isDir,
		entryDigest: entryDigest,
		spec:        spec,
		drv:         drv,
	}
	manifest, ok := buildcache.LookupFrontend(key)
	if !ok {
		return frontendHit{}, state, false
	}
	// When diagnostics or relative #line directives depend on the raw CLI path
	// spelling, require the exact same spelling on a hit.
	if (manifest.Stderr != "" || (spec.lines && !spec.debug)) && manifest.InputSpelling != spec.input {
		return frontendHit{}, state, false
	}
	binary, ok := buildcache.VerifyFrontend(manifest, frontendTrackedEnvNames, "OAK_MEASURED_", verifyFrontendCachedModule)
	if !ok {
		return frontendHit{}, state, false
	}
	return frontendHit{
		binary:        binary,
		defaultOutput: manifest.DefaultOutput,
		stderr:        manifest.Stderr,
		drvObject:     drv.Object,
		read:          readOfManifest(manifest, spec.input),
	}, state, true
}

// prepareFrontendManifest records the source text and filenames observed by
// code generation. Later edits are detected by VerifyFrontend on cache lookup.
func prepareFrontendManifest(state frontendLookupState, inputs compiler.BuildInputs, defaultOutput string) (*buildcache.FrontendManifest, bool) {
	if !state.eligible || inputs.FileDigests == nil {
		return nil, false
	}
	resolvedLinks, err := compiler.ResolveSDKLinks(inputs.Links, state.spec.target)
	if err != nil {
		return nil, false
	}
	digests := maps.Clone(inputs.FileDigests)
	for _, link := range resolvedLinks {
		if link.Kind == "object" && link.Path != "" {
			path, err := filepath.Abs(link.Path)
			if err != nil {
				return nil, false
			}
			digest, err := buildcache.FileDigest(path)
			if err != nil {
				return nil, false
			}
			if source, ok := digests[path]; ok && source != digest {
				return nil, false
			}
			digests[path] = digest
		}
	}
	if len(digests) == 0 {
		return nil, false
	}
	filePaths := make([]string, 0, len(digests))
	for path := range digests {
		filePaths = append(filePaths, path)
	}
	sort.Strings(filePaths)
	fileInputs := make([]buildcache.FrontendInput, 0, len(filePaths))
	for _, path := range filePaths {
		realPath, err := filepath.EvalSymlinks(path)
		if err != nil {
			return nil, false
		}
		fileInputs = append(fileInputs, buildcache.FrontendInput{
			Path:     path,
			RealPath: realPath,
			SHA256:   digests[path],
		})
	}
	// For single-file builds, confirm the input file did not change between
	// lookupFrontendBuild and emission.
	if !state.isDir {
		absInput, err := filepath.Abs(state.spec.input)
		if err != nil {
			return nil, false
		}
		if digests[absInput] != state.entryDigest {
			return nil, false
		}
	}
	dirInputs := make([]buildcache.FrontendDir, 0, len(inputs.Dirs))
	for _, d := range inputs.Dirs {
		realPath, err := filepath.EvalSymlinks(d.Path)
		if err != nil {
			return nil, false
		}
		dirInputs = append(dirInputs, buildcache.FrontendDir{
			Path:         d.Path,
			RealPath:     realPath,
			IncludeAsm:   d.IncludeAsm,
			IncludeTests: d.IncludeTests,
			Files:        inputs.DirFiles[d.Path],
		})
	}
	cachedMods := make([]buildcache.FrontendCachedModule, 0, len(inputs.CachedModules))
	for _, cm := range inputs.CachedModules {
		treeHash, err := modules.TreeHash(cm.Dir)
		if err != nil {
			return nil, false
		}
		recordPath := filepath.Join(cm.Dir, modules.RecordFile)
		if recDigest, err := buildcache.FileDigest(recordPath); err == nil {
			cachedMods = append(cachedMods, buildcache.FrontendCachedModule{
				Dir:          cm.Dir,
				PinnedDigest: cm.PinnedDigest,
				TreeHash:     treeHash,
				RecordDigest: recDigest,
			})
		} else if errors.Is(err, fs.ErrNotExist) && cm.PinnedDigest == "" {
			cachedMods = append(cachedMods, buildcache.FrontendCachedModule{
				Dir:      cm.Dir,
				TreeHash: treeHash,
			})
		} else {
			return nil, false
		}
	}
	return &buildcache.FrontendManifest{
		Version:       buildcache.FrontendManifestVersion,
		Key:           state.key,
		DefaultOutput: defaultOutput,
		InputSpelling: state.spec.input,
		Inputs:        fileInputs,
		Dirs:          dirInputs,
		AbsentFiles:   append([]string(nil), inputs.AbsentFiles...),
		NoSourceDirs:  append([]string(nil), inputs.NoSourceDirs...),
		CachedModules: cachedMods,
		Env:           buildcache.CaptureEnv(frontendTrackedEnvNames),
		MeasuredEnv:   buildcache.CaptureEnvPrefix("OAK_MEASURED_"),
	}, true
}

// defaultOutputName computes the default output filename `oak build` chooses
// when --output is absent, using the already-parsed module metadata instead of
// re-parsing the package directory.
func defaultOutputName(dir string, tgt target.Target, rootPackage, rootModule string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	output := strings.TrimSuffix(filepath.Base(abs), ".oak")
	if info, statErr := os.Stat(dir); statErr == nil && info.IsDir() {
		name := modules.LastSegment(rootPackage)
		if (name == "main" || name == "") && rootModule != "" {
			name = modules.LastSegment(rootModule)
		}
		if name == "" || name == "main" {
			name = filepath.Base(abs)
		}
		if modules.ValidPackageName(name) {
			output = name
		}
	}
	if tgt.Freestanding() {
		output += ".o"
	} else if tgt.WASI() {
		output += ".wasm"
	}
	return output
}
