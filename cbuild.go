package main

// Turning a compilation into an executable with the target's C toolchain
// (docs/spec/90-backend.md): shared by `oak build`, `oak run`, `oak
// install`, and the prover's compiled witness and solver. External
// programs are invoked with fixed argument lists and no shell.

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/discipline"
	"github.com/SCKelemen/oak/internal/childproc"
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
	if text := modules.DemangleText(d.PlainText()); !slices.Contains(r.recorded, text) {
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
func emitFor(comp compiler.Compilation, asmMode string, tgt target.Target, cpu string) (string, []byte, error) {
	comp = comp.WithTarget(tgt).WithCPU(cpu).WithLockedAtomicsAccepted(toolchain.AcceptsLockedAtomics(nil))
	if asmMode == "native" {
		native, err := comp.EmitNative(compiler.ObjectFormat(tgt)).Get()
		if err != nil {
			return "", nil, err
		}
		return native.C, native.Object, nil
	}
	code, err := comp.EmitC().Get()
	return code, nil, err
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
	// Every caller builds an executable (oak install, the Oak solver, the
	// compiled witness): native lowering covers what main reaches.
	comp = comp.WithTarget(tgt).WithCPU(cpu).WithEntryReachable()
	code, object, err := emitFor(comp, asmMode, tgt, cpu)
	if err != nil {
		return err
	}
	inputs, err := comp.LinkInputs()
	if err != nil {
		return err
	}
	drv, err := toolchain.Resolve(tgt, toolchain.Options{CPU: cpu}, nil, nil)
	if err != nil {
		return err
	}
	resume := phaseMark()
	_, err = compileC(stdout, stderr, tgt, drv, code, object, inputs, binary)
	resume()
	return err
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
// executable. The C compiler's own output goes to stdout and stderr. It
// reports whether the output came from the cache. binary is compileC's
// staging file, never a path a user named (cbuild_staging.go).
func compileStaged(stdout, stderr io.Writer, tgt target.Target, drv toolchain.Driver, code string, object []byte, inputs []compiler.LinkInput, binary string) (bool, error) {
	work, err := os.MkdirTemp("", "oak-build-")
	if err != nil {
		return false, err
	}
	defer childproc.Scratch(work)()
	linkArgs, linkIdentity, err := linkArguments(tgt, inputs, work, stderr)
	if err != nil {
		return false, err
	}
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
				return true, nil
			}
		}
	}
	cPath := filepath.Join(work, "program.c")
	if err := os.WriteFile(cPath, []byte(code), 0o600); err != nil {
		return false, err
	}
	ccArgs := append(append([]string{}, flags...), "-o", binary, cPath)
	if object != nil {
		objPath := filepath.Join(work, "asm.o")
		if err := os.WriteFile(objPath, object, 0o600); err != nil {
			return false, err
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
			compile.Stdout, compile.Stderr = stdout, stderr
			if err := childproc.Run(compile); err != nil {
				return false, fmt.Errorf("C compilation for %s failed (%s): %v", tgt, drv.Command(), err)
			}
			mergeArgs := append(append([]string{}, drv.Args...), "-nostdlib", "-r", "-o", binary, cObject, objPath)
			merge := exec.Command(drv.Path, mergeArgs...)
			merge.Stdout, merge.Stderr = stdout, stderr
			if err := childproc.Run(merge); err != nil {
				return false, fmt.Errorf("partial link for %s failed (%s -r): %v", tgt, drv.Command(), err)
			}
			if key != "" {
				_ = buildcache.Store(key, binary)
			}
			return false, nil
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
	var wasiStderr bytes.Buffer
	build.Stdout = stdout
	if tgt.WASI() && !drv.Object {
		build.Stderr = io.MultiWriter(stderr, &wasiStderr)
	} else {
		build.Stderr = stderr
	}
	if err := childproc.Run(build); err != nil {
		return false, fmt.Errorf("C compilation for %s failed (%s): %v", tgt, drv.Command(), err)
	}
	if tgt.WASI() && !drv.Object && strings.Contains(wasiStderr.String(), "function signature mismatch") {
		return false, fmt.Errorf("WASI link for %s reported a function signature mismatch; update the c.extern signature to match wasi-libc", tgt)
	}
	if key != "" {
		// A failed store is a miss next time, never a failed build.
		_ = buildcache.Store(key, binary)
	}
	return false, nil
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
