package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// buildOptions are the flags of `oak build`.
type buildOptions struct {
	wasmExports                                            []string
	output, header, lean, leanNamespace, leanFloats, metal string
	profile, target, cpu, opt, asm, link, entry            string
	emitC, metalCheck, lines, native, verifyFresh, debug   bool
	optReport, verified                                    bool
	// sanitize is --sanitize's set (docs/spec/115-tooling.md section 1a).
	sanitize toolchain.Sanitizers
	// cpuGiven and optGiven report --cpu and --opt on the command line, as
	// opposed to OAKCPU and OAKOPT, which a core/wasm32 build ignores.
	cpuGiven, optGiven bool
	// generated is --generated: the one input is a file oak itself wrote
	// (docs/spec/83-modules.md section 7, compiler/reserved_names.go).
	generated bool
}

// newBuildCommand returns `oak build` (docs/spec/115-tooling.md).
func newBuildCommand() *clix.Command {
	cmd := clix.NewCommand("build")
	cmd.Short = "compile a package to an executable (or C with -o x.c / --emit-c)"
	cmd.Usage = "oak build [flags] [dir|file.oak|pattern]..."
	cmd.Long = "A pattern (./..., dir/...) builds each package under the directory that declares main and checks the others without linking them; a package named directly is a program and must declare main."
	var o buildOptions
	var packages []string
	var wasmExports string
	fs := cmd.Flags
	str := func(value *string, name, short, usage string) {
		fs.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: name, Short: short, Usage: usage}, Value: value})
	}
	boolean := func(value *bool, name, usage string) {
		fs.BoolVar(clix.BoolVarOptions{FlagOptions: clix.FlagOptions{Name: name, Usage: usage}, Value: value})
	}
	str(&wasmExports, "wasm-exports", "", "<names> comma-separated function names to export from core/wasm32")
	str(&o.entry, "entry", "", "<name> process entry: a top-level function of type (): i32 (default main)")
	str(&o.output, "output", "o", "<file> output file: an executable, or C when it ends in .c")
	cliapp.TargetFlag(fs, &o.target, "platform os/arch, e.g. linux/riscv64, freestanding/arm, or core/wasm32 (default: $OAKOS/$OAKARCH, else the host; docs/spec/90-backend.md section 2a)")
	cliapp.CPUFlag(fs, &o.cpu)
	cliapp.OptFlag(fs, &o.opt)
	boolean(&o.emitC, "emit-c", "write C instead of an executable")
	str(&o.header, "header", "", "<file> write the C header of the exported surface (docs/spec/92-ffi.md section 2.6)")
	str(&o.lean, "lean", "", "<file> write the Lean 4 extraction of the package (docs/spec/95-extraction.md)")
	str(&o.leanNamespace, "lean-namespace", "", "<name> namespace for --lean (default: Oak.<package directory>; docs/spec/95-extraction.md)")
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{
			Name:     "lean-floats",
			Usage:    "<mode> how --lean renders f32 arithmetic: bits for Oak.FloatOps' bit-level operations (docs/spec/95-extraction.md section 3)",
			Validate: oneOf("bits"),
		},
		Value: &o.leanFloats,
	})
	str(&o.metal, "metal", "", "<file> write the Metal Shading Language of the package's kernels (docs/spec/56-kernels.md)")
	boolean(&o.metalCheck, "metal-check", "with --metal, compile the emitted kernels on this machine's GPU device and report the driver's errors (docs/spec/56-kernels.md section 9)")
	cliapp.ProfileFlag(fs, &o.profile)
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{
			Name:     "asm",
			Usage:    "<mode> asm units: native (Oak assembler companion object) or c (inline __asm__; default native where the target has a lane; docs/spec/94-assembler.md section 9)",
			Validate: oneOf("native", "c"),
		},
		Value: &o.asm,
	})
	boolean(&o.lines, "lines", "emit #line directives so C diagnostics point at Oak source")
	boolean(&o.debug, "debug", "write DWARF debug information that maps the executable to Oak source lines, for lldb and gdb: absolute #line directives and the C compiler's -g; on macOS the debug map is the .dSYM beside the executable (implies --lines; docs/spec/90-backend.md section 10)")
	cliapp.SanitizeFlag(fs, &o.sanitize)
	boolean(&o.native, "native", "lower Oak bodies through the native backend where its subset reaches (docs/spec/94-assembler.md section 9)")
	boolean(&o.verifyFresh, "verify-fresh", "verify every natively lowered body anew, replacing the verdict cache (the full check; OAK_VERIFY_CACHE=0 bypasses it without replacing; docs/spec/94-assembler.md section 9)")
	// OAK_OPT_REPORT is the compiler's own switch (any value turns the
	// report on, for every compilation), so the flag does not read it.
	boolean(&o.optReport, "opt-report", "print the native lane's optimization report: what the candidate search tried, kept, and set aside for each body, with the facts that licensed it (OAK_OPT_REPORT=1 does the same; docs/notes/optimizer-search-2026-09.md)")
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{
			Name:     "link",
			Usage:    "<mode> link: c (the target's C compiler links the emitted C and the companion object), oak (the Oak assembler alone realizes the natively lowered bodies: a static ELF executable on Linux, an ad-hoc signed Mach-O executable that dyld starts on darwin/arm64, a relocatable object on a freestanding target; implies --native), or oak-image (a standalone freestanding image with Oak's start stub, for an emulator or a bare board); default c",
			Validate: oneOf("c", "oak", "oak-image"),
		},
		Default: "c",
		Value:   &o.link,
	})
	boolean(&o.generated, "generated", "internal: the input is one file that oak itself wrote, such as the witness driver of oak prove, so its identifiers may contain the reserved sequence __; not for a program (docs/spec/83-modules.md section 7)")
	boolean(&o.verified, "verified", "hold the build to the verified native profile: every body lowered natively with a proven verdict, none witnessed, trusted, or left to C; the refusal lists what holds the program back (implies --link oak; docs/spec/94-assembler.md section 9)")
	fs.ArgsVar(clix.ArgsVarOptions{Name: "packages", Usage: "package directories, source files, or patterns (default .)", Value: &packages})
	cmd.Run = func(ctx *clix.Context) error {
		if fs.Changed("wasm-exports") {
			o.wasmExports = strings.Split(wasmExports, ",")
			for i, name := range o.wasmExports {
				o.wasmExports[i] = strings.TrimSpace(name)
			}
		}
		o.cpuGiven, o.optGiven = fs.Changed("cpu"), fs.Changed("opt")
		return cliapp.Status(buildPackage(ctx.App.Out, ctx.App.Err, o, packages))
	}
	return cmd
}

// oneOf is a flag check that accepts the empty string (the flag's
// default) and the listed values.
func oneOf(values ...string) func(string) error {
	return func(value string) error {
		if value == "" {
			return nil
		}
		for _, allowed := range values {
			if value == allowed {
				return nil
			}
		}
		return fmt.Errorf("takes %s, got %q", strings.Join(values, " or "), value)
	}
}

// buildPackage implements `oak build [flags] [dir|file.oak|pattern]...`
// (docs/spec/115-tooling.md): the package at dir (default ".") and
// everything it imports, resolved through the enclosing module's oak.mod
// (docs/spec/83-modules.md), compile to one C translation unit, which the
// system C compiler turns into an executable named after the package (or
// `--output`); `--emit-c`, or an `--output` ending in .c, writes the C.
func buildPackage(stdout, stderr io.Writer, o buildOptions, packages []string) int {
	tgt, err := target.FromEnv(o.target, nil)
	if err != nil {
		fmt.Fprintf(stderr, "oak build: %v\n", err)
		return 2
	}
	if o.link == "oak-image" && tgt.OS == target.OSDarwin {
		// The image is an ELF for an emulator or a board; the Oak-linked
		// darwin program is the Mach-O executable of --link oak.
		fmt.Fprintf(stderr, "oak build: --link oak-image writes a standalone ELF image, not a %s executable; use --link oak (docs/spec/94-assembler.md section 9)\n", tgt)
		return 2
	}
	asmGiven := o.asm != ""
	if o.asm == "" {
		o.asm = defaultAsmMode(tgt)
	}
	if len(o.sanitize) > 0 {
		if code := checkSanitize("oak build", stderr, o.sanitize, tgt, o.native || o.link != "c" || o.verified, asmGiven, &o.asm); code != 0 {
			return code
		}
	}
	if len(o.sanitize.Runtime()) > 0 {
		if o.emitC || strings.HasSuffix(o.output, ".c") {
			fmt.Fprintln(stderr, "oak build: --sanitize builds an executable; --emit-c writes C, which a sanitizer instruments only when the C is compiled with its flags (docs/spec/115-tooling.md section 1a)")
			return 2
		}
		// A report names Oak lines: a sanitized build is a debug build
		// (line directives and -g). Trap mode prints no report.
		if !o.sanitize.Trapping(tgt) {
			o.debug = true
		}
	}
	if tgt.CoreWasm() && (o.entry != "" || o.verified || o.native || asmGiven || o.link != "c" || o.cpuGiven || o.optGiven || o.emitC || strings.HasSuffix(o.output, ".c") || o.header != "" || o.lean != "" || o.metal != "" || o.metalCheck || o.lines || o.debug) {
		fmt.Fprintln(stderr, "oak build: core/wasm32 scalar profile does not support --verified, native/C/link/CPU/optimization/extraction options")
		return 2
	}
	if !tgt.CoreWasm() {
		if len(o.wasmExports) != 0 {
			fmt.Fprintln(stderr, "oak build: --wasm-exports requires --target core/wasm32")
			return 2
		}
		if err := applyOptLevel(o.opt); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 2
		}
	}
	if o.debug && (o.link != "c" || o.verified) {
		// The Oak assembler and linker write no DWARF yet; a debug build
		// that silently had none would be worse than a refusal.
		fmt.Fprintln(stderr, "oak build: --debug needs the C link (--link c): the Oak assembler does not write DWARF yet")
		return 2
	}
	// The C driver's -g is this build's alone: oak run, install and prove
	// compile through the same driver in the same process (tests).
	applyDebugInfo(o.debug)
	defer applyDebugInfo(false)
	applySanitizers(o.sanitize)
	defer applySanitizers(nil)
	if o.verified && o.link == "c" {
		o.link = "oak"
	}
	if o.link != "c" {
		o.native = true
	}
	targets, err := pkgargs.Expand(packages)
	if err != nil {
		fmt.Fprintf(stderr, "oak build: %v\n", err)
		return 1
	}
	if o.generated {
		if code := checkGenerated(stderr, o, targets); code != 0 {
			return code
		}
	}
	if len(targets) > 1 && (o.output != "" || o.header != "" || o.lean != "" || o.metal != "") {
		fmt.Fprintln(stderr, "oak build: --output, --header, --lean, and --metal apply to a single package")
		return 2
	}
	if tgt.CoreWasm() && len(targets) != 1 {
		fmt.Fprintln(stderr, "oak build: core/wasm32 requires exactly one package")
		return 2
	}
	// A pattern names every package under a directory, and not all of them
	// are programs: one that declares no entry is checked and not linked
	// (docs/spec/115-tooling.md section 1, "Package patterns"). A package
	// an argument names itself is a program, pattern beside it or not.
	patterned, err := pkgargs.Patterned(packages)
	if err != nil {
		fmt.Fprintf(stderr, "oak build: %v\n", err)
		return 1
	}
	// Every package is built or checked, whatever became of the one before
	// it, as `oak vet` checks every package it is given: the status is
	// that of the first one that failed.
	status := 0
	for _, dir := range targets {
		if code := buildOne(stdout, stderr, dir, o, tgt, asmGiven, patterned[dir]); code != 0 && status == 0 {
			status = code
		}
	}
	return status
}

// packageDeclaresEntry reports whether a package's source tree declares the
// named top-level entry function (`main` by default). Used by pattern builds
// (`oak build ./...`) so library packages are checked rather than rejected for
// lacking an executable entry point (cli-dx 4; docs/spec/115-tooling.md).
func packageDeclaresEntry(comp compiler.Compilation, entry string) (bool, error) {
	if entry == "" {
		entry = "main"
	}
	tree, err := comp.Parse().Get()
	if err != nil {
		return false, err
	}
	root := tree.Root
	if tree.Modules != nil && tree.Modules.Public != nil {
		root = tree.Modules.Public
	}
	if root == nil {
		return false, nil
	}
	for _, stmt := range root.Statements {
		if fn, ok := stmt.(*ast.FunctionStatement); ok && fn.Receiver == nil && fn.Name != nil && fn.Name.Value == entry {
			return true, nil
		}
	}
	return false, nil
}

// checkGenerated holds --generated to what it is for: one file, which oak
// wrote, built through C. The option lets that file's identifiers contain
// the reserved sequence and nothing else (docs/spec/83-modules.md section
// 7). The native lane is left out because it still finds the standard
// library's validator by its spelling (nativegen, calleeName), which a
// function of such a file could have; the C lane is told the function by
// the build.
func checkGenerated(stderr io.Writer, o buildOptions, targets []string) int {
	if len(targets) != 1 {
		fmt.Fprintln(stderr, "oak build: --generated takes one file, the one oak wrote")
		return 2
	}
	if info, err := os.Stat(targets[0]); err == nil && info.IsDir() {
		fmt.Fprintf(stderr, "oak build: --generated takes one file, the one oak wrote, and %s is a directory\n", targets[0])
		return 2
	}
	if o.native {
		fmt.Fprintln(stderr, "oak build: --generated builds through C; it does not go with --native, --link oak or --verified")
		return 2
	}
	return 0
}

// buildOne builds a single package or file. o.asm is already resolved for
// the target; asmGiven reports whether --asm named it, fromPattern that no
// argument named the package itself: a pattern reached it.
func buildOne(stdout, stderr io.Writer, dir string, o buildOptions, tgt target.Target, asmGiven, fromPattern bool) (status int) {
	// Front-end build cache fast path: when building a single executable or
	// relocatable object on the C link route, verify the recorded source
	// files, directories, manifests, link inputs, and environment before
	// touching the compiler front end or C compiler.
	feEligible := !o.generated && !tgt.CoreWasm() && o.link == "c" && !o.native && !o.verified && !o.verifyFresh && !o.optReport && !o.emitC && !strings.HasSuffix(o.output, ".c") && o.header == "" && o.lean == "" && o.metal == "" && !(o.debug && tgt.OS == target.OSDarwin)
	var feState frontendLookupState
	if feEligible {
		prelimObjectOutput := false
		if o.output != "" {
			prelimObjectOutput = strings.HasSuffix(o.output, ".o") && !tgt.Freestanding()
		} else if abs, absErr := filepath.Abs(dir); absErr == nil {
			if info, statErr := os.Stat(dir); statErr == nil {
				if info.IsDir() {
					if strings.HasSuffix(filepath.Base(abs), ".o") {
						feEligible = false
					}
				} else if !tgt.Freestanding() && !tgt.WASI() {
					prelimObjectOutput = strings.HasSuffix(strings.TrimSuffix(filepath.Base(abs), ".oak"), ".o")
				}
			}
		}
		if feEligible {
			prelimAsmMode := o.asm
			if prelimObjectOutput {
				if asmGiven && prelimAsmMode == "native" {
					fmt.Fprintln(stderr, "oak build: object output (-o name.o) inlines the asm units; --asm native would need a second object")
					return 2
				}
				prelimAsmMode = "c"
			}
			spec := frontendBuildSpec{
				input:        dir,
				target:       tgt,
				cpu:          effectiveCPU(o.cpu),
				optLevel:     cOptLevel,
				debug:        o.debug,
				lines:        o.lines || o.debug,
				sanitize:     o.sanitize,
				profile:      o.profile,
				entry:        o.entry,
				asmMode:      prelimAsmMode,
				objectOutput: prelimObjectOutput,
			}
			hit, state, ok := lookupFrontendBuild(spec)
			feState = state
			if ok {
				output := o.output
				if output == "" {
					output = hit.defaultOutput
				}
				if output != "" {
					// The cache recorded what the build read, and the
					// output is held to that (outputs.go).
					if err := hit.read.Check(namedOutput(o, output)); err != nil {
						fmt.Fprintln(stderr, err)
						return 1
					}
					delivered, err := deliverCachedArtifact(hit.binary, output, hit.drvObject)
					if err != nil {
						fmt.Fprintf(stderr, "oak build: %v\n", err)
						return 1
					}
					if delivered {
						frontendCacheHits.Add(1)
						fmt.Fprintf(stdout, "Built %s -> %s (cached)\n", dir, output)
						if hit.stderr != "" {
							_, _ = io.WriteString(stderr, hit.stderr)
						}
						return 0
					}
				}
			}
		}
	}
	frontendCompiles.Add(1)
	var comp compiler.Compilation
	var err error
	if o.generated {
		// The file is not read from the build cache either, above: a
		// recorded build of it would let the same bytes through without
		// the option.
		comp, err = pkgargs.GeneratedFile(dir)
	} else {
		comp, err = pkgargs.Compilation(dir)
	}
	if err != nil {
		fmt.Fprintf(stderr, "oak build: %v\n", err)
		return 1
	}
	// A build that succeeds says which tail calls it left as calls
	// (buildReports; docs/spec/85-discipline.md section 2).
	var diagBuf bytes.Buffer
	diagStderr := io.MultiWriter(stderr, &diagBuf)
	notes := newBuildReports(diagStderr)
	defer func() {
		if status == 0 {
			notes.flush()
		}
	}()
	// What the build reads is entered as it is read, and every path the
	// build writes is held to it before the first of them is written
	// (outputs.go; docs/spec/115-tooling.md section 1b).
	read := &outpath.Inputs{}
	if info, statErr := os.Stat(dir); statErr == nil && !info.IsDir() {
		read.Add(outpath.Source, dir)
	}
	comp = comp.WithProfile(o.profile).WithDiagnosticSink(notes.sink).WithTarget(tgt).WithEntryFunction(o.entry).WithInputObserver(readInto(read))
	output := o.output
	if tgt.CoreWasm() {
		module, err := comp.WithWasmExports(o.wasmExports...).EmitWasm().Get()
		if err != nil {
			fmt.Fprintln(stderr, err)
			return 1
		}
		if output == "" {
			output = "out.wasm"
		}
		if err := read.Check(namedOutput(o, output)); err != nil {
			fmt.Fprintln(stderr, err)
			return 1
		}
		if err := os.WriteFile(output, module.Bytes, 0o644); err != nil {
			fmt.Fprintln(stderr, err)
			return 1
		}
		fmt.Fprintf(stderr, "Wasm %s: source checked; bytes validated; translation NOT formally verified (%d bytes)\n", module.Profile, len(module.Bytes))
		return 0
	}
	// The processor selects the asm lane's extensions. The Wasm profile
	// above has none, so an OAKCPU in the environment never reaches it.
	comp = comp.WithCPU(o.cpu).WithLockedAtomicsAccepted(toolchain.AcceptsLockedAtomics(nil))
	if o.lines {
		comp = comp.WithLineDirectives()
	}
	if o.debug {
		comp = comp.WithDebugInfo()
	}
	if o.native {
		comp = comp.WithNativeBodies()
	}
	if o.verifyFresh {
		// Every natively lowered body is verified anew, the verdict cache
		// bypassed (compiler/verdict_cache.go).
		comp = comp.WithVerifyFresh()
	}
	if o.optReport {
		comp = comp.WithOptReport()
	}
	if o.sanitize.Has(toolchain.Elision) {
		comp = comp.WithElisionAudit()
	}
	if o.verified {
		comp = comp.WithVerifiedProfile()
	}
	emitC := o.emitC || strings.HasSuffix(output, ".c")
	if o.verified && emitC {
		fmt.Fprintln(stderr, "oak build: --verified cannot be combined with C emission (--emit-c / -o *.c); the C backend is outside the verified native profile")
		return 2
	}
	if output == "" {
		abs, err := filepath.Abs(dir)
		if err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		output = strings.TrimSuffix(filepath.Base(abs), ".oak")
		if info, statErr := os.Stat(dir); statErr == nil && info.IsDir() {
			if name, nameErr := executableName(dir); nameErr == nil {
				output = name
			}
		}
		if emitC {
			output += ".c"
		} else if tgt.Freestanding() {
			output += ".o"
		} else if tgt.WASI() {
			output += ".wasm"
		}
	}
	// The paths this build writes, in the order it writes them. The build
	// has read its whole program before the first write, so it asks about
	// all of them there and writes none when one is refused. The program
	// itself joins the list here when it is sure to be written: a package
	// that only a pattern reached and that declares no entry is checked
	// and not linked, and its name is asked about below, once that is
	// known.
	var planned []outpath.Output
	if o.lean != "" {
		planned = append(planned, outpath.Flag("--lean", o.lean))
	}
	if o.metal != "" {
		planned = append(planned, outpath.Flag("--metal", o.metal))
	}
	if o.header != "" {
		planned = append(planned, outpath.Flag("--header", o.header))
	}
	program := programOutputs(o, tgt, output, emitC)
	if o.output != "" || !fromPattern || emitC {
		planned = append(planned, program...)
	}
	// Each path is asked about once, before the first write after it
	// joined the list: the answer does not change while the build writes
	// paths that are none of its inputs.
	asked := 0
	allowed := func() bool {
		for ; asked < len(planned); asked++ {
			if err := read.Check(planned[asked]); err != nil {
				fmt.Fprintln(stderr, err)
				return false
			}
		}
		return true
	}
	// The C is emitted once, by emitFor below in the chosen asm mode; only
	// --emit-c needs it here (the inline-__asm__ form). Compiling the
	// program up front as well ran the native backend and its verifier
	// twice per build.
	var code string
	if emitC {
		emitted, err := comp.EmitC().Get()
		if err != nil {
			fmt.Fprintf(stderr, "%v\n", err)
			return 1
		}
		code = emitted
	}
	if o.lean != "" {
		namespace := o.leanNamespace
		if namespace == "" {
			namespace = "Oak." + leanNamespace(dir)
		}
		extracted, err := comp.WithLeanFloats(o.leanFloats).EmitLean(namespace).Get()
		if err != nil {
			fmt.Fprintf(stderr, "%v\n", err)
			return 1
		}
		if !allowed() {
			return 1
		}
		if err := os.WriteFile(o.lean, []byte(extracted), 0o644); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
	}
	if o.metal != "" {
		result, err := comp.EmitMetal().Get()
		if err != nil {
			fmt.Fprintf(stderr, "%v\n", err)
			return 1
		}
		if len(result.Kernels) == 0 {
			fmt.Fprintf(stderr, "oak build: %s declares no kernels\n", dir)
			return 1
		}
		if !allowed() {
			return 1
		}
		if err := os.WriteFile(o.metal, []byte(result.Source), 0o644); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		if o.metalCheck {
			// The device's own compiler judges the emitted source
			// (docs/spec/56-kernels.md section 9): no Xcode toolchain, the
			// Metal framework at run time.
			if reason := gpu.Available(); reason != "" {
				fmt.Fprintf(stderr, "oak build: --metal-check: %s\n", reason)
				return 2
			}
			ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
			defer cancel()
			if err := gpu.Check(ctx, result.Source); err != nil {
				fmt.Fprintf(stderr, "oak build: the device rejects %s:\n%v\n", o.metal, err)
				return 1
			}
			device, _ := gpu.Device()
			fmt.Fprintf(stderr, "oak build: %s compiles on %s (%d kernels)\n", o.metal, device, len(result.Kernels))
		}
	}
	if o.header != "" {
		api, err := comp.EmitHeader().Get()
		if err != nil {
			fmt.Fprintf(stderr, "%v\n", err)
			return 1
		}
		if !allowed() {
			return 1
		}
		if err := os.WriteFile(o.header, []byte(api), 0o644); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
	}
	if emitC {
		if !allowed() {
			return 1
		}
		if err := os.WriteFile(output, []byte(code), 0o644); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		fmt.Fprintf(stdout, "Built %s -> %s\n", dir, output)
		return 0
	}
	// Object output (docs/spec/115-tooling.md): `-o name.o` on a hosted
	// target compiles the emitted C to one relocatable object instead of
	// linking an executable — the OS pilot's N5, a host-linked native
	// differential harness that links the object against its own driver.
	// Asm units are inlined (--asm c) so one object results.
	asmMode := o.asm
	objectOutput := strings.HasSuffix(output, ".o") && !tgt.Freestanding() && o.link == "c"
	if objectOutput {
		if asmGiven && asmMode == "native" {
			fmt.Fprintln(stderr, "oak build: object output (-o name.o) inlines the asm units; --asm native would need a second object")
			return 2
		}
		asmMode = "c"
	}
	// What needs an entry is an executable: every hosted link, the Oak
	// assembler's included, and the freestanding image. A freestanding
	// module is an object, which has none, as C and object output have none
	// (docs/spec/90-backend.md §3a). A package without an entry that the
	// command reached through a pattern alone is not a program to link: it
	// is checked, by lowering it completely, so that it fails here for
	// everything `oak vet` or a build that imports it would refuse it for
	// (docs/spec/115-tooling.md section 1, "Package patterns"; review
	// report cli-dx, finding 4).
	linksExecutable := !objectOutput && (!tgt.Freestanding() || o.link == "oak-image")
	if fromPattern && o.output == "" && linksExecutable {
		hasEntry, entryErr := packageDeclaresEntry(comp, o.entry)
		if entryErr != nil {
			fmt.Fprintf(stderr, "%v\n", entryErr)
			return 1
		}
		if !hasEntry {
			if o.verified {
				if _, err := comp.EmitNativeObject(compiler.ObjectFormat(tgt)).Get(); err != nil {
					fmt.Fprintf(stderr, "oak build: %v\n", err)
					return 1
				}
				fmt.Fprintf(stdout, "Checked %s (library)\n", dir)
				return 0
			}
			if _, err := comp.EmitC().Get(); err != nil {
				fmt.Fprintf(stderr, "%v\n", err)
				return 1
			}
			fmt.Fprintf(stdout, "Checked %s (library)\n", dir)
			return 0
		}
	}
	if fromPattern && o.output == "" {
		// The package a pattern reached is written after all.
		planned = append(planned, program...)
	}
	if o.link == "oak" && tgt.Freestanding() {
		// A freestanding module realized by the Oak assembler alone: one
		// relocatable object of natively lowered bodies, no C compiled
		// (docs/spec/94-assembler.md §9).
		object, err := comp.EmitNativeObject(compiler.ObjectFormat(tgt)).Get()
		if err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		if !allowed() {
			return 1
		}
		if err := os.WriteFile(output, object, 0o644); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		fmt.Fprintf(stdout, "Built %s -> %s (an object of the Oak assembler's code alone)\n", dir, output)
		return 0
	}
	if o.link == "oak" || o.link == "oak-image" {
		// The Oak assembler links the natively lowered program itself
		// (docs/spec/94-assembler.md §9): no C compiler, no system linker.
		image, err := comp.EmitExecutable().Get()
		if err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		output = oakLinkedName(output, o.link)
		if !allowed() {
			return 1
		}
		if err := os.WriteFile(output, image, 0o755); err != nil {
			fmt.Fprintf(stderr, "oak build: %v\n", err)
			return 1
		}
		fmt.Fprintf(stdout, "Built %s -> %s (linked by the Oak assembler)\n", dir, output)
		return 0
	}
	// An executable, like `go build`: the emitted C compiled by the target's
	// C compiler into the named output, through the build cache. Every
	// build is a cross build; the host is only the default target.
	// In native mode the C carries prototypes for the units the object
	// realizes; the inline-__asm__ C emitted above is for --emit-c only.
	if !objectOutput {
		// An executable: native lowering covers what main reaches.
		comp = comp.WithEntryReachable()
	} else {
		// An object needs no main, but the C entry wrapper of a
		// parameterless main is compiled into it
		// (docs/spec/90-backend.md §3a).
		comp = comp.WithEntryWrapper()
	}
	out, err := emitFor(comp, asmMode, tgt, o.cpu)
	if err != nil {
		fmt.Fprintf(stderr, "%v\n", err)
		return 1
	}
	var feManifest *buildcache.FrontendManifest
	if feState.eligible {
		defaultOut := defaultOutputName(dir, tgt, out.Inputs.RootPackage, out.Inputs.RootModule)
		if prepared, ok := prepareFrontendManifest(feState, out.Inputs, defaultOut); ok {
			feManifest = prepared
		}
	}
	drv, err := toolchain.Resolve(tgt, toolchain.Options{CPU: o.cpu}, nil, nil)
	if err != nil {
		fmt.Fprintf(stderr, "oak build: %v\n", err)
		return 1
	}
	if objectOutput {
		drv.Object = true
	}
	// Asked before the C compiler runs: the delivery replaces the output,
	// and with --debug on macOS it removes the debug map beside it before
	// it copies the new one (compileCWithKey).
	if !allowed() {
		return 1
	}
	cached, exeKey, err := compileCWithKey(stdout, stderr, diagStderr, tgt, drv, out.C, out.Object, out.Inputs.Links, output)
	if err != nil {
		fmt.Fprintf(stderr, "oak build: %v\n", err)
		return 1
	}
	if cached {
		fmt.Fprintf(stdout, "Built %s -> %s (cached)\n", dir, output)
	} else {
		fmt.Fprintf(stdout, "Built %s -> %s\n", dir, output)
	}
	notes.flush()
	if feManifest != nil && exeKey != "" {
		feManifest.ExeKey = exeKey
		feManifest.Stderr = diagBuf.String()
		_ = buildcache.StoreFrontend(*feManifest)
	}
	return 0
}

// leanNamespace derives a Lean namespace component from a package
// directory: its base name capitalized, with every character outside the
// identifier alphabet spelled as an underscore.
func leanNamespace(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		abs = dir
	}
	var out strings.Builder
	for i, r := range filepath.Base(abs) {
		switch {
		case r >= 'a' && r <= 'z':
			if i == 0 {
				r -= 'a' - 'A'
			}
			out.WriteRune(r)
		case (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9' && i > 0):
			out.WriteRune(r)
		default:
			out.WriteByte('_')
		}
	}
	if out.Len() == 0 {
		return "Package"
	}
	return out.String()
}

// checkSanitize validates --sanitize for a build of tgt
// (docs/spec/115-tooling.md section 1a) and settles the asm mode, printing
// the refusal and returning a nonzero exit status when the build cannot
// carry the set. native reports natively lowered bodies, which are machine
// code no sanitizer sees. A sanitizer that needs every body instrumented
// (thread, memory) takes the asm units inline, where the C compiler at
// least sees their operands, unless --asm native was asked for.
func checkSanitize(command string, stderr io.Writer, set toolchain.Sanitizers, tgt target.Target, native, asmGiven bool, asm *string) int {
	if err := set.Check(tgt); err != nil {
		fmt.Fprintf(stderr, "%s: --sanitize: %v\n", command, err)
		return 2
	}
	// The elision audit is the compiler's own and reaches native bodies
	// too; only the runtime sanitizers need the C path.
	if native && len(set.Runtime()) > 0 {
		fmt.Fprintf(stderr, "%s: --sanitize instruments the emitted C, and natively lowered bodies are machine code no sanitizer sees; drop --native, --link oak and --verified\n", command)
		return 2
	}
	if set.Instruments() && *asm == "native" {
		if asmGiven {
			fmt.Fprintf(stderr, "%s: --sanitize=%s needs every body instrumented, and --asm native assembles the asm units into an object it cannot see; use --asm c\n", command, set)
			return 2
		}
		*asm = "c"
	}
	return 0
}
