package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"github.com/SCKelemen/oak/codegen/metal/gpu"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
	"io"
	"os"
	"os/exec"
	"os/user"
	"path"
	"path/filepath"
	"strings"
	"time"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/diagnostic"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
	"github.com/SCKelemen/oak/repl"
	"github.com/SCKelemen/oak/testrunner"
)

func main() {
	if len(os.Args) < 2 {
		startREPL()
		return
	}
	name, args := os.Args[1], os.Args[2:]
	switch name {
	case "test":
		os.Exit(testrunner.Main(args, os.Stdout, os.Stderr))
	case "repl":
		startREPL()
		return
	case "protocol":
		os.Exit(protocolCommand(args, os.Stdout, os.Stderr))
	case "prove":
		os.Exit(proveCommand(args, os.Stdout, os.Stderr))
	case "-h", "-help", "--help":
		printUsage(os.Stdout)
		return
	}
	if c := findCommand(name); c != nil && c.run != nil {
		os.Exit(c.run(args))
	}
	if strings.HasSuffix(name, ".oak") {
		// Compile mode: oak file.oak writes file.c beside the source.
		os.Exit(compileFile(name))
	}
	fmt.Fprintf(os.Stderr, "oak %s: unknown command\n", name)
	fmt.Fprintln(os.Stderr, "Run 'oak help' for usage.")
	os.Exit(2)
}

// compileFile is the original single-file mode: `oak file.oak` emits C beside
// the source.
func compileFile(filename string) int {
	source, err := os.ReadFile(filename)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak: %v\n", err)
		return 1
	}
	output, err := compiler.New().WithSource(filename, string(source)).EmitC().Get()
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	outputFile := strings.TrimSuffix(filename, ".oak") + ".c"
	if err := os.WriteFile(outputFile, []byte(output), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "oak: %v\n", err)
		return 1
	}
	fmt.Printf("Compiled %s -> %s\n", filename, outputFile)
	return 0
}

// startREPL runs the interactive session.
func startREPL() {
	usr, err := user.Current()
	if err != nil {
		panic(err)
	}
	fmt.Printf("Hello %s, welcome to Oak 🌳\n", usr.Username)
	fmt.Printf("Type Oak code or 'exit' to quit\n")
	repl.Start(os.Stdin, os.Stdout)
}

// reportAsmVerdict prints the assembler's verification verdicts
// (docs/spec/94-assembler.md §8) — proven, witness-checked, or trusted —
// which never reject a build but are the reader's evidence that an asm
// unit matches its Oak fallback body. Mismatches are errors and arrive
// through the compilation's error instead.
func reportAsmVerdict(d *diagnostic.Diagnostic) {
	if (d.Source == "asm" || d.Source == "native") && d.Severity == diagnostic.SeverityInformation {
		fmt.Fprintf(os.Stderr, "%s: %s\n", d.Source, d.Message)
	}
}

// buildPackage implements `oak build [-o out] [-emit-c] [dir|file.oak]`
// (docs/spec/115-tooling.md): the package at dir
// (default ".") and everything it imports, resolved through the enclosing
// module's oak.mod (docs/spec/83-modules.md), compile to one C translation
// unit, which the system C compiler turns into an executable named after the
// package (or `-o out`); `-emit-c`, or an `-o` ending in .c, writes the C.
func buildPackage(args []string) int {
	output, header, leanOut, metalOut, profile, targetFlag, cpu, opt := "", "", "", "", "", "", "", ""
	leanFloats, leanNS := "", ""
	metalCheck := false
	lines, emitC, nativeBodies, verified := false, false, false, false
	asmMode, linkMode := "", "c"
	fs := newFlagSet("build", "oak build [-o out] [-target os/arch] [-cpu name] [-opt 0..3] [-emit-c] [-header out.h] [-lean out.lean] [-lean-namespace Name] [-lean-floats bits] [-metal out.metal] [-profile default|strict] [-asm native|c] [-native] [-link c|oak] [-opt-report] [-lines] [dir|file.oak|pattern]...")
	fs.StringVar(&targetFlag, "target", "", "platform os/arch, e.g. linux/riscv64 or freestanding/arm (default: OAKOS/OAKARCH, else the host; docs/spec/90-backend.md section 2a)")
	fs.StringVar(&cpu, "cpu", "", "processor for the C compiler's -mcpu, e.g. cortex_m0 (default: OAKCPU, else the target's default)")
	fs.StringVar(&opt, "opt", "", "C compiler optimization level 0..3 (default: OAKOPT, else 1; docs/spec/05-ergonomics-and-cost.md, the mechanical backend)")
	fs.StringVar(&output, "o", "", "output file: an executable, or C when it ends in .c")
	fs.BoolVar(&emitC, "emit-c", false, "write C instead of an executable")
	fs.StringVar(&header, "header", "", "write the C header of the exported surface (docs/spec/92-ffi.md section 2.6)")
	fs.StringVar(&leanOut, "lean", "", "write the Lean 4 extraction of the package (docs/spec/95-extraction.md)")
	fs.StringVar(&leanNS, "lean-namespace", "", "namespace for -lean (default: Oak.<package directory>; docs/spec/95-extraction.md)")
	fs.StringVar(&leanFloats, "lean-floats", "", "how -lean renders f32 arithmetic: bits for Oak.FloatOps' bit-level operations (docs/spec/95-extraction.md section 3)")
	fs.StringVar(&metalOut, "metal", "", "write the Metal Shading Language of the package's kernels (docs/spec/56-kernels.md)")
	fs.BoolVar(&metalCheck, "metal-check", false, "with -metal, compile the emitted kernels on this machine's GPU device and report the driver's errors (docs/spec/56-kernels.md section 9)")
	fs.StringVar(&profile, "profile", "", "discipline profile: default or strict (docs/spec/85-discipline.md)")
	fs.StringVar(&asmMode, "asm", "", "asm units: native (Oak assembler companion object) or c (inline __asm__; default native where the target has a lane; docs/spec/94-assembler.md section 9)")
	fs.BoolVar(&lines, "lines", false, "emit #line directives so C diagnostics point at Oak source")
	fs.BoolVar(&nativeBodies, "native", false, "lower Oak bodies through the native backend where its subset reaches (docs/spec/94-assembler.md section 9)")
	fs.BoolVar(&verifyFresh, "verify-fresh", false, "verify every natively lowered body anew, bypassing the verdict cache under the temporary directory (the full check; OAK_VERIFY_CACHE=0 does the same; docs/spec/94-assembler.md section 9)")
	fs.BoolVar(&optReport, "opt-report", false, "print the native lane's optimization report: what the candidate search tried, kept, and set aside for each body, with the facts that licensed it (OAK_OPT_REPORT=1 does the same; docs/notes/optimizer-search-2026-09.md)")
	fs.StringVar(&linkMode, "link", "c", "link: c (the target's C compiler links the emitted C and the companion object), oak (the Oak assembler alone realizes the natively lowered bodies: a static ELF executable on Linux, an ad-hoc signed Mach-O executable that dyld starts on darwin/arm64, a relocatable object on a freestanding target; implies -native), or oak-image (a standalone freestanding image with Oak's start stub, for an emulator or a bare board)")
	fs.BoolVar(&verified, "verified", false, "hold the build to the verified native profile: every body lowered natively with a proven verdict, none witnessed, trusted, or left to C; the refusal lists what holds the program back (implies -link oak; docs/spec/94-assembler.md section 9)")
	rest, code, stop := parseFlags(fs, args)
	if stop {
		return code
	}
	if !validProfile(profile) {
		fmt.Fprintf(os.Stderr, "oak build: unknown profile %q (default or strict; docs/spec/85-discipline.md section 1)\n", profile)
		return 2
	}
	tgt, err := target.FromEnv(targetFlag, nil)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
		return 2
	}
	asmGiven := asmMode != ""
	if asmMode == "" {
		asmMode = defaultAsmMode(tgt)
	}
	if asmMode != "native" && asmMode != "c" {
		fmt.Fprintf(os.Stderr, "oak build: -asm takes native or c, got %q\n", asmMode)
		return 2
	}
	if linkMode != "c" && linkMode != "oak" && linkMode != "oak-image" {
		fmt.Fprintf(os.Stderr, "oak build: -link takes c, oak, or oak-image, got %q\n", linkMode)
		return 2
	}
	if linkMode == "oak-image" && tgt.OS == target.OSDarwin {
		// The image is an ELF for an emulator or a board; the Oak-linked
		// darwin program is the Mach-O executable of -link oak.
		fmt.Fprintf(os.Stderr, "oak build: -link oak-image writes a standalone ELF image, not a %s executable; use -link oak (docs/spec/94-assembler.md section 9)\n", tgt)
		return 2
	}
	if tgt.CoreWasm() && (verified || nativeBodies || asmGiven || linkMode != "c" || cpu != "" || opt != "" || emitC || strings.HasSuffix(output, ".c") || header != "" || leanOut != "" || metalOut != "" || metalCheck || lines) {
		fmt.Fprintln(os.Stderr, "oak build: core/wasm32 scalar profile does not support -verified, native/C/link/CPU/optimization/extraction options")
		return 2
	}
	if err := applyOptLevel(opt); err != nil {
		fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
		return 2
	}
	if verified && linkMode == "c" {
		linkMode = "oak"
	}
	if linkMode != "c" {
		nativeBodies = true
	}
	targets, err := expandPackagePatterns(rest)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
		return 1
	}
	if len(targets) > 1 && (output != "" || header != "" || leanOut != "" || metalOut != "") {
		fmt.Fprintln(os.Stderr, "oak build: -o, -header, -lean, and -metal apply to a single package")
		return 2
	}
	if tgt.CoreWasm() && len(targets) != 1 {
		fmt.Fprintln(os.Stderr, "oak build: core/wasm32 requires exactly one package")
		return 2
	}
	for _, dir := range targets {
		if code := buildOne(dir, output, header, leanOut, leanNS, leanFloats, metalOut, profile, asmMode, linkMode, tgt, cpu, lines, emitC, nativeBodies, metalCheck, asmGiven, verified); code != 0 {
			return code
		}
	}
	return 0
}

// buildOne builds a single package or file.
// verifyFresh is `oak build -verify-fresh`: every natively lowered body is
// verified anew, the verdict cache bypassed (compiler/verdict_cache.go).
var verifyFresh bool

// optReport prints the native lane's optimization report (-opt-report;
// compiler.Options.OptReport).
var optReport bool

func buildOne(dir, output, header, leanOut, leanNS, leanFloats, metalOut, profile, asmMode, linkMode string, tgt target.Target, cpu string, lines, emitC, nativeBodies, metalCheck, asmGiven, verified bool) int {
	comp, err := compilationFor(dir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
		return 1
	}
	comp = comp.WithProfile(profile).WithDiagnosticSink(reportAsmVerdict).WithTarget(tgt).WithCPU(cpu)
	if tgt.CoreWasm() {
		module, err := comp.EmitWasm().Get()
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 1
		}
		if output == "" {
			output = "out.wasm"
		}
		if err := os.WriteFile(output, module.Bytes, 0o644); err != nil {
			fmt.Fprintln(os.Stderr, err)
			return 1
		}
		fmt.Fprintf(os.Stderr, "Wasm %s: source checked; bytes validated; translation NOT formally verified (%d bytes)\n", module.Profile, len(module.Bytes))
		return 0
	}
	if lines {
		comp = comp.WithLineDirectives()
	}
	if nativeBodies {
		comp = comp.WithNativeBodies()
	}
	if verifyFresh {
		comp = comp.WithVerifyFresh()
	}
	if optReport {
		comp = comp.WithOptReport()
	}
	if verified {
		comp = comp.WithVerifiedProfile()
	}
	if strings.HasSuffix(output, ".c") {
		emitC = true
	}
	// The C is emitted once, by emitFor below in the chosen asm mode; only
	// -emit-c needs it here (the inline-__asm__ form). Compiling the
	// program up front as well ran the native backend and its verifier
	// twice per build.
	var code string
	if emitC {
		emitted, err := comp.EmitC().Get()
		if err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			return 1
		}
		code = emitted
	}
	if leanOut != "" {
		if leanFloats != "" && leanFloats != "bits" {
			fmt.Fprintf(os.Stderr, "oak build: -lean-floats takes bits, got %q\n", leanFloats)
			return 2
		}
		if leanNS == "" {
			leanNS = "Oak." + leanNamespace(dir)
		}
		extracted, err := comp.WithLeanFloats(leanFloats).EmitLean(leanNS).Get()
		if err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			return 1
		}
		if err := os.WriteFile(leanOut, []byte(extracted), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
	}
	if metalOut != "" {
		result, err := comp.EmitMetal().Get()
		if err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			return 1
		}
		if len(result.Kernels) == 0 {
			fmt.Fprintf(os.Stderr, "oak build: %s declares no kernels\n", dir)
			return 1
		}
		if err := os.WriteFile(metalOut, []byte(result.Source), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
		if metalCheck {
			// The device's own compiler judges the emitted source
			// (docs/spec/56-kernels.md section 9): no Xcode toolchain, the
			// Metal framework at run time.
			if reason := gpu.Available(); reason != "" {
				fmt.Fprintf(os.Stderr, "oak build: -metal-check: %s\n", reason)
				return 2
			}
			ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
			defer cancel()
			if err := gpu.Check(ctx, result.Source); err != nil {
				fmt.Fprintf(os.Stderr, "oak build: the device rejects %s:\n%v\n", metalOut, err)
				return 1
			}
			device, _ := gpu.Device()
			fmt.Fprintf(os.Stderr, "oak build: %s compiles on %s (%d kernels)\n", metalOut, device, len(result.Kernels))
		}
	}
	if header != "" {
		api, err := comp.EmitHeader().Get()
		if err != nil {
			fmt.Fprintf(os.Stderr, "%v\n", err)
			return 1
		}
		if err := os.WriteFile(header, []byte(api), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
	}
	if output == "" {
		abs, err := filepath.Abs(dir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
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
		}
	}
	if emitC {
		if err := os.WriteFile(output, []byte(code), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
		fmt.Printf("Built %s -> %s\n", dir, output)
		return 0
	}
	// Object output (docs/spec/115-tooling.md): `-o name.o` on a hosted
	// target compiles the emitted C to one relocatable object instead of
	// linking an executable — the OS pilot's N5, a host-linked native
	// differential harness that links the object against its own driver.
	// Asm units are inlined (-asm c) so one object results.
	objectOutput := strings.HasSuffix(output, ".o") && !tgt.Freestanding() && linkMode == "c"
	if objectOutput {
		if asmGiven && asmMode == "native" {
			fmt.Fprintln(os.Stderr, "oak build: object output (-o name.o) inlines the asm units; -asm native would need a second object")
			return 2
		}
		asmMode = "c"
	}
	if linkMode == "oak" && tgt.Freestanding() {
		// A freestanding module realized by the Oak assembler alone: one
		// relocatable object of natively lowered bodies, no C compiled
		// (docs/spec/94-assembler.md §9).
		object, err := comp.EmitNativeObject(compiler.ObjectFormat(tgt)).Get()
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
		if err := os.WriteFile(output, object, 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
		fmt.Printf("Built %s -> %s (an object of the Oak assembler's code alone)\n", dir, output)
		return 0
	}
	if linkMode == "oak" || linkMode == "oak-image" {
		// The Oak assembler links the natively lowered program itself
		// (docs/spec/94-assembler.md §9): no C compiler, no system linker.
		image, err := comp.EmitExecutable().Get()
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
		output = strings.TrimSuffix(output, ".o")
		if linkMode == "oak-image" && !strings.HasSuffix(output, ".elf") {
			output += ".elf"
		}
		if err := os.WriteFile(output, image, 0o755); err != nil {
			fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
			return 1
		}
		fmt.Printf("Built %s -> %s (linked by the Oak assembler)\n", dir, output)
		return 0
	}
	// An executable, like `go build`: the emitted C compiled by the target's
	// C compiler into the named output, through the build cache. Every
	// build is a cross build; the host is only the default target.
	// In native mode the C carries prototypes for the units the object
	// realizes; the inline-__asm__ C emitted above is for -emit-c only.
	var object []byte
	if !objectOutput {
		// An executable: native lowering covers what main reaches.
		comp = comp.WithEntryReachable()
	}
	code, object, err = emitFor(comp, asmMode, tgt, cpu)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	inputs, err := comp.LinkInputs()
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	drv, err := toolchain.Resolve(tgt, toolchain.Options{CPU: cpu}, nil, nil)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
		return 1
	}
	if objectOutput {
		drv.Object = true
	}
	cached, err := compileC(tgt, drv, code, object, inputs, output)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak build: %v\n", err)
		return 1
	}
	if cached {
		fmt.Printf("Built %s -> %s (cached)\n", dir, output)
		return 0
	}
	fmt.Printf("Built %s -> %s\n", dir, output)
	return 0
}

// modCommand implements the module tooling (docs/spec/82-package-semver.md
// sections 6-8, docs/spec/83-modules.md section 4.4):
//
//	oak mod download [dir]            fetch pinned requirements into $OAKMODCACHE,
//	                                  verifying digests and carried api.json
//	oak mod api [dir]                 print the module's API snapshot (JSON)
//	oak mod api -package P [-version V] <dir|file.oak>
//	                                  snapshot one package (a directory or a
//	                                  single source file)
//	oak mod diff previous.json [dir|current.json]
//	                                  classify the API change since previous.json
//	                                  (module or package snapshots)
//	oak mod bump previous.json [dir|current.json]
//	                                  print the required version; with a
//	                                  `version` directive (or a current
//	                                  snapshot), enforce it
//	oak mod compat dep-api.json [dir] check sealed imports against a
//	                                  dependency's snapshot
//	oak mod pack [-o out.tar.gz] [-previous prev.json] [-url location] [dir]
//	                                  build the module archive carrying api.json
//	                                  and print its `require` line
//	oak mod tidy [-w] [dir]          reconcile require directives with imports;
//	                                  -w rewrites oak.mod
//	oak mod try path candidate-dir [-dir dir]
//	                                  build every package with `path` replaced
//	                                  by a local candidate: decides unsealed imports
//	oak mod upgrade [-dir dir] dep-api.json...
//	                                  pick the highest candidate version whose
//	                                  snapshot satisfies the module's sealed imports
//
// The compiler itself never fetches; every input here is a local file.
func modCommand(args []string) int {
	if len(args) == 0 || args[0] == "help" {
		printModUsage(os.Stderr)
		return 2
	}
	switch args[0] {
	case "init":
		return modInit(args[1:])
	case "graph":
		return modGraph(args[1:])
	case "why":
		return modWhy(args[1:])
	case "edit":
		return modEdit(args[1:])
	case "vendor":
		return modVendor(args[1:])
	case "verify":
		return modVerify(args[1:])
	case "download":
		return modDownload(args[1:])
	case "api":
		return modAPI(args[1:])
	case "diff":
		return modDiff(args[1:], false)
	case "bump":
		return modDiff(args[1:], true)
	case "compat":
		return modCompat(args[1:])
	case "pack":
		return modPack(args[1:])
	case "upgrade":
		return modUpgrade(args[1:])
	case "try":
		return modTry(args[1:])
	case "tidy":
		return modTidy(args[1:])
	}
	fmt.Fprintf(os.Stderr, "oak mod: unknown subcommand %q\n", args[0])
	printModUsage(os.Stderr)
	return 2
}

// printModUsage lists the module subcommands.
func printModUsage(out io.Writer) {
	fmt.Fprintln(out, "usage: oak mod <subcommand> [args]")
	fmt.Fprintln(out)
	for _, line := range []string{
		"init <module-path> [dir]         create oak.mod",
		"download [dir]                   fetch pinned requirements into $OAKMODCACHE",
		"tidy [-w] [dir]                  reconcile require directives with imports",
		"edit [-require p@v] [-droprequire p] [-replace p=>dir] [-dropreplace p] [-version v] [-profile p] [dir]",
		"                                 rewrite oak.mod directives",
		"vendor [dir]                     copy dependencies into vendor/ (builds then need no cache)",
		"verify [dir]                     check cached dependencies against their download records",
		"graph [dir]                      print the module requirement graph",
		"why <import-path> [dir]          show which packages import a path",
		"api [dir] | api -package P [-version V] <dir|file>",
		"                                 print an API snapshot (JSON)",
		"diff previous.json [dir|cur.json] classify the API change",
		"bump previous.json [dir|cur.json] enforce the exact required version",
		"compat dep-api.json [dir]        check sealed imports against a snapshot",
		"pack [-o out.tar.gz] [-previous prev.json] [-url location] [dir]",
		"                                 build the module archive",
		"upgrade [-dir dir] dep-api.json... pick the highest compatible candidate",
		"try path candidate-dir [-dir dir] build against a local candidate",
	} {
		fmt.Fprintf(out, "\t%s\n", line)
	}
}

func modDownload(args []string) int {
	dir := "."
	if len(args) > 0 {
		dir = args[0]
	}
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	fetcher := &modules.Fetcher{
		Cache:  os.Getenv("OAKMODCACHE"),
		Log:    func(format string, args ...interface{}) { fmt.Printf(format+"\n", args...) },
		Verify: compiler.VerifyArchiveAPI,
	}
	if err := fetcher.Download(context.Background(), manifest); err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	return 0
}

func modAPI(args []string) int {
	dir, packageName, packageVersion := ".", "", ""
	fs := newFlagSet("mod api", "oak mod api [dir] | oak mod api -package P [-version V] <dir|file.oak>")
	fs.StringVar(&packageName, "package", "", "snapshot one package under this import path")
	fs.StringVar(&packageVersion, "version", "", "version to record in a single-package snapshot (default 0.0.0)")
	rest, code, stop := parseFlags(fs, args)
	if stop {
		return code
	}
	if len(rest) > 0 {
		dir = rest[0]
	}
	if packageName != "" {
		return modAPIPackage(packageName, packageVersion, dir)
	}
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	version := manifest.Version
	if version == "" {
		version = "0.0.0"
	}
	snapshot, err := compiler.ModuleAPISnapshot(dir, version)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetEscapeHTML(false)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(snapshot); err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	return 0
}

// modAPIPackage snapshots a single package — a directory built through the
// module loader or one source file — the former `oak-api` tool.
func modAPIPackage(name, version, target string) int {
	if version == "" {
		version = "0.0.0"
	}
	comp := compiler.New().WithPackageName(name)
	if info, err := os.Stat(target); err == nil && info.IsDir() {
		comp = comp.WithPackageDir(target)
	} else {
		source, err := os.ReadFile(target)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak mod api: %v\n", err)
			return 1
		}
		comp = comp.WithSource(target, string(source))
	}
	snapshot, err := comp.APISnapshot(version).Get()
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod api: %v\n", err)
		return 1
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetEscapeHTML(false)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(snapshot); err != nil {
		fmt.Fprintf(os.Stderr, "oak mod api: %v\n", err)
		return 1
	}
	return 0
}

func modDiff(args []string, enforce bool) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: oak mod diff|bump previous.json [dir]")
		return 2
	}
	dir := "."
	if len(args) > 1 {
		dir = args[1]
	}
	previous, err := compiler.ReadModuleSnapshot(args[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	// The current API is the module at dir, or a second snapshot file (the
	// former `oak-semver` form); with a file, its version is the declared
	// candidate.
	var current packageapi.ModuleSnapshot
	declared := ""
	if info, statErr := os.Stat(dir); statErr == nil && !info.IsDir() {
		current, err = compiler.ReadModuleSnapshot(dir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
			return 1
		}
		declared = current.Version
	} else {
		manifest, err := readManifest(dir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
			return 1
		}
		declared = manifest.Version
		candidate := declared
		if candidate == "" {
			candidate = previous.Version
		}
		current, err = compiler.ModuleAPISnapshot(dir, candidate)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
			return 1
		}
	}
	required, report, err := packageapi.RequiredVersion(previous, current)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	for _, pkg := range report.Packages {
		if pkg.Reason != "" {
			fmt.Printf("%s: %s (%s)\n", pkg.Package, pkg.Reason, pkg.Level)
		}
		for _, change := range pkg.Changes {
			fmt.Printf("%s: %s: %s (%s)\n", pkg.Package, change.Name, change.Reason, change.Level)
		}
	}
	fmt.Printf("required change: %s; required version: %s\n", report.Required, required)
	if !enforce {
		return 0
	}
	if declared == "" {
		fmt.Fprintf(os.Stderr, "oak mod bump: add `version %s` to %s\n", required, modules.ManifestFile)
		return 1
	}
	if _, err := packageapi.EnforceModule(previous, current); err != nil {
		fmt.Fprintf(os.Stderr, "oak mod bump: %v\n", err)
		return 1
	}
	fmt.Printf("version %s is the exact required bump\n", declared)
	return 0
}

func modCompat(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: oak mod compat dep-api.json [dir]")
		return 2
	}
	dir := "."
	if len(args) > 1 {
		dir = args[1]
	}
	snapshot, err := compiler.ReadModuleSnapshot(args[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	problems, err := compiler.CheckSealedCompatibility(dir, snapshot)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod: %v\n", err)
		return 1
	}
	for _, problem := range problems {
		fmt.Println(problem.String())
	}
	if len(problems) != 0 {
		fmt.Printf("%d sealed member(s) incompatible with %s %s\n", len(problems), snapshot.Module, snapshot.Version)
		return 1
	}
	fmt.Printf("every sealed import of %s is satisfied by %s\n", snapshot.Module, snapshot.Version)
	return 0
}

// modPack builds the archive `oak mod download` consumes (docs/spec/
// 82-package-semver.md section 7): the module's files under one
// `<name>-<version>/` wrapper plus api.json, the snapshot at the manifest's
// `version`. With -previous the exact-bump rule is enforced first, so an
// archive whose version lies about its API change is never produced.
func modPack(args []string) int {
	dir, output, previousPath, location := ".", "", "", "<url>"
	fs := newFlagSet("mod pack", "oak mod pack [-o out.tar.gz] [-previous prev.json] [-url location] [dir]")
	fs.StringVar(&output, "o", "", "archive to write (default <name>-<version>.tar.gz)")
	fs.StringVar(&previousPath, "previous", "", "previous snapshot; the exact bump is enforced before packing")
	fs.StringVar(&location, "url", "<url>", "HTTPS location to print in the require line")
	rest, code, stop := parseFlags(fs, args)
	if stop {
		return code
	}
	if len(rest) > 0 {
		dir = rest[0]
	}
	manifest, err := readManifest(dir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
		return 1
	}
	if manifest.Version == "" {
		fmt.Fprintf(os.Stderr, "oak mod pack: %s declares no `version`; a packed module must name the version it publishes\n", modules.ManifestFile)
		return 1
	}
	if location != "<url>" {
		if err := modules.ValidateLocation(location); err != nil {
			fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
			return 1
		}
	}
	snapshot, err := compiler.ModuleAPISnapshot(dir, manifest.Version)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
		return 1
	}
	if previousPath != "" {
		previous, err := compiler.ReadModuleSnapshot(previousPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
			return 1
		}
		if _, err := packageapi.EnforceModule(previous, snapshot); err != nil {
			fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
			return 1
		}
	}
	api, err := json.MarshalIndent(snapshot, "", "  ")
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
		return 1
	}
	wrapper := path.Base(manifest.Path) + "-" + manifest.Version
	archive, digest, err := modules.Pack(dir, wrapper, api)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
		return 1
	}
	if output == "" {
		output = wrapper + ".tar.gz"
	}
	if err := os.WriteFile(output, archive, 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "oak mod pack: %v\n", err)
		return 1
	}
	fmt.Printf("wrote %s (%d bytes, %d packages)\n", output, len(archive), len(snapshot.Packages))
	fmt.Printf("require %s %s %s %s\n", manifest.Path, manifest.Version, location, digest)
	return 0
}

// modUpgrade picks, among candidate snapshots of one dependency, the highest
// version whose API satisfies every sealed import of the module
// (docs/spec/82-package-semver.md section 8). Every input is a local file.
func modUpgrade(args []string) int {
	dir := "."
	var files []string
	fs := newFlagSet("mod upgrade", "oak mod upgrade [-dir dir] dep-api.json...")
	fs.StringVar(&dir, "dir", ".", "module directory")
	rest, code, stop := parseFlags(fs, args)
	if stop {
		return code
	}
	files = rest
	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "usage: oak mod upgrade [-dir dir] dep-api.json...")
		return 2
	}
	candidates := make([]packageapi.ModuleSnapshot, 0, len(files))
	for _, file := range files {
		snapshot, err := compiler.ReadModuleSnapshot(file)
		if err != nil {
			fmt.Fprintf(os.Stderr, "oak mod upgrade: %v\n", err)
			return 1
		}
		candidates = append(candidates, snapshot)
	}
	best, results, err := compiler.HighestCompatible(dir, candidates)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod upgrade: %v\n", err)
		return 1
	}
	for _, result := range results {
		if len(result.Problems) == 0 {
			fmt.Printf("%s %s: compatible\n", result.Snapshot.Module, result.Snapshot.Version)
			continue
		}
		fmt.Printf("%s %s: %d incompatible sealed member(s)\n", result.Snapshot.Module, result.Snapshot.Version, len(result.Problems))
		for _, problem := range result.Problems {
			fmt.Printf("  %s\n", problem)
		}
	}
	if best == nil {
		fmt.Fprintf(os.Stderr, "oak mod upgrade: no candidate satisfies the module's sealed imports\n")
		return 1
	}
	fmt.Printf("require %s %s\n", best.Module, best.Version)
	return 0
}

// modTry decides the unsealed imports of a module against a local candidate
// of a dependency by building (docs/spec/82-package-semver.md section 8).
func modTry(args []string) int {
	dir := "."
	var positional []string
	fs := newFlagSet("mod try", "oak mod try path candidate-dir [-dir dir]")
	fs.StringVar(&dir, "dir", ".", "module directory")
	rest, code, stop := parseFlags(fs, args)
	if stop {
		return code
	}
	positional = rest
	if len(positional) != 2 {
		fmt.Fprintln(os.Stderr, "usage: oak mod try path candidate-dir [-dir dir]")
		return 2
	}
	results, err := compiler.TryReplacement(dir, positional[0], positional[1])
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod try: %v\n", err)
		return 1
	}
	failed := 0
	for _, result := range results {
		if result.Err == nil {
			fmt.Printf("%s: compatible\n", result.Package)
			continue
		}
		failed++
		fmt.Printf("%s: incompatible\n  %s\n", result.Package, strings.ReplaceAll(strings.TrimSpace(result.Err.Error()), "\n", "\n  "))
	}
	if failed != 0 {
		fmt.Printf("%d of %d package(s) do not build against %s\n", failed, len(results), positional[1])
		return 1
	}
	fmt.Printf("every package builds against %s\n", positional[1])
	return 0
}

// modTidy reconciles require directives with the module's imports
// (docs/spec/83-modules.md section 4.5). Without -w it reports; with -w it
// rewrites oak.mod, dropping unused requires and adding the missing ones
// the module cache ($OAKMODCACHE) can provide.
func modTidy(args []string) int {
	dir, write := ".", false
	fs := newFlagSet("mod tidy", "oak mod tidy [-w] [dir]")
	fs.BoolVar(&write, "w", false, "rewrite oak.mod")
	rest, code, stop := parseFlags(fs, args)
	if stop {
		return code
	}
	if len(rest) > 0 {
		dir = rest[0]
	}
	report, err := compiler.Tidy(dir, os.Getenv("OAKMODCACHE"))
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak mod tidy: %v\n", err)
		return 1
	}
	for _, path := range report.Unused {
		fmt.Printf("unused: require %s (no package imports from it)\n", path)
	}
	for _, missing := range report.Missing {
		version := missing.Version
		if version == "" {
			version = "<version unknown>"
		}
		fmt.Printf("missing: require %s %s (imported: %s)\n", missing.Path, version, strings.Join(missing.Imports, ", "))
	}
	for _, path := range report.Uncovered {
		fmt.Printf("uncovered: import %q matches no require or replace; add the module that provides it\n", path)
	}
	if report.Clean() {
		fmt.Println("oak.mod is tidy")
		return 0
	}
	if !write {
		fmt.Println("run `oak mod tidy -w` to rewrite oak.mod")
		return 1
	}
	if err := compiler.TidyWrite(dir, report); err != nil {
		fmt.Fprintf(os.Stderr, "oak mod tidy: %v\n", err)
		return 1
	}
	fmt.Printf("rewrote %s\n", filepath.Join(dir, modules.ManifestFile))
	unresolved := len(report.Uncovered)
	for _, missing := range report.Missing {
		if missing.Version == "" {
			unresolved++
		}
	}
	if unresolved != 0 {
		fmt.Printf("%d requirement(s) still need a version or module path by hand\n", unresolved)
		return 1
	}
	return 0
}

func readManifest(dir string) (modules.Manifest, error) {
	text, err := os.ReadFile(filepath.Join(dir, modules.ManifestFile))
	if err != nil {
		return modules.Manifest{}, err
	}
	return modules.ParseManifest(string(text))
}

// validProfile accepts the discipline profiles of docs/spec/85-discipline.md
// section 1; "" selects the default profile.
func validProfile(profile string) bool {
	return profile == "" || profile == "default" || profile == "strict"
}

// runPackage implements `oak run [-profile p] [dir]`: build the package through the module
// loader, compile the emitted C with the system C compiler into a temporary
// directory, execute the binary with this process's stdio, and propagate its
// exit status. This is a development convenience over trusted local source,
// not a sandbox.
func runPackage(args []string) int {
	dir := "."
	profile := ""
	own, programArgs := splitProgramArgs(args)
	nativeBodies := false
	targetFlag, cpu, opt := "", "", ""
	asmMode := ""
	fs := newFlagSet("run", "oak run [-profile default|strict] [-target os/arch] [-cpu name] [-opt 0..3] [-asm native|c] [-native] [dir] [-- program arguments]")
	fs.StringVar(&profile, "profile", "", "discipline profile: default or strict")
	fs.StringVar(&targetFlag, "target", "", "platform os/arch; a foreign Linux target runs through an emulator (qemu-<arch> or OAK_EMULATOR; docs/spec/90-backend.md section 2a)")
	fs.StringVar(&cpu, "cpu", "", "processor for the C compiler's -mcpu (default: OAKCPU, else the target's default)")
	fs.StringVar(&opt, "opt", "", "C compiler optimization level 0..3 (default: OAKOPT, else 1)")
	fs.StringVar(&asmMode, "asm", asmMode, "asm units: native or c (docs/spec/94-assembler.md section 9)")
	fs.BoolVar(&nativeBodies, "native", false, "lower Oak bodies through the native backend where its subset reaches (docs/spec/94-assembler.md section 9)")
	rest, exit, stop := parseFlags(fs, own)
	if stop {
		return exit
	}
	tgt, err := target.FromEnv(targetFlag, nil)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 2
	}
	// A foreign target runs through an emulator, resolved before anything
	// is built so a refusal costs nothing.
	emulator, err := toolchain.ResolveEmulator(tgt, nil, nil)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 2
	}
	if asmMode == "" {
		asmMode = defaultAsmMode(tgt)
	}
	if len(rest) > 1 {
		fmt.Fprintln(os.Stderr, "oak run: one package directory; pass program arguments after --")
		return 2
	}
	if len(rest) == 1 {
		dir = rest[0]
	}
	if !validProfile(profile) {
		fmt.Fprintf(os.Stderr, "oak run: unknown profile %q (default or strict; docs/spec/85-discipline.md section 1)\n", profile)
		return 2
	}
	if err := applyOptLevel(opt); err != nil {
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 2
	}
	if asmMode != "native" && asmMode != "c" {
		fmt.Fprintf(os.Stderr, "oak run: -asm takes native or c, got %q\n", asmMode)
		return 2
	}
	comp := compiler.New().WithPackageDir(dir).WithProfile(profile).WithDiagnosticSink(reportAsmVerdict)
	if nativeBodies {
		comp = comp.WithNativeBodies()
	}
	comp = comp.WithEntryReachable() // oak run builds an executable
	code, object, err := emitFor(comp, asmMode, tgt, cpu)
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	work, err := os.MkdirTemp("", "oak-run-")
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 1
	}
	defer os.RemoveAll(work)
	binary := filepath.Join(work, "program")
	inputs, err := comp.LinkInputs()
	if err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		return 1
	}
	drv, err := toolchain.Resolve(tgt, toolchain.Options{CPU: cpu}, nil, nil)
	if err != nil {
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 1
	}
	if _, err := compileC(tgt, drv, code, object, inputs, binary); err != nil {
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 1
	}
	var program *exec.Cmd
	if emulator == nil {
		program = exec.Command(binary, programArgs...)
	} else {
		// The emulator's argv, then the binary, then the program's own
		// arguments — one argument vector, never a shell.
		argv := append(append([]string{}, emulator.Args...), binary)
		program = exec.Command(emulator.Path, append(argv, programArgs...)...)
	}
	program.Stdin, program.Stdout, program.Stderr = os.Stdin, os.Stdout, os.Stderr
	if err := program.Run(); err != nil {
		var exitErr *exec.ExitError
		if errors.As(err, &exitErr) {
			return exitErr.ExitCode()
		}
		fmt.Fprintf(os.Stderr, "oak run: %v\n", err)
		return 1
	}
	return 0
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
	comp = comp.WithTarget(tgt).WithCPU(cpu)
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
