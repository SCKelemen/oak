package main

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// runOptions are the flags of `oak run`.
type runOptions struct {
	profile, target, cpu, opt, asm string
	native                         bool
	// sanitize is --sanitize's set (docs/spec/115-tooling.md section 1a).
	sanitize toolchain.Sanitizers
}

// newRunCommand returns `oak run`. The package directory or single .oak
// file is the first argument (default "."); every later argument is the
// program's. clix stops reading flags at "--", so arguments that begin with
// a dash reach the program only after it: `oak run . -- -v input.txt`,
// `oak run hello.oak -- -v`.
func newRunCommand() *clix.Command {
	cmd := clix.NewCommand("run")
	cmd.Short = "compile and run a package or one file (a foreign Linux target through an emulator)"
	cmd.Usage = "oak run [flags] [dir|file.oak] [-- program arguments]"
	var o runOptions
	var dir string
	var programArgs []string
	fs := cmd.Flags
	cliapp.ProfileFlag(fs, &o.profile)
	cliapp.TargetFlag(fs, &o.target, "platform os/arch; a foreign Linux target runs through an emulator (qemu-<arch> or OAK_EMULATOR; default: $OAKOS/$OAKARCH, else the host; docs/spec/90-backend.md section 2a)")
	cliapp.CPUFlag(fs, &o.cpu)
	cliapp.OptFlag(fs, &o.opt)
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "asm", Usage: "asm units: native or c (docs/spec/94-assembler.md section 9)", Validate: oneOf("native", "c")},
		Value:       &o.asm,
	})
	fs.BoolVar(clix.BoolVarOptions{
		FlagOptions: clix.FlagOptions{Name: "native", Usage: "lower Oak bodies through the native backend where its subset reaches (docs/spec/94-assembler.md section 9)"},
		Value:       &o.native,
	})
	cliapp.SanitizeFlag(fs, &o.sanitize)
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "package directory or .oak file to run", Positional: true},
		Default:     ".",
		Value:       &dir,
	})
	fs.ArgsVar(clix.ArgsVarOptions{Name: "args", Usage: "the program's arguments; put them after -- when one begins with a dash", Value: &programArgs})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(runPackage(ctx.App.In, ctx.App.Out, ctx.App.Err, o, dir, programArgs))
	}
	return cmd
}

// runPackage implements `oak run`: build the package through the module
// loader (or the single file, as `oak build file.oak` does), compile the emitted C with the target's C compiler into a
// temporary directory, execute the binary with the command's stdio and the
// program arguments, and return its exit status, or 128 plus the number of
// the signal that ended it (docs/spec/115-tooling.md section 1, "Signals").
// This is a development convenience over trusted local source, not a
// sandbox.
func runPackage(stdin io.Reader, stdout, stderr io.Writer, o runOptions, dir string, programArgs []string) int {
	if pkgargs.IsPattern(dir) {
		// One program runs (docs/spec/115-tooling.md section 1, "Package
		// patterns").
		fmt.Fprintf(stderr, "oak run: %s is a package pattern, and oak run runs one program: name its package directory or its file\n", dir)
		return 2
	}
	tgt, err := target.FromEnv(o.target, nil)
	if err != nil {
		fmt.Fprintf(stderr, "oak run: %v\n", err)
		return 2
	}
	// A foreign target runs through an emulator, resolved before anything
	// is built so a refusal costs nothing.
	emulator, err := toolchain.ResolveEmulator(tgt, nil, nil)
	if err != nil {
		fmt.Fprintf(stderr, "oak run: %v\n", err)
		return 2
	}
	if _, err := os.Stat(dir); err != nil {
		fmt.Fprintf(stderr, "oak run: %v (the package comes first; program arguments follow it, after -- when one begins with a dash)\n", err)
		return 2
	}
	asmMode := o.asm
	if asmMode == "" {
		asmMode = defaultAsmMode(tgt)
	}
	sanitized := len(o.sanitize) > 0
	if sanitized {
		if code := checkSanitize("oak run", stderr, o.sanitize, tgt, o.native, o.asm != "", &asmMode); code != 0 {
			return code
		}
	}
	// A sanitized program's reports name Oak lines: line directives and -g
	// (trap mode prints none). The driver state is this run's alone.
	reports := len(o.sanitize.Runtime()) > 0 && !o.sanitize.Trapping(tgt)
	applyDebugInfo(reports)
	defer applyDebugInfo(false)
	applySanitizers(o.sanitize)
	defer applySanitizers(nil)
	if err := applyOptLevel(o.opt); err != nil {
		fmt.Fprintf(stderr, "oak run: %v\n", err)
		return 2
	}
	var work string
	var binary string
	var releaseWork func()
	createWork := func() error {
		if work != "" {
			return nil
		}
		dir, err := os.MkdirTemp("", "oak-run-")
		if err != nil {
			return err
		}
		work = dir
		releaseWork = childproc.Scratch(work)
		binary = filepath.Join(work, "program")
		return nil
	}
	defer func() {
		if releaseWork != nil {
			releaseWork()
		}
	}()

	// Front-end build cache fast path: when eligible and verified, skip the
	// compiler front end and C compiler and run the cached executable directly.
	var feState frontendLookupState
	feHit := false
	if !o.native && !(reports && tgt.OS == target.OSDarwin) {
		spec := frontendBuildSpec{
			input:        dir,
			target:       tgt,
			cpu:          effectiveCPU(o.cpu),
			optLevel:     cOptLevel,
			debug:        reports,
			lines:        reports,
			sanitize:     o.sanitize,
			profile:      o.profile,
			entry:        "",
			asmMode:      asmMode,
			objectOutput: false,
		}
		hit, state, ok := lookupFrontendBuild(spec)
		feState = state
		if ok {
			if err := createWork(); err != nil {
				fmt.Fprintf(stderr, "oak run: %v\n", err)
				return 1
			}
			delivered, deliverErr := deliverCachedArtifact(hit.binary, binary, hit.drvObject)
			if deliverErr != nil {
				fmt.Fprintf(stderr, "oak run: %v\n", deliverErr)
				return 1
			}
			if delivered {
				frontendCacheHits.Add(1)
				if hit.stderr != "" {
					_, _ = io.WriteString(stderr, hit.stderr)
				}
				feHit = true
			}
		}
	}
	if !feHit {
		frontendCompiles.Add(1)
		comp, err := pkgargs.Compilation(dir)
		if err != nil {
			fmt.Fprintf(stderr, "oak run: %v\n", err)
			return 1
		}
		var diagBuf bytes.Buffer
		diagStderr := io.MultiWriter(stderr, &diagBuf)
		notes := newBuildReports(diagStderr)
		comp = comp.WithProfile(o.profile).WithDiagnosticSink(notes.sink)
		if o.native {
			comp = comp.WithNativeBodies()
		}
		if reports {
			comp = comp.WithDebugInfo()
		}
		if o.sanitize.Has(toolchain.Elision) {
			comp = comp.WithElisionAudit()
		}
		comp = comp.WithEntryReachable() // oak run builds an executable
		code, object, err := emitFor(comp, asmMode, tgt, o.cpu)
		if err != nil {
			fmt.Fprintf(stderr, "%v\n", err)
			return 1
		}
		if err := createWork(); err != nil {
			fmt.Fprintf(stderr, "oak run: %v\n", err)
			return 1
		}
		buildInputs, err := comp.BuildInputs()
		if err != nil {
			fmt.Fprintf(stderr, "%v\n", err)
			return 1
		}
		var feManifest *buildcache.FrontendManifest
		if feState.eligible {
			defaultOut := defaultOutputName(dir, tgt, buildInputs.RootPackage, buildInputs.RootModule)
			if prepared, ok := prepareFrontendManifest(feState, buildInputs, defaultOut); ok {
				feManifest = prepared
			}
		}
		drv, err := toolchain.Resolve(tgt, toolchain.Options{CPU: o.cpu}, nil, nil)
		if err != nil {
			fmt.Fprintf(stderr, "oak run: %v\n", err)
			return 1
		}
		_, exeKey, err := compileCWithKey(stdout, stderr, diagStderr, tgt, drv, code, object, buildInputs.Links, binary)
		if err != nil {
			fmt.Fprintf(stderr, "oak run: %v\n", err)
			return 1
		}
		// What the build has to say comes before the program's own output.
		notes.flush()
		if feManifest != nil && exeKey != "" {
			feManifest.ExeKey = exeKey
			feManifest.Stderr = diagBuf.String()
			_ = buildcache.StoreFrontend(*feManifest)
		}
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
	program.Stdin, program.Stdout, program.Stderr = stdin, stdout, stderr
	var watch *sanitizerWatch
	if reports {
		// The runtime options the user did not set get their defaults,
		// and a report is named once the program has exited.
		program.Env = o.sanitize.Environment(tgt, os.Environ())
		watch = &sanitizerWatch{out: stderr}
		program.Stderr = watch
	}
	status := runProgram(stderr, program)
	if watch != nil {
		if name := watch.reported(); name != "" && status != 0 {
			fmt.Fprintf(stderr, "oak run: %s reported an error in the program: exit status %d\n", name, status)
		}
	}
	return status
}

// runProgram runs the program in the foreground and returns its exit
// status, or 128 plus the number of the signal that ended it.
func runProgram(stderr io.Writer, program *exec.Cmd) int {
	if err := childproc.RunForeground(program); err != nil {
		if end, signaled := childproc.Signaled(err); signaled {
			// A shell gives a command that a signal ended the status 128
			// plus the signal's number and names the signal, unless the
			// user asked for it (Ctrl-C, a pipeline whose reader left).
			// ExitCode alone is -1, which the process would exit as 255.
			if !end.Requested {
				fmt.Fprintf(stderr, "oak run: the program was terminated by %s: exit status %d\n", end.Name, 128+end.Signal)
			}
			return 128 + end.Signal
		}
		var exitErr *exec.ExitError
		if errors.As(err, &exitErr) {
			return exitErr.ExitCode()
		}
		fmt.Fprintf(stderr, "oak run: %v\n", err)
		return 1
	}
	return 0
}
