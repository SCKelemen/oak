package main

// The oak command (docs/spec/115-tooling.md): one binary with the shape of
// the go tool — `oak <command> [flags] [arguments]`, `oak help [command]` —
// over the compiler, the module system, the test runner, and the REPL,
// built on clix. Flags are `--long`, a few with a one-letter `-s` short.
// Every command is offline unless it says otherwise (`oak mod download`),
// external programs are invoked with fixed argument lists and no shell,
// and nothing is written outside the paths a command names, the caches,
// and scratch files it removes (section 1).
//
// Each command's constructor sits with its implementation: in this
// package for the commands that share the C toolchain helpers with the
// prover (build, run, install, prove), and under internal/ for the rest
// (the test runner in package testrunner).

import (
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/SCKelemen/clix/v2"
	"github.com/SCKelemen/clix/v2/ext/autocomplete"
	"github.com/SCKelemen/clix/v2/ext/help"
	"github.com/SCKelemen/clix/v2/ext/version"

	"github.com/SCKelemen/oak/internal/childproc"
	"github.com/SCKelemen/oak/internal/cleancmd"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/doccmd"
	"github.com/SCKelemen/oak/internal/envcmd"
	"github.com/SCKelemen/oak/internal/fmtcmd"
	"github.com/SCKelemen/oak/internal/listcmd"
	"github.com/SCKelemen/oak/internal/lspcmd"
	"github.com/SCKelemen/oak/internal/modcmd"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/internal/protocolcmd"
	"github.com/SCKelemen/oak/internal/replcmd"
	"github.com/SCKelemen/oak/internal/vetcmd"
	"github.com/SCKelemen/oak/testrunner"
)

// newApp builds the oak command line. Tests pass options such as
// clix.WithAppOut, which clix.NewApp applies before it creates the
// default prompter.
func newApp(opts ...clix.AppOption) *clix.App {
	root := clix.NewCommand("oak")
	root.Short = "Oak is a tool for managing Oak source code."
	root.Usage = "oak <command> [flags] [arguments]"
	root.Long = `Running "oak" with no arguments starts the REPL; "oak file.oak" compiles one file to C beside it.`
	var file string
	root.Flags.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "file", Usage: "an .oak file to compile to C beside it (the original single-file mode)", Positional: true},
		Value:       &file,
	})
	root.Run = func(ctx *clix.Context) error {
		switch {
		case file == "":
			return replcmd.Start(ctx.App.In, ctx.App.Out, ctx.App.Err)
		case strings.HasSuffix(file, ".oak"):
			return cliapp.Status(compileFile(ctx.App.Out, ctx.App.Err, file))
		}
		return clix.UsageErrorf("oak %s: unknown command\nRun 'oak help' for usage.", file)
	}
	for _, cmd := range []*clix.Command{
		newBuildCommand(),
		newRunCommand(),
		newInstallCommand(),
		vetcmd.NewCommand(),
		testrunner.NewCommand(),
		listcmd.NewCommand(),
		doccmd.NewCommand(),
		fmtcmd.NewCommand(),
		modcmd.NewCommand(),
		cleancmd.NewCommand(),
		envcmd.NewCommand(),
		replcmd.NewCommand(),
		lspcmd.NewCommand(),
		protocolcmd.NewCommand(),
		newProveCommand(),
	} {
		root.AddCommand(cmd)
	}
	// build, run, install, prove, test and protocol start other programs
	// (the C compiler, the program, the solver, the test program and its
	// workers, Java and TLC) and can be abandoned wherever they are: a
	// signal ends them and everything they started
	// (docs/spec/115-tooling.md section 1, "Signals"; internal/childproc).
	// A signal that came before this point has canceled the context, and
	// the command does not begin. A SIGINT or a SIGHUP the process was
	// started ignoring is none of them: the supervisor does not take it,
	// and nothing has noted it (main.go).
	for _, name := range []string{"build", "run", "install", "prove", "test", "protocol"} {
		cmd := root.ResolvePath([]string{name})
		run := cmd.Run
		cmd.Run = func(ctx *clix.Context) error {
			defer childproc.HandleSignals()()
			if err := ctx.Err(); err != nil {
				return err
			}
			return run(ctx)
		}
	}

	app := cliapp.New(root, opts...)
	app.Description = root.Short
	// `oak help environment` lists oak's variables, the table `oak env`
	// resolves, and `oak help exit-codes` oak's statuses, in place of
	// clix's generated topics.
	app.AddHelpTopic("environment", "Environment variables oak reads", envcmd.Topic())
	app.AddHelpTopic("exit-codes", "Exit codes and what they mean", exitCodesTopic)
	app.AddExtension(help.Extension{})         // oak help [command...]
	app.AddExtension(version.Extension{})      // oak version, oak --version
	app.AddExtension(autocomplete.Extension{}) // oak autocomplete bash|zsh|fish|powershell
	if err := app.ApplyExtensions(); err == nil {
		// The name of oak's completion command before clix.
		if cmd := root.ResolvePath([]string{"autocomplete"}); cmd != nil {
			cmd.Aliases = append(cmd.Aliases, "completion")
			// An unknown shell is a usage error (exit 2), refused while
			// the arguments are read rather than by the script generator.
			if shell := cmd.Flags.Lookup("shell"); shell != nil {
				shell.Validate = validShell
			}
		}
	}
	return app
}

// validShell accepts the shells clix's autocomplete extension writes
// scripts for, spelled as it accepts them.
func validShell(shell string) error {
	switch strings.ToLower(strings.TrimSpace(shell)) {
	case "", "bash", "zsh", "fish", "powershell", "pwsh":
		return nil
	}
	return fmt.Errorf("unsupported shell: %s (want bash, zsh, fish or powershell)", shell)
}

// exitCodesTopic is the body of `oak help exit-codes`
// (docs/spec/115-tooling.md section 1).
const exitCodesTopic = `oak exits with one of these statuses:

  0    Success.
  1    A failed check or build: a compilation error, a refuted or open
       theorem (oak prove), a failing test (oak test), a file oak fmt
       leaves alone, an input that failed in an oak repl session that
       reads a pipe or a file.
  2    A usage error: an unknown command or flag, a single-dash long flag
       (write --target, not -target), a bad flag value from the command
       line or from the flag's environment variable, unexpected or missing
       arguments. oak prove and oak test also exit 2 when the package does
       not compile.
  70   An internal compiler error: the compiler itself failed. It prints
       one error[OAK-I0001] line that names the phase and the compiler
       version; OAK_BACKTRACE=1 adds the Go stack. Please report it.
  124  oak prove --timeout expired before every theorem had a verdict.
  129  The terminal went away (SIGHUP).
  130  Interrupted with Ctrl-C (SIGINT).
  143  Terminated by SIGTERM.

On one of these signals oak build, oak run, oak install, oak prove, oak
test and oak protocol end the programs they started (the C compiler, the
program, the solver, the test program and its workers, Java and TLC) and
remove their temporary files before they exit. A replay file that oak test
recorded for a failing test, and the state of a campaign, are results and
stay.

A SIGINT or a SIGHUP that oak was started ignoring stays ignored: for a
command that a shell script runs in the background, and for one run under
nohup. The command goes on, and so do the programs it started. SIGTERM
ends a command whatever it was started with.

oak run exits with the status of the program it ran. When a signal ended
the program, that is 128 plus the signal's number (133 for SIGTRAP, a
failed runtime check on arm64), and oak run names the signal on standard
error.

oak repl at a terminal is not ended by Ctrl-C: the key drops the input
being typed, or stops the evaluation in progress, and the session goes on
and exits 0 when it is left. A second Ctrl-C before the first has stopped
anything ends it with 130. A session that reads a pipe or a file ends on a
signal as the other commands do.`

// compileFile is the original single-file mode: `oak file.oak` emits C
// beside the source.
func compileFile(stdout, stderr io.Writer, filename string) int {
	// The file is the root package of one file, as every command that
	// takes a file compiles it (internal/pkgargs).
	file, err := pkgargs.Compilation(filename)
	if err != nil {
		fmt.Fprintf(stderr, "oak: %v\n", err)
		return 1
	}
	// What the file's package reads holds the name of the C beside it
	// (internal/outpath): `file.c` may be a link to a source.
	read := &outpath.Inputs{}
	read.Add(outpath.Source, filename)
	output, err := file.WithInputObserver(readInto(read)).EmitC().Get()
	if err != nil {
		fmt.Fprintf(stderr, "%v\n", err)
		return 1
	}
	outputFile := strings.TrimSuffix(filename, ".oak") + ".c"
	if err := read.Check(outpath.Default(outputFile)); err != nil {
		fmt.Fprintln(stderr, err)
		return 1
	}
	if err := os.WriteFile(outputFile, []byte(output), 0o644); err != nil {
		fmt.Fprintf(stderr, "oak: %v\n", err)
		return 1
	}
	fmt.Fprintf(stdout, "Compiled %s -> %s\n", filename, outputFile)
	return 0
}
