package main

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/envcmd"
	"github.com/SCKelemen/oak/internal/outpath"
	"github.com/SCKelemen/oak/internal/pkgargs"
	"github.com/SCKelemen/oak/target"
)

// installOptions are the flags of `oak install`.
type installOptions struct {
	profile, target, cpu, opt string
}

// newInstallCommand returns `oak install`.
func newInstallCommand() *clix.Command {
	cmd := clix.NewCommand("install")
	cmd.Short = "compile a package and install the executable into $OAKBIN"
	cmd.Usage = "oak install [--profile default|strict] [--target os/arch] [--cpu name] [--opt 0..3] [dir]"
	var o installOptions
	var dir string
	fs := cmd.Flags
	cliapp.ProfileFlag(fs, &o.profile)
	cliapp.TargetFlag(fs, &o.target, "platform os/arch (default: $OAKOS/$OAKARCH, else the host; docs/spec/90-backend.md section 2a); a foreign target installs under $OAKBIN/<os>_<arch>")
	cliapp.CPUFlag(fs, &o.cpu)
	cliapp.OptFlag(fs, &o.opt)
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "package", Usage: "package directory to install", Positional: true},
		Default:     ".",
		Value:       &dir,
	})
	cmd.Run = func(ctx *clix.Context) error {
		return cliapp.Status(installPackage(ctx.App.Out, ctx.App.Err, o, dir))
	}
	return cmd
}

// installPackage builds the package's executable into $OAKBIN (default
// $HOME/.oak/bin), named after the package (executableName).
func installPackage(stdout, stderr io.Writer, o installOptions, dir string) int {
	if pkgargs.IsPattern(dir) {
		// One program, one name in $OAKBIN (docs/spec/115-tooling.md
		// section 1, "Package patterns").
		fmt.Fprintf(stderr, "oak install: %s is a package pattern, and oak install installs one program: name its package directory\n", dir)
		return 2
	}
	if err := applyOptLevel(o.opt); err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	tgt, err := target.FromEnv(o.target, nil)
	if err != nil {
		fmt.Fprintf(stderr, "oak install: %v\n", err)
		return 2
	}
	bin := envcmd.BinDir()
	if bin == "" {
		fmt.Fprintln(stderr, "oak install: cannot determine $OAKBIN or the home directory")
		return 1
	}
	if !tgt.IsHost() {
		// A cross-built executable lives under $OAKBIN/<os>_<arch>/, as
		// go install places them, so it never shadows the host's.
		bin = filepath.Join(bin, tgt.OS+"_"+tgt.Arch)
	}
	if err := os.MkdirAll(bin, 0o755); err != nil {
		fmt.Fprintf(stderr, "oak install: %v\n", err)
		return 1
	}
	name, err := executableName(dir)
	if err != nil {
		fmt.Fprintf(stderr, "oak install: %v\n", err)
		return 1
	}
	output := filepath.Join(bin, name)
	notes := newBuildReports(stderr)
	comp := compiler.New().WithPackageDir(dir).WithProfile(o.profile).WithDiagnosticSink(notes.sink)
	// The executable is not written over what the build read
	// (internal/outpath): $OAKBIN may be a directory of the module.
	err = compileBinaryChecked(stdout, stderr, comp, output, defaultAsmMode(tgt), tgt, o.cpu, func(read *outpath.Inputs) error {
		return read.Check(outpath.Derived("the executable", output, "$OAKBIN"))
	})
	var refusal *outpath.Refusal
	if errors.As(err, &refusal) {
		fmt.Fprintln(stderr, refusal)
		return 1
	}
	if err != nil {
		fmt.Fprintf(stderr, "oak install: %v\n", err)
		return 1
	}
	notes.flush()
	fmt.Fprintf(stdout, "installed %s\n", output)
	return 0
}
