// Package envcmd implements `oak env` (docs/spec/115-tooling.md): the
// environment variables oak reads, with the value each resolves to. The
// same table is the `oak help environment` topic.
package envcmd

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/buildcache"
	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/target"
	"github.com/SCKelemen/oak/toolchain"
)

// NewCommand returns `oak env`.
func NewCommand() *clix.Command {
	cmd := clix.NewCommand("env")
	cmd.Short = "print oak environment information"
	cmd.Usage = "oak env [NAME...]"
	var names []string
	cmd.Flags.ArgsVar(clix.ArgsVarOptions{Name: "names", Usage: "variables to print, one value per line (default: every variable as NAME=\"value\")", Value: &names})
	cmd.Run = func(ctx *clix.Context) error {
		printVariables(ctx.App.Out, names)
		return nil
	}
	return cmd
}

// variable is one environment variable oak reads, with how its value is
// resolved when unset.
type variable struct {
	name, describe string
	resolve        func() string
}

// variables are the environment variables oak reads, in the order `oak
// env` prints them.
var variables = []variable{
	{"OAKMODCACHE", "module cache; unset means dependencies resolve only through replace directives", func() string { return os.Getenv("OAKMODCACHE") }},
	{"OAKBIN", "where oak install puts executables (default $HOME/.oak/bin)", BinDir},
	{"OAKCACHE", "cache root: compiled executables (build/) and the proof caches (proof/) (default: the user cache directory, oak/; off disables both)", func() string {
		dir, err := buildcache.Dir()
		if err != nil {
			return "off"
		}
		return dir
	}},
	{"OAKPROOFCACHE", "proof caches, private to the current user: native verdicts (verdict/) and the solver oak prove builds (solver/) (default: proof/ under OAKCACHE; a directory keeps them when OAKCACHE=off; off verifies every body and builds the solver for each run)", func() string {
		dir, err := buildcache.ProofDir()
		if err != nil {
			return "off"
		}
		return dir
	}},
	{"OAK_LEAN_DIR", "spec/lean directory for :lean check (default: found above the working directory)", func() string { return os.Getenv("OAK_LEAN_DIR") }},
	{"OAKOS", "target operating system when --target is not given (default: the host's)", func() string { return resolvedTarget().OS }},
	{"OAKARCH", "target architecture when --target is not given (default: the host's)", func() string { return resolvedTarget().Arch }},
	{"OAK_CC", "C compiler that already targets OAKOS/OAKARCH, and oak test's --cc (default: resolved — cc for the host, else zig cc, clang with OAK_SYSROOT, or a GNU cross compiler)", func() string {
		if drv, err := toolchain.Resolve(resolvedTarget(), toolchain.Options{}, nil, nil); err == nil {
			return drv.Command()
		}
		return ""
	}},
	{"OAK_CFLAGS", "extra C compiler arguments, split on whitespace (with OAK_CC)", func() string { return os.Getenv("OAK_CFLAGS") }},
	{"OAK_CC_ENV", "names of more environment variables the C compiler reads, split on whitespace: the build cache keys on their values, as on those of the variables it knows compilers to read", func() string { return os.Getenv("OAK_CC_ENV") }},
	{"OAKOPT", "C compiler optimization level for executables when --opt is not given, 0..3 (default 1)", func() string {
		switch level := os.Getenv("OAKOPT"); level {
		case "0", "1", "2", "3":
			return level
		}
		return "1"
	}},
	{"OAKCPU", "processor for -mcpu when --cpu is not given (default: the target's, e.g. cortex_m4 for freestanding/arm)", func() string {
		if cpu := os.Getenv("OAKCPU"); cpu != "" {
			return cpu
		}
		return resolvedTarget().DefaultCPU()
	}},
	{"OAK_SYSROOT", "sysroot for a cross clang targeting a hosted platform", func() string { return os.Getenv("OAK_SYSROOT") }},
	{"OAK_EMULATOR", "user-mode emulator oak run uses for a foreign Linux target (default: qemu-<arch>); OAK_EMULATOR_ARGS adds arguments", func() string {
		if e, err := toolchain.ResolveEmulator(resolvedTarget(), nil, nil); err == nil && e != nil {
			return e.Command()
		}
		return ""
	}},
	{"OAK_BACKTRACE", "print the compiler's Go stack after an internal compiler error (OAK-I0001) when set to anything but 0", func() string { return os.Getenv("OAK_BACKTRACE") }},
	{"OAK_STATS", "print one line of counters of the work a command did (tokens, type checks, bytes of C) on standard error when it ends, when set to anything but 0", func() string { return os.Getenv("OAK_STATS") }},
	{"OAKROOT", "the module root of the working directory (derived)", moduleRoot},
}

// printVariables writes every variable as NAME="value", or with names only those
// variables' values, one per line.
func printVariables(out io.Writer, names []string) {
	wanted := map[string]bool{}
	for _, name := range names {
		wanted[name] = true
	}
	for _, v := range variables {
		if len(wanted) != 0 && !wanted[v.name] {
			continue
		}
		value := v.resolve()
		if len(wanted) != 0 {
			fmt.Fprintln(out, value)
			continue
		}
		fmt.Fprintf(out, "%s=%q\n", v.name, value)
	}
}

// Topic is the body of the `oak help environment` topic: every variable
// with what it does.
func Topic() string {
	var b strings.Builder
	b.WriteString("oak reads these environment variables; `oak env` prints the value each resolves to.\nA flag given on the command line takes precedence over its variable.\n\n")
	width := 0
	for _, v := range variables {
		width = max(width, len(v.name))
	}
	for _, v := range variables {
		fmt.Fprintf(&b, "  %-*s  %s\n", width, v.name, v.describe)
	}
	return strings.TrimRight(b.String(), "\n")
}

// BinDir is where `oak install` puts executables: $OAKBIN, else
// $HOME/.oak/bin, or "" without a home directory.
func BinDir() string {
	if bin := os.Getenv("OAKBIN"); bin != "" {
		return bin
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return ""
	}
	return filepath.Join(home, ".oak", "bin")
}

// resolvedTarget is the build target of the environment, or the host when
// the variables name an unsupported platform (oak env reports, it does not
// refuse).
func resolvedTarget() target.Target {
	if tgt, err := target.FromEnv("", nil); err == nil {
		return tgt
	}
	return target.Host()
}

// moduleRoot walks up from the working directory to the nearest oak.mod.
func moduleRoot() string {
	dir, err := os.Getwd()
	if err != nil {
		return ""
	}
	for {
		if info, err := os.Stat(filepath.Join(dir, modules.ManifestFile)); err == nil && !info.IsDir() {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return ""
		}
		dir = parent
	}
}
