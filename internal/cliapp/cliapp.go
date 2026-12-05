// Package cliapp holds the conventions every oak command line shares
// (docs/spec/115-tooling.md section 1): how the clix application is
// configured, the exit status of a command that has already reported its
// outcome, and the refusal of the single-dash long flags oak accepted
// before it moved to clix.
package cliapp

import (
	"errors"
	"fmt"
	"io"
	"os"
	"strings"
	"unicode/utf8"

	"github.com/SCKelemen/clix/v2"
)

// New returns a clix application rooted at root, configured as every oak
// command line is:
//
//   - A flag reads only the environment variables it names (FlagOptions
//     EnvVar, such as OAKCPU for --cpu), never the clix default
//     OAK_<FLAG>: an output path, a target, or a verification profile that
//     followed a stray OAK_OUTPUT or OAK_VERIFIED would be a hazard.
//   - There is no configuration file. clix reads App.ConfigPath, so it
//     points at the empty device: a ~/.config/oak left by another program
//     can neither change nor break a build.
//   - The root rejects unknown flags, like every other command.
//   - The help of a command shows, after the name of a flag that takes a
//     value, what the value is (value_names.go).
//   - The handler of every command in root runs behind the internal-error
//     boundary (docs/spec/15-diagnostics.md §13.1): a panic is reported as
//     one OAK-I0001 line and the command exits with InternalError.
//
// Precedence is clix's: the command line, then the named environment
// variable, then the flag's default.
func New(root *clix.Command, opts ...clix.AppOption) *clix.App {
	guard(root)
	app := clix.NewApp(root.Name, append([]clix.AppOption{clix.WithAppRoot(root)}, opts...)...)
	off := false
	app.AutoEnv = &off
	app.AutoConfig = &off
	app.ConfigPath = os.DevNull
	app.Flags().SetStrict(true)
	showValueNames(app, root)
	return app
}

// statusError ends a command with an exit status and prints nothing more.
// It wraps a *clix.PluginExitError because clix.ExitCode passes that
// error's status through unchanged and App.Main prints nothing for it:
// the contract of a program that reports its own outcome, which is what a
// command whose status is its verdict is.
type statusError struct {
	exit *clix.PluginExitError
}

func (e statusError) Error() string { return fmt.Sprintf("exit status %d", e.exit.Code) }

func (e statusError) Unwrap() error { return e.exit }

// Status returns the error that ends a command with exit status code once
// the command has printed why: `oak run` passes on the program's status,
// `oak prove` exits 1 when a theorem is refuted and 2 when the package
// does not compile, and the other commands exit 1 or 2 after their own
// messages. Status(0) is nil.
func Status(code int) error {
	if code == 0 {
		return nil
	}
	return statusError{&clix.PluginExitError{Name: "oak", Path: "oak", Code: code}}
}

// Exit reports err as clix's App.Main does and returns the exit status
// Main would end the process with: nothing is printed for success, for a
// Status error (the command already reported), or for a cancellation, and
// any other error is printed to w on a line of its own.
func Exit(w io.Writer, err error) int {
	var exit *clix.PluginExitError
	if err != nil && clix.ExitCode(err) != 130 && !errors.As(err, &exit) {
		fmt.Fprintln(w, err)
	}
	return clix.ExitCode(err)
}

// RetiredFlag refuses an argument that spells a long flag of the invoked
// command with a single dash: `-target` for --target, the Go flag
// package's syntax that oak accepted before it moved to clix. clix reads
// such a word as a cluster of one-letter flags, so without this check
// "-verified" would fail on a letter it never mentions and "-opt 2" would
// set -o (--output) to "pt". The error is a usage error (exit status 2)
// that names the spelling to use instead.
//
// The words before the first non-command word name the command path, as
// clix routes them; flags anywhere before "--" are checked against the
// long flags of every command on that path. Nothing after "--" is
// checked: those arguments belong to the program `oak run` starts. A
// one-letter flag (-o, -w) is a short flag and is left to clix.
func RetiredFlag(root *clix.Command, args []string) error {
	path := []*clix.Command{root}
	for _, arg := range args {
		if arg == "--" {
			break
		}
		if strings.HasPrefix(arg, "-") && arg != "-" {
			continue
		}
		child := path[len(path)-1].ResolvePath([]string{arg})
		if child == nil {
			break
		}
		path = append(path, child)
	}
	for i := 0; i < len(args); i++ {
		arg := args[i]
		if arg == "--" {
			return nil
		}
		if len(arg) < 2 || arg[0] != '-' {
			continue
		}
		if arg[1] == '-' {
			// A long flag whose value is the next argument: skip the value,
			// which may itself begin with a dash.
			name, _, inline := strings.Cut(arg[2:], "=")
			if f := lookup(path, name); f != nil && !inline && !isSwitch(f) {
				i++
			}
			continue
		}
		name, _, inline := strings.Cut(arg[1:], "=")
		if utf8.RuneCountInString(name) > 1 {
			if f := lookup(path, name); f != nil {
				return clix.UsageErrorf("unknown flag: -%s (long flags take two dashes: --%s)", name, f.Name)
			}
			continue
		}
		if f := lookupShort(path, name); f != nil && !inline && !isSwitch(f) {
			i++
		}
	}
	return nil
}

// lookup finds the long flag name on path, innermost command first.
func lookup(path []*clix.Command, name string) *clix.Flag {
	for i := len(path) - 1; i >= 0; i-- {
		if path[i].Flags == nil {
			continue
		}
		if f := path[i].Flags.Lookup(name); f != nil {
			return f
		}
	}
	return nil
}

// lookupShort finds the one-letter flag short on path, innermost command
// first.
func lookupShort(path []*clix.Command, short string) *clix.Flag {
	for i := len(path) - 1; i >= 0; i-- {
		if path[i].Flags == nil {
			continue
		}
		for _, f := range path[i].Flags.Flags() {
			if f.Short == short {
				return f
			}
		}
	}
	return nil
}

// isSwitch reports whether f is a boolean switch, which never takes the
// next argument as its value (clix's rule: a Value with SetBool).
func isSwitch(f *clix.Flag) bool {
	_, ok := f.Value.(interface{ SetBool(bool) error })
	return ok
}
