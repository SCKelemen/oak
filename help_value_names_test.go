package main

import (
	"bytes"
	"strings"
	"testing"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/internal/cliapp"
)

// The help of a command says, after the name of a flag that takes a
// value, what the value is: `--metal <file>`
// (docs/spec/115-tooling.md section 1c; library request D71). The help of
// `oak build` listed `--metal`, `--lean` and `-o, --output` as it lists a
// switch, and `oak build --metal kernels.oak` was then read as it is
// written: the Metal source is written to kernels.oak, of the package in
// the working directory.
//
// The test renders the help of every command of the live tree, as `oak
// help <command>` and `<command> --help` do, and holds the row of each
// flag to the flag's declaration.
func TestEveryFlagThatTakesAValueShowsIt(t *testing.T) {
	app := newApp()
	values, switches, arguments := 0, 0, 0
	var walk func(cmd *clix.Command)
	walk = func(cmd *clix.Command) {
		if cmd.Hidden {
			return
		}
		path := cmd.Path()
		// The style that prints a flag's names learns the command from
		// its usage line, which begins with the command's path
		// (internal/cliapp/value_names.go).
		if cmd.Usage != "" && cmd.Usage != path && !strings.HasPrefix(cmd.Usage, path+" ") {
			t.Errorf("%s: the usage line %q does not begin with the command's path", path, cmd.Usage)
		}
		var out bytes.Buffer
		if err := (clix.HelpRenderer{App: app, Command: cmd}).Render(&out); err != nil {
			t.Fatalf("%s: %v", path, err)
		}
		help := out.String()
		_, flags, found := strings.Cut(help, "\nFLAGS\n")
		if !found {
			t.Fatalf("%s: the help has no FLAGS section:\n%s", path, help)
		}
		flags, _, _ = strings.Cut(flags, "\n\n")
		rows := map[string]string{}
		for _, line := range strings.Split(flags, "\n") {
			fields := strings.Fields(line)
			for _, field := range fields {
				if name, isLong := strings.CutPrefix(field, "--"); isLong {
					rows[name] = line
					break
				}
			}
		}
		for _, flag := range cmd.Flags.Flags() {
			row, shown := rows[flag.Name]
			if !shown {
				t.Errorf("%s: the help has no row for --%s:\n%s", path, flag.Name, flags)
				continue
			}
			names := "--" + flag.Name
			if flag.Short != "" && strings.Contains(row, "-"+flag.Short+", ") {
				names = "-" + flag.Short + ", " + names
			}
			word, rest, declared := cliapp.ValueName(flag.Usage)
			switch {
			case cliapp.IsSwitch(flag):
				switches++
				if declared {
					t.Errorf("%s --%s is a switch, and its usage begins with a word for a value: %q", path, flag.Name, flag.Usage)
				}
				if after := strings.TrimPrefix(row, "  "+names); strings.HasPrefix(strings.TrimLeft(after, " "), "<") {
					t.Errorf("%s --%s is a switch, and its row shows a value:\n%s", path, flag.Name, row)
				}
			case flag.Positional:
				// An argument is a flag by its name too, and the word for
				// its value is the one the ARGUMENTS section has.
				arguments++
				want := "  " + names + " <" + flag.Name + ">"
				if flag.IsVariadic() {
					want += "..."
				}
				if !strings.HasPrefix(row, want+" ") {
					t.Errorf("%s --%s is an argument, and its row does not begin with %q:\n%s", path, flag.Name, want, row)
				}
			case !declared:
				t.Errorf("%s --%s takes a value, and its declaration has no word for it: begin its usage with one in angle brackets, as in %q", path, flag.Name, "<file> "+flag.Usage)
			default:
				values++
				want := "  " + names + " <" + word + "> "
				if !strings.HasPrefix(row, want) {
					t.Errorf("%s --%s takes a value, and its row does not begin with %q:\n%s", path, flag.Name, want, row)
				}
				// The word is shown once: the usage beside it is the rest.
				if text := strings.TrimLeft(strings.TrimPrefix(row, strings.TrimRight(want, " ")), " "); !strings.HasPrefix(text, firstWords(rest)) {
					t.Errorf("%s --%s: the row does not go on with the usage %q:\n%s", path, flag.Name, firstWords(rest), row)
				}
			}
		}
		for _, child := range cmd.Children {
			walk(child)
		}
	}
	walk(app.Root)
	// The tree has many of each; a walk that saw few read the help wrong.
	if values < 80 || switches < 40 || arguments < 25 {
		t.Errorf("the walk saw %d flags that take a value, %d switches and %d arguments", values, switches, arguments)
	}
}

// firstWords is the start of a usage text, as far as it is sure to stand
// on one line of a row.
func firstWords(usage string) string {
	if len(usage) > 24 {
		usage = usage[:24]
	}
	return usage
}

// The two ways to a command's help print the same rows.
func TestHelpShowsAValueNameEitherWay(t *testing.T) {
	for _, args := range [][]string{{"build", "--help"}, {"build", "-h"}, {"help", "build"}} {
		code, out := oak(t, args...)
		for _, want := range []string{
			"  --metal <file>       write the Metal Shading Language of the package's kernels",
			"  -o, --output <file>  output file: an executable, or C when it ends in .c",
			"  --lean <file>        write the Lean 4 extraction of the package",
			"  --emit-c             write C instead of an executable",
		} {
			if code != 0 || !strings.Contains(out, want) {
				t.Errorf("oak %s: status %d, and the help lacks the row %q:\n%s", strings.Join(args, " "), code, want, out)
			}
		}
	}
	// A flag of one name takes what its own command says: a requirement
	// of a module here, a kind of evidence there.
	for command, want := range map[string]string{
		"mod edit": "  --require <path@version> add the requirement path@version",
		"prove":    "  --require <mode>     require independently verified proof evidence",
	} {
		args := append(strings.Fields(command), "--help")
		if code, out := oak(t, args...); code != 0 || !strings.Contains(out, want) {
			t.Errorf("oak %s: status %d, and the help lacks the row %q:\n%s", strings.Join(args, " "), code, want, out)
		}
	}
}
