package cliapp

// What a flag takes, in the help of its command
// (docs/spec/115-tooling.md section 1c): `--metal <file>`.
//
// clix has no value name on a flag. A row of its help is the flag's names
// and, beside them, the usage text; nothing in a flag's declaration says
// what a value is called, and the row has no hook that is given the flag.
// What clix does offer is a style for each column of the row (Styles):
// a function from the text of the column to the text that is printed,
// which may add to it. So the word is declared where clix lets a flag
// carry text, at the head of its usage, `<file> output file: ...`, and two
// styles move it: the one for a flag's names appends it, and the one for
// its usage leaves it out.
//
// The style for the names is given the names and not the flag, and two
// commands may have a flag of one name that takes two kinds of value
// (`oak mod edit --require <path@version>`, `oak prove --require <mode>`).
// clix prints the usage line of a command before its flags, through a
// style of its own, and that style notes which command's help is being
// printed. The test of every command's help
// (TestEveryFlagThatTakesAValueShowsIt) holds the three together: were
// clix to print the rows first, no row would show its word and the test
// would say so.
//
// A positional argument is a flag too, and clix lists it under FLAGS by
// its name as well as under ARGUMENTS: `--dir` beside `<dir>`. It takes a
// value, and the word for it is the one clix prints under ARGUMENTS, its
// name.

import (
	"strings"

	"github.com/SCKelemen/clix/v2"
)

// ValueName splits the usage text of a flag that takes a value: the word
// between the angle brackets at its head, and the text after it. ok is
// false for a usage that does not begin with such a word.
func ValueName(usage string) (name, rest string, ok bool) {
	if !strings.HasPrefix(usage, "<") {
		return "", usage, false
	}
	end := strings.Index(usage, "> ")
	if end < 2 {
		return "", usage, false
	}
	return usage[1:end], usage[end+2:], true
}

// IsSwitch reports whether a flag takes no value: given alone it is on,
// and the word after it is not its value.
func IsSwitch(flag *clix.Flag) bool { return isSwitch(flag) }

// helpRows carries, from one style of a help screen to the next, what the
// styles cannot be told: the command whose help is being printed, and
// whether the names of the row being printed took the word from its
// usage.
type helpRows struct {
	root *clix.Command
	// path is the command being printed and the commands above it, the
	// nearest first: a row of an inherited or a global flag is a flag of
	// one of them.
	path  []*clix.Command
	moved bool
}

// showValueNames installs the three styles on app, each in front of the
// style the application has for the same text.
func showValueNames(app *clix.App, root *clix.Command) {
	rows := &helpRows{root: root}
	usageLine, names, usage := app.Styles.Usage, app.Styles.FlagName, app.Styles.FlagUsage
	app.Styles.Usage = clix.StyleFunc(func(text ...string) string {
		line := strings.Join(text, " ")
		rows.path = commandOfUsage(root, line)
		return styled(usageLine, line)
	})
	app.Styles.FlagName = clix.StyleFunc(func(text ...string) string {
		return styled(names, rows.names(strings.Join(text, " ")))
	})
	app.Styles.FlagUsage = clix.StyleFunc(func(text ...string) string {
		return styled(usage, rows.usage(strings.Join(text, " ")))
	})
}

func styled(style clix.TextStyle, text string) string {
	if style == nil {
		return text
	}
	return style.Render(text)
}

// commandOfUsage finds the command whose usage line is line, with the
// commands above it: the command with the longest path that begins the
// line. Every usage line begins with the path of its command (`oak mod
// edit [--require p@v] ...`), those clix builds included.
func commandOfUsage(root *clix.Command, line string) []*clix.Command {
	var best []*clix.Command
	length := -1
	var walk func(cmd *clix.Command, above []*clix.Command)
	walk = func(cmd *clix.Command, above []*clix.Command) {
		path := append([]*clix.Command{cmd}, above...)
		if name := cmd.Path(); (line == name || strings.HasPrefix(line, name+" ")) && len(name) > length {
			best, length = path, len(name)
		}
		for _, child := range cmd.Children {
			walk(child, path)
		}
	}
	walk(root, nil)
	return best
}

// names is the names of a flag as the row shows them: `-o, --output
// <file>` for a flag that takes a value, the names alone for a switch
// and for the label of an argument.
func (rows *helpRows) names(text string) string {
	rows.moved = false
	at := strings.LastIndex(text, "--")
	if at < 0 {
		return text
	}
	long := text[at+2:]
	for _, cmd := range rows.path {
		if cmd.Flags == nil {
			continue
		}
		flag := cmd.Flags.Lookup(long)
		if flag == nil {
			continue
		}
		if name, _, ok := ValueName(flag.Usage); ok && !isSwitch(flag) {
			rows.moved = true
			return text + " <" + name + ">"
		}
		if flag.Positional {
			name := "<" + flag.Name + ">"
			if flag.IsVariadic() {
				name += "..."
			}
			return text + " " + name
		}
		return text
	}
	return text
}

// usage is the usage text of a row: without the word, when the names of
// the row show it.
func (rows *helpRows) usage(text string) string {
	if !rows.moved {
		return text
	}
	rows.moved = false
	if _, rest, ok := ValueName(text); ok {
		return rest
	}
	return text
}
