package cliapp

import (
	"bytes"
	"strings"
	"testing"

	"github.com/SCKelemen/clix/v2"
)

// The word for a flag's value stands at the head of its usage text.
func TestValueName(t *testing.T) {
	for _, c := range []struct {
		usage, name, rest string
		ok                bool
	}{
		{"<file> output file", "file", "output file", true},
		{"<os/arch> platform os/arch", "os/arch", "platform os/arch", true},
		{"<path=>dir> set a replace path=>dir", "path=>dir", "set a replace path=>dir", true},
		{"output file (default <name>.c)", "", "output file (default <name>.c)", false},
		{"<file>", "", "<file>", false},
		{"<> nothing", "", "<> nothing", false},
		{"", "", "", false},
	} {
		name, rest, ok := ValueName(c.usage)
		if name != c.name || rest != c.rest || ok != c.ok {
			t.Errorf("ValueName(%q) = %q, %q, %v; want %q, %q, %v", c.usage, name, rest, ok, c.name, c.rest, c.ok)
		}
	}
}

// The help of a command shows the word after the names of a flag that
// takes a value and the rest of the usage beside it; a switch, and an
// argument listed by its name, are shown as what they are; and a flag of
// one name is shown as its own command declares it.
func TestHelpShowsWhatAFlagTakes(t *testing.T) {
	root := clix.NewCommand("tool")
	root.Usage = "tool <command>"
	command := func(name, word string) *clix.Command {
		cmd := clix.NewCommand(name)
		cmd.Usage = "tool " + name + " [flags] [dir]"
		var output, level, dir string
		var quiet bool
		cmd.Flags.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: "output", Short: "o", Usage: "<" + word + "> where the result goes"}, Value: &output})
		cmd.Flags.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: "level", Usage: "how much to do"}, Value: &level})
		cmd.Flags.BoolVar(clix.BoolVarOptions{FlagOptions: clix.FlagOptions{Name: "quiet", Usage: "say nothing"}, Value: &quiet})
		cmd.Flags.StringVar(clix.StringVarOptions{FlagOptions: clix.FlagOptions{Name: "dir", Usage: "the directory to read", Positional: true}, Value: &dir})
		cmd.Run = func(*clix.Context) error { return nil }
		root.AddCommand(cmd)
		return cmd
	}
	pack, send := command("pack", "file"), command("send", "host:port")
	app := New(root)
	for _, c := range []struct {
		cmd  *clix.Command
		want []string
	}{
		{pack, []string{
			"  -o, --output <file>  where the result goes\n",
			// A flag that takes a value and declares no word for it is
			// shown as it was, which the test of every oak command refuses.
			"  --level              how much to do\n",
			"  --quiet              say nothing\n",
			"  --dir <dir>          the directory to read\n",
			"  <dir>                the directory to read\n",
		}},
		{send, []string{"  -o, --output <host:port> where the result goes\n"}},
	} {
		var out bytes.Buffer
		if err := (clix.HelpRenderer{App: app, Command: c.cmd}).Render(&out); err != nil {
			t.Fatal(err)
		}
		for _, want := range c.want {
			if !strings.Contains(out.String(), want) {
				t.Errorf("%s: the help lacks the row %q:\n%s", c.cmd.Path(), want, out.String())
			}
		}
	}
}
