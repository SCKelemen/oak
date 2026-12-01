package main

import (
	"os"
	"strings"
	"testing"

	"github.com/SCKelemen/clix/v2"
	"github.com/SCKelemen/oak/internal/cliapp"
	"github.com/SCKelemen/oak/internal/envcmd"
)

// TestDocsCLICoversAllRegisteredCommands ensures docs/cli/README.md documents
// every registered top-level command, every `oak mod` subcommand, and every
// environment variable advertised by `oak help environment`.
func TestDocsCLICoversAllRegisteredCommands(t *testing.T) {
	raw, err := os.ReadFile("docs/cli/README.md")
	if err != nil {
		t.Fatalf("read docs/cli/README.md: %v", err)
	}
	manual := string(raw)

	app := newApp()
	if app.Root == nil {
		t.Fatal("newApp().Root is nil")
	}

	seenTop := 0
	for _, child := range app.Root.Children {
		if child.Hidden {
			continue
		}
		seenTop++
		heading := "### `oak " + child.Name + "`"
		if !strings.Contains(manual, heading) {
			t.Errorf("docs/cli/README.md is missing command section %q", heading)
		}
		if child.Name == "mod" {
			seenMod := 0
			for _, sub := range child.Children {
				if sub.Hidden {
					continue
				}
				seenMod++
				row := "| `" + sub.Name + "` |"
				if !strings.Contains(manual, row) {
					t.Errorf("docs/cli/README.md is missing `oak mod` subcommand row %q", row)
				}
			}
			if seenMod == 0 {
				t.Error("expected at least one `oak mod` subcommand")
			}
		}
	}
	if seenTop == 0 {
		t.Error("expected at least one top-level oak command")
	}

	// Verify every environment variable registered in `oak help environment`
	// appears in docs/cli/README.md.
	seenEnv := 0
	for _, line := range strings.Split(envcmd.Topic(), "\n") {
		if !strings.HasPrefix(line, "  OAK") {
			continue
		}
		fields := strings.Fields(line)
		if len(fields) == 0 {
			continue
		}
		name := fields[0]
		seenEnv++
		if !strings.Contains(manual, "`"+name+"`") {
			t.Errorf("docs/cli/README.md is missing environment variable `%s`", name)
		}
	}
	if seenEnv == 0 {
		t.Error("expected at least one environment variable in envcmd.Topic()")
	}
}

// TestDocsREADMECommandsValid checks that every concrete `oak` command and
// flag shown inside shell code blocks of README.md and docs/install.md resolves
// against the live clix command tree.
func TestDocsREADMECommandsValid(t *testing.T) {
	app := newApp()
	files := []string{"README.md", "docs/install.md", "docs/cli/README.md"}

	checked := 0
	for _, path := range files {
		raw, err := os.ReadFile(path)
		if err != nil {
			t.Fatalf("read %s: %v", path, err)
		}
		for _, block := range extractShellBlocks(string(raw)) {
			for _, line := range strings.Split(block, "\n") {
				args := parseOakInvocation(line)
				if len(args) == 0 || hasUsagePlaceholder(args) {
					continue
				}
				checked++
				if err := validateOakCommandArgs(app.Root, args); err != nil {
					t.Errorf("%s: invalid command `oak %s`: %v", path, strings.Join(args, " "), err)
				}
			}
		}
	}
	if checked == 0 {
		t.Fatal("expected to validate at least one oak CLI invocation in docs")
	}
}

func extractShellBlocks(md string) []string {
	var blocks []string
	lines := strings.Split(md, "\n")
	inShell := false
	var cur []string
	for _, line := range lines {
		trimmed := strings.TrimSpace(line)
		if !inShell {
			if trimmed == "```sh" || trimmed == "```bash" || trimmed == "```shell" {
				inShell = true
				cur = nil
			}
			continue
		}
		if strings.HasPrefix(trimmed, "```") {
			blocks = append(blocks, strings.Join(cur, "\n"))
			inShell = false
			continue
		}
		cur = append(cur, line)
	}
	return blocks
}

// parseOakInvocation extracts the argument slice following `oak` or `./build/oak`
// from a shell snippet line, handling common wrappers like `eval "$(oak ...)"`
// and `source <(oak ...)`. Returns nil if the line does not invoke oak.
func parseOakInvocation(line string) []string {
	trimmed := strings.TrimSpace(line)
	if trimmed == "" || strings.HasPrefix(trimmed, "#") {
		return nil
	}
	// Strip inline trailing comments outside quotes.
	tokens := splitShellTokens(trimmed)
	if len(tokens) == 0 {
		return nil
	}
	// Unwrap `eval "$(oak ...)"` or `source <(oak ...)`.
	if tokens[0] == "eval" && len(tokens) >= 2 && strings.HasPrefix(tokens[1], "$(") && strings.HasSuffix(tokens[1], ")") {
		inner := strings.TrimSuffix(strings.TrimPrefix(tokens[1], "$("), ")")
		tokens = splitShellTokens(inner)
	} else if tokens[0] == "source" && len(tokens) >= 2 && strings.HasPrefix(tokens[1], "<(") {
		joined := strings.Join(tokens[1:], " ")
		if start := strings.Index(joined, "<("); start >= 0 {
			if end := strings.Index(joined[start+2:], ")"); end >= 0 {
				tokens = splitShellTokens(joined[start+2 : start+2+end])
			}
		}
	}
	if len(tokens) == 0 {
		return nil
	}
	bin := tokens[0]
	if bin != "oak" && bin != "./build/oak" && !strings.HasSuffix(bin, "/oak") {
		return nil
	}
	var args []string
	for _, tok := range tokens[1:] {
		// Stop at shell pipes or redirections.
		if tok == "|" || tok == ">" || tok == ">>" || tok == "&&" || tok == "||" || tok == ";" {
			break
		}
		args = append(args, tok)
	}
	return args
}

func splitShellTokens(s string) []string {
	var out []string
	var cur strings.Builder
	inSingle := false
	inDouble := false
	flush := func() {
		if cur.Len() > 0 {
			out = append(out, cur.String())
			cur.Reset()
		}
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch {
		case inSingle:
			if c == '\'' {
				inSingle = false
			} else {
				cur.WriteByte(c)
			}
		case inDouble:
			if c == '"' {
				inDouble = false
			} else {
				cur.WriteByte(c)
			}
		case c == '\'':
			inSingle = true
		case c == '"':
			inDouble = true
		case c == '#' && cur.Len() == 0:
			return out
		case c == ' ' || c == '\t':
			flush()
		default:
			cur.WriteByte(c)
		}
	}
	flush()
	return out
}

func validateOakCommandArgs(root *clix.Command, args []string) error {
	if len(args) == 0 {
		return nil
	}
	// Reject retired Go-style single-dash long flags.
	if err := cliapp.RetiredFlag(root, args); err != nil {
		return err
	}
	// Single-file legacy mode: `oak file.oak`.
	if strings.HasSuffix(args[0], ".oak") {
		return nil
	}
	// Global root flags (`oak --version`, `oak --help`).
	if args[0] == "-v" || args[0] == "--version" || args[0] == "-h" || args[0] == "--help" {
		return nil
	}

	path := []*clix.Command{root}
	i := 0
	for i < len(args) {
		arg := args[i]
		if arg == "--" || strings.HasPrefix(arg, "-") {
			break
		}
		child := path[len(path)-1].ResolvePath([]string{arg})
		if child == nil {
			break
		}
		path = append(path, child)
		i++
	}
	if len(path) == 1 {
		return clix.UsageErrorf("unknown command %q", args[0])
	}
	// A group runs nothing itself (`oak mod`): the word after it is one of
	// its commands, or the line names a command that does not exist.
	if i < len(args) && path[len(path)-1].IsGroup() && args[i] != "--" && !strings.HasPrefix(args[i], "-") {
		return clix.UsageErrorf("unknown command %q for %s", args[i], commandPathName(path))
	}

	// Validate every flag up to `--`.
	for ; i < len(args); i++ {
		arg := args[i]
		if arg == "--" {
			break
		}
		if !strings.HasPrefix(arg, "-") || arg == "-" {
			continue
		}
		if strings.HasPrefix(arg, "--") {
			name := strings.TrimPrefix(arg, "--")
			inline := false
			if eq := strings.IndexByte(name, '='); eq >= 0 {
				name = name[:eq]
				inline = true
			}
			f := lookupFlagOnPath(path, name)
			if f == nil {
				return clix.UsageErrorf("unknown flag --%s on %s", name, commandPathName(path))
			}
			if !inline && !isBoolFlag(f) && i+1 < len(args) {
				i++
			}
			continue
		}
		// Short flag(s): e.g. `-o`, `-l`, `-w`, `-v`, `-h`.
		shorts := strings.TrimPrefix(arg, "-")
		for j := 0; j < len(shorts); j++ {
			ch := shorts[j : j+1]
			f := lookupShortFlagOnPath(path, ch)
			if f == nil {
				return clix.UsageErrorf("unknown short flag -%s on %s", ch, commandPathName(path))
			}
			if !isBoolFlag(f) {
				if j == len(shorts)-1 && i+1 < len(args) {
					i++
				}
				break
			}
		}
	}
	return nil
}

func lookupFlagOnPath(path []*clix.Command, name string) *clix.Flag {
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

func lookupShortFlagOnPath(path []*clix.Command, short string) *clix.Flag {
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

func hasUsagePlaceholder(args []string) bool {
	for _, a := range args {
		if strings.ContainsAny(a, "<>[]|") {
			return true
		}
	}
	return false
}

func isBoolFlag(f *clix.Flag) bool {
	_, ok := f.Value.(interface{ SetBool(bool) error })
	return ok
}

func commandPathName(path []*clix.Command) string {
	names := make([]string, len(path))
	for i, c := range path {
		names[i] = c.Name
	}
	return strings.Join(names, " ")
}
