package repl

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// `:lean <file>` writes the session's obligations to the file it names,
// and not over a file the session read (docs/spec/115-tooling.md section
// 1b; library request D71): a source of a package the session imports, the
// manifest above it. `:lean util/u.oak` after an import of the package
// replaced that source with the Lean text, and the session went on.
func TestADirectiveDoesNotWriteOverWhatTheSessionRead(t *testing.T) {
	dir := t.TempDir()
	if resolved, err := filepath.EvalSymlinks(dir); err == nil {
		dir = resolved
	}
	sources := map[string]string{
		"oak.mod":    "module example.com/over\noak 0.1.0\n",
		"util/u.oak": "package util\n\npub zero: (): i32 = 0\n",
		"notes.txt":  "no file of the session\n",
	}
	for name, text := range sources {
		file := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink("util/u.oak", filepath.Join(dir, "alias")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(dir)
	session := func(lines ...string) (status int, out, errs string) {
		var stdout, stderr bytes.Buffer
		input := "import(\"example.com/over/util\")\nutil.zero()\n" + strings.Join(lines, "\n") + "\n"
		status = Run(Options{In: strings.NewReader(input), Out: &stdout, Err: &stderr})
		return status, stdout.String(), stderr.String()
	}
	for _, c := range []struct{ directive, want string }{
		{":lean util/u.oak", "error[OAK-C0501]: :lean util/u.oak is a source file this command reads; nothing is written\n"},
		{":lean ./util/u.oak", "error[OAK-C0501]: :lean ./util/u.oak is a source file this command reads; nothing is written\n"},
		{":lean alias", "error[OAK-C0501]: :lean alias is the source file util/u.oak, which this command reads; nothing is written\n"},
		{":lean oak.mod", "error[OAK-C0501]: :lean oak.mod is a manifest this command reads; nothing is written\n"},
		{":lean check util/u.oak", "error[OAK-C0501]: :lean check util/u.oak is a source file this command reads; nothing is written\n"},
	} {
		status, out, errs := session(c.directive)
		if status != 1 || errs != c.want {
			t.Errorf("%s: status %d, standard error %q, want 1 and %q\n%s", c.directive, status, errs, c.want, out)
		}
		for name, text := range sources {
			if got, err := os.ReadFile(name); err != nil || string(got) != text {
				t.Errorf("%s: %s is not what it was (%v):\n%s", c.directive, name, err, got)
			}
		}
	}
	// A file that is none of the session's is written as before, a new one
	// and one that is there.
	for _, file := range []string{"fresh.lean", "notes.txt"} {
		status, out, errs := session(":lean " + file)
		text, err := os.ReadFile(file)
		if status != 0 || errs != "" || err != nil || !strings.HasPrefix(string(text), "import Oak.Loops\n") || !strings.Contains(out, "wrote "+file) {
			t.Errorf(":lean %s: status %d, standard error %q, read %v; the file begins %q\n%s", file, status, errs, err, firstLine(string(text)), out)
		}
	}
}

func firstLine(text string) string {
	line, _, _ := strings.Cut(text, "\n")
	return line
}
