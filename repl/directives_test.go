package repl

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// transcript runs a REPL over the given lines, outside any module, and
// returns everything it wrote: prompts, answers and messages.
func transcript(t *testing.T, lines ...string) string {
	t.Helper()
	dir := t.TempDir()
	t.Chdir(dir)
	inPath, outPath := filepath.Join(dir, "in"), filepath.Join(dir, "out")
	if err := os.WriteFile(inPath, []byte(strings.Join(lines, "\n")+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	in, err := os.Open(inPath)
	if err != nil {
		t.Fatal(err)
	}
	defer in.Close()
	out, err := os.Create(outPath)
	if err != nil {
		t.Fatal(err)
	}
	defer out.Close()
	// One file for both streams, so that an error stands where it was
	// written among the prompts and the values.
	Run(Options{In: in, Out: out, Err: out})
	written, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatal(err)
	}
	return string(written)
}

// Directives are the REPL's own input (docs/spec/83-modules.md section 10).
// The REPL reads them with parser.NewREPL, so taking them out of the grammar
// of source files (docs/spec/10-syntax.md section 1) changes nothing a
// session can do.
func TestDirectivesDriveTheREPL(t *testing.T) {
	got := transcript(t,
		":ptrsize(32)",
		":ptrsize()",
		":intsize(32)",
		":typeof(1 + 2)",
		":strict",
		":strict",
		":obligations",
		":nonsense",
		"x: i32 = 5",
		"x + 1",
		":typeof(x)",
		":reset",
		":help",
		":exit",
		"x + 2",
	)
	for _, want := range []string{
		"> ptr/uptr size set to 32 bits\n",
		"> ptr/uptr size: 32 bits\n",
		"> int/uint size set to 32 bits\n",
		"> int\n",
		"> strict profile on: recorded assumptions reject\n",
		"> strict profile off\n",
		"> no recorded assumptions",
		"unknown REPL command: nonsense",
		"> : i32\n",
		"> 6\n",
		"> i32\n",
		"> Environment reset.\n",
		"> Oak REPL Commands:\n",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("the transcript lacks %q:\n%s", want, got)
		}
	}
	// :exit ends the session: the line after it is never read.
	if !strings.HasSuffix(got, "> Goodbye!\n") {
		t.Errorf("the session did not end at :exit:\n%s", got)
	}
}

// A directive is an input of its own. After other text on the same input it
// is not Oak source, so the session rejects the input where it used to keep
// the declaration and drop the directive unread.
func TestDirectiveAfterSourceTextIsRejected(t *testing.T) {
	got := transcript(t, "y: i32 = 1; :help", "y", ":exit")
	if !strings.Contains(got, "not a statement") || strings.Contains(got, "Oak REPL Commands:") {
		t.Errorf("want the input rejected at the colon and no help printed:\n%s", got)
	}
	if !strings.Contains(got, "undefined variable: y") {
		t.Errorf("the rejected input must declare nothing:\n%s", got)
	}
}
