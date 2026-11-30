package repl

import (
	"bytes"
	"strings"
	"testing"
)

// run runs a session that is not interactive over input, outside any
// module, and returns what it wrote to each stream and its exit status.
func run(t *testing.T, input string) (stdout, stderr string, status int) {
	t.Helper()
	t.Chdir(t.TempDir())
	var out, errOut bytes.Buffer
	status = Run(Options{In: strings.NewReader(input), Out: &out, Err: &errOut})
	return out.String(), errOut.String(), status
}

// answers are the answers of a session's standard output, one for each
// prompt: the text between a prompt and the next.
func answers(stdout string) []string {
	parts := strings.Split(stdout, PROMPT)
	for i := range parts {
		parts[i] = strings.TrimSuffix(parts[i], "\n")
	}
	return parts[1:]
}

// An input that does not parse is one error, and the next line is read as
// a new input (docs/spec/115-tooling.md section 1, "The session"). The
// review's session `1 +* 2` took every later line as a continuation of the
// first, `:exit` included, and never said why (cli-dx finding 7).
func TestInputThatDoesNotParseIsOneError(t *testing.T) {
	stdout, stderr, status := run(t, "1 +* 2\nundefined_thing\n7\n:exit\n8\n")
	if got, want := answers(stdout), []string{"", "", "7", "Goodbye!"}; strings.Join(got, "|") != strings.Join(want, "|") {
		t.Errorf("answers %q, want %q", got, want)
	}
	if strings.Contains(stdout, CONTINUATION_PROMPT) {
		t.Errorf("a line was read as a continuation:\n%s", stdout)
	}
	if n := strings.Count(stderr, "syntax failed:"); n != 1 || !strings.Contains(stderr, "error[OAK-P1002]: 1:4: ") {
		t.Errorf("want the syntax error once, at 1:4, got %d:\n%s", n, stderr)
	}
	if !strings.Contains(stderr, "undefined variable: undefined_thing") {
		t.Errorf("the line after the mistake was not checked on its own:\n%s", stderr)
	}
	if status != 1 {
		t.Errorf("exit status %d, want 1", status)
	}
}

// What makes an input continue on the next line is that it stops too early:
// everything wrong with it is at its end. A mistake before the end is
// final.
func TestOnlyAnInputThatStopsEarlyContinues(t *testing.T) {
	for _, tc := range []struct {
		text       string
		errors     bool
		incomplete bool
	}{
		// Complete.
		{"1 + 2", false, false},
		{"x: i32 = 1", false, false},
		{"f: (): i32 {\n  1\n}", false, false},
		{":help", false, false},
		{"", false, false},
		// Stops too early: more lines can complete it.
		{"f: (): i32 {", true, true},
		{"f: (): i32 {\n  x: i32 = 1", true, true},
		{"x := (1 +", true, true},
		{"x := 1 +", true, true},
		{"g(1,", true, true},
		{"xs := [3]u8{1, 2,", true, true},
		{"f: (): i32 =", true, true},
		{"Color: type =", true, true},
		{"s := \"abc", true, true},
		{"1 /* note", true, true},
		// A mistake no later line repairs.
		{"1 +* 2", true, false},
		{"x := )", true, false},
		{"}", true, false},
		{"x := 99999999999999999999999", true, false},
		{"u128(340282366920938463463374607431768211455)", true, false},
		{":nonsense", true, false},
		{"f: (): i32 {\n  1 +* 2", true, false},
	} {
		_, errs, incomplete := parseInput(tc.text)
		if (len(errs) != 0) != tc.errors || incomplete != tc.incomplete {
			t.Errorf("%q: %d errors, incomplete=%v; want errors=%v, incomplete=%v: %v", tc.text, len(errs), incomplete, tc.errors, tc.incomplete, syntaxErrors(errs))
		}
	}
}

// A block is entered over several lines, and an input that the end of the
// input cuts short says what it lacks.
func TestInputContinuesOverLines(t *testing.T) {
	stdout, stderr, status := run(t, "twice: (v: i32): i32 {\n  v * 2\n}\ntwice(21)\nhalf: (v: i32): i32 {\n  v / 2\n")
	if got := answers(stdout); len(got) != 3 || got[1] != "42" {
		t.Errorf("answers %q, want the function, 42 and the end of the session", got)
	}
	if strings.Count(stdout, CONTINUATION_PROMPT) != 4 {
		t.Errorf("want four continuation prompts:\n%s", stdout)
	}
	if !strings.Contains(stderr, "OAK-P1004") || strings.Count(stderr, "syntax failed:") != 1 {
		t.Errorf("the input that the end cut short was not reported once as an open block:\n%s", stderr)
	}
	if status != 1 {
		t.Errorf("exit status %d, want 1", status)
	}
}

// A long line is read once: one prompt, one answer. The review's 200 KB
// line was answered with a megabyte of prompts, one for each buffer the
// reader refused, until the pipe was closed. A line beyond the bound is one
// error, and the session reads on after it.
func TestLongLineIsReadOnce(t *testing.T) {
	text := strings.Repeat("a", 200_000)
	stdout, stderr, status := run(t, "len(\""+text+"\")\n1 + 1\n")
	if got, want := answers(stdout), []string{"200000", "2", "\nGoodbye!"}; strings.Join(got, "|") != strings.Join(want, "|") {
		t.Errorf("answers %q, want %q", got, want)
	}
	if stderr != "" || status != 0 {
		t.Errorf("exit status %d, standard error:\n%s", status, stderr)
	}

	// A line of exactly the bound is read.
	text = strings.Repeat("a", maxLineBytes-len(`len("")`))
	stdout, stderr, status = run(t, "len(\""+text+"\")\n")
	if got := answers(stdout); len(got) != 2 || got[0] != "1048569" || stderr != "" || status != 0 {
		t.Errorf("at the bound: answers %q, exit status %d, standard error:\n%s", got, status, stderr)
	}

	stdout, stderr, status = run(t, strings.Repeat("1+", maxLineBytes/2)+"1\n1 + 1\n")
	if got, want := answers(stdout), []string{"", "2", "\nGoodbye!"}; strings.Join(got, "|") != strings.Join(want, "|") {
		t.Errorf("beyond the bound: answers %q, want %q", got, want)
	}
	if want := "input line 1 is longer than 1048576 bytes\n"; stderr != want {
		t.Errorf("beyond the bound: standard error %q, want %q", stderr, want)
	}
	if status != 1 {
		t.Errorf("beyond the bound: exit status %d, want 1", status)
	}
}

// The last line of an input need not end in a line break, and a line may
// end in a carriage return and a line feed.
func TestLineTerminators(t *testing.T) {
	stdout, stderr, status := run(t, "x: i32 = 40\r\nx + 2")
	if got := answers(stdout); len(got) != 3 || got[1] != "42" {
		t.Errorf("answers %q, want the binding, 42 and the end of the session", got)
	}
	if stderr != "" || status != 0 {
		t.Errorf("exit status %d, standard error:\n%s", status, stderr)
	}
}

// A string literal keeps its bytes whatever they are: the review typed
// `"héllo 木"` and the session evaluated `"hllo "`.
func TestNonASCIITextKeepsItsBytes(t *testing.T) {
	stdout, stderr, status := run(t, "\"héllo 木\"\nlen(\"héllo 木\")\n")
	if got, want := answers(stdout), []string{"héllo 木", "10", "\nGoodbye!"}; strings.Join(got, "|") != strings.Join(want, "|") {
		t.Errorf("answers %q, want %q", got, want)
	}
	if stderr != "" || status != 0 {
		t.Errorf("exit status %d, standard error:\n%s", status, stderr)
	}
}

// Values and prompts are standard output, and every error is standard
// error: an input that does not parse, check or evaluate, and a directive
// that is misused. A session that is not interactive reads on after an
// error and exits 1.
func TestErrorsGoToStandardError(t *testing.T) {
	stdout, stderr, status := run(t, strings.Join([]string{
		"x: i32 = true",
		"1 / 0",
		":ptrsize(48)",
		":typeof(missing)",
		":nonsense",
		"40 + 2",
	}, "\n")+"\n")
	if got, want := answers(stdout), []string{"", "", "", "", "", "42", "\nGoodbye!"}; strings.Join(got, "|") != strings.Join(want, "|") {
		t.Errorf("answers %q, want %q", got, want)
	}
	for _, want := range []string{
		"typecheck failed:\n\terror[OAK-T1101]",
		"ERROR: division by zero\n",
		"Error: ptrsize must be 32 or 64, got 48\n",
		"Type errors:\n",
		"unknown REPL command: nonsense",
	} {
		if !strings.Contains(stderr, want) {
			t.Errorf("standard error lacks %q:\n%s", want, stderr)
		}
		if strings.Contains(stdout, want) {
			t.Errorf("standard output holds %q:\n%s", want, stdout)
		}
	}
	if status != 1 {
		t.Errorf("exit status %d, want 1", status)
	}

	if _, stderr, status := run(t, "40 + 2\n:exit\n"); stderr != "" || status != 0 {
		t.Errorf("a session without an error: exit status %d, standard error:\n%s", status, stderr)
	}
}
