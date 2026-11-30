package repl

import (
	"bufio"
	"bytes"
	"errors"
	"io"
	"strings"
	"testing"
)

// edit feeds keys to the line editor as a terminal in raw mode would and
// returns the line it read.
func edit(t *testing.T, history *History, keys string) (string, error) {
	t.Helper()
	if history == nil {
		history = NewHistory()
	}
	var screen bytes.Buffer
	return editLine(PROMPT, history, bufio.NewReader(strings.NewReader(keys)), &screen)
}

const (
	left      = "\x1b[D"
	right     = "\x1b[C"
	up        = "\x1b[A"
	down      = "\x1b[B"
	backspace = "\x7f"
	enter     = "\r"
)

// The editor reads text, not bytes: a character outside ASCII is one
// character to insert, to step over and to erase. The review typed
// `"héllo 木"` at a terminal and the session evaluated `"hllo "` (cli-dx
// finding 7).
func TestEditorKeepsNonASCIICharacters(t *testing.T) {
	for _, tc := range []struct {
		name, keys, want string
	}{
		{"typed", "\"héllo 木\"" + enter, "\"héllo 木\""},
		{"erased from the end", "木é" + backspace + enter, "木"},
		{"erased in the middle", "a木é" + left + backspace + enter, "aé"},
		{"inserted before a wide character", "木" + left + "é" + enter, "é木"},
		{"stepped over and back", "é木" + left + left + right + "x" + enter, "éx木"},
		{"a tab is a character", "a\tb" + enter, "a\tb"},
		{"a byte that is not UTF-8 is dropped", "a\xffb" + enter, "ab"},
		{"an escape sequence it does not know", "a\x1b[Zb" + enter, "ab"},
	} {
		got, err := edit(t, nil, tc.keys)
		if err != nil || got != tc.want {
			t.Errorf("%s: %q, %v; want %q", tc.name, got, err, tc.want)
		}
	}
}

// The interrupt key ends the line with what was typed dropped, and the
// end-of-input key ends the session on an empty line only.
func TestEditorInterruptAndEndOfInput(t *testing.T) {
	if got, err := edit(t, nil, "x: i32 = (1 +\x03"); !errors.Is(err, errInterrupted) || got != "" {
		t.Errorf("the interrupt key: %q, %v; want the line dropped", got, err)
	}
	if _, err := edit(t, nil, "\x04"); err != io.EOF {
		t.Errorf("the end-of-input key on an empty line: %v, want the end of the input", err)
	}
	if got, err := edit(t, nil, "1 + \x041"+enter); err != nil || got != "1 + 1" {
		t.Errorf("the end-of-input key inside a line: %q, %v; want it ignored", got, err)
	}
	if _, err := edit(t, nil, "1 + "); err != io.EOF {
		t.Errorf("a terminal that went away: %v, want the end of the input", err)
	}
}

// The arrows walk the history, and a line that was read joins it.
func TestEditorHistory(t *testing.T) {
	history := NewHistory()
	for _, tc := range []struct{ keys, want string }{
		{"40 + 2" + enter, "40 + 2"},
		{"木" + enter, "木"},
		{up + enter, "木"},
		{up + up + enter, "40 + 2"},
		{up + up + down + "!" + enter, "40 + 2!"},
		{up + down + down + "fresh" + enter, "fresh"},
	} {
		history.Reset()
		got, err := edit(t, history, tc.keys)
		if err != nil || got != tc.want {
			t.Errorf("%q: %q, %v; want %q", tc.keys, got, err, tc.want)
		}
	}
}

// The editor moves the cursor by writing the text before it again, so it
// never counts the columns of a character: after an insertion in the middle
// the last thing written is the prompt and the text up to the cursor.
func TestEditorPlacesTheCursorByRewriting(t *testing.T) {
	var screen bytes.Buffer
	keys := bufio.NewReader(strings.NewReader("木b" + left + "é" + enter))
	if got, err := editLine(PROMPT, NewHistory(), keys, &screen); err != nil || got != "木éb" {
		t.Fatalf("%q, %v", got, err)
	}
	if want := "\r\x1b[K" + PROMPT + "木éb\r" + PROMPT + "木é\r\n"; !strings.HasSuffix(screen.String(), want) {
		t.Errorf("the screen ends %q, want %q", screen.String(), want)
	}
}
