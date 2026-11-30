package repl

import (
	"bufio"
	"fmt"
	"io"
	"os"
	"unicode/utf8"

	"golang.org/x/term"
)

// History stores command history
type History struct {
	lines []string
	index int
}

func NewHistory() *History {
	return &History{
		lines: make([]string, 0),
		index: -1,
	}
}

func (h *History) Add(line string) {
	if line == "" {
		return
	}
	// Don't add duplicate consecutive entries
	if len(h.lines) > 0 && h.lines[len(h.lines)-1] == line {
		return
	}
	h.lines = append(h.lines, line)
	h.index = len(h.lines)
}

func (h *History) Previous() string {
	if len(h.lines) == 0 {
		return ""
	}
	if h.index > 0 {
		h.index--
	}
	if h.index >= 0 && h.index < len(h.lines) {
		return h.lines[h.index]
	}
	return ""
}

func (h *History) Next() string {
	if len(h.lines) == 0 {
		return ""
	}
	if h.index < len(h.lines)-1 {
		h.index++
		return h.lines[h.index]
	}
	h.index = len(h.lines)
	return ""
}

func (h *History) Reset() {
	h.index = len(h.lines)
}

// terminalSource reads the lines of an interactive session: the terminal is
// in raw mode while a line is being edited and as it was found while the
// line is evaluated, so that the interrupt key is a key at the prompt and a
// signal during an evaluation (docs/spec/115-tooling.md section 1, "The
// session").
type terminalSource struct {
	in      *os.File
	out     io.Writer
	keys    *bufio.Reader
	history *History
	// raw is told how to put the terminal back while it is in raw mode,
	// and nil once it has been put back: a signal that ends the session
	// restores the terminal first.
	raw func(restore func())
	// cooked reads lines when the terminal refuses raw mode.
	cooked *pipeSource
}

func newTerminalSource(in *os.File, out io.Writer, history *History, raw func(restore func())) *terminalSource {
	return &terminalSource{in: in, out: out, keys: bufio.NewReaderSize(in, 256), history: history, raw: raw}
}

func (s *terminalSource) readLine(prompt string) (string, error) {
	// A new line starts after the last one of the history.
	s.history.Reset()
	fd := int(s.in.Fd())
	state, err := term.MakeRaw(fd)
	if err != nil {
		if s.cooked == nil {
			s.cooked = &pipeSource{reader: s.keys, out: s.out}
		}
		return s.cooked.readLine(prompt)
	}
	restore := func() { _ = term.Restore(fd, state) }
	s.raw(restore)
	defer func() {
		restore()
		s.raw(nil)
		// The cursor is at the start of a line whatever the editor left.
		fmt.Fprint(s.out, "\r")
	}()
	return editLine(prompt, s.history, s.keys, s.out)
}

// The keys the editor acts on. A terminal in raw mode delivers the
// interrupt and end-of-input keys as these bytes instead of acting on them.
const (
	keyInterrupt = 0x03 // Ctrl-C
	keyEnd       = 0x04 // Ctrl-D
	keyBackspace = 0x08 // Ctrl-H
	keyTab       = 0x09
	keyEscape    = 0x1b
	keyDelete    = 0x7f
)

// editLine reads one line from a terminal in raw mode: keys is what is
// typed, out is the terminal. The line is text in UTF-8, edited a character
// at a time: a letter with an accent or a CJK character is one character to
// insert, to step over and to erase, whatever its bytes. The review found
// every byte outside ASCII dropped, so `"héllo 木"` was the string `"hllo "`.
//
// The interrupt key ends the line with errInterrupted, and the end-of-input
// key on an empty line with io.EOF.
func editLine(prompt string, history *History, keys *bufio.Reader, out io.Writer) (string, error) {
	var line []rune
	cursor := 0
	// redraw writes the line again and leaves the cursor after its first
	// cursor characters. The terminal puts the cursor after what was
	// written last, so the part before the cursor is written last: nothing
	// here has to know how many columns a character takes.
	redraw := func() {
		fmt.Fprint(out, "\r\033[K", prompt, string(line))
		if cursor < len(line) {
			fmt.Fprint(out, "\r", prompt, string(line[:cursor]))
		}
	}
	replace := func(text string) {
		line = []rune(text)
		cursor = len(line)
		redraw()
	}
	fmt.Fprint(out, prompt)
	for {
		key, size, err := keys.ReadRune()
		if err != nil {
			return "", err
		}
		switch {
		case key == keyInterrupt:
			fmt.Fprint(out, "^C\r\n")
			return "", errInterrupted
		case key == keyEnd:
			if len(line) == 0 {
				return "", io.EOF
			}
		case key == '\r' || key == '\n':
			fmt.Fprint(out, "\r\n")
			text := string(line)
			history.Add(text)
			return text, nil
		case key == keyEscape:
			// An arrow key is ESC [ and a letter.
			if next, _, err := keys.ReadRune(); err != nil || next != '[' {
				continue
			}
			arrow, _, err := keys.ReadRune()
			if err != nil {
				continue
			}
			switch arrow {
			case 'A':
				if previous := history.Previous(); previous != "" {
					replace(previous)
				}
			case 'B':
				replace(history.Next())
			case 'C':
				if cursor < len(line) {
					cursor++
					redraw()
				}
			case 'D':
				if cursor > 0 {
					cursor--
					redraw()
				}
			}
		case key == keyDelete || key == keyBackspace:
			if cursor > 0 {
				line = append(line[:cursor-1], line[cursor:]...)
				cursor--
				redraw()
			}
		case key == utf8.RuneError && size == 1:
			// A byte that is not UTF-8 is no character of Oak source
			// (docs/spec/70-strings.md section 8).
		case key >= ' ' || key == keyTab:
			line = append(line, 0)
			copy(line[cursor+1:], line[cursor:])
			line[cursor] = key
			cursor++
			if cursor == len(line) {
				fmt.Fprint(out, string(key))
			} else {
				redraw()
			}
		}
	}
}
