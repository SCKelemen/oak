package compiler

import (
	"bufio"
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Exercise every string up to length five over LF, CR, an ordinary byte
// and an invalid UTF-8 byte. For each prefix which asks for more input,
// resuming at the split must give the same token and advance as Go.
func TestE2EStdlibBufioScanLines(t *testing.T) {
	alphabet := []byte{'\n', '\r', 'x', 0xff}
	var want []string
	for size, count := 0, 1; size <= 5; size, count = size+1, count*len(alphabet) {
		for code := 0; code < count; code++ {
			data := make([]byte, size)
			for i, digits := 0, code; i < size; i, digits = i+1, digits/len(alphabet) {
				data[i] = alphabet[digits%len(alphabet)]
			}
			want = append(want, lineOutcomes(t, data)...)
		}
	}
	// Slide windows across packed-word boundaries. 0x0b and 0x8a exercise
	// the adjacent-lane borrow and high-bit cases of the byte search.
	long := make([]byte, 96)
	for i := range long {
		long[i] = [...]byte{0x0b, 0x8a, 0xff, 0x00}[i%4]
	}
	for _, i := range []int{0, 17, 39, 93} {
		long[i] = '\n'
	}
	long[38] = '\r'
	var fixture strings.Builder
	writeBytes(&fixture, "long", long)
	for start := 0; start < 16; start++ {
		for end := start; end <= len(long); end++ {
			want = append(want, lineOutcomes(t, long[start:end])...)
		}
	}
	program := fmt.Sprintf(`package main
import("bufio")

expected: [%d]u32 = [%s]
encoded: (s: bufio.Split): u32 =
  s ? | .Token(line) => line.end * u32(128) + line.advance | .NeedMore(c) => u32(4294967294) | .End => u32(4294967295)

check: (src: []u8, eof: Bool, want: u32): Bool {
  encoded(bufio.split_line(src, eof)) != want ? { return false }
  cut: u32 = 0
  while cut <= len(src) {
    bufio.split_line(src[u32(0):cut], false) ? | .NeedMore(c) => {
      encoded(bufio.resume_line(src, c, eof)) != want ? { return false }
    } | _ => {}
    cut = cut + u32(1)
  }
  true
}

main: (): i32 {
  alphabet: [4]u8 = [10, 13, 120, 255]
  store: [5]u8
  at: u32 = 0
  size: u32 = 0
  count: u32 = 1
  while size <= u32(5) {
    code: u32 = 0
    while code < count {
      digits: u32 = code
      i: u32 = 0
      while i < size {
        store[i] = alphabet[digits %% u32(4)]
        digits = digits / u32(4)
        i = i + u32(1)
      }
      all: []u8 = view(&store)
      src: []u8 = all[u32(0):size]
      !check(src, false, expected[at]) || !check(src, true, expected[at + u32(1)]) ? { return i32(1) }
      at = at + u32(2)
      code = code + u32(1)
    }
    size = size + u32(1)
    count = count * u32(4)
  }
  %s
  start: u32 = 0
  while start < u32(16) {
    end: u32 = start
    while end <= len(long) {
      part: []u8 = long[start:end]
      !check(part, false, expected[at]) || !check(part, true, expected[at + u32(1)]) ? { return i32(1) }
      at = at + u32(2)
      end = end + u32(1)
    }
    start = start + u32(1)
  }
  42
}
`, len(want), strings.Join(want, ","), fixture.String())
	dir := writeModule(t, map[string]string{
		"oak.mod": "module example.com/bufio-test\noak 0.1.0\n", "main.oak": program,
	})
	comp := New().WithPackageDir(dir)
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, alloc := range []string{"malloc(", "calloc(", "realloc("} {
		if strings.Contains(output, alloc) {
			t.Fatalf("freestanding scanner emitted %s", alloc)
		}
	}
	if code, abnormal := buildPackageAndRun(t, comp); abnormal || code != 42 {
		t.Fatalf("compiled scanner exited (%d, abnormal=%v)", code, abnormal)
	}
	// Run the same corpus with seeded defects. Each replacement must compile
	// and return the oracle mismatch code. A build failure or a trap fails the test.
	for _, defect := range []struct{ name, old, replacement string }{
		{"last_lane", "0x8080808080808080", "0x0080808080808080"},
		{"strip_cr", "== u8(13)", "== u8(12)"},
		{"premature_eof", "!at_eof ?", "false ?"},
	} {
		t.Run(defect.name, func(t *testing.T) {
			body := stdlib.Packages["bufio"]
			if strings.Count(body, defect.old) != 1 {
				t.Fatalf("expected one mutation site for %q", defect.old)
			}
			dir := writeModule(t, map[string]string{
				"oak.mod":         "module example.com/line-mutant\noak 0.1.0\n",
				"main.oak":        strings.Replace(program, `import("bufio")`, `import("example.com/line-mutant/bufio")`, 1),
				"bufio/bufio.oak": strings.Replace(body, defect.old, defect.replacement, 1),
			})
			if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(dir)); abnormal || code != 1 {
				t.Fatalf("expected an oracle mismatch, got exit=(%d, abnormal=%v)", code, abnormal)
			}
		})
	}
}

func lineOutcomes(t *testing.T, data []byte) []string {
	t.Helper()
	var want []string
	for _, eof := range []bool{false, true} {
		advance, token, err := bufio.ScanLines(data, eof)
		if err != nil {
			t.Fatal(err)
		}
		// Every window is at most 96 bytes, so seven bits encode advance.
		value := uint32(len(token)*128 + advance)
		if token == nil {
			value = ^uint32(0) - 1 // NeedMore
			if eof {
				value = ^uint32(0) // End
			}
		}
		want = append(want, fmt.Sprint(value))
	}
	return want
}
