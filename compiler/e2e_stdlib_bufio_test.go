package compiler

import (
	"bufio"
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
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
	// Put LF in every lane of a 64-byte block after at least one clear block.
	// Vary the view start, final tail length, EOF flag and every refill point.
	wide, widths, wideOutcomes := wideLineCorpus(t)
	writeBytes(&fixture, "wide", wide)
	writeBytes(&fixture, "widths", widths)
	want = append(want, wideOutcomes...)
	program := fmt.Sprintf(`package main
import("bufio")

expected: [%d]u32 = [%s]
encoded: (s: bufio.Split): u32 =
  s ? | .Token(line) => line.end * u32(256) + line.advance | .NeedMore(c) => u32(4294967294) | .End => u32(4294967295)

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
  start = u32(0)
  while start < u32(64) {
    i: u32 = 0
    while i < len(widths) {
      width: u32 = u32(widths[i])
      end: u32 = width == u32(0) ? len(wide) | start + width
      part: []u8 = wide[start:end]
      !check(part, false, expected[at]) || !check(part, true, expected[at + u32(1)]) ? { return i32(1) }
      at = at + u32(2)
      i = i + u32(1)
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
	t.Run("portable", func(t *testing.T) {
		if _, code, abnormal := buildAndRunFrom(t, "bufio_portable", comp, "-DOAK_PORTABLE_INTRINSICS"); abnormal || code != 42 {
			t.Fatalf("portable scanner exited (%d, abnormal=%v)", code, abnormal)
		}
	})
	// Run the same corpus with seeded defects. Each replacement must compile
	// and return the oracle mismatch code. A build failure or a trap fails the test.
	for _, defect := range []struct{ name, old, replacement string }{
		{"last_lane", "0x8080808080808080", "0x0080808080808080"},
		{"omit_vector", "simd.or_u8x16(c, d)", "simd.or_u8x16(c, c)"},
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

func wideLineCorpus(t *testing.T) (wide, widths []byte, want []string) {
	t.Helper()
	wide = make([]byte, 255)
	for i := range wide {
		wide[i] = 0x8a
	}
	wide[159], wide[160], wide[224] = '\r', '\n', '\n'
	widths = []byte{31, 32, 33, 95, 96, 97, 158, 159, 160, 161, 162, 192, 0}
	for start := range 64 {
		for _, width := range widths {
			end := start + int(width)
			if width == 0 {
				end = len(wide)
			}
			want = append(want, lineOutcomes(t, wide[start:end])...)
		}
	}
	return wide, widths, want
}

// Execute the extracted scanner against the same unaligned windows used by
// the compiled test. Fuel exhaustion is distinct from every valid outcome.
func TestLeanStdlibBufioFaithful(t *testing.T) {
	lake := findLake()
	if lake == "" {
		t.Skip("lake is needed to execute the extracted scanner")
	}
	root := filepath.Join("..", "spec", "lean")
	build := exec.Command(lake, "build", "Oak.Stdlib.BufioExtracted")
	build.Dir = root
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	wide, widths, want := wideLineCorpus(t)
	driver := fmt.Sprintf(`import Oak.Stdlib.BufioExtracted
open Oak.Stdlib.Bufio

def main : IO Unit := do
  let data := %s
  let widths := %s
  for start in [:64] do
    for width in widths do
      let last := if width = 0 then data.size else start + width.toNat
      let src := data.extract start last
      for eof in [false, true] do
        match split_line src eof 300 with
        | some (.Token l) => IO.println (l.end_.toNat * 256 + l.advance.toNat)
        | some (.NeedMore _) => IO.println "4294967294"
        | some .End => IO.println "4294967295"
        | none => throw (IO.userError "exhausted fuel")
`, leanU8Array(wide), leanU8Array(widths))
	file := filepath.Join(t.TempDir(), "bufio.lean")
	if err := os.WriteFile(file, []byte(driver), 0644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", "--run", file)
	run.Dir = root
	out, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("run extracted scanner: %v\n%s", err, out)
	}
	rows := strings.Fields(string(out))
	if len(rows) != len(want) {
		t.Fatalf("extracted scanner produced %d rows, want %d", len(rows), len(want))
	}
	for i, expected := range want {
		if rows[i] != expected {
			t.Fatalf("row %d: extracted scanner returned %s, want %s", i, rows[i], expected)
		}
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
		// Every window is at most 255 bytes, so eight bits encode advance.
		value := uint32(len(token)*256 + advance)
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

func TestE2EStdlibBufioReadLines(t *testing.T) {
	example := filepath.Join("..", "examples", "text", "readlines")
	binary := buildE2EBinary(t, "readlines", New().WithPackageDir(example))
	// A regular file fills the first 8 KiB request through the CR. Its LF
	// arrives after the reader compacts the second record.
	across := []byte("p\n" + strings.Repeat("x", 8189) + "\r\n\n" +
		strings.Repeat("Oak\x00\xff\r\n", 3000) + "unterminated\r")

	oracle := func(data []byte) []byte {
		t.Helper()
		var out bytes.Buffer
		scanner := bufio.NewScanner(bytes.NewReader(data))
		for scanner.Scan() {
			out.Write(scanner.Bytes())
			out.WriteByte('\n')
		}
		if err := scanner.Err(); err != nil {
			t.Fatal(err)
		}
		return out.Bytes()
	}
	run := func(t *testing.T, bin string, data []byte, wantCode int) []byte {
		t.Helper()
		path := filepath.Join(t.TempDir(), "input")
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
		f, err := os.Open(path)
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
		defer cancel()
		cmd := exec.CommandContext(ctx, bin)
		cmd.Stdin = f
		out, err := cmd.Output()
		if ctx.Err() != nil || cmd.ProcessState == nil || cmd.ProcessState.ExitCode() != wantCode {
			t.Fatalf("readlines: %v, want exit %d", err, wantCode)
		}
		return out
	}
	for _, tc := range []struct {
		name string
		data []byte
	}{
		{"empty", nil},
		{"empty_lines", []byte("\n\r\n\r")},
		{"cross_refill", across},
		{"full_with_lf", []byte(strings.Repeat("a", 8191) + "\n")},
		{"eof_with_room", bytes.Repeat([]byte{0xff}, 8191)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, want := run(t, binary, tc.data, 0), oracle(tc.data)
			if !bytes.Equal(got, want) {
				t.Fatalf("output differs from Go Scanner (got %d bytes, want %d)", len(got), len(want))
			}
		})
	}
	t.Run("limit", func(t *testing.T) {
		data := []byte("keep\n" + strings.Repeat("a", 8192))
		if got := run(t, binary, data, 2); string(got) != "keep\n" {
			t.Fatalf("unexpected output at capacity: %q", got)
		}
	})

	main, err := os.ReadFile(filepath.Join(example, "main.oak"))
	if err != nil {
		t.Fatal(err)
	}
	for _, defect := range []struct{ name, old, replacement string }{
		{"drop_refill", "next.end = s.end + t.count", "next.end = s.end"},
		{"lose_partial_line", "next.end = s.end - s.start", "next.end = u32(0)"},
	} {
		t.Run(defect.name, func(t *testing.T) {
			body := stdlib.Packages["bufio"]
			if strings.Count(body, defect.old) != 1 {
				t.Fatalf("expected one mutation site for %q", defect.old)
			}
			dir := writeModule(t, map[string]string{
				"oak.mod":         "module example.com/mutant\noak 0.1.0\n",
				"main.oak":        strings.Replace(string(main), `import("bufio")`, `import("example.com/mutant/bufio")`, 1),
				"bufio/bufio.oak": strings.Replace(body, defect.old, defect.replacement, 1),
			})
			bin := buildE2EBinary(t, "mutant", New().WithPackageDir(dir))
			if bytes.Equal(run(t, bin, across, 0), oracle(across)) {
				t.Fatal("mutated reader matched Go Scanner")
			}
		})
	}
}

// Frame each request so comparison also detects excess sink calls and differences
// in their boundaries, even when the concatenated payload is identical.
type bufferedTrace struct{ frames bytes.Buffer }

func (s *bufferedTrace) Write(p []byte) (int, error) {
	s.frames.Write([]byte{byte(len(p)), byte(len(p) >> 8)})
	return s.frames.Write(p)
}

func TestE2EStdlibBufioWriter(t *testing.T) {
	widths := []int{0, 1, 8191, 0, 1, 8192, 8193, 7, 8193, 18, 8174, 8192}
	digits := make([]string, len(widths))
	for i, n := range widths {
		digits[i] = fmt.Sprint(n)
	}
	program := fmt.Sprintf(`package main
import("bufio")
import("stream")
import("streamnative")

sink: (p: []u8): stream.Transfer effects { Host.Write } {
  hdr: [2]u8 = [u8_trunc_u32(len(p)), u8_trunc_u32(len(p) / u32(256))]
  mark: stream.Transfer = streamnative.streamnative_write(streamnative.streamnative_stdout(), view(&hdr))
  assert(mark.count == u32(2))
  streamnative.streamnative_write(streamnative.streamnative_stdout(), p)
}

stop: (p: []u8): stream.Transfer effects { Host.Write } {
  t: stream.Transfer = sink(p[u32(0):u32(1)])
  stream.blocked(t.count)
}

main: (): i32 {
  w: [1]bufio.Writer[8192]
  i: u32 = 0
  while i < u32(4096) {
    _ = bufio.write(span(&w), sink, str_bytes("x"))
    _ = bufio.write(span(&w), sink, str_bytes("\n"))
    i = i + u32(1)
  }
  _ = bufio.flush(span(&w), sink)
  data: [8193]u8
  i = u32(0)
  while i < len(data) {
    data[i] = u8_trunc_u32(i %% u32(251))
    i = i + u32(1)
  }
  widths: [%d]u32 = [%s]
  src: []u8 = view(&data)
  i = u32(0)
  while i < len(widths) {
    _ = bufio.write(span(&w), sink, src[u32(0):widths[i]])
    i = i + u32(1)
  }
  _ = bufio.flush(span(&w), sink)
  _ = bufio.write(span(&w), sink, str_bytes("tail"))
  t: stream.Transfer = bufio.flush(span(&w), stop)
  assert(t.count == u32(1))
  _ = bufio.flush(span(&w), sink)
  0
}
`, len(widths), strings.Join(digits, ","))
	var trace bufferedTrace
	w := bufio.NewWriterSize(&trace, 8192)
	for range 4096 {
		w.WriteString("x")
		w.WriteString("\n")
	}
	w.Flush()
	if trace.frames.Len() != 8194 {
		t.Fatal("expected one 8192-byte payload and its two-byte header")
	}
	data := make([]byte, 8193)
	for i := range data {
		data[i] = byte(i % 251)
	}
	for _, n := range widths {
		w.Write(data[:n])
	}
	w.Flush()
	// The explicit Oak retry accepts one byte of "tail", then its remaining suffix.
	trace.Write([]byte("t"))
	trace.Write([]byte("ail"))

	for _, tc := range []struct{ name, old, replacement string }{
		{name: "go_reference"},
		{"drop_staged_bytes", "bytes.copy_into(tail, src[u32(0):n])", "bytes.copy_into(tail, src[u32(0):u32(0)])"},
		{"drop_short_write_suffix", "n == q.end - q.start ? Range", "true ? Range"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/buffered-test\noak 0.1.0\n", "main.oak": program}
			if tc.old != "" {
				body := stdlib.Packages["bufio"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				files["main.oak"] = strings.Replace(program, `import("bufio")`, `import("example.com/buffered-test/bufio")`, 1)
				files["bufio/bufio.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
			}
			out, code, abnormal := buildAndRunFrom(t, "writer", New().WithPackageDir(writeModule(t, files)))
			if code != 0 || abnormal {
				t.Fatalf("writer exited (%d, abnormal=%v)", code, abnormal)
			}
			if (out == trace.frames.String()) != (tc.old == "") {
				t.Fatalf("unexpected trace comparison: got %d framed bytes, reference %d", len(out), trace.frames.Len())
			}
		})
	}
}

func TestE2EStdlibBufioWriterBorrow(t *testing.T) {
	dir := writeModule(t, map[string]string{
		"oak.mod": "module example.com/pending-write\noak 0.1.0\n",
		"main.oak": `package main
import("bufio")

reuse: (w: [*]bufio.Writer[8]): u32 {
  live: []u8 = bufio.pending_bytes(w)
  _ = bufio.stage(w, str_bytes("another"))
  len(live)
}

main: (): i32 {
  w: [1]bufio.Writer[8]
  _ = reuse(span(&w))
  0
}`,
	})
	_, err := New().WithPackageDir(dir).Check().Get()
	if err == nil || !strings.Contains(err.Error(), "OAK-B0107") {
		t.Fatalf("expected the pending view to suspend its writer, got %v", err)
	}
}
