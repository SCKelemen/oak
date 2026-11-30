package compiler

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"os/exec"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// The byte and token forms of the reader, compared with Go's bufio.Reader
// over the same sixteen-byte buffer. One script of operations per input is
// run by the Oak program in two ways: through the poll forms against an
// in-memory source under eight chunkings, and through the blocking forms
// against stdin split into fixed-width reads.

const (
	readerPeek = iota
	readerFull
	readerDiscard
	readerUntil
)

const readerCapacity = 16

type readerScenario struct {
	input []byte
	ops   []byte // (kind, argument) pairs
	// A source that reports the end with its last bytes lets a final
	// delimiter-free run fill the buffer and still be a token. Go, and a
	// source that reports the end afterwards, call that run too long.
	early, late []uint32
}

func readerCode(tag, size int, data []byte) uint32 {
	h := uint32(7)
	for _, b := range data {
		h = (h*31 + uint32(b)) % 65521
	}
	return uint32(tag)<<24 | uint32(size)<<16 | h
}

func (s *readerScenario) run(t *testing.T) {
	t.Helper()
	r := bufio.NewReaderSize(bytes.NewReader(s.input), readerCapacity)
	for i := 0; i < len(s.ops); i += 2 {
		kind, n := s.ops[i], int(s.ops[i+1])
		var early, late uint32
		switch kind {
		case readerPeek:
			if n > readerCapacity {
				early = readerCode(3, 0, nil)
			} else if b, err := r.Peek(n); err == nil {
				early = readerCode(1, len(b), b)
			} else if err == io.EOF {
				early = readerCode(2, len(b), b)
			} else {
				t.Fatalf("Peek(%d): %v", n, err)
			}
			late = early
		case readerFull:
			buf := make([]byte, n)
			k, err := io.ReadFull(r, buf)
			tag := 4
			if err != nil {
				tag = 5
			}
			early = readerCode(tag, k, buf[:k])
			late = early
		case readerDiscard:
			k, _ := r.Discard(n)
			early = readerCode(6, k, nil)
			late = early
		case readerUntil:
			line, err := r.ReadSlice(byte(n))
			switch {
			case err == nil:
				early = readerCode(7, len(line)-1, line[:len(line)-1])
				late = early
			case err == io.EOF && len(line) == 0:
				early = readerCode(8, 0, nil)
				late = early
			case err == io.EOF:
				early = readerCode(7, len(line), line)
				late = early
			case errors.Is(err, bufio.ErrBufferFull):
				late = readerCode(9, 0, nil)
				early = late
				if _, err := r.Peek(1); err == io.EOF {
					early = readerCode(7, len(line), line)
				}
			default:
				t.Fatalf("ReadSlice(%d): %v", n, err)
			}
		}
		s.early = append(s.early, early)
		s.late = append(s.late, late)
	}
}

func readerScenarios(t *testing.T) []readerScenario {
	t.Helper()
	rng := rand.New(rand.NewSource(20261130))
	alphabet := []byte{';', '\n', '\r', 'x', 'y', 0x00, 0xff}
	random := func(n int) []byte {
		data := make([]byte, n)
		for i := range data {
			data[i] = alphabet[rng.Intn(len(alphabet))]
			// Leave some delimiter-free runs longer than the buffer.
			if rng.Intn(4) == 0 {
				for j := 0; j < 24 && i < n; j, i = j+1, i+1 {
					data[i] = alphabet[3+rng.Intn(4)]
				}
			}
		}
		return data
	}
	sizes := []byte{0, 1, 2, 15, 16, 17, 31, 32, 33, 40}
	script := func(n int) []byte {
		var ops []byte
		for range n {
			switch kind := byte(rng.Intn(4)); kind {
			case readerUntil:
				ops = append(ops, kind, alphabet[rng.Intn(2)])
			case readerPeek:
				ops = append(ops, kind, byte(rng.Intn(readerCapacity+3)))
			default:
				if rng.Intn(3) == 0 {
					ops = append(ops, kind, sizes[rng.Intn(len(sizes))])
				} else {
					ops = append(ops, kind, byte(rng.Intn(9)))
				}
			}
		}
		return ops
	}
	edges := []byte{
		// The delimiter is the last byte of a full buffer, then a run too
		// long for the buffer, then a one-byte token.
		readerUntil, ';', readerUntil, ';', readerUntil, ';',
		readerPeek, 0, readerPeek, readerCapacity, readerPeek, readerCapacity + 1,
		readerFull, 0, readerFull, readerCapacity, readerFull, readerCapacity + 1,
		readerDiscard, 0, readerDiscard, readerCapacity, readerDiscard, readerCapacity + 1,
		readerPeek, readerCapacity, readerUntil, '\n', readerFull, 40, readerPeek, 1,
		readerDiscard, 40, readerUntil, ';', readerFull, 1, readerPeek, 0,
	}
	drained := []byte{
		readerPeek, 0, readerPeek, 1, readerFull, 0, readerFull, 3, readerDiscard, 2,
		readerUntil, ';', readerUntil, '\n', readerPeek, readerCapacity + 1,
	}
	scenarios := []readerScenario{
		{input: []byte(strings.Repeat("a", 15) + ";" + strings.Repeat("b", 16) + "c;" + string(random(120))), ops: edges},
		{ops: drained},
		// The input ends with a run of exactly the capacity.
		{input: []byte("ab;" + strings.Repeat("z", 16)), ops: []byte{readerUntil, ';', readerUntil, ';', readerUntil, ';', readerPeek, 1}},
		{input: []byte(strings.Repeat("q", 16)), ops: []byte{readerPeek, 16, readerUntil, '\n', readerFull, 1}},
	}
	for _, n := range []int{1, 16, 17, 90, 200, 300, 300} {
		scenarios = append(scenarios, readerScenario{input: random(n), ops: append(script(n/2+8), drained...)})
	}
	for i := range scenarios {
		scenarios[i].run(t)
	}
	return scenarios
}

func oakArray(name, elem string, n int, at func(int) uint32) string {
	items := make([]string, max(n, 1))
	for i := range items {
		items[i] = "0"
		if i < n {
			items[i] = fmt.Sprint(at(i))
		}
	}
	return fmt.Sprintf("%s: [%d]%s = [%s]\n", name, len(items), elem, strings.Join(items, ","))
}

// readerProgram's main reads one byte of stdin. 255 selects the poll forms
// over every scenario and chunking. Any other value selects one scenario
// for the blocking forms, whose input is the rest of stdin.
func readerProgram(scenarios []readerScenario, width int, blocking bool) string {
	var input, ops []byte
	var table, early, late []uint32
	for _, s := range scenarios {
		table = append(table, uint32(len(input)), uint32(len(s.input)), uint32(len(ops)/2), uint32(len(s.ops)/2))
		input = append(input, s.input...)
		ops = append(ops, s.ops...)
		early = append(early, s.early...)
		late = append(late, s.late...)
	}
	chunks := make([]byte, 61)
	rng := rand.New(rand.NewSource(7))
	rng.Read(chunks)
	var src strings.Builder
	src.WriteString("package main\nimport(\"bufio\")\nimport(\"stream\")\n")
	if blocking {
		src.WriteString("import(\"streamnative\")\n")
	}
	src.WriteString(oakArray("input", "u8", len(input), func(i int) uint32 { return uint32(input[i]) }))
	src.WriteString(oakArray("ops", "u8", len(ops), func(i int) uint32 { return uint32(ops[i]) }))
	src.WriteString(oakArray("chunks", "u8", len(chunks), func(i int) uint32 { return uint32(chunks[i]) }))
	src.WriteString(oakArray("table", "u32", len(table), func(i int) uint32 { return table[i] }))
	src.WriteString(oakArray("early", "u32", len(early), func(i int) uint32 { return early[i] }))
	src.WriteString(oakArray("late", "u32", len(late), func(i int) uint32 { return late[i] }))
	src.WriteString(`
digest: (data: []u8, start: u32, end: u32): u32 {
  h: u32 = 7
  i: u32 = start
  while i < end {
    h = (h * u32(31) + u32(data[i])) % u32(65521)
    i = i + u32(1)
  }
  h
}

code: (tag: u32, size: u32, h: u32): u32 = tag * u32(16777216) + size * u32(65536) + h

peek_code: (p: bufio.Peek, data: []u8): u32 =
  p ? | .Bytes(r) => code(u32(1), r.end - r.start, digest(data, r.start, r.end))
    | .Short(r) => code(u32(2), r.end - r.start, digest(data, r.start, r.end))
    | .NeedSpace(n) => code(u32(3), u32(0), u32(7))
    | .Stopped(t) => code(u32(15), u32(0), u32(0))

// Go's ReadSlice hands over the full buffer with its error. Drop it here.
line_code: (r: [*]bufio.LineReader[16], l: bufio.ReadLine): u32 {
  l ? | .Token(t) => { return code(u32(7), t.end - t.start, digest(view(&r[0].data), t.start, t.end)) }
    | .End => { return code(u32(8), u32(0), u32(7)) }
    | .NeedSpace(n) => { return bufio.discard(r, n) == u32(16) ? code(u32(9), u32(0), u32(7)) | code(u32(15), u32(1), u32(0)) }
    | .Stopped(t) => { return code(u32(15), u32(2), u32(0)) }
  u32(0)
}

// Even modes report the end with the last bytes, odd modes on the read
// after them. The width is one byte, one to five, the whole offer, or a
// byte of the tape plus one.
source: (pos: [*]u32, turn: [*]u32, mode: u32, src: []u8, data: [*]u8, at: u32): stream.Transfer {
  dst: [*]u8 = data[at:len(data)]
  pick: u32 = u32(chunks[turn[0] % len(chunks)])
  turn[0] = turn[0] + u32(1)
  shape: u32 = mode / u32(2)
  width: u32 = shape == u32(0) ? u32(1) | shape == u32(1) ? u32(1) + pick % u32(5) | shape == u32(2) ? u32(255) | u32(1) + pick
  left: u32 = len(src) - pos[0]
  offer: u32 = width < len(dst) ? width | len(dst)
  n: u32 = offer < left ? offer | left
  i: u32 = 0
  while i < n {
    dst[i] = src[pos[0] + i]
    i = i + u32(1)
  }
  pos[0] = pos[0] + n
  pos[0] == len(src) && (mode % u32(2) == u32(0) || n == u32(0)) ? stream.ended(n) | stream.ready(n)
}

fill: (r: [*]bufio.LineReader[16], pos: [*]u32, turn: [*]u32, mode: u32, src: []u8, at: u32): () {
  t: stream.Transfer = source(pos, turn, mode, src, span(&r[0].data), at)
  bufio.supply(r, t)
}

polled: (r: [*]bufio.LineReader[16], pos: [*]u32, turn: [*]u32, mode: u32, src: []u8, kind: u32, arg: u32): u32 {
  out: [64]u8
  got: u32 = 0
  kind == u32(0) ? {
    while true {
      bufio.poll_peek(r, arg) ? | .Fill(at) => { fill(r, pos, turn, mode, src, at) }
        | .Peek(p) => { return peek_code(p, view(&r[0].data)) }
    }
  }
  kind == u32(1) ? {
    while true {
      got = got + bufio.take(r, span(&out)[got:arg])
      got == arg ? { return code(u32(4), got, digest(view(&out), u32(0), got)) }
      bufio.poll_peek(r, u32(1)) ? | .Fill(at) => { fill(r, pos, turn, mode, src, at) } | .Peek(p) => {
        p ? | .Bytes(x) => {} | .Short(x) => { return code(u32(5), got, digest(view(&out), u32(0), got)) }
          | _ => { return code(u32(15), u32(3), u32(0)) }
      }
    }
  }
  kind == u32(2) ? {
    while true {
      got = got + bufio.discard(r, arg - got)
      got == arg ? { return code(u32(6), got, u32(7)) }
      bufio.poll_peek(r, u32(1)) ? | .Fill(at) => { fill(r, pos, turn, mode, src, at) } | .Peek(p) => {
        p ? | .Bytes(x) => {} | .Short(x) => { return code(u32(6), got, u32(7)) }
          | _ => { return code(u32(15), u32(4), u32(0)) }
      }
    }
  }
  while true {
    bufio.poll_until(r, u8_trunc_u32(arg)) ? | .Fill(at) => { fill(r, pos, turn, mode, src, at) }
      | .Line(l) => { return line_code(r, l) }
  }
  u32(0)
}

// Before every other operation, search for a byte the input never holds
// and feed the refill it asks for. The operation that follows must not
// inherit the prefix that search has passed.
run_polled: (which: u32, mode: u32): Bool {
  all: []u8 = view(&input)
  src: []u8 = all[table[which * u32(4)]:table[which * u32(4)] + table[which * u32(4) + u32(1)]]
  first: u32 = table[which * u32(4) + u32(2)]
  count: u32 = table[which * u32(4) + u32(3)]
  r: [1]bufio.LineReader[16]
  pos: [1]u32
  turn: [1]u32
  i: u32 = 0
  while i < count {
    i % u32(2) == u32(1) && bufio.buffered(span(&r)) < u32(16) && pos[0] < len(src) ? {
      bufio.poll_until(span(&r), u8(238)) ? | .Fill(at) => { fill(span(&r), span(&pos), span(&turn), mode, src, at) }
        | _ => { return false }
    }
    op: u32 = (first + i) * u32(2)
    got: u32 = polled(span(&r), span(&pos), span(&turn), mode, src, u32(ops[op]), u32(ops[op + u32(1)]))
    want: u32 = mode % u32(2) == u32(0) ? early[first + i] | late[first + i]
    got != want ? { return false }
    i = i + u32(1)
  }
  true
}

// A stop is reported once with its count and cause, after the bytes that
// came with it, and the retry continues the same request.
stops: (): Bool {
  r: [1]bufio.LineReader[16]
  bufio.poll_peek(span(&r), u32(4)) ? | .Fill(at) => {
    r[0].data[at] = u8(104)
    r[0].data[at + u32(1)] = u8(105)
    bufio.supply(span(&r), stream.failed(u32(2), i32(-5)))
  } | _ => { return false }
  saw_failure: Bool = bufio.poll_peek(span(&r), u32(4)) ? | .Peek(p) => {
    p ? | .Stopped(t) => { t.status ? | .Failed => t.count == u32(2) && t.cause == i32(-5) | _ => false } | _ => false
  } | _ => false
  !saw_failure ? { return false }
  bufio.poll_until(span(&r), u8(59)) ? | .Fill(at) => {
    at != u32(2) ? { return false }
    bufio.supply(span(&r), stream.blocked(u32(0)))
  } | _ => { return false }
  saw_block: Bool = bufio.poll_until(span(&r), u8(59)) ? | .Line(l) => {
    l ? | .Stopped(t) => { t.status ? | .Blocked => t.count == u32(0) | _ => false } | _ => false
  } | _ => false
  !saw_block ? { return false }
  bufio.poll_until(span(&r), u8(59)) ? | .Fill(at) => {
    r[0].data[at] = u8(59)
    bufio.supply(span(&r), stream.ended(u32(1)))
  } | _ => { return false }
  out: [4]u8
  bufio.take(span(&r), span(&out)[u32(0):u32(1)]) != u32(1) || out[0] != u8(104) ? { return false }
  l: bufio.ReadLine = bufio.next_until(span(&r), absent, u8(59))
  line_code(span(&r), l) != code(u32(7), u32(1), u32(7) * u32(31) + u32(105)) ? { return false }
  l = bufio.next_until(span(&r), absent, u8(59))
  line_code(span(&r), l) == code(u32(8), u32(0), u32(7))
}

absent: (dst: [*]u8): stream.Transfer = stream.failed(u32(0), i32(-1))

poll_all: (): i32 {
  which: u32 = 0
  while which < len(table) / u32(4) {
    mode: u32 = 0
    while mode < u32(8) {
      !run_polled(which, mode) ? { return 1 }
      mode = mode + u32(1)
    }
    which = which + u32(1)
  }
  stops() ? i32(42) | i32(2)
}
`)
	if !blocking {
		src.WriteString("\nmain: (): i32 = poll_all()\n")
		return src.String()
	}
	fmt.Fprintf(&src, `
read: (dst: [*]u8): stream.Transfer effects { Host.Read } {
  n: u32 = len(dst) < u32(%d) ? len(dst) | u32(%d)
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst[u32(0):n])
}

failing: (dst: [*]u8): stream.Transfer {
  dst[0] = u8(104)
  stream.failed(u32(1), i32(-5))
}

block_op: (r: [*]bufio.LineReader[16], kind: u32, arg: u32): u32 {
  out: [64]u8
  kind == u32(0) ? {
    p: bufio.Peek = bufio.peek(r, read, arg)
    return peek_code(p, view(&r[0].data))
  }
  kind == u32(1) ? {
    t: stream.Transfer = bufio.read_full(r, read, span(&out)[u32(0):arg])
    tag: u32 = t.status ? | .Ready => u32(4) | .End => u32(5) | _ => u32(15)
    return code(tag, t.count, digest(view(&out), u32(0), t.count))
  }
  kind == u32(2) ? {
    got: u32 = 0
    while true {
      got = got + bufio.discard(r, arg - got)
      got == arg ? { return code(u32(6), got, u32(7)) }
      p: bufio.Peek = bufio.peek(r, read, u32(1))
      p ? | .Bytes(x) => {} | .Short(x) => { return code(u32(6), got, u32(7)) }
        | _ => { return code(u32(15), u32(4), u32(0)) }
    }
  }
  l: bufio.ReadLine = bufio.next_until(r, read, u8_trunc_u32(arg))
  line_code(r, l)
}

run_blocked: (which: u32): i32 {
  first: u32 = table[which * u32(4) + u32(2)]
  count: u32 = table[which * u32(4) + u32(3)]
  r: [1]bufio.LineReader[16]
  i: u32 = 0
  while i < count {
    op: u32 = (first + i) * u32(2)
    block_op(span(&r), u32(ops[op]), u32(ops[op + u32(1)])) != late[first + i] ? { return 1 }
    i = i + u32(1)
  }
  // The byte that came with the failure is delivered, then the failure.
  again: [1]bufio.LineReader[16]
  out: [3]u8
  t: stream.Transfer = bufio.read_full(span(&again), failing, span(&out))
  t.status ? | .Failed => { t.count == u32(1) && t.cause == i32(-5) && out[0] == u8(104) ? i32(42) | i32(3) } | _ => { i32(3) }
}

main: (): i32 {
  head: [1]u8
  t: stream.Transfer = streamnative.streamnative_read(streamnative.streamnative_stdin(), span(&head))
  t.count != u32(1) ? { return 4 }
  head[0] == u8(255) ? poll_all() | run_blocked(u32(head[0]))
}
`, width, width)
	return src.String()
}

func TestE2EStdlibBufioBytes(t *testing.T) {
	scenarios := readerScenarios(t)
	run := func(t *testing.T, bin string, stdin []byte) int {
		t.Helper()
		ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
		defer cancel()
		cmd := exec.CommandContext(ctx, bin)
		cmd.Stdin = bytes.NewReader(stdin)
		err := cmd.Run()
		if ctx.Err() != nil || cmd.ProcessState == nil {
			t.Fatalf("reader program did not finish: %v", err)
		}
		return cmd.ProcessState.ExitCode()
	}
	module := func(program string) string {
		return writeModule(t, map[string]string{"oak.mod": "module example.com/reader-test\noak 0.1.0\n", "main.oak": program})
	}
	// One byte per read, short reads, and reads wider than the buffer.
	for _, width := range []int{1, 5, 4096} {
		t.Run(fmt.Sprintf("width_%d", width), func(t *testing.T) {
			comp := New().WithPackageDir(module(readerProgram(scenarios, width, true)))
			if width == 1 {
				output, err := comp.EmitC().Get()
				if err != nil {
					t.Fatal(err)
				}
				for _, alloc := range []string{"malloc(", "calloc(", "realloc("} {
					if strings.Contains(output, alloc) {
						t.Fatalf("reader emitted %s", alloc)
					}
				}
			}
			bin := buildE2EBinary(t, "reader", comp)
			if code := run(t, bin, []byte{255}); code != 42 {
				t.Fatalf("poll forms differ from Go: exit %d", code)
			}
			for i, s := range scenarios {
				if code := run(t, bin, append([]byte{byte(i)}, s.input...)); code != 42 {
					t.Fatalf("blocking forms differ from Go on scenario %d: exit %d", i, code)
				}
			}
		})
	}
	t.Run("interpreted", func(t *testing.T) {
		program := readerProgram(scenarios, 0, false)
		if got := interpretPackageMain(t, New().WithPackageDir(module(program))); got != 42 {
			t.Fatalf("interpreted poll forms returned %d", got)
		}
	})
	// Each seeded defect must compile and be caught by the comparison. The
	// last one is visible only through the blocking forms.
	for _, defect := range []struct {
		name, old, replacement string
		blocking               bool
	}{
		{"stale_cursor", "s.sought != delim ?", "false ?", false},
		{"keep_delimiter", "advance: size + u32(1)", "advance: size", false},
		{"peek_past_storage", "N - begin < n ?", "false ?", false},
		{"discard_all", "k: u32 = n < live ? n | live", "k: u32 = live", false},
		{"lose_short_count", "stopped.count = total", "stopped.count = u32(0)", true},
	} {
		t.Run(defect.name, func(t *testing.T) {
			body := stdlib.Packages["bufio"]
			if strings.Count(body, defect.old) != 1 {
				t.Fatalf("expected one mutation site for %q", defect.old)
			}
			program := readerProgram(scenarios, 5, defect.blocking)
			comp := New().WithPackageDir(writeModule(t, map[string]string{
				"oak.mod":         "module example.com/reader-mutant\noak 0.1.0\n",
				"main.oak":        strings.Replace(program, `import("bufio")`, `import("example.com/reader-mutant/bufio")`, 1),
				"bufio/bufio.oak": strings.Replace(body, defect.old, defect.replacement, 1),
			}))
			if !defect.blocking {
				if code, abnormal := buildPackageAndRun(t, comp); abnormal || code != 1 {
					t.Fatalf("expected a mismatch with Go, got exit=(%d, abnormal=%v)", code, abnormal)
				}
				return
			}
			bin, caught := buildE2EBinary(t, "mutant", comp), 0
			for i, s := range scenarios {
				switch code := run(t, bin, append([]byte{byte(i)}, s.input...)); code {
				case 1:
					caught++
				case 3, 42:
					// The script agreed with Go. Exit 3 is the fixed failure check.
				default:
					t.Fatalf("mutated reader exited %d on scenario %d", code, i)
				}
			}
			if caught == 0 {
				t.Fatal("mutated reader matched Go on every scenario")
			}
		})
	}
}
