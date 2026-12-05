package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// The byte-stream contract (docs/spec/122-stream.md): the in-memory
// realization's exact counts, the end of input arriving with partial data,
// empty requests, the progress and copy machines with every status and at
// the top of their counters, read_full and write_all through specialized
// function values, and adversarial realizations that make no progress or
// claim too much. One program, interpreted and compiled.
const streamPackageProgram = `package main

import("stream")

is: (t: stream.Transfer, count: u32, status: stream.Status): Bool = t.count == count && same(t.status, status) && t.cause == i32(0)

code: (s: stream.Status): u32 = s ? | .Ready => u32(0) | .End => u32(1) | .Blocked => u32(2) | .Canceled => u32(3) | .Failed => u32(4) | .Stalled => u32(5)
same: (a: stream.Status, b: stream.Status): Bool = code(a) == code(b)

fill: (dst: [*]u8, first: u8): () {
  i: u32 = u32(0)
  while i < len(dst) {
    dst[i] = first + u8_trunc_u32(i)
    i = i + u32(1)
  }
}

// One read and one write at a time: exact counts, the end with partial
// data, the bytes past the count untouched, and empty requests.
single: (): () {
  input: [10]u8
  fill(span(&input), u8(1))
  src: []u8 = view(&input)
  rs: [1]u32
  r: [*]u32 = span(&rs)
  out: [4]u8
  d: [*]u8 = span(&out)
  assert(is(stream.read(r, src, d), u32(4), .Ready))
  assert(r[0] == u32(4) && d[0] == u8(1) && d[3] == u8(4))
  assert(is(stream.read(r, src, subslice(d, u32(0), u32(0))), u32(0), .Ready))
  assert(r[0] == u32(4))
  assert(is(stream.read(r, src, d), u32(4), .Ready))
  assert(d[0] == u8(5) && d[3] == u8(8))
  assert(is(stream.read(r, src, d), u32(2), .End))
  assert(r[0] == u32(10) && d[0] == u8(9) && d[1] == u8(10) && d[2] == u8(7) && d[3] == u8(8))
  assert(is(stream.read(r, src, d), u32(0), .End))
  assert(is(stream.read(r, src, subslice(d, u32(0), u32(0))), u32(0), .Ready))
  assert(d[0] == u8(9) && d[3] == u8(8))
  // A request that exactly drains the view is Ready; the next is the end.
  r[0] = u32(6)
  assert(is(stream.read(r, src, d), u32(4), .Ready))
  assert(is(stream.read(r, src, d), u32(0), .End))

  store: [8]u8
  fill(span(&store), u8(200))
  ws: [1]u32
  writes(span(&ws), span(&store)[u32(1):u32(7)], src)
  assert(store[0] == u8(200) && store[7] == u8(207))
  assert(store[1] == u8(1) && store[2] == u8(2) && store[3] == u8(1) && store[6] == u8(4))
}

writes: (w: [*]u32, window: [*]u8, src: []u8): () {
  assert(is(stream.write(w, window, subslice(src, u32(0), u32(4))), u32(4), .Ready))
  assert(is(stream.write(w, window, subslice(src, u32(0), u32(0))), u32(0), .Ready))
  assert(is(stream.write(w, window, subslice(src, u32(4), u32(4))), u32(2), .End))
  assert(w[0] == u32(6))
  assert(window[0] == u8(1) && window[3] == u8(4) && window[4] == u8(5) && window[5] == u8(6))
  assert(is(stream.write(w, window, subslice(src, u32(6), u32(1))), u32(0), .End))
  assert(is(stream.write(w, window, subslice(src, u32(0), u32(0))), u32(0), .Ready))
  // A write that exactly fills the span is Ready; the next is the end.
  w[0] = u32(2)
  assert(is(stream.write(w, window, subslice(src, u32(0), u32(4))), u32(4), .Ready))
  assert(is(stream.write(w, window, subslice(src, u32(0), u32(1))), u32(0), .End))
}

positioned: (): () {
  frame: [6]u8
  assert(is(stream.write_at(span(&frame), str_bytes("oak"), u64(2)), u32(3), .Ready))
  output: [4]u8 = [1, 2, 3, 4]
  assert(is(stream.read_at(view(&frame), span(&output), u64(4)), u32(2), .End))
  assert(output[0] == u8(107) && output[1] == u8(0) && output[2] == u8(3))
  assert(is(stream.write_at(span(&frame), str_bytes("z"), u64(4294967296)), u32(0), .End))
  assert(frame[0] == u8(0) && frame[2] == u8(111))
}

// The progress machine alone: every status keeps its exact prefix, a Ready
// zero is named, a count above the request is clamped and failed, and
// neither the count nor the rest can wrap at the top of u32.
machine: (): () {
  none: stream.Progress = stream.begin(u32(0))
  assert(!stream.pending(none) && stream.complete(none) && stream.rest(none) == u32(0))
  p: stream.Progress = stream.begin(u32(10))
  assert(stream.pending(p) && stream.rest(p) == u32(10))
  p = stream.advance(p, stream.ready(u32(4)))
  assert(p.done == u32(4) && stream.pending(p) && stream.rest(p) == u32(6))
  blocked: stream.Progress = stream.advance(p, stream.blocked(u32(2)))
  assert(blocked.done == u32(6) && same(blocked.status, .Blocked) && !stream.pending(blocked) && !stream.complete(blocked))
  resumed: stream.Progress = stream.resume(blocked)
  assert(resumed.done == u32(6) && stream.pending(resumed) && stream.rest(resumed) == u32(4))
  canceled: stream.Progress = stream.advance(p, stream.canceled(u32(0)))
  assert(canceled.done == u32(4) && same(canceled.status, .Canceled) && !stream.pending(canceled))
  ended: stream.Progress = stream.advance(p, stream.ended(u32(3)))
  assert(ended.done == u32(7) && same(ended.status, .End) && stream.rest(ended) == u32(3))
  failed: stream.Progress = stream.advance(p, stream.failed(u32(1), i32(0) - i32(5)))
  assert(failed.done == u32(5) && same(failed.status, .Failed) && failed.cause == i32(0) - i32(5))
  stalled: stream.Progress = stream.advance(p, stream.ready(u32(0)))
  assert(stalled.done == u32(4) && same(stalled.status, .Stalled) && !stream.pending(stalled))
  over: stream.Progress = stream.advance(p, stream.ready(u32(7)))
  assert(over.done == u32(10) && same(over.status, .Failed) && over.cause == i32(0))
  met: stream.Progress = stream.advance(p, stream.ended(u32(6)))
  assert(stream.complete(met) && same(met.status, .End) && !stream.pending(met))
  top: stream.Progress = stream.Progress { done: u32(4294967294), goal: u32(4294967295), status: .Ready, cause: i32(0) }
  assert(stream.rest(top) == u32(1))
  wrapped: stream.Progress = stream.advance(top, stream.ready(u32(4294967295)))
  assert(wrapped.done == u32(4294967295) && same(wrapped.status, .Failed))
  exact: stream.Progress = stream.advance(top, stream.ready(u32(1)))
  assert(stream.complete(exact) && same(exact.status, .Ready) && !stream.pending(exact))
}

// read_full and write_all over the in-memory realization, through a reader
// that hands out at most three bytes a call.
full_by_threes: (r: [*]u32, src: []u8, dst: [*]u8, calls: [*]u32): stream.Progress =
  stream.read_full(fn(d: [*]u8): stream.Transfer {
    calls[0] = calls[0] + u32(1)
    n: u32 = len(d) < u32(3) ? len(d) | u32(3)
    stream.read(r, src, subslice(d, u32(0), n))
  }, dst)

all_into: (w: [*]u32, dst: [*]u8, src: []u8): stream.Progress =
  stream.write_all(fn(s: []u8): stream.Transfer = stream.write(w, dst, s), src)

helpers: (): () {
  input: [10]u8
  fill(span(&input), u8(1))
  rs: [1]u32
  calls: [1]u32
  out: [8]u8
  p: stream.Progress = full_by_threes(span(&rs), view(&input), span(&out), span(&calls))
  assert(stream.complete(p) && p.done == u32(8) && same(p.status, .Ready) && calls[0] == u32(3) && rs[0] == u32(8))
  assert(out[0] == u8(1) && out[7] == u8(8))
  // Two bytes remain: the exact shortfall, the end, and the tail untouched.
  fill(span(&out), u8(100))
  calls[0] = u32(0)
  q: stream.Progress = full_by_threes(span(&rs), view(&input), span(&out), span(&calls))
  assert(q.done == u32(2) && stream.rest(q) == u32(6) && same(q.status, .End) && !stream.complete(q) && calls[0] == u32(1))
  assert(out[0] == u8(9) && out[1] == u8(10) && out[2] == u8(102) && out[7] == u8(107))
  // An empty destination asks nothing of the source.
  calls[0] = u32(0)
  e: stream.Progress = full_by_threes(span(&rs), view(&input), span(&out)[u32(0):u32(0)], span(&calls))
  assert(stream.complete(e) && calls[0] == u32(0))

  small: [6]u8
  ws: [1]u32
  a: stream.Progress = all_into(span(&ws), span(&small), view(&input))
  assert(a.done == u32(6) && stream.rest(a) == u32(4) && same(a.status, .End) && ws[0] == u32(6))
  assert(small[0] == u8(1) && small[5] == u8(6))
  big: [16]u8
  ws[0] = u32(0)
  b: stream.Progress = all_into(span(&ws), span(&big), view(&input))
  assert(stream.complete(b) && same(b.status, .Ready) && big[9] == u8(10) && big[10] == u8(0))
}

// Adversarial realizations: zero progress, a count above the request, and
// one byte at a time. Every loop ends and says why.
never: (dst: [*]u8, calls: [*]u32): stream.Progress =
  stream.read_full(fn(d: [*]u8): stream.Transfer {
    calls[0] = calls[0] + u32(1)
    stream.ready(u32(0))
  }, dst)

never_takes: (src: []u8, calls: [*]u32): stream.Progress =
  stream.write_all(fn(s: []u8): stream.Transfer {
    calls[0] = calls[0] + u32(1)
    stream.ready(u32(0))
  }, src)

always_blocked: (dst: [*]u8, calls: [*]u32): stream.Progress =
  stream.read_full(fn(d: [*]u8): stream.Transfer {
    calls[0] = calls[0] + u32(1)
    stream.blocked(u32(0))
  }, dst)

liar: (dst: [*]u8, calls: [*]u32): stream.Progress =
  stream.read_full(fn(d: [*]u8): stream.Transfer {
    calls[0] = calls[0] + u32(1)
    stream.ready(len(d) + u32(5))
  }, dst)

trickle: (dst: [*]u8, calls: [*]u32): stream.Progress =
  stream.read_full(fn(d: [*]u8): stream.Transfer {
    calls[0] = calls[0] + u32(1)
    d[0] = u8(7)
    stream.ready(u32(1))
  }, dst)

stall_plain: (d: [*]u8): stream.Transfer = stream.ready(u32(0))

adversarial: (): () {
  out: [8]u8
  input: [8]u8
  calls: [1]u32
  a: stream.Progress = never(span(&out), span(&calls))
  assert(a.done == u32(0) && same(a.status, .Stalled) && calls[0] == u32(1))
  calls[0] = u32(0)
  b: stream.Progress = never_takes(view(&input), span(&calls))
  assert(b.done == u32(0) && same(b.status, .Stalled) && calls[0] == u32(1))
  calls[0] = u32(0)
  c: stream.Progress = always_blocked(span(&out), span(&calls))
  assert(c.done == u32(0) && same(c.status, .Blocked) && calls[0] == u32(1))
  calls[0] = u32(0)
  d: stream.Progress = liar(span(&out), span(&calls))
  assert(d.done == u32(8) && same(d.status, .Failed) && calls[0] == u32(1))
  calls[0] = u32(0)
  e: stream.Progress = trickle(span(&out), span(&calls))
  assert(stream.complete(e) && calls[0] == u32(8) && out[7] == u8(7))
  // A named function is a bare code pointer: the same contract, one
  // indirect call.
  f: stream.Progress = stream.read_full(stall_plain, span(&out))
  assert(f.done == u32(0) && same(f.status, .Stalled))
}

// A bounded copy through four bytes of scratch the consumer owns: the loop
// docs/spec/122-stream.md section 4 gives, over the in-memory realization.
copy_mem: (r: [*]u32, src: []u8, w: [*]u32, dst: [*]u8, limit: u64, held: [*]u8): stream.Copy {
  scratch: [4]u8
  c: stream.Copy = stream.copy_begin(limit)
  while stream.copy_active(c) {
    stream.copy_writes(c) ? {
      c = stream.copy_gave(c, stream.write(w, dst, view(&scratch)[c.lo:c.hi]))
    } | {
      n: u32 = stream.copy_request(c, u32(4))
      c = stream.copy_took(c, n, stream.read(r, src, span(&scratch)[u32(0):n]))
    }
  }
  i: u32 = c.lo
  while i < c.hi {
    held[i - c.lo] = scratch[i]
    i = i + u32(1)
  }
  c
}

copying: (): () {
  input: [10]u8
  fill(span(&input), u8(1))
  rs: [1]u32
  ws: [1]u32
  out: [16]u8
  held: [4]u8
  a: stream.Copy = copy_mem(span(&rs), view(&input), span(&ws), span(&out), u64(100), span(&held))
  assert(a.taken == u64(10) && a.given == u64(10) && a.lo == a.hi && same(a.source, .End) && same(a.sink, .Ready))
  assert(out[0] == u8(1) && out[9] == u8(10) && out[10] == u8(0) && ws[0] == u32(10))
  // The limit stops the copy with both sides ready and seven bytes moved.
  rs[0] = u32(0)
  ws[0] = u32(0)
  b: stream.Copy = copy_mem(span(&rs), view(&input), span(&ws), span(&out), u64(7), span(&held))
  assert(b.taken == u64(7) && b.given == u64(7) && same(b.source, .Ready) && same(b.sink, .Ready) && rs[0] == u32(7) && ws[0] == u32(7))
  zero: stream.Copy = copy_mem(span(&rs), view(&input), span(&ws), span(&out), u64(0), span(&held))
  assert(zero.taken == u64(0) && rs[0] == u32(7) && !stream.copy_active(zero))
  // A sink of five bytes: eight taken, five given, and the three bytes the
  // sink refused still held, in order.
  rs[0] = u32(0)
  ws[0] = u32(0)
  c: stream.Copy = copy_mem(span(&rs), view(&input), span(&ws), span(&out)[u32(0):u32(5)], u64(100), span(&held))
  assert(c.taken == u64(8) && c.given == u64(5) && same(c.sink, .End) && same(c.source, .Ready))
  assert(c.hi - c.lo == u32(3) && c.taken - c.given == u64(c.hi - c.lo))
  assert(held[0] == u8(6) && held[1] == u8(7) && held[2] == u8(8))

  // The copy machine alone: counts at the top of u64 stop at the limit.
  top: u64 = u64(18446744073709551615)
  near: stream.Copy = stream.Copy { limit: top, taken: top - u64(2), given: top - u64(2), lo: u32(0), hi: u32(0), source: .Ready, source_cause: i32(0), sink: .Ready, sink_cause: i32(0) }
  assert(stream.copy_reads(near) && stream.copy_request(near, u32(64)) == u32(2))
  near = stream.copy_took(near, u32(2), stream.ready(u32(2)))
  assert(near.taken == top && near.hi == u32(2) && stream.copy_writes(near))
  near = stream.copy_gave(near, stream.ready(u32(2)))
  assert(near.given == top && !stream.copy_active(near) && same(near.source, .Ready) && same(near.sink, .Ready))
  // Zero progress on either side is named; an empty scratch is a stall.
  m: stream.Copy = stream.copy_begin(u64(9))
  assert(stream.copy_request(m, u32(0)) == u32(0))
  s: stream.Copy = stream.copy_took(m, u32(0), stream.ready(u32(0)))
  assert(same(s.source, .Stalled) && !stream.copy_active(s))
  m = stream.copy_took(m, u32(4), stream.ended(u32(3)))
  assert(m.taken == u64(3) && m.hi == u32(3) && same(m.source, .End) && stream.copy_writes(m) && !stream.copy_reads(m))
  g: stream.Copy = stream.copy_gave(m, stream.ready(u32(0)))
  assert(same(g.sink, .Stalled) && g.given == u64(0) && g.hi - g.lo == u32(3) && !stream.copy_active(g))
  l: stream.Copy = stream.copy_gave(m, stream.ready(u32(9)))
  assert(same(l.sink, .Failed) && l.given == u64(3) && l.lo == l.hi)
  k: stream.Copy = stream.copy_took(stream.copy_begin(u64(9)), u32(4), stream.ready(u32(5)))
  assert(same(k.source, .Failed) && k.taken == u64(4) && k.hi == u32(4))
  f: stream.Copy = stream.copy_gave(m, stream.failed(u32(1), i32(0) - i32(32)))
  assert(same(f.sink, .Failed) && f.sink_cause == i32(0) - i32(32) && f.given == u64(1) && f.lo == u32(1) && !stream.copy_active(f))
  m = stream.copy_gave(m, stream.ready(u32(2)))
  assert(m.lo == u32(2) && stream.copy_writes(m))
  m = stream.copy_gave(m, stream.ready(u32(1)))
  assert(m.given == u64(3) && !stream.copy_active(m) && same(m.source, .End))
}

main: (): i32 {
  single()
  positioned()
  machine()
  helpers()
  adversarial()
  copying()
  42
}
`

func streamPackageModule(t *testing.T) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":  "module example.com/stream-test\noak 0.1.0\n",
		"main.oak": streamPackageProgram,
	})
}

func TestE2EStdlibStreamPackageInterpreted(t *testing.T) {
	if got := interpretModule(t, streamPackageModule(t)); got != 42 {
		t.Fatalf("main() returned %d, want 42", got)
	}
}

func TestE2EStdlibStreamPackageCompiled(t *testing.T) {
	comp := New().WithPackageDir(streamPackageModule(t))
	output, err := comp.EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The contract is freestanding: no allocation, no host shim, and no
	// other library package rides along.
	for _, forbidden := range []string{
		"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED",
		"oak_host_read", "oak_buffer__", "oak_bytes__", "oak_strings__",
	} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("qualified stream package emitted forbidden %q", forbidden)
		}
	}
	// Both endpoints use the same bounds-proven byte loop even in unoptimized C.
	kernel := "oak_stream__copy_uprefix"
	for _, entry := range []string{"oak_stream__read", "oak_stream__write"} {
		if !strings.Contains(cFunctionBody(t, output, entry), kernel+"(") {
			t.Errorf("%s does not use the checked-window copy", entry)
		}
	}
	body := cFunctionBody(t, output, kernel)
	for _, check := range []string{"oak_span_store_", "oak_view_index_", "oak_span_index_"} {
		if strings.Contains(body, check) {
			t.Errorf("byte loop contains a checked access %s", check)
		}
	}
	code, abnormal := buildPackageAndRun(t, comp)
	if abnormal || code != 42 {
		t.Fatalf("compiled stream package exited (%d, abnormal=%v)", code, abnormal)
	}
}

// A function literal that captures its realization is specialized away
// (docs/spec/60-effects-allocation.md section 11; docs/spec/75-standard-library.md
// section 4): the clone of read_full made for the call has no function
// parameter and calls the lifted literal by name. Only the unspecialized
// template, reached here by the one named-function call, keeps a pointer.
func TestStreamHelpersSpecializeTheirFunctionValues(t *testing.T) {
	output, err := New().WithPackageDir(streamPackageModule(t)).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	clones := 0
	for _, line := range strings.Split(output, "\n") {
		// A clone is a function nothing outside the unit names: its
		// definition opens with the storage class (docs/spec/90-backend.md
		// section 9a).
		line = strings.TrimPrefix(line, "OAK_PRIVATE ")
		if !strings.HasPrefix(line, "oak_stream__Progress oak_0clos_") || !strings.HasSuffix(line, "{") {
			continue
		}
		clones++
		if strings.Contains(line, "(*") {
			t.Errorf("specialized clone keeps a function pointer parameter: %s", line)
		}
	}
	// full_by_threes, all_into, never, never_takes, always_blocked, liar, trickle.
	if clones != 7 {
		t.Fatalf("found %d specialized read_full/write_all clones, want 7", clones)
	}
	// A call through a value is written with its callee in parentheses
	// (docs/spec/90-backend.md, "C identifier mangling").
	for _, call := range []string{"p, (from)(", "p, (into)("} {
		if got := strings.Count(output, call); got != 1 {
			t.Errorf("emitted C calls through %q %d times, want once (the template)", call, got)
		}
	}
}

// The substitution law (docs/spec/75-standard-library.md section 18;
// docs/spec/122-stream.md section 6): one consumer text against three
// realizations of the same two operations. The consumer reads a five-byte
// header exactly, copies the body through seven bytes of scratch to the end
// of the input, asks for four bytes past the end, makes an empty request,
// and writes a trailer; it asserts every count and status the contract
// fixes and returns a digest of the bytes it moved. The realizations may
// chunk differently — the simulated one is driven to short reads and
// writes by its tape, the native one by a pipe written in pieces — and the
// observations must not.
const streamConsumer = `package main

import("stream")
import("example.com/streamconf/edge")

fold_all: (h: u32, bytes: []u8): u32 {
  acc: u32 = h
  i: u32 = u32(0)
  while i < len(bytes) {
    acc = ((acc << u32(5)) | (acc >> u32(27))) ^ u32(bytes[i])
    i = i + u32(1)
  }
  acc
}

expect: (i: u32): u8 = u8_trunc_u32((i * u32(7) + u32(3)) & u32(255))

code: (s: stream.Status): u32 = s ? | .Ready => u32(0) | .End => u32(1) | .Blocked => u32(2) | .Canceled => u32(3) | .Failed => u32(4) | .Stalled => u32(5)

main: (): i32 {
  edge.open()
  // A five-byte header, exactly.
  head: [5]u8
  h: stream.Progress = stream.read_full(edge.read, span(&head))
  assert(stream.complete(h) && h.done == u32(5))
  assert(head[0] == expect(u32(0)) && head[4] == expect(u32(4)))
  digest: u32 = fold_all(u32(0), view(&head))
  hw: stream.Progress = stream.write_all(edge.write, view(&head))
  assert(stream.complete(hw))
  // The body, through seven bytes of scratch, to the end of the input.
  scratch: [7]u8
  c: stream.Copy = stream.copy_begin(u64(1000))
  while stream.copy_active(c) {
    stream.copy_writes(c) ? {
      before: u32 = c.lo
      c = stream.copy_gave(c, edge.write(view(&scratch)[c.lo:c.hi]))
      digest = fold_all(digest, view(&scratch)[before:c.lo])
    } | {
      n: u32 = stream.copy_request(c, u32(7))
      c = stream.copy_took(c, n, edge.read(span(&scratch)[u32(0):n]))
    }
  }
  assert(c.taken == u64(195) && c.given == u64(195) && c.lo == c.hi)
  assert(code(c.source) == u32(1) && code(c.sink) == u32(0))
  // Past the end: the exact shortfall, the end again, nothing written.
  tail: [4]u8 = [u8(9), u8(9), u8(9), u8(9)]
  t: stream.Progress = stream.read_full(edge.read, span(&tail))
  assert(t.done == u32(0) && stream.rest(t) == u32(4) && code(t.status) == u32(1))
  assert(tail[0] == u8(9) && tail[3] == u8(9))
  // An empty request observes nothing, even at the end.
  z: stream.Transfer = edge.read(span(&tail)[u32(0):u32(0)])
  assert(z.count == u32(0) && code(z.status) == u32(0))
  trailer: [3]u8 = [u8(224), u8(225), u8(226)]
  tw: stream.Progress = stream.write_all(edge.write, view(&trailer))
  assert(stream.complete(tw))
  digest = fold_all(digest, view(&trailer))
  assert(edge.sink_digest() == digest)
  i32_bits_u32(digest & u32(127))
}
`

// The in-memory edge: a view of the input and a span for the output.
const streamEdgeMem = `package edge

import("stream")

input: [200]u8
output: [256]u8
position: [1]u32
length: [1]u32

pub open: (): () {
  i: u32 = u32(0)
  while i < u32(200) {
    input[i] = u8_trunc_u32((i * u32(7) + u32(3)) & u32(255))
    i = i + u32(1)
  }
  position[0] = u32(0)
  length[0] = u32(0)
}

pub read: (dst: [*]u8): stream.Transfer = stream.read(span(&position), view(&input), dst)
pub write: (src: []u8): stream.Transfer = stream.write(span(&length), span(&output), src)

pub sink_digest: (): u32 {
  acc: u32 = u32(0)
  i: u32 = u32(0)
  while i < length[0] {
    acc = ((acc << u32(5)) | (acc >> u32(27))) ^ u32(output[i])
    i = i + u32(1)
  }
  acc
}
`

// The simulated edge: the same input as a script, short reads and writes
// drawn from a tape of the byte SEED. A byte that is 7 modulo 8 and 0
// modulo 3 makes every roll a short transfer (streamsim's pick_fault) of a
// SEED-dependent size, until the 128 bytes run out and the rest is whole.
const streamEdgeSim = `package edge

import("stream")
import("streamsim")
import(testing)

input: [200]u8
output: [256]u8
source: [1]streamsim.StreamSim
sink: [1]streamsim.StreamSim
tape: [128]u8
choices: [1]TestChoices

pub open: (): () {
  i: u32 = u32(0)
  while i < u32(200) {
    input[i] = u8_trunc_u32((i * u32(7) + u32(3)) & u32(255))
    i = i + u32(1)
  }
  i = u32(0)
  while i < u32(128) {
    tape[i] = u8(SEED)
    i = i + u32(1)
  }
  source[0] = streamsim.streamsim_new()
  sink[0] = streamsim.streamsim_new()
  choices[0] = TestChoices { offset: u32(0) }
}

pub read: (dst: [*]u8): stream.Transfer =
  streamsim.streamsim_read(span(&source), view(&input), dst, streamsim.STREAMSIM_SHORT, span(&choices), view(&tape))
pub write: (src: []u8): stream.Transfer =
  streamsim.streamsim_write(span(&sink), span(&output), src, streamsim.STREAMSIM_SHORT, span(&choices), view(&tape))

pub sink_digest: (): u32 {
  // The run is only a substitution test if the tape shortened something.
  assert(source[0].shorts + sink[0].shorts > u32(0))
  acc: u32 = u32(0)
  i: u32 = u32(0)
  while i < streamsim.streamsim_captured(span(&sink)) {
    acc = ((acc << u32(5)) | (acc >> u32(27))) ^ u32(output[i])
    i = i + u32(1)
  }
  acc
}
`

// The native edge: standard input and standard output. It cannot read its
// sink back, so it digests the bytes the host accepted and the test
// compares the process's output byte for byte.
const streamEdgeNative = `package edge

import("stream")
import("streamnative")

digest: [1]u32

pub open: (): () { digest[0] = u32(0) }

pub read: (dst: [*]u8): stream.Transfer effects { Host.Read } =
  streamnative.streamnative_read(streamnative.streamnative_stdin(), dst)

pub write: (src: []u8): stream.Transfer effects { Host.Write } {
  t: stream.Transfer = streamnative.streamnative_write(streamnative.streamnative_stdout(), src)
  i: u32 = u32(0)
  while i < t.count {
    digest[0] = ((digest[0] << u32(5)) | (digest[0] >> u32(27))) ^ u32(src[i])
    i = i + u32(1)
  }
  t
}

pub sink_digest: (): u32 = digest[0]
`

func streamConformanceModule(t *testing.T, edge string) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":       "module example.com/streamconf\noak 0.1.0\n",
		"main.oak":      streamConsumer,
		"edge/edge.oak": edge,
	})
}

// streamConformanceWant is the consumer's input, the output every
// realization must hold, and the exit code its digest folds to.
func streamConformanceWant() (input, output []byte, exit int) {
	for i := 0; i < 200; i++ {
		input = append(input, byte(i*7+3))
	}
	output = append(append([]byte{}, input...), 224, 225, 226)
	digest := uint32(0)
	for _, b := range output {
		digest = (digest<<5 | digest>>27) ^ uint32(b)
	}
	return input, output, int(digest & 127)
}

var streamSimSeeds = []string{"15", "39", "63", "111", "255"}

func TestStreamSubstitutionInterpreted(t *testing.T) {
	_, _, want := streamConformanceWant()
	if got := interpretModule(t, streamConformanceModule(t, streamEdgeMem)); got != int64(want) {
		t.Fatalf("in-memory: main() returned %d, want %d", got, want)
	}
	for _, seed := range streamSimSeeds {
		t.Run("simulated-"+seed, func(t *testing.T) {
			edge := strings.Replace(streamEdgeSim, "SEED", seed, 1)
			if got := interpretModule(t, streamConformanceModule(t, edge)); got != int64(want) {
				t.Fatalf("main() returned %d, want %d", got, want)
			}
		})
	}
}

func TestStreamSubstitutionCompiled(t *testing.T) {
	input, output, want := streamConformanceWant()
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(streamConformanceModule(t, streamEdgeMem))); abnormal || code != want {
		t.Fatalf("in-memory: exit (%d, abnormal=%v), want %d", code, abnormal, want)
	}
	// Native: the same text over standard input and output, the input
	// arriving in pieces so reads come back short.
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	source, err := New().WithPackageDir(streamConformanceModule(t, streamEdgeNative)).EmitC().Get()
	if err != nil {
		t.Fatalf("native: compilation failed: %v", err)
	}
	dir := t.TempDir()
	cPath, binPath := filepath.Join(dir, "program.c"), filepath.Join(dir, "program")
	if err := os.WriteFile(cPath, []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	if combined, err := exec.Command(cc, "-std=c99", "-O1", "-o", binPath, cPath, "-lm").CombinedOutput(); err != nil {
		t.Fatalf("cc failed: %v\n%s", err, combined)
	}
	ctx, cancel := context.WithTimeout(context.Background(), runDeadline)
	defer cancel()
	run := exec.CommandContext(ctx, binPath)
	stdin, err := run.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	var stdout strings.Builder
	run.Stdout = &stdout
	if err := run.Start(); err != nil {
		t.Fatal(err)
	}
	for _, piece := range [][]byte{input[:3], input[3:4], input[4:90], input[90:91], input[91:]} {
		if _, err := stdin.Write(piece); err != nil {
			t.Fatal(err)
		}
		time.Sleep(20 * time.Millisecond)
	}
	if err := stdin.Close(); err != nil {
		t.Fatal(err)
	}
	code := 0
	if err := run.Wait(); err != nil {
		exit, ok := err.(*exec.ExitError)
		if !ok || exit.ExitCode() < 0 {
			t.Fatalf("native: %v", err)
		}
		code = exit.ExitCode()
	}
	if code != want || stdout.String() != string(output) {
		t.Fatalf("native: exit %d with %d bytes out, want exit %d with %d bytes", code, stdout.Len(), want, len(output))
	}
}

// Faults keep the exact prefix (docs/spec/122-stream.md sections 3 and 5):
// under short transfers, injected errors and early ends, every read_full
// and write_all loop over the simulated realization stops with the count it
// really moved, an error is resumed from that count, and the bytes read and
// captured are the script's prefix with nothing lost or repeated. Sixty-four
// tapes; the totals show each fault kind fired and the capture filled.
const streamSimFaultProgram = `package main

import("stream")
import("streamsim")
import(testing)

code: (s: stream.Status): u32 = s ? | .Ready => u32(0) | .End => u32(1) | .Blocked => u32(2) | .Canceled => u32(3) | .Failed => u32(4) | .Stalled => u32(5)

fill_script: (s: [*]streamsim.StreamSim, choices: [*]TestChoices, input: []u8, tape: []u8, faults: u32, dst: [*]u8): stream.Progress =
  stream.read_full(fn(part: [*]u8): stream.Transfer = streamsim.streamsim_read(s, input, part, faults, choices, tape), dst)

drain_script: (s: [*]streamsim.StreamSim, choices: [*]TestChoices, output: [*]u8, tape: []u8, faults: u32, src: []u8): stream.Progress =
  stream.write_all(fn(part: []u8): stream.Transfer = streamsim.streamsim_write(s, output, part, faults, choices, tape), src)

scenario: (seed: u32, totals: [*]u32): () {
  script: [40]u8
  tape: [96]u8
  i: u32 = u32(0)
  while i < u32(40) {
    script[i] = u8_trunc_u32((i * u32(13) + u32(5)) & u32(255))
    i = i + u32(1)
  }
  i = u32(0)
  while i < u32(96) {
    tape[i] = u8_trunc_u32((i * u32(37) + i * i + seed * u32(101)) & u32(255))
    i = i + u32(1)
  }
  t: [1]TestChoices
  choices: [*]TestChoices = span(&t)
  choices[0] = TestChoices { offset: u32(0) }
  si: [1]streamsim.StreamSim
  so: [1]streamsim.StreamSim
  sim_in: [*]streamsim.StreamSim = span(&si)
  sim_out: [*]streamsim.StreamSim = span(&so)
  sim_in[0] = streamsim.streamsim_new()
  sim_out[0] = streamsim.streamsim_new()
  faults: u32 = streamsim.STREAMSIM_SHORT | streamsim.STREAMSIM_ERROR | streamsim.STREAMSIM_EARLY_END
  got: [40]u8
  capture: [32]u8

  // Read in goals of sixteen, resuming after each injected error.
  total: u32 = u32(0)
  ended: Bool = false
  rounds: u32 = u32(0)
  while !ended && total < u32(40) {
    assert(rounds < u32(1000))
    rounds = rounds + u32(1)
    want: u32 = u32(40) - total < u32(16) ? u32(40) - total | u32(16)
    p: stream.Progress = fill_script(sim_in, choices, view(&script), view(&tape), faults, span(&got)[total:total + want])
    assert(streamsim.streamsim_captured(sim_in) == total + p.done)
    status: u32 = code(p.status)
    assert(status == u32(0) || status == u32(1) || status == u32(4))
    status == u32(0) ? { assert(stream.complete(p)) }
    status == u32(4) ? { assert(p.cause == i32(0) - i32(5)) }
    ended = status == u32(1)
    total = total + p.done
  }
  assert(total == u32(40) || sim_in[0].early_ends == u32(1))
  i = u32(0)
  while i < u32(40) {
    assert(got[i] == (i < total ? script[i] | u8(0)))
    i = i + u32(1)
  }

  // Write what arrived into a capture of thirty-two bytes.
  sent: u32 = u32(0)
  full: Bool = false
  while !full && sent < total {
    assert(rounds < u32(1000))
    rounds = rounds + u32(1)
    q: stream.Progress = drain_script(sim_out, choices, span(&capture), view(&tape), faults, view(&got)[sent:total])
    assert(streamsim.streamsim_captured(sim_out) == sent + q.done)
    status: u32 = code(q.status)
    assert(status == u32(0) || status == u32(1) || status == u32(4))
    status == u32(0) ? { assert(stream.complete(q)) }
    status == u32(4) ? { assert(q.cause == i32(0) - i32(5)) }
    full = status == u32(1)
    sent = sent + q.done
  }
  assert(sent == (total < u32(32) ? total | u32(32)))
  assert(!full || sent == u32(32))
  i = u32(0)
  while i < sent {
    assert(capture[i] == script[i])
    i = i + u32(1)
  }
  totals[0] = totals[0] + sim_in[0].shorts + sim_out[0].shorts
  totals[1] = totals[1] + sim_in[0].errors + sim_out[0].errors
  totals[2] = totals[2] + sim_in[0].early_ends
  totals[3] = totals[3] + (full ? u32(1) | u32(0))
  totals[4] = totals[4] + (total == u32(40) ? u32(1) | u32(0))
}

main: (): i32 {
  totals: [5]u32
  seed: u32 = u32(0)
  while seed < u32(64) {
    scenario(seed, span(&totals))
    seed = seed + u32(1)
  }
  assert(totals[0] > u32(0) && totals[1] > u32(0) && totals[2] > u32(0) && totals[3] > u32(0) && totals[4] > u32(0))
  42
}
`

func streamSimFaultModule(t *testing.T) string {
	t.Helper()
	return writeModule(t, map[string]string{
		"oak.mod":  "module example.com/stream-faults\noak 0.1.0\n",
		"main.oak": streamSimFaultProgram,
	})
}

func TestStreamSimulatedFaultsKeepExactPrefix(t *testing.T) {
	if got := interpretModule(t, streamSimFaultModule(t)); got != 42 {
		t.Fatalf("main() returned %d, want 42", got)
	}
}
