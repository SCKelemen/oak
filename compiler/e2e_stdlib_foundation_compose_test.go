package compiler

import "testing"

// The foundation packages were each specified and tested alone: utf8
// (docs/spec/72-utf8.md), strconv (73-strconv.md), bits (74-bits.md), cmp and
// the core Ordering (84-cmp.md), atomic (89-atomic.md), and stream
// (122-stream.md). These programs import them together, so a name one package
// exports cannot capture another's, the core prelude names they share
// (Ordering, index_range_fits) have one meaning, and the flat spellings of
// import(std) stay distinct from the qualified ones.

const foundationComposeQualified = `package main

import("atomic")
import("bits")
import("bytes")
import("cmp")
import("strconv")
import("stream")
import("strings")
import("utf8")

hits: Atomic[u32]

code: (o: Ordering): u32 = o ? | .Less => u32(0) | .Equal => u32(1) | .Greater => u32(2)

parsed: (r: Result[u64, strconv.ParseError]): u64 = r ? | .Ok(n) => n | .Err(e) => u64(0)
text_parsed: (r: Result[u64, strings.TextParseError]): u64 = r ? | .Ok(n) => n | .Err(e) => u64(1)
written: (r: Result[u32, strconv.FormatError]): u32 = r ? | .Ok(end) => end | .Err(e) => u32(99)
counted: (r: Result[u32, utf8.Error]): u32 = r ? | .Ok(n) => n | .Err(e) => u32(98)
text_counted: (r: Result[u32, strings.TextError]): u32 = r ? | .Ok(n) => n | .Err(e) => u32(97)

main: (): i32 {
  a: [3]u8 = [3]u8{ 1, 2, 3 }
  b: [3]u8 = [3]u8{ 1, 2, 4 }
  text: [4]u8 = [4]u8{ 97, 195, 169, 98 }
  bad: [4]u8 = [4]u8{ 97, 237, 160, 128 }
  digits: [4]u8 = [4]u8{ 49, 50, 51, 52 }
  out: [20]u8

  // bytes.order is the Ordering cmp consumes; bytes.compare is its integer.
  order: Ordering = bytes.order(view(&a), view(&b))
  ordered: Bool = code(order) == u32(0) && cmp.is_less(order) && code(cmp.reverse(order)) == u32(2) && bytes.compare(view(&b), view(&a)) == i32(1) && cmp.sign(bytes.order(view(&b), view(&a))) == bytes.compare(view(&b), view(&a))
  compared: Bool = code(cmp.compare(u32(3), u32(3))) == u32(1) && cmp.minimum(u8(3), u8(9)) == u8(3) && cmp.clamp(i32(50), i32(0), i32(10)) == i32(10)

  // The one range predicate under its two names.
  ranges: Bool = bytes.range_fits(u32(10), u32(4), u32(6)) && !bytes.range_fits(u32(10), u32(5), u32(6)) && index_range_fits(u32(10), u32(4), u32(6)) && !index_range_fits(u32(10), u32(4294967295), u32(2))

  // strings restates utf8 and derives its decimal text from strconv.
  encoded: Bool = utf8.first_error(view(&text)) == u32(4) && strings.utf8_first_error(view(&bad)) == utf8.first_error(view(&bad)) && utf8.first_error(view(&bad)) == u32(1) && counted(utf8.count(view(&text))) == u32(3) && text_counted(strings.utf8_count(view(&text))) == u32(3)
  numbers: Bool = parsed(strconv.parse_u64(view(&digits))) == u64(1234) && text_parsed(strings.text_parse_u64(view(&digits), u32(10))) == u64(1234)
  digit_count: u32 = written(strconv.format_u64(span(&out), u32(0), u64(1234)))
  formatted: Bool = digit_count == u32(4) && out[0] == u8(49) && out[1] == u8(50) && out[2] == u8(51) && out[3] == u8(52)

  counts: Bool = bits.count_ones_u32(u32(255)) == u32(8) && bits.leading_zeros_u8(u8(1)) == u32(7)

  atomic.store_seq_cst(hits, u32(40))
  prior: u32 = atomic.fetch_or_acq_rel(hits, u32(3))
  cells: Bool = prior == u32(40) && atomic.load_acquire(hits) == u32(43)

  transfer: stream.Transfer = stream.ready(u32(5))
  progress: stream.Progress = stream.advance(stream.begin(u32(5)), transfer)
  streams: Bool = transfer.count == u32(5) && stream.complete(progress)

  !ordered ? i32(1) | !compared ? i32(2) | !ranges ? i32(3) | !encoded ? i32(4) | !numbers ? i32(5) | !formatted ? i32(6) | !counts ? i32(7) | !cells ? i32(8) | !streams ? i32(9) | i32(42)
}
`

// A program's own declarations keep the short names the packages export.
const foundationComposeLocals = `package main

import("bits")
import("bytes")
import("cmp")
import("strconv")
import("stream")
import("utf8")

uses: (): Bool {
  a: [3]u8 = [3]u8{ 1, 2, 3 }
  out: [20]u8
  end: u32 = strconv.format_u64(span(&out), u32(0), u64(1234)) ? | .Ok(n) => n | .Err(e) => u32(99)
  transfer: stream.Transfer = stream.ready(u32(5))
  bytes.compare(view(&a), view(&a)) == i32(0) && cmp.minimum(u8(3), u8(9)) == u8(3) && bits.count_ones_u32(u32(255)) == u32(8) && utf8.first_error(view(&a)) == u32(3) && end == u32(4) && transfer.count == u32(5)
}

count: (): u32 = u32(7)
valid: (): Bool = true
compare: (a: u32, b: u32): u32 = a + b
order: (): u32 = u32(3)
minimum: (a: u32, b: u32): u32 = u32(5)
read: (): u32 = u32(1)
write: (): u32 = u32(2)
format_u64: (): u32 = u32(4)
ready: (): u32 = u32(6)
reverse: (): u32 = u32(8)

main: (): i32 {
  uses() && valid() && count() + compare(u32(1), u32(2)) + order() + minimum(u32(9), u32(9)) + read() + write() + format_u64() + ready() + reverse() == u32(39) ? i32(42) | i32(1)
}
`

// The flat prelude beside the packages: each flat spelling names the same
// operation as its qualified form, and the prelude's Ordering is the one type.
const foundationComposeFlat = `package main

import(std)
import("cmp")
import("strconv")
import("utf8")

main: (): i32 {
  out: [20]u8
  a: [3]u8 = [3]u8{ 1, 2, 3 }
  flat_count: u32 = strconv_format_u64(span(&out), u32(0), u64(77)) ? | .Ok(end) => end | .Err(e) => u32(99)
  package_count: u32 = strconv.format_u64(span(&out), u32(2), u64(77)) ? | .Ok(end) => end | .Err(e) => u32(99)
  order: Ordering = bytes_order(view(&a), view(&a))
  ordered: Bool = cmp.is_equal(order) && bytes_compare(view(&a), view(&a)) == i32(0)
  encoded: Bool = utf8_pkg_first_error(view(&a)) == u32(3) && utf8.first_error(view(&a)) == u32(3) && utf8_first_error(view(&a)) == u32(3)
  ranges: Bool = bytes_range_fits(u32(3), u32(1), u32(2)) && index_range_fits(u32(3), u32(1), u32(2))
  flat_count != u32(2) ? i32(10) | package_count != u32(2) ? i32(11) | out[0] != out[2] ? i32(1) | !ordered ? i32(2) | !encoded ? i32(3) | !ranges ? i32(4) | i32(42)
}
`

func TestE2EStdlibFoundationPackagesCompose(t *testing.T) {
	for _, program := range []struct{ name, source string }{
		{"qualified", foundationComposeQualified},
		{"program names", foundationComposeLocals},
		{"flat prelude", foundationComposeFlat},
	} {
		t.Run(program.name, func(t *testing.T) {
			root := writeModule(t, map[string]string{
				"oak.mod":  "module example.com/foundation-compose\noak 0.1.0\n",
				"main.oak": program.source,
			})
			comp := New().WithPackageDir(root)
			if _, err := comp.Check().Get(); err != nil {
				t.Fatalf("check failed: %v", err)
			}
			code, abnormal := buildPackageAndRun(t, comp)
			if abnormal || code != 42 {
				t.Fatalf("compiled program exited (%d, abnormal=%v)", code, abnormal)
			}
		})
	}
}
