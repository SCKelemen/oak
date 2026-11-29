package compiler

import (
	"errors"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The strconv package tests (docs/spec/73-strconv.md) generate Oak programs
// whose expectations come from two independent sources: Go's strconv, and a
// direct statement of the chapter's parse contract in arbitrary precision
// (strconvModel*). The two are themselves compared wherever Go's grammar
// coincides with the package's, so a mistake in the model is not silently
// the oracle.

const (
	strconvOK = iota
	strconvEmpty
	strconvInvalidDigit
	strconvOutOfRange
)

// strconvOutcome is a parse result in the encoding the generated programs
// compare: the kind, and the value's 64-bit pattern or the reported position.
type strconvOutcome struct {
	kind  int
	value uint64
}

func strconvDigit(c byte, hex bool) int {
	switch {
	case c >= '0' && c <= '9':
		return int(c - '0')
	case hex && c >= 'a' && c <= 'f':
		return int(c-'a') + 10
	case hex && c >= 'A' && c <= 'F':
		return int(c-'A') + 10
	}
	return -1
}

// strconvModelDigits is section 3 of the chapter for the digits from start:
// the first failure in input order decides, and the bound is compared in
// unbounded arithmetic.
func strconvModelDigits(s []byte, start int, max *big.Int, hex bool) (kind int, value *big.Int, pos int) {
	radix := big.NewInt(10)
	if hex {
		radix = big.NewInt(16)
	}
	value = new(big.Int)
	if start >= len(s) {
		return strconvEmpty, value, start
	}
	for i := start; i < len(s); i++ {
		d := strconvDigit(s[i], hex)
		if d < 0 {
			return strconvInvalidDigit, value, i
		}
		next := new(big.Int).Mul(value, radix)
		next.Add(next, big.NewInt(int64(d)))
		if next.Cmp(max) > 0 {
			return strconvOutOfRange, value, i
		}
		value = next
	}
	return strconvOK, value, len(s)
}

func strconvModelUnsigned(s []byte, bits int, hex bool) strconvOutcome {
	max := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bits)), big.NewInt(1))
	kind, value, pos := strconvModelDigits(s, 0, max, hex)
	switch kind {
	case strconvOK:
		return strconvOutcome{kind, value.Uint64()}
	case strconvInvalidDigit:
		return strconvOutcome{kind, uint64(pos)}
	}
	return strconvOutcome{kind, 0}
}

func strconvModelSigned(s []byte, bits int) strconvOutcome {
	max := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bits-1)), big.NewInt(1))
	start := 0
	negative := len(s) > 0 && s[0] == '-'
	if negative {
		start = 1
		max.Add(max, big.NewInt(1))
	}
	kind, value, pos := strconvModelDigits(s, start, max, false)
	switch kind {
	case strconvOK:
		if negative {
			value.Neg(value)
		}
		return strconvOutcome{kind, uint64(value.Int64())}
	case strconvInvalidDigit:
		return strconvOutcome{kind, uint64(pos)}
	}
	return strconvOutcome{kind, 0}
}

// strconvAgreesWithGo holds the model to Go's strconv on the inputs where
// the two grammars coincide: Go's signed parser also accepts a leading '+',
// which the package rejects by specification.
func strconvAgreesWithGo(t *testing.T, s []byte, bits int, signed, hex bool, got strconvOutcome) {
	t.Helper()
	var value uint64
	var err error
	switch {
	case signed:
		if len(s) > 0 && s[0] == '+' {
			if got.kind != strconvInvalidDigit || got.value != 0 {
				t.Fatalf("model accepted a leading plus in %q", s)
			}
			return
		}
		var v int64
		v, err = strconv.ParseInt(string(s), 10, bits)
		value = uint64(v)
	case hex:
		value, err = strconv.ParseUint(string(s), 16, bits)
	default:
		value, err = strconv.ParseUint(string(s), 10, bits)
	}
	switch {
	case err == nil:
		if got.kind != strconvOK || got.value != value {
			t.Fatalf("model disagrees with Go on %q (%d bits): %+v, Go %d", s, bits, got, value)
		}
	case errors.Is(err, strconv.ErrRange):
		if got.kind != strconvOutOfRange {
			t.Fatalf("model disagrees with Go's range error on %q (%d bits): %+v", s, bits, got)
		}
	default:
		if got.kind != strconvEmpty && got.kind != strconvInvalidDigit {
			t.Fatalf("model disagrees with Go's syntax error on %q (%d bits): %+v", s, bits, got)
		}
	}
}

// strconvStream is SplitMix64, so the corpora are fixed without a seed file.
type strconvStream struct{ state uint64 }

func (s *strconvStream) next() uint64 {
	s.state += 0x9e3779b97f4a7c15
	z := s.state
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb
	return z ^ (z >> 31)
}

func strconvInputs() [][]byte {
	fixed := []string{
		"", "0", "00", "007", "1", "9", "10", "99", "100", "+1", "+", "-", "--1", "-0", "-00", "-1", "- 1", " 1", "1 ",
		"1x", "x", "x1", "1_0", "0x10", "1e3", "1.0", "\x00", "1\x00", "/", ":", "@", "G", "`", "g", "a", "f", "A", "F",
		"ff", "FF", "fF", "0g", "ffg", "100", "ffff", "10000", "ffffffff", "100000000", "ffffffffffffffff",
		"10000000000000000", "0000000000000000000000ff",
		"127", "128", "129", "-127", "-128", "-129", "255", "256", "0255", "0256", "999",
		"32767", "32768", "-32768", "-32769", "65535", "65536", "99999",
		"2147483647", "2147483648", "-2147483648", "-2147483649", "4294967295", "4294967296", "9999999999",
		"9223372036854775807", "9223372036854775808", "-9223372036854775808", "-9223372036854775809",
		"18446744073709551615", "18446744073709551616", "18446744073709551620", "99999999999999999999",
		"100000000000000000000", "999999999999999999999999999999",
		"00000000000000000000000000000000000000001", "000000000000000000000018446744073709551615",
		"000000000000000000000018446744073709551616", "99999999999999999999x", "1x99999999999999999999",
		"-99999999999999999999", "-x", "-1x", "12345678901234567890", "1844674407370955161", "18446744073709551609",
	}
	var inputs [][]byte
	for _, text := range fixed {
		inputs = append(inputs, []byte(text))
	}
	stream := &strconvStream{state: 74}
	alphabet := []byte("0123456789-+ xafAF")
	for i := 0; i < 420; i++ {
		length := int(stream.next()%23) + 1
		text := make([]byte, length)
		for j := range text {
			text[j] = '0' + byte(stream.next()%10)
		}
		switch stream.next() % 6 {
		case 0:
			text[int(stream.next()%uint64(length))] = alphabet[stream.next()%uint64(len(alphabet))]
		case 1:
			text[0] = '-'
		case 2:
			for j := 0; j < length/2; j++ {
				text[j] = '0'
			}
		}
		inputs = append(inputs, text)
	}
	// Every string of at most three bytes over a small alphabet: the whole
	// shape space around the 8-bit bounds.
	small := []byte("0125-+x")
	for _, a := range small {
		inputs = append(inputs, []byte{a})
		for _, b := range small {
			inputs = append(inputs, []byte{a, b})
			for _, c := range small {
				inputs = append(inputs, []byte{a, b, c})
			}
		}
	}
	return inputs
}

// strconvValues are the bit patterns formatted at every width: the
// boundaries of each type, every power of ten and of two with its
// neighbors, and a stream of values of uniformly chosen digit count.
func strconvValues() []uint64 {
	values := []uint64{0, 1, 9, 10, 11, 99, 100, 101, 127, 128, 129, 255, 256, 999, 1000, 32767, 32768, 65535, 65536}
	power := uint64(1)
	for i := 0; i < 20; i++ {
		values = append(values, power-1, power, power+1)
		if i < 19 {
			power *= 10
		}
	}
	for shift := uint(0); shift < 64; shift++ {
		bit := uint64(1) << shift
		values = append(values, bit-1, bit, bit+1, -bit, -bit-1, -bit+1)
	}
	values = append(values, ^uint64(0), ^uint64(0)-1, 1<<63, 1<<63-1, 1<<63+1)
	stream := &strconvStream{state: 2026}
	for i := 0; i < 260; i++ {
		digits := stream.next()%20 + 1
		value := stream.next()
		if digits < 20 {
			bound := uint64(1)
			for j := uint64(0); j < digits; j++ {
				bound *= 10
			}
			value %= bound
		}
		if stream.next()%4 == 0 {
			value = -value
		}
		values = append(values, value)
	}
	return values
}

func strconvU8Table(name string, data []byte) string {
	if len(data) == 0 {
		data = []byte{0}
	}
	var b strings.Builder
	fmt.Fprintf(&b, "%s: [%d]u8 = [%d]u8{", name, len(data), len(data))
	for i, c := range data {
		if i > 0 {
			b.WriteString(", ")
		}
		if i%32 == 0 {
			b.WriteString("\n  ")
		}
		fmt.Fprintf(&b, "%d", c)
	}
	b.WriteString("\n}\n")
	return b.String()
}

func strconvTable(name, kind string, data []uint64) string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s: [%d]%s = [%d]%s{", name, len(data), kind, len(data), kind)
	for i, c := range data {
		if i > 0 {
			b.WriteString(", ")
		}
		if i%8 == 0 {
			b.WriteString("\n  ")
		}
		fmt.Fprintf(&b, "%d", c)
	}
	b.WriteString("\n}\n")
	return b.String()
}

// strconvBlob concatenates texts and returns the bytes with their starts.
func strconvBlob(texts [][]byte) ([]byte, []uint64) {
	var blob []byte
	starts := []uint64{0}
	for _, text := range texts {
		blob = append(blob, text...)
		starts = append(starts, uint64(len(blob)))
	}
	return blob, starts
}

const strconvHelpers = `package main

import("strconv")

GUARD: u8 = 170
BAD: u32 = 4294967295

fill: (dst: [*]u8): () {
  i: u32 = u32(0)
  while i < len(dst) {
    dst[i] = GUARD
    i = i + u32(1)
  }
}

// Every byte outside [from, to) still holds the guard.
clean: (dst: [*]u8, from: u32, to: u32): Bool {
  ok: Bool = true
  i: u32 = u32(0)
  while i < len(dst) {
    (i < from || i >= to) && dst[i] != GUARD ? { ok = false }
    i = i + u32(1)
  }
  ok
}

same: (dst: [*]u8, at: u32, want: []u8): Bool {
  ok: Bool = true
  i: u32 = u32(0)
  while i < len(want) {
    dst[at + i] != want[i] ? { ok = false }
    i = i + u32(1)
  }
  ok
}

written: (result: Result[u32, strconv.FormatError]): u32 = result ? | .Ok(count) => count | .Err(reason) => BAD

error_kind: (reason: strconv.ParseError): u32 = reason ? | .Empty => u32(1) | .InvalidDigit(at) => u32(2) | .OutOfRange => u32(3)
error_value: (reason: strconv.ParseError): u64 = reason ? | .Empty => u64(0) | .InvalidDigit(at) => u64(at) | .OutOfRange => u64(0)
state_kind: (state: strconv.ScanState): u32 = state ? | .Digits => u32(0) | .NoDigits => u32(1) | .OutOfRange => u32(3)
`

// strconvParser describes one parse entry point for the generated checks.
type strconvParser struct {
	name   string // parse_u8
	result string // u8
	bits   int
	signed bool
	hex    bool
	widen  string // an expression widening `got` to its 64-bit pattern
}

var strconvParsers = []strconvParser{
	{"parse_u8", "u8", 8, false, false, "u64(got)"},
	{"parse_u16", "u16", 16, false, false, "u64(got)"},
	{"parse_u32", "u32", 32, false, false, "u64(got)"},
	{"parse_u64", "u64", 64, false, false, "got"},
	{"parse_i8", "i8", 8, true, false, "u64_bits_i64(i64(got))"},
	{"parse_i16", "i16", 16, true, false, "u64_bits_i64(i64(got))"},
	{"parse_i32", "i32", 32, true, false, "u64_bits_i64(i64(got))"},
	{"parse_i64", "i64", 64, true, false, "u64_bits_i64(got)"},
	{"parse_hex_u8", "u8", 8, false, true, "u64(got)"},
	{"parse_hex_u16", "u16", 16, false, true, "u64(got)"},
	{"parse_hex_u32", "u32", 32, false, true, "u64(got)"},
	{"parse_hex_u64", "u64", 64, false, true, "got"},
}

// strconvFormatter describes one format entry point: the Oak conversion of
// a 64-bit pattern to the argument, Go's rendering of that argument, the
// matching parser and scanner, and the published maximum.
type strconvFormatter struct {
	name    string
	bits    int
	signed  bool
	convert string
	render  func(pattern uint64) string
	parser  string
	scanner string
	widen   string
	max     string
	maxLen  int
}

func strconvFormatters() []strconvFormatter {
	mask := func(bits int, pattern uint64) uint64 {
		if bits == 64 {
			return pattern
		}
		return pattern & (uint64(1)<<uint(bits) - 1)
	}
	signExtend := func(bits int, pattern uint64) int64 {
		shift := uint(64 - bits)
		return int64(pattern<<shift) >> shift
	}
	var out []strconvFormatter
	decimalMax := map[int]int{8: 3, 16: 5, 32: 10, 64: 20}
	signedMax := map[int]int{8: 4, 16: 6, 32: 11, 64: 20}
	for _, bits := range []int{8, 16, 32, 64} {
		bits := bits
		unsignedConvert := fmt.Sprintf("u%d_trunc_u64(pattern)", bits)
		unsignedWiden := "u64(got)"
		signedConvert := fmt.Sprintf("i%d_trunc_i64(i64_bits_u64(pattern))", bits)
		signedWiden := "u64_bits_i64(i64(got))"
		if bits == 64 {
			unsignedConvert, unsignedWiden = "pattern", "got"
			signedConvert, signedWiden = "i64_bits_u64(pattern)", "u64_bits_i64(got)"
		}
		out = append(out,
			strconvFormatter{fmt.Sprintf("format_u%d", bits), bits, false, unsignedConvert,
				func(p uint64) string { return strconv.FormatUint(mask(bits, p), 10) },
				fmt.Sprintf("parse_u%d", bits), fmt.Sprintf("scan_u%d", bits), unsignedWiden,
				fmt.Sprintf("MAX_DECIMAL_U%d", bits), decimalMax[bits]},
			strconvFormatter{fmt.Sprintf("format_i%d", bits), bits, true, signedConvert,
				func(p uint64) string { return strconv.FormatInt(signExtend(bits, p), 10) },
				fmt.Sprintf("parse_i%d", bits), fmt.Sprintf("scan_i%d", bits), signedWiden,
				fmt.Sprintf("MAX_DECIMAL_I%d", bits), signedMax[bits]},
			strconvFormatter{fmt.Sprintf("format_hex_u%d", bits), bits, false, unsignedConvert,
				func(p uint64) string { return strconv.FormatUint(mask(bits, p), 16) },
				fmt.Sprintf("parse_hex_u%d", bits), fmt.Sprintf("scan_hex_u%d", bits), unsignedWiden,
				fmt.Sprintf("MAX_HEX_U%d", bits), bits / 4},
			strconvFormatter{fmt.Sprintf("format_hex_upper_u%d", bits), bits, false, unsignedConvert,
				func(p uint64) string { return strings.ToUpper(strconv.FormatUint(mask(bits, p), 16)) },
				fmt.Sprintf("parse_hex_u%d", bits), fmt.Sprintf("scan_hex_u%d", bits), unsignedWiden,
				fmt.Sprintf("MAX_HEX_U%d", bits), bits / 4},
			strconvFormatter{fmt.Sprintf("format_binary_u%d", bits), bits, false, unsignedConvert,
				func(p uint64) string { return strconv.FormatUint(mask(bits, p), 2) },
				"", "", unsignedWiden, fmt.Sprintf("MAX_BINARY_U%d", bits), bits},
		)
	}
	return out
}

// strconvParseProgram checks every parser against the model over the whole
// input corpus, and every scanner against the same model at an offset inside
// a larger buffer.
func strconvParseProgram(t *testing.T) string {
	inputs := strconvInputs()
	blob, starts := strconvBlob(inputs)
	var src strings.Builder
	src.WriteString(strconvHelpers)
	src.WriteString(strconvU8Table("INPUT", blob))
	src.WriteString(strconvTable("STARTS", "u32", starts))
	for _, p := range strconvParsers {
		kinds := make([]uint64, len(inputs))
		values := make([]uint64, len(inputs))
		for i, text := range inputs {
			var want strconvOutcome
			if p.signed {
				want = strconvModelSigned(text, p.bits)
			} else {
				want = strconvModelUnsigned(text, p.bits, p.hex)
			}
			strconvAgreesWithGo(t, text, p.bits, p.signed, p.hex, want)
			kinds[i], values[i] = uint64(want.kind), want.value
		}
		upper := strings.ToUpper(p.name)
		src.WriteString(strconvTable("KIND_"+upper, "u32", kinds))
		src.WriteString(strconvTable("VALUE_"+upper, "u64", values))
		fmt.Fprintf(&src, `
kind_%[1]s: (result: Result[%[2]s, strconv.ParseError]): u32 = result ? | .Ok(got) => u32(0) | .Err(reason) => error_kind(reason)
value_%[1]s: (result: Result[%[2]s, strconv.ParseError]): u64 = result ? | .Ok(got) => %[3]s | .Err(reason) => error_value(reason)

check_%[1]s: (): () {
  input: []u8 = view(&INPUT)
  i: u32 = u32(0)
  while i < u32(%[4]d) {
    text: []u8 = input[STARTS[i]:STARTS[i + u32(1)]]
    result: Result[%[2]s, strconv.ParseError] = strconv.%[1]s(text)
    assert(kind_%[1]s(result) == KIND_%[5]s[i])
    assert(value_%[1]s(result) == VALUE_%[5]s[i])
    i = i + u32(1)
  }
}
`, p.name, p.result, p.widen, len(inputs), upper)
	}
	// A scan at an offset stops where the whole-input parse of the same
	// bytes would: the scanner's end and state determine the parse result.
	for _, p := range strconvParsers {
		scan := strings.Replace(p.name, "parse_", "scan_", 1)
		value := "found.value"
		if p.signed {
			value = "u64_bits_i64(found.value)"
		}
		record := "strconv.Scan"
		if p.signed {
			record = "strconv.ScanSigned"
		}
		upper := strings.ToUpper(p.name)
		fmt.Fprintf(&src, `
check_%[1]s: (): () {
  input: []u8 = view(&INPUT)
  i: u32 = u32(0)
  while i < u32(%[2]d) {
    start: u32 = STARTS[i]
    end: u32 = STARTS[i + u32(1)]
    found: %[3]s = strconv.%[1]s(input[0:end], start)
    kind: u32 = KIND_%[4]s[i]
    kind == u32(0) ? {
      assert(state_kind(found.state) == u32(0) && found.end == end && %[5]s == VALUE_%[4]s[i])
    }
    kind == u32(1) ? { assert(state_kind(found.state) == u32(1) && found.end == end) }
    kind == u32(2) ? {
      assert(state_kind(found.state) != u32(3) && u64(found.end - start) == VALUE_%[4]s[i])
    }
    kind == u32(3) ? { assert(state_kind(found.state) == u32(3) && found.end < end) }
    i = i + u32(1)
  }
}
`, scan, len(inputs), record, upper, value)
	}
	src.WriteString("\nmain: (): i32 {\n")
	for _, p := range strconvParsers {
		fmt.Fprintf(&src, "  check_%s()\n  check_%s()\n", p.name, strings.Replace(p.name, "parse_", "scan_", 1))
	}
	src.WriteString("  42\n}\n")
	return src.String()
}

// strconvFormatProgram checks every formatter against Go's rendering of each
// value: the exact bytes at an offset, the untouched frame, every
// destination too small by any amount, hostile offsets, the published
// maximum, and the parse and scan of what was written. The stride thins the
// value corpus for the interpreter, whose cost is the too-small sweep; the
// compiled run takes every value.
func strconvFormatProgram(stride int) string {
	var patterns []uint64
	for i, pattern := range strconvValues() {
		if i%stride == 0 {
			patterns = append(patterns, pattern)
		}
	}
	var src strings.Builder
	src.WriteString(strconvHelpers)
	src.WriteString(strconvTable("PATTERNS", "u64", patterns))
	// The whole corpus reaches every published maximum; a thinned one stays
	// within it.
	reached := "=="
	if stride != 1 {
		reached = "<="
	}
	formatters := strconvFormatters()
	for _, f := range formatters {
		texts := make([][]byte, len(patterns))
		for i, pattern := range patterns {
			texts[i] = []byte(f.render(pattern))
		}
		blob, starts := strconvBlob(texts)
		upper := strings.ToUpper(f.name)
		src.WriteString(strconvU8Table("TEXT_"+upper, blob))
		src.WriteString(strconvTable("STARTS_"+upper, "u32", starts))
		roundTrip := ""
		if f.parser != "" {
			record := "strconv.Scan"
			scanned := "found.value"
			if f.signed {
				record = "strconv.ScanSigned"
				scanned = "u64_bits_i64(found.value)"
			}
			kind := strconvArgumentType(f)
			fmt.Fprintf(&src, "widen_%s: (got: %s): u64 = %s\n", f.name, kind, f.widen)
			roundTrip = fmt.Sprintf(`
    text: []u8 = view(&data)
    parsed: Result[%[1]s, strconv.ParseError] = strconv.%[2]s(text[3:u32(3) + n])
    back: u64 = parsed ? | .Ok(got) => %[3]s | .Err(reason) => u64(0)
    good: Bool = parsed ? | .Ok(got) => true | .Err(reason) => false
    assert(good && back == widen_%[6]s(value))
    found: %[4]s = strconv.%[5]s(text, u32(3))
    assert(state_kind(found.state) == u32(0) && found.end == u32(3) + n && %[7]s == back)
`, kind, f.parser, f.widen, record, f.scanner, f.name, scanned)
		}
		fmt.Fprintf(&src, `
check_%[1]s: (): () {
  assert(strconv.%[5]s == u32(%[6]d))
  data: [72]u8
  longest: u32 = u32(0)
  i: u32 = u32(0)
  while i < u32(%[2]d) {
    pattern: u64 = PATTERNS[i]
    value: %[7]s = %[3]s
    want: []u8 = view(&TEXT_%[4]s)[STARTS_%[4]s[i]:STARTS_%[4]s[i + u32(1)]]
    n: u32 = len(want)
    n > longest ? { longest = n }
    true ? {
      whole: [*]u8 = span(&data)
      dst: [*]u8 = whole[0:n + u32(6)]
      fill(dst)
      assert(written(strconv.%[1]s(dst, u32(3), value)) == n)
      assert(same(dst, u32(3), want))
      assert(clean(dst, u32(3), u32(3) + n))
      room: u32 = u32(0)
      while room < u32(3) + n {
        fill(dst)
        assert(written(strconv.%[1]s(dst[0:room], u32(3), value)) == BAD)
        assert(written(strconv.%[1]s(dst[0:room], room + u32(1), value)) == BAD)
        assert(written(strconv.%[1]s(dst[0:room], u32(4294967295), value)) == BAD)
        assert(clean(dst, u32(0), u32(0)))
        room = room + u32(1)
      }
      fill(dst)
      assert(written(strconv.%[1]s(dst[0:u32(3) + n], u32(3), value)) == n)
      assert(same(dst, u32(3), want))
      assert(clean(dst, u32(3), u32(3) + n))
    }%[8]s
    i = i + u32(1)
  }
  assert(longest %[9]s strconv.%[5]s)
}
`, f.name, len(patterns), f.convert, upper, f.max, f.maxLen, strconvArgumentType(f), roundTrip, reached)
	}
	src.WriteString("\nmain: (): i32 {\n")
	for _, f := range formatters {
		fmt.Fprintf(&src, "  check_%s()\n", f.name)
	}
	src.WriteString("  42\n}\n")
	return src.String()
}

func strconvArgumentType(f strconvFormatter) string {
	if f.signed {
		return fmt.Sprintf("i%d", f.bits)
	}
	return fmt.Sprintf("u%d", f.bits)
}

// strconvChecksum is FNV-1a over the rendering of the values of a narrow
// type, each followed by a newline: the comparison with Go, exhaustive at
// step one.
func strconvChecksum(count, step int, render func(i int) string) uint64 {
	acc := uint64(14695981039346656037)
	for i := 0; i < count; i += step {
		for _, c := range []byte(render(i) + "\n") {
			acc = (acc ^ uint64(c)) * 1099511628211
		}
	}
	return acc
}

// strconvExhaustiveProgram formats every 8-bit value and every step-th
// 16-bit value in every radix, folds the bytes into a checksum Go computed
// from its own strconv, and parses each one back. The compiled run uses step
// one; the interpreter, whose 16-bit sweep is otherwise minutes long, takes a
// step coprime to every power of ten and of two.
func strconvExhaustiveProgram(step int) string {
	var src strings.Builder
	src.WriteString(strconvHelpers)
	src.WriteString(`
fold: (acc: u64, data: [*]u8, n: u32): u64 {
  out: u64 = acc
  i: u32 = u32(0)
  while i < n {
    out = (out ^ u64(data[i])) * u64(1099511628211)
    i = i + u32(1)
  }
  (out ^ u64(10)) * u64(1099511628211)
}
`)
	type lane struct {
		format, parse, kind string
		count               int
		value               string // the argument for index i: u32
		render              func(i int) string
	}
	lanes := []lane{
		{"format_u8", "parse_u8", "u8", 256, "u8_trunc_u32(i)", func(i int) string { return strconv.Itoa(i) }},
		{"format_i8", "parse_i8", "i8", 256, "i8_bits_u8(u8_trunc_u32(i))", func(i int) string { return strconv.Itoa(int(int8(uint8(i)))) }},
		{"format_u16", "parse_u16", "u16", 65536, "u16_trunc_u32(i)", func(i int) string { return strconv.Itoa(i) }},
		{"format_i16", "parse_i16", "i16", 65536, "i16_bits_u16(u16_trunc_u32(i))", func(i int) string { return strconv.Itoa(int(int16(uint16(i)))) }},
		{"format_hex_u8", "parse_hex_u8", "u8", 256, "u8_trunc_u32(i)", func(i int) string { return strconv.FormatUint(uint64(i), 16) }},
		{"format_hex_upper_u8", "parse_hex_u8", "u8", 256, "u8_trunc_u32(i)", func(i int) string { return strings.ToUpper(strconv.FormatUint(uint64(i), 16)) }},
		{"format_hex_u16", "parse_hex_u16", "u16", 65536, "u16_trunc_u32(i)", func(i int) string { return strconv.FormatUint(uint64(i), 16) }},
		{"format_hex_upper_u16", "parse_hex_u16", "u16", 65536, "u16_trunc_u32(i)", func(i int) string { return strings.ToUpper(strconv.FormatUint(uint64(i), 16)) }},
		{"format_binary_u8", "", "u8", 256, "u8_trunc_u32(i)", func(i int) string { return strconv.FormatUint(uint64(i), 2) }},
		{"format_binary_u16", "", "u16", 65536, "u16_trunc_u32(i)", func(i int) string { return strconv.FormatUint(uint64(i), 2) }},
	}
	for _, l := range lanes {
		by := step
		if l.count == 256 {
			by = 1
		}
		back := ""
		if l.parse != "" {
			back = fmt.Sprintf(`
    parsed: Result[%[1]s, strconv.ParseError] = strconv.%[2]s(view(&data)[0:n])
    matches: Bool = parsed ? | .Ok(got) => got == value | .Err(reason) => false
    assert(matches)`, l.kind, l.parse)
		}
		fmt.Fprintf(&src, `
all_%[1]s: (): () {
  data: [20]u8
  acc: u64 = u64(14695981039346656037)
  i: u32 = u32(0)
  while i < u32(%[2]d) {
    value: %[3]s = %[4]s
    n: u32 = u32(0)
    true ? {
      dst: [*]u8 = span(&data)
      n = written(strconv.%[1]s(dst, u32(0), value))
      assert(n != BAD)
      acc = fold(acc, dst, n)
    }%[6]s
    i = i + u32(%[7]d)
  }
  assert(acc == u64(%[5]d))
}
`, l.format, l.count, l.kind, l.value, strconvChecksum(l.count, by, l.render), back, by)
	}
	src.WriteString("\nmain: (): i32 {\n")
	for _, l := range lanes {
		fmt.Fprintf(&src, "  all_%s()\n", l.format)
	}
	src.WriteString("  42\n}\n")
	return src.String()
}

// runStrconvProgram executes a generated program through the interpreter
// and through the C backend, and holds the emitted C to the package's
// freestanding claims. The two texts come from one generator and differ only
// in corpus size.
func runStrconvProgram(t *testing.T, interpreted, compiled string) {
	t.Helper()
	module := func(program string) Compilation {
		return New().WithPackageDir(writeModule(t, map[string]string{
			"oak.mod":  "module example.com/strconv-test\noak 0.1.0\n",
			"main.oak": program,
		}))
	}
	output, err := module(compiled).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	for _, forbidden := range []string{
		"malloc(", "calloc(", "realloc(", "OAK_UNSUPPORTED",
		"oak_strings__", "oak_unicode__", "oak_bytes__", "oak_json__", "oak_encoding__",
	} {
		if strings.Contains(output, forbidden) {
			t.Fatalf("qualified strconv package emitted forbidden %q", forbidden)
		}
	}

	t.Run("interpreter", func(t *testing.T) {
		model, err := module(interpreted).Check().Get()
		if err != nil {
			t.Fatalf("check failed: %v", err)
		}
		env := object.NewEnvironment()
		env.SetArithmeticWidths(model.TypeChecker.ArithmeticType)
		if result := evaluator.Eval(model.Tree.Root, env); result != nil {
			if evalErr, isErr := result.(*object.Error); isErr {
				t.Fatalf("interpreter error evaluating strconv package: %s", evalErr.Message)
			}
		}
		call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
		result := evaluator.Eval(call, env)
		if evalErr, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error in main: %s", evalErr.Message)
		}
		integer, ok := result.(*object.Integer)
		if !ok || integer.Value != 42 {
			t.Fatalf("interpreter returned %s", result.Inspect())
		}
	})

	t.Run("c", func(t *testing.T) {
		cc, err := exec.LookPath("cc")
		if err != nil {
			t.Skip("no C compiler on PATH")
		}
		dir := t.TempDir()
		cPath := filepath.Join(dir, "program.c")
		if err := os.WriteFile(cPath, []byte(output), 0o644); err != nil {
			t.Fatal(err)
		}
		binary := filepath.Join(dir, "program")
		if out, err := exec.Command(cc, "-std=c99", "-O1", "-o", binary, cPath).CombinedOutput(); err != nil {
			t.Fatalf("cc failed: %v\n%s", err, out)
		}
		out, err := exec.Command(binary).CombinedOutput()
		var exitErr *exec.ExitError
		if !errors.As(err, &exitErr) || exitErr.ExitCode() != 42 {
			t.Fatalf("compiled strconv program: %v\n%s", err, out)
		}
	})
}

func TestE2EStdlibStrconvPackageParse(t *testing.T) {
	program := strconvParseProgram(t)
	runStrconvProgram(t, program, program)
}

func TestE2EStdlibStrconvPackageFormat(t *testing.T) {
	runStrconvProgram(t, strconvFormatProgram(8), strconvFormatProgram(1))
}

func TestE2EStdlibStrconvPackageExhaustive(t *testing.T) {
	runStrconvProgram(t, strconvExhaustiveProgram(61), strconvExhaustiveProgram(1))
}

// The flat prelude carries strconv under prefixed names only, so a program
// that imports std may declare the package's short names itself, and the
// two spellings are one implementation.
func TestE2EStdlibStrconvPackageAgreesWithFlatPrelude(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/strconv-flat\noak 0.1.0\n",
		"main.oak": `package main

import(std)
import("strconv")

FormatError: type = | Local
ParseError: type = | AlsoLocal
Scan: type = struct { local: u32 }
format_u64: (): u32 = u32(1)
parse_u64: (): u32 = u32(2)
scan_u64: (): u32 = u32(3)
finish: (): u32 = u32(4)
write_decimal: (): u32 = u32(5)
decimal_len_u64: (): u32 = u32(6)
MAX_DECIMAL_U64: u32 = 7

main: (): i32 {
  package_data: [24]u8
  flat_data: [24]u8
  package_write: Result[u32, strconv.FormatError] = strconv.format_i64(span(&package_data), u32(2), i64(-1234567890123))
  flat_write: Result[u32, StrconvFormatError] = strconv_format_i64(span(&flat_data), u32(2), i64(-1234567890123))
  package_count: u32 = package_write ? | .Ok(n) => n | .Err(e) => u32(99)
  flat_count: u32 = flat_write ? | .Ok(n) => n | .Err(e) => u32(98)
  package_read: Result[i64, strconv.ParseError] = strconv.parse_i64(view(&package_data)[2:16])
  flat_read: Result[i64, StrconvParseError] = strconv_parse_i64(view(&flat_data)[2:16])
  package_value: i64 = package_read ? | .Ok(got) => got | .Err(e) => i64(0)
  flat_value: i64 = flat_read ? | .Ok(got) => got | .Err(e) => i64(1)
  flat_scan: StrconvScan = strconv_scan_u8(view(&flat_data), u32(3))
  locals: u32 = format_u64() + parse_u64() + scan_u64() + finish() + write_decimal() + decimal_len_u64() + MAX_DECIMAL_U64
  package_count == flat_count && package_count == u32(14) && package_value == flat_value && package_value == i64(-1234567890123) && flat_scan.value == u64(123) && flat_scan.end == u32(6) && STRCONV_MAX_DECIMAL_I64 == strconv.MAX_DECIMAL_I64 && locals == u32(28) ? 42 | 1
}
`,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("flat and qualified strconv exited (%d, abnormal=%v)", code, abnormal)
	}
}
