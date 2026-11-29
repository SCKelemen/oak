package compiler

import (
	"bytes"
	"crypto/hmac"
	"crypto/md5"
	"crypto/sha1"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// The uuid package against two oracles. The RFC 9562 test vectors
// (Appendix A.1 to A.6 and Appendix B.1, B.2) are compared with the RFC's
// own text. Everything else is differential: one compiled Oak program
// prints a line per call, and a Go implementation written here from the RFC
// (encoding/binary field packing, math/big bit fields for the monotonic
// layout, encoding/hex for text, crypto/md5 and crypto/sha1 for names,
// crypto/hmac for the generator) predicts every line, including the bytes a
// call must leave untouched. Both sides draw their inputs from the same
// xoshiro256** stream. MD5 and SHA-1 appear only as the oracle for versions
// 3 and 5, which RFC 9562 defines over them.

// uuidDiffPrelude: output helpers. `show` prints "+<count>" or "!<code>",
// then the whole buffer in hex, so a store past the reported length or
// after a refusal is visible.
const uuidDiffPrelude = `
putchar: (ch: c.Int): c.Int = c.extern("putchar")

put: (ch: u32): () { _ = putchar(c.Int(i32_bits_u32(ch))) }

digit: (v: u32): u32 = v < u32(10) ? v + u32(48) | v + u32(87)

emit_hex: (src: []u8): () {
  i: u32 = u32(0)
  while i < len(src) {
    put(digit(u32(src[i] >> u8(4))))
    put(digit(u32(src[i] & u8(15))))
    i = i + u32(1)
  }
}

emit_text: (src: []u8): () {
  i: u32 = u32(0)
  while i < len(src) {
    put(u32(src[i]))
    i = i + u32(1)
  }
  put(u32(10))
}

emit_u64: (v: u64): () {
  i: u32 = u32(0)
  while i < u32(16) {
    put(digit(u32_trunc_u64((v >> u64(u32(60) - u32(4) * i)) & u64(15))))
    i = i + u32(1)
  }
}

head: (r: Result[u32, uuid.UuidError]): () {
  r ? | .Ok(n) => { put(u32(43))
    emit_u64(u64(n)) } | .Err(e) => { put(u32(33))
    emit_u64(u64(uuid.uuid_error_code(e))) }
}

show: (r: Result[u32, uuid.UuidError], buf: []u8): () {
  head(r)
  put(u32(32))
  emit_hex(buf)
  put(u32(10))
}

opt32: (o: Option[u32]): u64 = o ? | .Some(v) => u64(v) | .None => u64(18446744073709551615)
opt64: (o: Option[u64]): u64 = o ? | .Some(v) => v | .None => u64(18446744073709551615)

// describe prints every accessor's reading of one value.
describe: (v: []u8): () {
  emit_u64(opt32(uuid.uuid_version(v)))
  put(u32(32))
  emit_u64(opt32(uuid.uuid_variant(v)))
  put(u32(32))
  emit_u64(opt64(uuid.uuid_v7_millis(v)))
  put(u32(32))
  emit_u64(opt64(uuid.uuid_gregorian_ticks(v)))
  put(u32(32))
  put(uuid.uuid_is_nil(v) ? u32(49) | u32(48))
  put(uuid.uuid_is_max(v) ? u32(49) | u32(48))
  put(u32(10))
}

fill: (dst: [*]u8, value: u8): () {
  i: u32 = u32(0)
  while i < len(dst) {
    dst[i] = value
    i = i + u32(1)
  }
}

copy: (dst: [*]u8, src: []u8): () {
  i: u32 = u32(0)
  while i < len(src) {
    dst[i] = src[i]
    i = i + u32(1)
  }
}
`

// runUuidProgram builds a package main that imports uuid and `imports`
// (an unused import is an error), runs it, and returns what it printed.
func runUuidProgram(t *testing.T, name string, imports []string, body string, ccFlags ...string) string {
	t.Helper()
	header := "package main\nimport(\"uuid\")\n"
	for _, path := range imports {
		header += "import(\"" + path + "\")\n"
	}
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": header + uuidDiffPrelude + body,
	})
	stdout, code, abnormal := buildAndRunFrom(t, name, New().WithPackageDir(root), ccFlags...)
	if abnormal || code != 0 {
		t.Fatalf("exit=(%d,%v)\n%s", code, abnormal, stdout)
	}
	return stdout
}

func compareLines(t *testing.T, got, want string) {
	t.Helper()
	g, w := strings.Split(got, "\n"), strings.Split(want, "\n")
	for i := 0; i < len(g) || i < len(w); i++ {
		var a, b string
		if i < len(g) {
			a = g[i]
		}
		if i < len(w) {
			b = w[i]
		}
		if a != b {
			t.Fatalf("line %d of %d (reference has %d):\n  Oak: %s\n  ref: %s", i+1, len(g), len(w), a, b)
		}
	}
}

// ---- RFC 9562 test vectors -------------------------------------------------

func TestE2EStdlibUuidRFCVectors(t *testing.T) {
	// Appendix A.1 and A.5 share one timestamp, clock sequence and node.
	const ticks = 0x1EC9414C232AB00
	node, _ := hex.DecodeString("9f6bdeced846")
	// A.3: random_a, random_b, random_c with the six fixed bits set wrong.
	v4Random, _ := hex.DecodeString("919108f752d1f3205bacf847db4148a8")
	// A.6: rand_a 0xCC3 and the 62 bits of rand_b behind wrong fixed bits.
	v7Random, _ := hex.DecodeString("acc358c4dc0c0c07398f")
	// B.1: custom_a, custom_b, custom_c.
	v8Custom, _ := hex.DecodeString("2489e9ad2ee20e000ec932d5f69181c0")
	// B.2: SHA-256 over the DNS namespace and the name, first 128 bits.
	named, _ := hex.DecodeString("6ba7b8109dad11d180b400c04fd430c8")
	named = append(named, "www.example.com"...)
	body := fmt.Sprintf(`
line: (r: Result[u32, uuid.UuidError], value: []u8): () {
  text: [36]u8
  head(r)
  put(u32(32))
  head(uuid.uuid_format(span(&text), value, false))
  put(u32(32))
  emit_text(view(&text))
  describe(value)
}

main: (): i32 {
  node: [6]u8 = %s
  v4_random: [16]u8 = %s
  v7_random: [10]u8 = %s
  v8_custom: [16]u8 = %s
  named: [31]u8 = %s
  digest: [32]u8
  out: [16]u8
  r: Result[u32, uuid.UuidError] = uuid.uuid_v1(u64(%d), u32(%d), view(&node), span(&out))
  line(r, view(&out))
  r = uuid.uuid_v4_from_bytes(view(&v4_random), span(&out))
  line(r, view(&out))
  r = uuid.uuid_v6(u64(%d), u32(%d), view(&node), span(&out))
  line(r, view(&out))
  r = uuid.uuid_v7_from_bytes(u64(%d), view(&v7_random), span(&out))
  line(r, view(&out))
  r = uuid.uuid_v8(view(&v8_custom), span(&out))
  line(r, view(&out))
  hashed: Bool = hash.sha256(view(&named), span(&digest))
  whole: []u8 = view(&digest)
  r = uuid.uuid_v8(whole[u32(0):u32(16)], span(&out))
  line(r, view(&out))
  r = uuid.uuid_nil(span(&out))
  line(r, view(&out))
  r = uuid.uuid_max(span(&out))
  line(r, view(&out))
  hashed ? i32(0) | i32(1)
}
`, oakByteArray(node), oakByteArray(v4Random), oakByteArray(v7Random), oakByteArray(v8Custom), oakByteArray(named),
		uint64(ticks), 0x33C8, uint64(ticks), 0x33C8, uint64(0x017F22E279B0))
	const none = "ffffffffffffffff"
	u := func(v uint64) string { return fmt.Sprintf("%016x", v) }
	ok := "+" + u(16) + " +" + u(36) + " "
	// 2022-02-22T19:22:22.000Z, the instant every time-based vector encodes:
	// in Unix milliseconds for version 7, and the same instant in ticks.
	const unixMillis = 1645557742000
	if (ticks-141427*86400*10000000)/10000 != unixMillis {
		t.Fatal("the version 1 and 6 vectors do not encode the version 7 instant")
	}
	want := strings.Join([]string{
		ok + "c232ab00-9414-11ec-b3c8-9f6bdeced846",
		u(1) + " " + u(1) + " " + none + " " + u(ticks) + " 00",
		ok + "919108f7-52d1-4320-9bac-f847db4148a8",
		u(4) + " " + u(1) + " " + none + " " + none + " 00",
		ok + "1ec9414c-232a-6b00-b3c8-9f6bdeced846",
		u(6) + " " + u(1) + " " + none + " " + u(ticks) + " 00",
		ok + "017f22e2-79b0-7cc3-98c4-dc0c0c07398f",
		u(7) + " " + u(1) + " " + u(unixMillis) + " " + none + " 00",
		ok + "2489e9ad-2ee2-8e00-8ec9-32d5f69181c0",
		u(8) + " " + u(1) + " " + none + " " + none + " 00",
		ok + "5c146b14-3c52-8afd-938a-375d0df1fbf6",
		u(8) + " " + u(1) + " " + none + " " + none + " 00",
		ok + "00000000-0000-0000-0000-000000000000",
		u(0) + " " + u(0) + " " + none + " " + none + " 10",
		ok + "ffffffff-ffff-ffff-ffff-ffffffffffff",
		u(15) + " " + u(3) + " " + none + " " + none + " 01",
		"",
	}, "\n")
	compareLines(t, runUuidProgram(t, "uuid_vectors", []string{"hash"}, body), want)
}

// ---- the Go reference ------------------------------------------------------

type refXoshiro struct{ s [4]uint64 }

func refSplitMix(x uint64) uint64 {
	x += 0x9e3779b97f4a7c15
	x = (x ^ x>>30) * 0xbf58476d1ce4e5b9
	x = (x ^ x>>27) * 0x94d049bb133111eb
	return x ^ x>>31
}

func refSeed(seed uint64) *refXoshiro {
	x := &refXoshiro{}
	for i := range x.s {
		x.s[i] = refSplitMix(seed + uint64(i)*0x9e3779b97f4a7c15)
	}
	return x
}

func (x *refXoshiro) next() uint64 {
	rotl := func(v uint64, k uint) uint64 { return v<<k | v>>(64-k) }
	result := rotl(x.s[1]*5, 7) * 9
	t := x.s[1] << 17
	x.s[2] ^= x.s[0]
	x.s[3] ^= x.s[1]
	x.s[1] ^= x.s[2]
	x.s[0] ^= x.s[3]
	x.s[2] ^= t
	x.s[3] = rotl(x.s[3], 45)
	return result
}

// fill is random.random_fill: one word per eight bytes, low byte first.
func (x *refXoshiro) fill(n int) []byte {
	out := make([]byte, n)
	var word uint64
	for i := range out {
		if i%8 == 0 {
			word = x.next()
		}
		out[i] = byte(word)
		word >>= 8
	}
	return out
}

const (
	refErrLength      = 1
	refErrCharacter   = 2
	refErrDestination = 3
	refErrTimestamp   = 4
	refErrCounter     = 5
	refErrRandom      = 6
)

// refLine is `show`: the result head and the buffer after the call, which
// is `out` over the front of a buffer of `size` bytes of 0xa5 on success
// and the untouched buffer on failure.
func refLine(out []byte, code int, size int) string {
	buf := bytes.Repeat([]byte{0xa5}, size)
	if code != 0 {
		return fmt.Sprintf("!%016x %x\n", code, buf)
	}
	copy(buf, out)
	return fmt.Sprintf("+%016x %x\n", len(out), buf)
}

func refStamp(b []byte, version byte) []byte {
	b[6] = b[6]&0x0f | version<<4
	b[8] = b[8]&0x3f | 0x80
	return b
}

func refV4(x *refXoshiro) []byte {
	b := make([]byte, 16)
	binary.BigEndian.PutUint64(b[0:], x.next())
	binary.BigEndian.PutUint64(b[8:], x.next())
	return refStamp(b, 4)
}

func refV7(millis uint64, x *refXoshiro) ([]byte, int) {
	if millis >= 1<<48 {
		return nil, refErrTimestamp
	}
	b := make([]byte, 16)
	binary.BigEndian.PutUint64(b[0:], millis<<16)
	binary.BigEndian.PutUint64(b[6:], x.next())
	binary.BigEndian.PutUint16(b[14:], uint16(x.next()))
	return refStamp(b, 7), 0
}

func refV7Bytes(millis uint64, random []byte) ([]byte, int) {
	if len(random) != 10 {
		return nil, refErrLength
	}
	if millis >= 1<<48 {
		return nil, refErrTimestamp
	}
	b := make([]byte, 16)
	binary.BigEndian.PutUint64(b[0:], millis<<16)
	copy(b[6:], random)
	return refStamp(b, 7), 0
}

func refFromBytes(random []byte, version byte) ([]byte, int) {
	if len(random) != 16 {
		return nil, refErrLength
	}
	return refStamp(append([]byte(nil), random...), version), 0
}

func refGregorian(ticks uint64, clock uint32, node []byte, version byte) ([]byte, int) {
	if len(node) != 6 {
		return nil, refErrLength
	}
	if ticks >= 1<<60 {
		return nil, refErrTimestamp
	}
	b := make([]byte, 16)
	if version == 1 {
		binary.BigEndian.PutUint32(b[0:], uint32(ticks))
		binary.BigEndian.PutUint16(b[4:], uint16(ticks>>32))
		binary.BigEndian.PutUint16(b[6:], uint16(ticks>>48))
	} else {
		binary.BigEndian.PutUint32(b[0:], uint32(ticks>>28))
		binary.BigEndian.PutUint16(b[4:], uint16(ticks>>12))
		binary.BigEndian.PutUint16(b[6:], uint16(ticks&0xfff))
	}
	binary.BigEndian.PutUint16(b[8:], uint16(clock))
	copy(b[10:], node)
	return refStamp(b, version), 0
}

// refDescribe is `describe`: every accessor, read from the RFC's field
// definitions.
func refDescribe(b []byte) string {
	const none = ^uint64(0)
	version := uint64(b[6] >> 4)
	variant := uint64(3)
	switch {
	case b[8]&0x80 == 0:
		variant = 0
	case b[8]&0xc0 == 0x80:
		variant = 1
	case b[8]&0xe0 == 0xc0:
		variant = 2
	}
	millis, ticks := none, none
	low, mid, high := uint64(binary.BigEndian.Uint32(b[0:])), uint64(binary.BigEndian.Uint16(b[4:])), uint64(binary.BigEndian.Uint16(b[6:])&0xfff)
	switch version {
	case 7:
		millis = binary.BigEndian.Uint64(b[0:]) >> 16
	case 1:
		ticks = high<<48 | mid<<32 | low
	case 6:
		ticks = low<<28 | mid<<12 | high
	}
	flag := func(v bool) string {
		if v {
			return "1"
		}
		return "0"
	}
	isNil := bytes.Equal(b, make([]byte, 16))
	isMax := bytes.Equal(b, bytes.Repeat([]byte{0xff}, 16))
	return fmt.Sprintf("%016x %016x %016x %016x %s%s\n", version, variant, millis, ticks, flag(isNil), flag(isMax))
}

// refGen is the monotonic generator, stated as the rule of RFC 9562 §6.2
// rather than as the Oak code: a later clock reading restarts the counter,
// anything else counts, and a full counter borrows the next millisecond.
type refGen struct{ millis, counter uint64 }

func (g *refGen) next(now, seed uint64, tail uint32) ([]byte, int) {
	const maxMillis, maxCounter = 1<<48 - 1, 1<<42 - 1
	if now > maxMillis {
		return nil, refErrTimestamp
	}
	millis, counter := g.millis, g.counter
	switch {
	case now > millis:
		millis, counter = now, seed&(1<<41-1)
	case millis > maxMillis:
		return nil, refErrCounter
	case counter < maxCounter:
		counter++
	case millis == maxMillis:
		return nil, refErrCounter
	default:
		millis, counter = millis+1, seed&(1<<41-1)
	}
	g.millis, g.counter = millis, counter
	// unix_ts_ms 48 | ver 4 | counter high 12 | var 2 | counter low 30 | random 32
	value := new(big.Int)
	field := func(width uint, v uint64) {
		value.Lsh(value, width)
		value.Or(value, new(big.Int).SetUint64(v&(1<<width-1)))
	}
	field(48, millis)
	field(4, 7)
	field(12, counter>>30)
	field(2, 2)
	field(30, counter)
	field(32, uint64(tail))
	return value.FillBytes(make([]byte, 16)), 0
}

func refCompare(a, b []byte) string {
	return string("<=>"[bytes.Compare(a, b)+1])
}

// refParse reads the hyphenated form; refParseAny chooses a form by length.
func refParse(text []byte) ([]byte, int) {
	if len(text) != 36 {
		return nil, refErrLength
	}
	for _, at := range []int{8, 13, 18, 23} {
		if text[at] != '-' {
			return nil, refErrCharacter
		}
	}
	digits := string(text[0:8]) + string(text[9:13]) + string(text[14:18]) + string(text[19:23]) + string(text[24:36])
	out, err := hex.DecodeString(digits)
	if err != nil {
		return nil, refErrCharacter
	}
	return out, 0
}

func refParseSimple(text []byte) ([]byte, int) {
	if len(text) != 32 {
		return nil, refErrLength
	}
	out, err := hex.DecodeString(string(text))
	if err != nil {
		return nil, refErrCharacter
	}
	return out, 0
}

func refParseURN(text []byte) ([]byte, int) {
	if len(text) != 45 {
		return nil, refErrLength
	}
	if strings.ToLower(string(text[:9])) != "urn:uuid:" {
		return nil, refErrCharacter
	}
	return refParse(text[9:])
}

func refParseBraced(text []byte) ([]byte, int) {
	if len(text) != 38 {
		return nil, refErrLength
	}
	if text[0] != '{' || text[37] != '}' {
		return nil, refErrCharacter
	}
	return refParse(text[1:37])
}

func refParseAny(text []byte) ([]byte, int) {
	switch len(text) {
	case 36:
		return refParse(text)
	case 32:
		return refParseSimple(text)
	case 45:
		return refParseURN(text)
	case 38:
		return refParseBraced(text)
	}
	return nil, refErrLength
}

func refText(b []byte, upper bool) string {
	s := hex.EncodeToString(b)
	if upper {
		s = strings.ToUpper(s)
	}
	return s[0:8] + "-" + s[8:12] + "-" + s[12:16] + "-" + s[16:20] + "-" + s[20:32]
}

// ---- generators and accessors ----------------------------------------------

func TestE2EStdlibUuidGeneratorsMatchGo(t *testing.T) {
	const rounds = 300
	body := fmt.Sprintf(`
main: (): i32 {
  states: [1]random.Xoshiro
  states[0] = random.random_seed(u64(20260917))
  state: [*]random.Xoshiro = span(&states)
  out: [16]u8
  short: [15]u8
  long: [20]u8
  rnd16: [16]u8
  rnd10: [10]u8
  node: [6]u8
  r: Result[u32, uuid.UuidError] = .Err(.InvalidLength)
  i: u32 = u32(0)
  while i < u32(%d) {
    random.random_fill(state, span(&rnd16))
    random.random_fill(state, span(&rnd10))
    random.random_fill(state, span(&node))
    millis: u64 = random.random_next(state) >> u64(15)
    ticks: u64 = random.random_next(state) >> u64(3)
    clock: u32 = u32_trunc_u64(random.random_next(state))
    fill(span(&out), u8(165))
    r = uuid.uuid_v4(state, span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&out), u8(165))
    r = uuid.uuid_v7(millis, state, span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&long), u8(165))
    r = uuid.uuid_v4_from_bytes(view(&rnd16), span(&long))
    show(r, view(&long))
    fill(span(&out), u8(165))
    r = uuid.uuid_v7_from_bytes(millis, view(&rnd10), span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&out), u8(165))
    r = uuid.uuid_v1(ticks, clock, view(&node), span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&out), u8(165))
    r = uuid.uuid_v6(ticks, clock, view(&node), span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&out), u8(165))
    r = uuid.uuid_v8(view(&rnd16), span(&out))
    show(r, view(&out))
    describe(view(&out))
    describe(view(&rnd16))
    i = i + u32(1)
  }
  // Refusals: wrong input lengths, then a destination one byte short.
  fill(span(&out), u8(165))
  r = uuid.uuid_v4_from_bytes(view(&rnd10), span(&out))
  show(r, view(&out))
  r = uuid.uuid_v7_from_bytes(u64(1), view(&rnd16), span(&out))
  show(r, view(&out))
  r = uuid.uuid_v8(view(&node), span(&out))
  show(r, view(&out))
  r = uuid.uuid_v1(u64(1), u32(1), view(&rnd10), span(&out))
  show(r, view(&out))
  r = uuid.uuid_v6(u64(1), u32(1), view(&rnd10), span(&out))
  show(r, view(&out))
  fill(span(&short), u8(165))
  r = uuid.uuid_v4(state, span(&short))
  show(r, view(&short))
  r = uuid.uuid_v7(u64(1), state, span(&short))
  show(r, view(&short))
  r = uuid.uuid_v4_from_bytes(view(&rnd16), span(&short))
  show(r, view(&short))
  r = uuid.uuid_v7_from_bytes(u64(1), view(&rnd10), span(&short))
  show(r, view(&short))
  r = uuid.uuid_v1(u64(1), u32(1), view(&node), span(&short))
  show(r, view(&short))
  r = uuid.uuid_v6(u64(1), u32(1), view(&node), span(&short))
  show(r, view(&short))
  r = uuid.uuid_v8(view(&rnd16), span(&short))
  show(r, view(&short))
  r = uuid.uuid_nil(span(&short))
  show(r, view(&short))
  r = uuid.uuid_max(span(&short))
  show(r, view(&short))
  describe(view(&short))
  // The refused calls drew nothing: the stream continues where it was.
  emit_u64(random.random_next(state))
  put(u32(10))
  0
}
`, rounds)
	x := refSeed(20260917)
	var want strings.Builder
	emit := func(out []byte, code int, size int, describe bool) {
		want.WriteString(refLine(out, code, size))
		if !describe {
			return
		}
		if code != 0 {
			out = bytes.Repeat([]byte{0xa5}, 16)
		}
		want.WriteString(refDescribe(out))
	}
	var rnd16, rnd10, node []byte
	for i := 0; i < rounds; i++ {
		rnd16, rnd10, node = x.fill(16), x.fill(10), x.fill(6)
		millis := x.next() >> 15
		ticks := x.next() >> 3
		clock := uint32(x.next())
		emit(refV4(x), 0, 16, true)
		out, code := refV7(millis, x)
		emit(out, code, 16, true)
		out, code = refFromBytes(rnd16, 4)
		emit(out, code, 20, false)
		out, code = refV7Bytes(millis, rnd10)
		emit(out, code, 16, true)
		out, code = refGregorian(ticks, clock, node, 1)
		emit(out, code, 16, true)
		out, code = refGregorian(ticks, clock, node, 6)
		emit(out, code, 16, true)
		out, code = refFromBytes(rnd16, 8)
		emit(out, code, 16, true)
		want.WriteString(refDescribe(rnd16))
	}
	for _, code := range []int{refErrLength, refErrLength, refErrLength, refErrLength, refErrLength} {
		emit(nil, code, 16, false)
	}
	for i := 0; i < 9; i++ {
		emit(nil, refErrDestination, 15, false)
	}
	fmt.Fprintf(&want, "%016x %016x %016x %016x 00\n", ^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0))
	fmt.Fprintf(&want, "%016x\n", x.next())
	compareLines(t, runUuidProgram(t, "uuid_generators", []string{"random"}, body), want.String())
}

// ---- the monotonic generator -----------------------------------------------

func TestE2EStdlibUuidMonotonicMatchesGo(t *testing.T) {
	const rounds = 2000
	const maxMillis, maxCounter = uint64(1<<48 - 1), uint64(1<<42 - 1)
	body := fmt.Sprintf(`
// make draws one value, by the generator on even rounds and from ten drawn
// bytes on odd ones.
make: (gen: [*]uuid.UuidV7State, now: u64, state: [*]random.Xoshiro, cur: [*]u8, round: u32): Result[u32, uuid.UuidError] {
  rnd10: [10]u8
  fill(cur, u8(165))
  r: Result[u32, uuid.UuidError] = .Err(.InvalidLength)
  round %% u32(2) == u32(0) ? { r = uuid.uuid_v7_monotonic(gen, now, state, cur) } | {
    random.random_fill(state, span(&rnd10))
    r = uuid.uuid_v7_monotonic_from_bytes(gen, now, view(&rnd10), cur)
  }
  r
}

// report prints the value, the state, and its order against the previous
// value.
report: (r: Result[u32, uuid.UuidError], millis: u64, counter: u64, prev: []u8, cur: []u8): () {
  head(r)
  put(u32(32))
  emit_hex(cur)
  put(u32(32))
  emit_u64(millis)
  put(u32(32))
  emit_u64(counter)
  put(u32(32))
  order: i32 = uuid.uuid_compare(prev, cur)
  put(order < i32(0) ? u32(60) | order == i32(0) ? u32(61) | u32(62))
  put(u32(10))
}

main: (): i32 {
  states: [1]random.Xoshiro
  states[0] = random.random_seed(u64(9562))
  state: [*]random.Xoshiro = span(&states)
  gens: [1]uuid.UuidV7State
  gens[0] = uuid.uuid_v7_state()
  gen: [*]uuid.UuidV7State = span(&gens)
  last: [16]u8
  cur: [16]u8
  r: Result[u32, uuid.UuidError] = .Err(.InvalidLength)
  now: u64 = u64(1700000000000)
  i: u32 = u32(0)
  while i < u32(%d) {
    pick: u64 = random.random_next(state)
    kind: u64 = pick & u64(7)
    jump: u64 = (pick >> u64(8)) & u64(7)
    // One round in eight the clock advances, one in eight it is set back;
    // otherwise it stands still. One in sixty-four the counter is nearly
    // full, so the carry into the timestamp is exercised.
    kind == u64(0) ? { now = now + jump }
    kind == u64(1) ? { now = now - jump }
    ((pick >> u64(16)) & u64(63)) == u64(0) ? { gen[0].counter = u64(%d) }
    r = make(gen, now, state, span(&cur), i)
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
    i = i + u32(1)
  }
  // The end of the range: the last timestamp with a nearly full counter.
  gen[0] = uuid.UuidV7State { millis: u64(%d), counter: u64(%d) }
  r = make(gen, u64(5), state, span(&cur), u32(0))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  r = make(gen, u64(5), state, span(&cur), u32(1))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  r = make(gen, u64(5), state, span(&cur), u32(0))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  r = make(gen, u64(%d), state, span(&cur), u32(1))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  r = make(gen, u64(%d), state, span(&cur), u32(0))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  r = make(gen, u64(%d), state, span(&cur), u32(1))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  // A carry one millisecond before the end still fits.
  gen[0] = uuid.UuidV7State { millis: u64(%d), counter: u64(%d) }
  r = make(gen, u64(0), state, span(&cur), u32(0))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  // A record no generator produced is refused rather than repaired.
  gen[0] = uuid.UuidV7State { millis: u64(%d), counter: u64(0) }
  r = make(gen, u64(3), state, span(&cur), u32(1))
  report(r, gen[0].millis, gen[0].counter, view(&last), view(&cur))
  uuid.uuid_ok(r) ? { copy(span(&last), view(&cur)) }
  // A destination one byte short, and ten bytes that are nine.
  short: [15]u8
  nine: [9]u8
  out: [16]u8
  fill(span(&short), u8(165))
  fill(span(&out), u8(165))
  gen[0] = uuid.UuidV7State { millis: u64(7), counter: u64(7) }
  r = uuid.uuid_v7_monotonic(gen, u64(9), state, span(&short))
  show(r, view(&short))
  r = uuid.uuid_v7_monotonic_from_bytes(gen, u64(9), view(&out), span(&short))
  show(r, view(&short))
  r = uuid.uuid_v7_monotonic_from_bytes(gen, u64(9), view(&nine), span(&out))
  show(r, view(&out))
  emit_u64(gen[0].millis)
  emit_u64(gen[0].counter)
  emit_u64(random.random_next(state))
  put(u32(10))
  0
}
`, rounds, maxCounter-1, maxMillis, maxCounter-1, maxMillis, maxMillis+1, maxMillis+1, maxMillis-1, maxCounter, maxMillis+7)

	x := refSeed(9562)
	g := &refGen{}
	prev := make([]byte, 16)
	var want strings.Builder
	increasing := 0
	reset := false
	step := func(now uint64, round int) {
		var out []byte
		var code int
		// A refusal draws no words; the Oak side draws its ten bytes first.
		if round%2 == 0 {
			probe := *g
			if _, code = probe.next(now, 0, 0); code == 0 {
				seed := x.next()
				out, code = g.next(now, seed, uint32(x.next()>>32))
			}
		} else {
			random := x.fill(10)
			out, code = g.next(now, binary.BigEndian.Uint64(append([]byte{0, 0}, random[:6]...)), binary.BigEndian.Uint32(random[6:]))
		}
		cur := bytes.Repeat([]byte{0xa5}, 16)
		head := fmt.Sprintf("!%016x", code)
		if code == 0 {
			cur = out
			head = fmt.Sprintf("+%016x", 16)
		}
		order := refCompare(prev, cur)
		fmt.Fprintf(&want, "%s %x %016x %016x %s\n", head, cur, g.millis, g.counter, order)
		if code == 0 {
			// The reference must itself be monotonic until the test resets
			// the state below the last value (the end-of-range cases).
			if order != "<" && !reset {
				t.Fatalf("reference generator is not increasing at %x -> %x", prev, cur)
			}
			if order == "<" {
				increasing++
			}
			copy(prev, cur)
		}
	}
	now := uint64(1700000000000)
	for i := 0; i < rounds; i++ {
		pick := x.next()
		switch pick & 7 {
		case 0:
			now += pick >> 8 & 7
		case 1:
			now -= pick >> 8 & 7
		}
		if pick>>16&63 == 0 {
			g.counter = maxCounter - 1
		}
		step(now, i)
	}
	*g = refGen{maxMillis, maxCounter - 1}
	step(5, 0)
	step(5, 1)
	step(5, 0)
	step(maxMillis, 1)
	step(maxMillis+1, 0)
	step(maxMillis+1, 1)
	reset = true
	*g = refGen{maxMillis - 1, maxCounter}
	step(0, 0)
	*g = refGen{maxMillis + 7, 0}
	step(3, 1)
	*g = refGen{7, 7}
	want.WriteString(refLine(nil, refErrDestination, 15))
	want.WriteString(refLine(nil, refErrLength, 15))
	want.WriteString(refLine(nil, refErrLength, 16))
	fmt.Fprintf(&want, "%016x%016x%016x\n", g.millis, g.counter, x.next())
	if increasing < rounds {
		t.Fatalf("only %d of the reference's values were produced", increasing)
	}
	compareLines(t, runUuidProgram(t, "uuid_monotonic", []string{"random"}, body), want.String())
}

// ---- batches ---------------------------------------------------------------

// A batch must produce the bytes of that many single calls from the same
// starting state. The reference makes the single calls.
func TestE2EStdlibUuidBatchesMatchSingleCalls(t *testing.T) {
	const maxMillis, maxCounter = uint64(1<<48 - 1), uint64(1<<42 - 1)
	sizes := []int{0, 1, 2, 7, 8, 9, 33}
	var calls strings.Builder
	for i, n := range sizes {
		// Each round: a version 4 batch, then a monotonic batch at a clock
		// that advances, stands still, or goes back.
		fmt.Fprintf(&calls, `  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(%d)]
    fill(piece, u8(165))
    r = uuid.uuid_v4_batch(state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(%d)]) }
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(%d)]
    fill(piece, u8(165))
    r = uuid.uuid_v7_monotonic_batch(gen, u64(%d), state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(%d)]) }
  emit_u64(gen[0].millis)
  emit_u64(gen[0].counter)
  put(u32(10))
`, n*16, n*16, n*16, 1700000000000+int64(i%3)-1, n*16)
	}
	body := fmt.Sprintf(`
main: (): i32 {
  states: [1]random.Xoshiro
  states[0] = random.random_seed(u64(8128))
  state: [*]random.Xoshiro = span(&states)
  gens: [1]uuid.UuidV7State
  gens[0] = uuid.uuid_v7_state()
  gen: [*]uuid.UuidV7State = span(&gens)
  buf: [528]u8
  r: Result[u32, uuid.UuidError] = .Err(.InvalidLength)
%s
  // A carry inside a batch: the counter is three short of full.
  gen[0].counter = u64(%d)
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(128)]
    fill(piece, u8(165))
    r = uuid.uuid_v7_monotonic_batch(gen, u64(5), state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(128)]) }
  emit_u64(gen[0].millis)
  emit_u64(gen[0].counter)
  put(u32(10))
  // Refusals write nothing and move nothing: a length that is not a
  // multiple of sixteen, a clock past 48 bits, and a batch that single
  // calls could only begin (the last timestamp, three increments left,
  // eight values asked for; three still fit).
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(40)]
    fill(piece, u8(165))
    r = uuid.uuid_v4_batch(state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(40)]) }
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(40)]
    r = uuid.uuid_v7_monotonic_batch(gen, u64(5), state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(40)]) }
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(32)]
    r = uuid.uuid_v7_monotonic_batch(gen, u64(%d), state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(40)]) }
  gen[0] = uuid.UuidV7State { millis: u64(%d), counter: u64(%d) }
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(128)]
    r = uuid.uuid_v7_monotonic_batch(gen, u64(5), state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(128)]) }
  emit_u64(gen[0].millis)
  emit_u64(gen[0].counter)
  put(u32(10))
  true ? { part: [*]u8 = span(&buf)
    piece: [*]u8 = part[u32(0):u32(48)]
    fill(piece, u8(165))
    r = uuid.uuid_v7_monotonic_batch(gen, u64(5), state, piece) }
  true ? { whole: []u8 = view(&buf)
    show(r, whole[u32(0):u32(48)]) }
  emit_u64(gen[0].millis)
  emit_u64(gen[0].counter)
  emit_u64(random.random_next(state))
  put(u32(10))
  0
}
`, calls.String(), maxCounter-3, maxMillis+1, maxMillis, maxCounter-3)

	x := refSeed(8128)
	g := &refGen{}
	var want strings.Builder
	// monotonic makes n single calls, or none at all if one would fail.
	monotonic := func(now uint64, n int) ([]byte, int) {
		tryX, tryG := *x, *g
		var out []byte
		for i := 0; i < n; i++ {
			probe := tryG
			if _, code := probe.next(now, 0, 0); code != 0 {
				return nil, code
			}
			seed := tryX.next()
			value, _ := tryG.next(now, seed, uint32(tryX.next()>>32))
			out = append(out, value...)
		}
		*x, *g = tryX, tryG
		return out, 0
	}
	for i, n := range sizes {
		var v4 []byte
		for j := 0; j < n; j++ {
			v4 = append(v4, refV4(x)...)
		}
		want.WriteString(refLine(v4, 0, n*16))
		out, code := monotonic(uint64(1700000000000+int64(i%3)-1), n)
		want.WriteString(refLine(out, code, n*16))
		fmt.Fprintf(&want, "%016x%016x\n", g.millis, g.counter)
	}
	g.counter = maxCounter - 3
	out, code := monotonic(5, 8)
	want.WriteString(refLine(out, code, 128))
	fmt.Fprintf(&want, "%016x%016x\n", g.millis, g.counter)
	want.WriteString(refLine(nil, refErrLength, 40))
	want.WriteString(refLine(nil, refErrLength, 40))
	want.WriteString(refLine(nil, refErrTimestamp, 40))
	*g = refGen{maxMillis, maxCounter - 3}
	out, code = monotonic(5, 8)
	if code != refErrCounter {
		t.Fatalf("the reference made the eight-value batch at the end of the range: code %d", code)
	}
	// The refused batch left the buffer as the carry batch wrote it, with
	// the forty bytes of pattern the refusals above did not disturb.
	previous := bytes.Repeat([]byte{0xa5}, 40)
	fmt.Fprintf(&want, "!%016x %x", refErrCounter, previous)
	want.WriteString("REST\n")
	fmt.Fprintf(&want, "%016x%016x\n", g.millis, g.counter)
	out, code = monotonic(5, 3)
	want.WriteString(refLine(out, code, 48))
	fmt.Fprintf(&want, "%016x%016x%016x\n", g.millis, g.counter, x.next())
	got := runUuidProgram(t, "uuid_batches", []string{"random"}, body)
	// The tail of the buffer under the refused batch is whatever the carry
	// batch left; take it from the carry batch's own line.
	lines := strings.Split(got, "\n")
	carry := lines[len(sizes)*3]
	rest := carry[len(carry)-(128-40)*2:]
	compareLines(t, got, strings.Replace(want.String(), "REST", rest, 1))
}

// ---- text ------------------------------------------------------------------

func TestE2EStdlibUuidTextMatchesGo(t *testing.T) {
	const rounds = 1500
	body := fmt.Sprintf(`
// The other three text forms, built from the hyphenated one.
make_simple: (dst: [*]u8, canon: []u8): Result[u32, uuid.UuidError] {
  o: u32 = u32(0)
  i: u32 = u32(0)
  while i < u32(36) {
    canon[i] != u8(45) ? { dst[o] = canon[i]
      o = o + u32(1) }
    i = i + u32(1)
  }
  .Ok(o)
}

make_urn: (dst: [*]u8, canon: []u8): Result[u32, uuid.UuidError] {
  prefix: [9]u8 = [9]u8{ u8(117), u8(114), u8(110), u8(58), u8(117), u8(117), u8(105), u8(100), u8(58) }
  copy(dst, view(&prefix))
  i: u32 = u32(0)
  while i < u32(36) {
    dst[u32(9) + i] = canon[i]
    i = i + u32(1)
  }
  .Ok(u32(45))
}

make_braced: (dst: [*]u8, canon: []u8): Result[u32, uuid.UuidError] {
  dst[0] = u8(123)
  i: u32 = u32(0)
  while i < u32(36) {
    dst[u32(1) + i] = canon[i]
    i = i + u32(1)
  }
  dst[37] = u8(125)
  .Ok(u32(38))
}

// parse_all runs both parsers over one text.
parse_all: (text: []u8): () {
  out: [16]u8
  fill(span(&out), u8(165))
  r: Result[u32, uuid.UuidError] = uuid.uuid_parse_any(span(&out), text)
  show(r, view(&out))
  fill(span(&out), u8(165))
  r = uuid.uuid_parse(span(&out), text)
  show(r, view(&out))
}

main: (): i32 {
  states: [1]random.Xoshiro
  states[0] = random.random_seed(u64(4122))
  state: [*]random.Xoshiro = span(&states)
  value: [16]u8
  canon: [40]u8
  simple: [40]u8
  urn: [50]u8
  braced: [40]u8
  work: [45]u8
  short: [15]u8
  r: Result[u32, uuid.UuidError] = .Err(.InvalidLength)
  i: u32 = u32(0)
  while i < u32(%d) {
    random.random_fill(state, span(&value))
    pick: u64 = random.random_next(state)
    upper: Bool = (pick & u64(1)) == u64(1)
    form: u64 = (pick >> u64(1)) & u64(3)
    damage: u64 = (pick >> u64(3)) & u64(7)
    spot: u32 = u32_trunc_u64((pick >> u64(8)) & u64(63))
    junk: u8 = u8_trunc_u64(pick >> u64(16))
    fill(span(&canon), u8(165))
    r = uuid.uuid_format(span(&canon), view(&value), upper)
    show(r, view(&canon))
    fill(span(&simple), u8(165))
    true ? { whole36: []u8 = view(&canon)
      r = make_simple(span(&simple), whole36[u32(0):u32(36)]) }
    show(r, view(&simple))
    fill(span(&urn), u8(165))
    true ? { whole36: []u8 = view(&canon)
      r = make_urn(span(&urn), whole36[u32(0):u32(36)]) }
    show(r, view(&urn))
    fill(span(&braced), u8(165))
    true ? { whole36: []u8 = view(&canon)
      r = make_braced(span(&braced), whole36[u32(0):u32(36)]) }
    show(r, view(&braced))
    // One of the four texts, damaged in one of several ways, through every
    // parser.
    n: u32 = u32(36)
    form == u64(0) ? { from: []u8 = view(&canon)
      copy(span(&work), from[u32(0):u32(36)]) }
    form == u64(1) ? { from: []u8 = view(&simple)
      copy(span(&work), from[u32(0):u32(32)])
      n = u32(32) }
    form == u64(2) ? { from: []u8 = view(&urn)
      copy(span(&work), from[u32(0):u32(45)])
      n = u32(45) }
    form == u64(3) ? { from: []u8 = view(&braced)
      copy(span(&work), from[u32(0):u32(38)])
      n = u32(38) }
    at: u32 = spot %% n
    // 1: any byte at one position. 2: the other case of one position.
    // 3: one character fewer. 4: a hyphen at one position. 5: a digit at one.
    damage == u64(1) ? { work[at] = junk }
    damage == u64(2) ? { work[at] = work[at] ^ u8(32) }
    damage == u64(3) ? { n = n - u32(1) }
    damage == u64(4) ? { work[at] = u8(45) }
    damage == u64(5) ? { work[at] = u8(48) + (junk & u8(7)) }
    true ? { damaged: []u8 = view(&work)
      parse_all(damaged[u32(0):n]) }
    i = i + u32(1)
  }
  // Refusals: a source that is not sixteen bytes, a destination one short.
  whole: []u8 = view(&value)
  fill(span(&canon), u8(165))
  r = uuid.uuid_format(span(&canon), whole[u32(0):u32(15)], false)
  show(r, view(&canon))
  fill(span(&work), u8(165))
  true ? { tight: [*]u8 = span(&work)
    r = uuid.uuid_format(tight[u32(0):u32(35)], whole, false) }
  show(r, view(&work))
  fill(span(&canon), u8(165))
  r = uuid.uuid_format(span(&canon), whole, false)
  room: []u8 = view(&canon)
  fill(span(&short), u8(165))
  r = uuid.uuid_parse(span(&short), room[u32(0):u32(36)])
  show(r, view(&short))
  r = uuid.uuid_parse_any(span(&short), room[u32(0):u32(36)])
  show(r, view(&short))
  0
}
`, rounds)

	x := refSeed(4122)
	var want strings.Builder
	var value []byte
	for i := 0; i < rounds; i++ {
		value = x.fill(16)
		pick := x.next()
		upper := pick&1 == 1
		form, damage := pick>>1&3, pick>>3&7
		where, with := int(pick>>8&63), byte(pick>>16)
		canon := refText(value, upper)
		simple := strings.ReplaceAll(canon, "-", "")
		urn := "urn:uuid:" + canon
		braced := "{" + canon + "}"
		want.WriteString(refLine([]byte(canon), 0, 40))
		want.WriteString(refLine([]byte(simple), 0, 40))
		want.WriteString(refLine([]byte(urn), 0, 50))
		want.WriteString(refLine([]byte(braced), 0, 40))
		work := []byte([]string{canon, simple, urn, braced}[form])
		at := where % len(work)
		switch damage {
		case 1:
			work[at] = with
		case 2:
			work[at] ^= 32
		case 3:
			work = work[:len(work)-1]
		case 4:
			work[at] = '-'
		case 5:
			work[at] = '0' + with&7
		}
		for _, parse := range []func([]byte) ([]byte, int){refParseAny, refParse} {
			out, code := parse(work)
			want.WriteString(refLine(out, code, 16))
		}
	}
	want.WriteString(refLine(nil, refErrLength, 40))
	want.WriteString(refLine(nil, refErrDestination, 45))
	want.WriteString(refLine(nil, refErrDestination, 15))
	want.WriteString(refLine(nil, refErrDestination, 15))
	compareLines(t, runUuidProgram(t, "uuid_text", []string{"random"}, body), want.String())
}

// ---- name-based values -----------------------------------------------------

// refNamed is RFC 9562 §5.3 and §5.5 over Go's digests.
func refNamed(namespace, name []byte, version byte) ([]byte, int) {
	if len(namespace) != 16 {
		return nil, refErrLength
	}
	message := append(append([]byte(nil), namespace...), name...)
	var sum []byte
	if version == 3 {
		d := md5.Sum(message)
		sum = d[:16]
	} else {
		d := sha1.Sum(message)
		sum = d[:16]
	}
	return refStamp(sum, version), 0
}

func TestE2EStdlibUuidNamedMatchesGo(t *testing.T) {
	// Every name length from empty past two block boundaries of the padded
	// message (16 + n + 9 bytes), then a few long ones.
	const lengths = 140
	body := fmt.Sprintf(`
main: (): i32 {
  states: [1]random.Xoshiro
  states[0] = random.random_seed(u64(3174))
  state: [*]random.Xoshiro = span(&states)
  namespace: [16]u8
  names: [1000]u8
  out: [16]u8
  short: [15]u8
  text: [36]u8
  host: [15]u8 = %s
  r: Result[u32, uuid.UuidError] = uuid.uuid_namespace_dns(span(&namespace))
  show(r, view(&namespace))
  // RFC 9562 Appendix A.2 and A.4: the DNS namespace and "www.example.com".
  r = uuid.uuid_v3(view(&namespace), view(&host), span(&out))
  head(r)
  put(u32(32))
  head(uuid.uuid_format(span(&text), view(&out), false))
  put(u32(32))
  emit_text(view(&text))
  describe(view(&out))
  r = uuid.uuid_v5(view(&namespace), view(&host), span(&out))
  head(r)
  put(u32(32))
  head(uuid.uuid_format(span(&text), view(&out), false))
  put(u32(32))
  emit_text(view(&text))
  describe(view(&out))
  r = uuid.uuid_namespace_url(span(&out))
  show(r, view(&out))
  r = uuid.uuid_namespace_oid(span(&out))
  show(r, view(&out))
  r = uuid.uuid_namespace_x500(span(&out))
  show(r, view(&out))
  n: u32 = u32(0)
  while n < u32(%d) {
    random.random_fill(state, span(&namespace))
    random.random_fill(state, span(&names))
    size: u32 = n < u32(%d) ? { n } | { u32(200) + u32_trunc_u64(random.random_next(state) & u64(511)) }
    true ? {
      whole: []u8 = view(&names)
      name: []u8 = whole[u32(0):size]
      fill(span(&out), u8(165))
      r = uuid.uuid_v3(view(&namespace), name, span(&out))
      show(r, view(&out))
      fill(span(&out), u8(165))
      r = uuid.uuid_v5(view(&namespace), name, span(&out))
      show(r, view(&out))
    }
    n = n + u32(1)
  }
  // Refusals: a namespace that is not sixteen bytes, a short destination.
  fill(span(&out), u8(165))
  fill(span(&short), u8(165))
  r = uuid.uuid_v3(view(&host), view(&host), span(&out))
  show(r, view(&out))
  r = uuid.uuid_v5(view(&host), view(&host), span(&out))
  show(r, view(&out))
  r = uuid.uuid_v3(view(&namespace), view(&host), span(&short))
  show(r, view(&short))
  r = uuid.uuid_v5(view(&namespace), view(&host), span(&short))
  show(r, view(&short))
  r = uuid.uuid_namespace_dns(span(&short))
  show(r, view(&short))
  0
}
`, oakByteArray([]byte("www.example.com")), lengths+12, lengths)

	u := func(v uint64) string { return fmt.Sprintf("%016x", v) }
	const none = "ffffffffffffffff"
	ok := "+" + u(16) + " +" + u(36) + " "
	dns, _ := hex.DecodeString("6ba7b8109dad11d180b400c04fd430c8")
	var want strings.Builder
	want.WriteString(refLine(dns, 0, 16))
	// The RFC's own text is the oracle for the two vectors.
	want.WriteString(ok + "5df41881-3aed-3515-88a7-2f4a814cf09e\n")
	want.WriteString(u(3) + " " + u(1) + " " + none + " " + none + " 00\n")
	want.WriteString(ok + "2ed6657d-e927-568b-95e1-2665a8aea6a2\n")
	want.WriteString(u(5) + " " + u(1) + " " + none + " " + none + " 00\n")
	for _, kind := range []byte{0x11, 0x12, 0x14} {
		namespace := append([]byte(nil), dns...)
		namespace[3] = kind
		want.WriteString(refLine(namespace, 0, 16))
	}
	x := refSeed(3174)
	var namespace []byte
	for n := 0; n < lengths+12; n++ {
		namespace = x.fill(16)
		names := x.fill(1000)
		size := n
		if n >= lengths {
			size = 200 + int(x.next()&511)
		}
		for _, version := range []byte{3, 5} {
			out, code := refNamed(namespace, names[:size], version)
			want.WriteString(refLine(out, code, 16))
		}
	}
	want.WriteString(refLine(nil, refErrLength, 16))
	want.WriteString(refLine(nil, refErrLength, 16))
	for i := 0; i < 3; i++ {
		want.WriteString(refLine(nil, refErrDestination, 15))
	}
	compareLines(t, runUuidProgram(t, "uuid_named", []string{"random"}, body), want.String())
}

// ---- the vector formatter --------------------------------------------------

// uuidsimd_format must write the bytes uuid_format writes. The Oak program
// prints both; the reference predicts the text from encoding/hex.
func TestE2EStdlibUuidSimdFormatMatchesScalar(t *testing.T) {
	const rounds = 400
	body := fmt.Sprintf(`
main: (): i32 {
  states: [1]random.Xoshiro
  states[0] = random.random_seed(u64(5566))
  state: [*]random.Xoshiro = span(&states)
  values: [80]u8
  fast: [200]u8
  slow: [200]u8
  r: Result[u32, uuid.UuidError] = .Err(.InvalidLength)
  i: u32 = u32(0)
  while i < u32(%d) {
    random.random_fill(state, span(&values))
    pick: u64 = random.random_next(state)
    upper: Bool = (pick & u64(1)) == u64(1)
    count: u32 = u32_trunc_u64((pick >> u64(1)) %% u64(6))
    fill(span(&fast), u8(165))
    fill(span(&slow), u8(165))
    true ? { whole: []u8 = view(&values)
      r = uuidsimd.uuidsimd_format(span(&fast), whole[u32(0):count * u32(16)], upper) }
    show(r, view(&fast))
    j: u32 = u32(0)
    while j < count {
      true ? { whole: []u8 = view(&values)
        room: [*]u8 = span(&slow)
        r = uuid.uuid_format(room[j * u32(36):j * u32(36) + u32(36)], whole[j * u32(16):j * u32(16) + u32(16)], upper) }
      j = j + u32(1)
    }
    emit_hex(view(&slow))
    put(u32(10))
    i = i + u32(1)
  }
  // Refusals: a source that is not whole values, a destination one short.
  fill(span(&fast), u8(165))
  true ? { whole: []u8 = view(&values)
    r = uuidsimd.uuidsimd_format(span(&fast), whole[u32(0):u32(17)], false) }
  show(r, view(&fast))
  true ? { whole: []u8 = view(&values)
    room: [*]u8 = span(&fast)
    r = uuidsimd.uuidsimd_format(room[u32(0):u32(71)], whole[u32(0):u32(32)], false) }
  show(r, view(&fast))
  0
}
`, rounds)
	x := refSeed(5566)
	var want strings.Builder
	for i := 0; i < rounds; i++ {
		values := x.fill(80)
		pick := x.next()
		upper := pick&1 == 1
		count := int(pick >> 1 % 6)
		var text []byte
		for j := 0; j < count; j++ {
			text = append(text, refText(values[j*16:j*16+16], upper)...)
		}
		want.WriteString(refLine(text, 0, 200))
		buf := bytes.Repeat([]byte{0xa5}, 200)
		copy(buf, text)
		fmt.Fprintf(&want, "%x\n", buf)
	}
	want.WriteString(refLine(nil, refErrLength, 200))
	want.WriteString(refLine(nil, refErrDestination, 200))
	compareLines(t, runUuidProgram(t, "uuid_simd", []string{"random", "uuidsimd"}, body), want.String())
	// The same program with the vectors lowered to portable loops instead
	// of the target's instructions.
	compareLines(t, runUuidProgram(t, "uuid_simd_portable", []string{"random", "uuidsimd"}, body, "-DOAK_PORTABLE_INTRINSICS"), want.String())
}

// ---- the cryptographic source ----------------------------------------------

// refDrbg is HMAC_DRBG over HMAC-SHA-256 (NIST SP 800-90A Rev. 1, 10.1.2)
// with no additional input.
type refDrbg struct{ k, v []byte }

func refMac(key []byte, parts ...[]byte) []byte {
	m := hmac.New(sha256.New, key)
	for _, p := range parts {
		m.Write(p)
	}
	return m.Sum(nil)
}

func (d *refDrbg) update(data []byte) {
	d.k = refMac(d.k, d.v, []byte{0}, data)
	d.v = refMac(d.k, d.v)
	if len(data) != 0 {
		d.k = refMac(d.k, d.v, []byte{1}, data)
		d.v = refMac(d.k, d.v)
	}
}

func newRefDrbg(seed []byte) *refDrbg {
	d := &refDrbg{k: make([]byte, 32), v: bytes.Repeat([]byte{1}, 32)}
	d.update(seed)
	return d
}

func (d *refDrbg) generate(n int) []byte {
	var out []byte
	for len(out) < n {
		d.v = refMac(d.k, d.v)
		out = append(out, d.v...)
	}
	d.update(nil)
	return out[:n]
}

func TestE2EStdlibUuidSecureMatchesGo(t *testing.T) {
	seed := make([]byte, 48)
	for i := range seed {
		seed[i] = byte(i*7 + 3)
	}
	const millis = 1700000000123
	body := fmt.Sprintf(`
main: (): i32 {
  seed: [48]u8 = %s
  st: [1]drbg.Drbg
  state: [*]drbg.Drbg = span(&st)
  state[0] = drbg.drbg_empty()
  gens: [1]uuid.UuidV7State
  gens[0] = uuid.uuid_v7_state()
  gen: [*]uuid.UuidV7State = span(&gens)
  out: [16]u8
  short: [15]u8
  fill(span(&out), u8(165))
  fill(span(&short), u8(165))
  // No seed yet: every entry point refuses and writes nothing.
  r: Result[u32, uuid.UuidError] = uuidsecure.uuidsecure_v4(state, span(&out))
  show(r, view(&out))
  r = uuidsecure.uuidsecure_v7(u64(%d), state, span(&out))
  show(r, view(&out))
  r = uuidsecure.uuidsecure_v7_monotonic(gen, u64(%d), state, span(&out))
  show(r, view(&out))
  emit_u64(gen[0].millis)
  emit_u64(gen[0].counter)
  put(u32(10))
  seeded: Bool = drbg.drbg_instantiate(state, view(&seed))
  i: u32 = u32(0)
  while i < u32(8) {
    fill(span(&out), u8(165))
    r = uuidsecure.uuidsecure_v4(state, span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&out), u8(165))
    r = uuidsecure.uuidsecure_v7(u64(%d) + u64(i), state, span(&out))
    show(r, view(&out))
    describe(view(&out))
    fill(span(&out), u8(165))
    // The clock stands still, then is set back: the values still increase.
    r = uuidsecure.uuidsecure_v7_monotonic(gen, u64(%d) - u64(i / u32(4)), state, span(&out))
    show(r, view(&out))
    emit_u64(gen[0].millis)
    emit_u64(gen[0].counter)
    put(u32(10))
    i = i + u32(1)
  }
  // A destination one byte short is refused before any draw; a timestamp
  // out of range is refused after it.
  r = uuidsecure.uuidsecure_v4(state, span(&short))
  show(r, view(&short))
  r = uuidsecure.uuidsecure_v7(u64(1), state, span(&short))
  show(r, view(&short))
  r = uuidsecure.uuidsecure_v7_monotonic(gen, u64(1), state, span(&short))
  show(r, view(&short))
  fill(span(&out), u8(165))
  r = uuidsecure.uuidsecure_v7(u64(281474976710656), state, span(&out))
  show(r, view(&out))
  r = uuidsecure.uuidsecure_v4(state, span(&out))
  show(r, view(&out))
  seeded ? i32(0) | i32(1)
}
`, oakByteArray(seed), millis, millis, millis, millis)

	var want strings.Builder
	for i := 0; i < 3; i++ {
		want.WriteString(refLine(nil, refErrRandom, 16))
	}
	fmt.Fprintf(&want, "%016x%016x\n", 0, 0)
	d := newRefDrbg(seed)
	g := &refGen{}
	var previous []byte
	for i := 0; i < 8; i++ {
		out, code := refFromBytes(d.generate(16), 4)
		want.WriteString(refLine(out, code, 16))
		want.WriteString(refDescribe(out))
		out, code = refV7Bytes(millis+uint64(i), d.generate(10))
		want.WriteString(refLine(out, code, 16))
		want.WriteString(refDescribe(out))
		random := d.generate(10)
		out, code = g.next(millis-uint64(i/4), binary.BigEndian.Uint64(append([]byte{0, 0}, random[:6]...)), binary.BigEndian.Uint32(random[6:]))
		want.WriteString(refLine(out, code, 16))
		fmt.Fprintf(&want, "%016x%016x\n", g.millis, g.counter)
		if previous != nil && bytes.Compare(previous, out) >= 0 {
			t.Fatalf("reference monotonic values do not increase: %x then %x", previous, out)
		}
		previous = out
	}
	for i := 0; i < 3; i++ {
		want.WriteString(refLine(nil, refErrDestination, 15))
	}
	d.generate(10)
	want.WriteString(refLine(nil, refErrTimestamp, 16))
	out, code := refFromBytes(d.generate(16), 4)
	want.WriteString(refLine(out, code, 16))
	compareLines(t, runUuidProgram(t, "uuid_secure", []string{"uuidsecure", "crypto/drbg"}, body), want.String())
}

// ---- the flat prelude ------------------------------------------------------

// The package is also spliced into `import(std)` with its qualifiers
// dropped; the names added beside version 4 and 7 must resolve there too
// and mean the same thing.
func TestE2EStdlibUuidFlatPrelude(t *testing.T) {
	src := `
import(std)
main: (): i32 {
  states: [1]Xoshiro
  states[0] = random_seed(u64(11))
  state: [*]Xoshiro = span(&states)
  gens: [1]UuidV7State
  gens[0] = uuid_v7_state()
  gen: [*]UuidV7State = span(&gens)
  first: [16]u8
  second: [16]u8
  third: [16]u8
  // Monotonic: the clock stands still, then goes back; the values increase.
  assert(uuid_written(uuid_v7_monotonic(gen, u64(1700000000000), state, span(&first))) == u32(16))
  assert(uuid_written(uuid_v7_monotonic(gen, u64(1700000000000), state, span(&second))) == u32(16))
  assert(uuid_written(uuid_v7_monotonic(gen, u64(1699999999000), state, span(&third))) == u32(16))
  assert(uuid_compare(view(&first), view(&second)) == i32(0) - i32(1) && uuid_compare(view(&second), view(&third)) == i32(0) - i32(1))
  assert(option_or[u64](uuid_v7_millis(view(&third)), u64(0)) == u64(1700000000000))
  assert(gen[0].millis == u64(1700000000000))
  assert(uuid_failure(uuid_v7_monotonic(gen, u64(281474976710656), state, span(&third))) == u32(4))
  // Every text form parses back; the strict parser takes only its own.
  canon: [36]u8
  simple: [32]u8
  urn: [45]u8
  braced: [38]u8
  back: [16]u8
  assert(uuid_written(uuid_format(span(&canon), view(&first), false)) == UUID_TEXT_SIZE)
  // The other forms, spelled from the hyphenated one.
  urn_prefix: [9]u8 = [9]u8{ u8(117), u8(114), u8(110), u8(58), u8(117), u8(117), u8(105), u8(100), u8(58) }
  assert(encoding_value(hex_encode(span(&simple), view(&first), true)) == u32(32))
  i: u32 = u32(0)
  while i < u32(9) {
    urn[i] = urn_prefix[i]
    i = i + u32(1)
  }
  i = u32(0)
  while i < u32(36) {
    urn[u32(9) + i] = canon[i]
    braced[u32(1) + i] = canon[i]
    i = i + u32(1)
  }
  braced[0] = u8(123)
  braced[37] = u8(125)
  assert(uuid_written(uuid_parse_any(span(&back), view(&canon))) == u32(16) && uuid_equal(view(&back), view(&first)))
  assert(uuid_written(uuid_parse_any(span(&back), view(&simple))) == u32(16) && uuid_equal(view(&back), view(&first)))
  assert(uuid_written(uuid_parse_any(span(&back), view(&urn))) == u32(16) && uuid_equal(view(&back), view(&first)))
  assert(uuid_written(uuid_parse_any(span(&back), view(&braced))) == u32(16) && uuid_equal(view(&back), view(&first)))
  assert(uuid_failure(uuid_parse(span(&back), view(&simple))) == u32(1))
  assert(uuid_failure(uuid_parse(span(&back), view(&urn))) == u32(1))
  assert(uuid_failure(uuid_parse(span(&back), view(&braced))) == u32(1))
  // Versions 1, 6, 8 and the name-based ones.
  node: [6]u8 = [6]u8{ u8(159), u8(107), u8(222), u8(206), u8(216), u8(70) }
  assert(uuid_written(uuid_v1(u64(138648505420000000), u32(13256), view(&node), span(&back))) == u32(16))
  assert(option_or[u32](uuid_version(view(&back)), u32(99)) == u32(1) && back[0] == u8(194) && back[15] == u8(70))
  assert(option_or[u64](uuid_gregorian_ticks(view(&back)), u64(0)) == u64(138648505420000000))
  assert((option_or[u64](uuid_gregorian_ticks(view(&back)), u64(0)) - UUID_GREGORIAN_UNIX_TICKS) / u64(10000) == u64(1645557742000))
  assert(uuid_written(uuid_v6(u64(138648505420000000), u32(13256), view(&node), span(&back))) == u32(16))
  assert(option_or[u32](uuid_version(view(&back)), u32(99)) == u32(6) && back[0] == u8(30) && back[6] == u8(107))
  assert(uuid_written(uuid_v8(view(&first), span(&back))) == u32(16))
  assert(option_or[u32](uuid_version(view(&back)), u32(99)) == u32(8) && option_or[u32](uuid_variant(view(&back)), u32(99)) == u32(1))
  assert(uuid_written(uuid_v4_from_bytes(view(&first), span(&back))) == u32(16))
  assert(option_or[u32](uuid_version(view(&back)), u32(99)) == u32(4))
  namespace: [16]u8
  host: [15]u8 = [15]u8{ u8(119), u8(119), u8(119), u8(46), u8(101), u8(120), u8(97), u8(109), u8(112), u8(108), u8(101), u8(46), u8(99), u8(111), u8(109) }
  assert(uuid_written(uuid_namespace_dns(span(&namespace))) == u32(16) && namespace[0] == u8(107) && namespace[3] == u8(16))
  // RFC 9562 Appendix A.4 and A.2.
  assert(uuid_written(uuid_v5(view(&namespace), view(&host), span(&back))) == u32(16))
  assert(back[0] == u8(46) && back[1] == u8(214) && back[6] == u8(86) && back[8] == u8(149) && back[15] == u8(162))
  assert(uuid_written(uuid_v3(view(&namespace), view(&host), span(&back))) == u32(16))
  assert(back[0] == u8(93) && back[1] == u8(244) && back[6] == u8(53) && back[8] == u8(136) && back[15] == u8(158))
  assert(uuid_written(uuid_nil(span(&back))) == u32(16) && uuid_is_nil(view(&back)) && !uuid_is_max(view(&back)))
  assert(uuid_written(uuid_max(span(&back))) == u32(16) && uuid_is_max(view(&back)) && !uuid_is_nil(view(&back)))
  42
}
`
	code, abnormal := buildAndRun(t, "stdlib_uuid_flat", src)
	if abnormal || code != 42 {
		t.Fatalf("exit=(%d,%v)", code, abnormal)
	}
}
