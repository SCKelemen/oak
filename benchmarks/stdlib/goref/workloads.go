package main

import (
	"cmp"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"hash/crc32"
	"math/bits"
	"math/rand/v2"
	"net/netip"
	"net/url"
	"slices"
	"sort"
	"strconv"
	"strings"
	"time"
	"unicode/utf16"
	"unicode/utf8"
)

// A workload mirrors one entry of a C bridge's table: the same name, the
// same corpus, the same checksum, computed with Go's standard library.
type workload struct {
	name    string
	backend string
	setup   func(scale float64)
	run     func() uint64
	items   uint64
	bytes   uint64
}

var workloads []*workload

func register(name, backend string, setup func(float64), run func() uint64) *workload {
	w := &workload{name: name, backend: backend, setup: setup, run: run}
	workloads = append(workloads, w)
	return w
}

// ---- sort ------------------------------------------------------------------

var sortRandom, sortSorted, sortReversed, sortWork, sortLinear []uint32
var sortRecords, sortOrderedRecords []uint32

func sortSetup(scale float64) {
	n := scaled(scale, 100000)
	sortRandom = fillU32(n, 1)
	sortRecords = make([]uint32, n)
	for i, word := range sortRandom {
		sortRecords[i] = word&0xffc00000 | uint32(i)
	}
	sortOrderedRecords = slices.Clone(sortRecords)
	slices.Sort(sortOrderedRecords)
	sortSorted = slices.Clone(sortRandom)
	slices.Sort(sortSorted)
	sortReversed = make([]uint32, n)
	for i := range sortReversed {
		sortReversed[i] = sortSorted[n-1-i]
	}
	sortWork = make([]uint32, n)
	sortLinear = make([]uint32, n)
	for i := range sortLinear {
		sortLinear[i] = uint32(i)
	}
	for _, w := range workloads {
		if len(w.name) > 5 && w.name[:5] == "sort/" {
			w.items, w.bytes = uint64(n), uint64(n)*4
		}
	}
}

func sortRun(input []uint32) uint64 {
	copy(sortWork, input)
	slices.Sort(sortWork)
	return fnvU32(sortWork)
}

func sortDedup(grouped bool) uint64 {
	copy(sortWork, sortLinear)
	if grouped {
		return fnvU32(slices.CompactFunc(sortWork, func(a, b uint32) bool { return a>>3 == b>>3 }))
	}
	return fnvU32(slices.Compact(sortWork))
}

func sortStable(input []uint32) uint64 {
	copy(sortWork, input)
	slices.SortStableFunc(sortWork, func(a, b uint32) int {
		return cmp.Compare(a>>22, b>>22)
	})
	return fnvU32(sortWork)
}

func sortLowerBound() uint64 {
	for i, id := range sortRandom {
		key := uint64(id) + uint64(i&1)
		sortWork[i] = uint32(sort.Search(len(sortSorted), func(j int) bool {
			return uint64(sortSorted[j]) >= key
		}))
	}
	return fnvU32(sortWork)
}

func sortEqualRange() uint64 {
	group := func(id uint32) uint64 { return uint64(id>>17) * 2 }
	hash := uint64(fnvOffset)
	for i, id := range sortRandom {
		key := group(id) + uint64(i&1)
		first := sort.Search(len(sortSorted), func(j int) bool { return group(sortSorted[j]) >= key })
		end := first
		limit := first + min(8, len(sortSorted)-first)
		for end < limit && group(sortSorted[end]) == key {
			end++
		}
		if end == limit && end < len(sortSorted) {
			end = limit + sort.Search(len(sortSorted)-limit, func(j int) bool {
				return group(sortSorted[limit+j]) > key
			})
		}
		hash = fnvStep(hash, uint64(first)<<32|uint64(end))
	}
	return hash
}

// ---- bits ------------------------------------------------------------------

var bitsValues []uint64

func bitsSetup(scale float64) {
	n := scaled(scale, 4000000)
	bitsValues = fillVarints(n, 11)
	for _, w := range workloads {
		if len(w.name) > 5 && w.name[:5] == "bits/" {
			w.items, w.bytes = uint64(n), uint64(n)*8
		}
	}
}

func bitsCountOnes() uint64 {
	total := uint64(0)
	for _, v := range bitsValues {
		total += uint64(bits.OnesCount64(v))
	}
	return total
}

func bitsZeros() uint64 {
	total := uint64(0)
	for _, v := range bitsValues {
		total += uint64(bits.LeadingZeros64(v)) + uint64(bits.TrailingZeros64(v))<<8 + uint64(bits.Len64(v))<<16
	}
	return total
}

func bitsReverse() uint64 {
	acc := uint64(fnvOffset)
	for _, v := range bitsValues {
		acc = bits.Reverse64(acc^v) + bits.ReverseBytes64(acc)
	}
	return acc
}

func bitsRotate() uint64 {
	acc := uint64(fnvOffset)
	for _, v := range bitsValues {
		count := uint32(v)
		acc = bits.RotateLeft64(acc^v, int(count%64)) + uint64(bits.RotateLeft32(uint32(acc), -int((count>>7)%32)))
	}
	return acc
}

func bitsCarry() uint64 {
	acc := uint64(fnvOffset)
	carry, borrow := uint64(0), uint64(0)
	for _, v := range bitsValues {
		var sum, difference uint64
		sum, carry = bits.Add64(acc, v, carry)
		difference, borrow = bits.Sub64(v, sum, borrow)
		acc = sum ^ (difference >> 1)
	}
	return acc + carry + 2*borrow
}

func bitsMulWide() uint64 {
	acc := uint64(fnvOffset)
	for _, v := range bitsValues {
		high, low := bits.Mul64(acc|1, v^11400714819323198485)
		acc = high ^ low
	}
	return acc
}

// ---- varint ----------------------------------------------------------------

var varintValues []uint64
var varintBytes, varintReference []byte

func varintSetup(scale float64) {
	n := scaled(scale, 1000000)
	varintValues = fillVarints(n, 2)
	varintBytes = make([]byte, n*10)
	varintReference = make([]byte, 0, n*10)
	for _, v := range varintValues {
		varintReference = binary.AppendUvarint(varintReference, v)
	}
	for _, w := range workloads {
		if len(w.name) > 7 && w.name[:7] == "varint/" {
			w.items, w.bytes = uint64(n), uint64(len(varintReference))
		}
	}
}

func varintEncode() uint64 {
	at := 0
	for _, v := range varintValues {
		at += binary.PutUvarint(varintBytes[at:], v)
	}
	return fnvBytes(varintBytes[:at])
}

func varintDecode() uint64 {
	at := 0
	acc := uint64(fnvOffset)
	for range varintValues {
		v, n := binary.Uvarint(varintReference[at:])
		if n <= 0 {
			return 0
		}
		acc = fnvStep(acc, v)
		at += n
	}
	if at != len(varintReference) {
		return 0
	}
	return acc
}

func varintDecodeSigned() uint64 {
	at := 0
	acc := uint64(fnvOffset)
	for range varintValues {
		v, n := binary.Varint(varintReference[at:])
		if n <= 0 {
			return 0
		}
		acc = fnvStep(acc, uint64(v))
		at += n
	}
	if at != len(varintReference) {
		return 0
	}
	return acc
}

// ---- encoding --------------------------------------------------------------

var raw, base64Text, hexText, decoded, percentRaw []byte
var percentText string

func encodingSetup(scale float64) {
	n := scaled(scale, 16<<20)
	m := scaled(scale, 4<<20)
	raw = fillBytes(n, 3)
	base64Text = make([]byte, base64.StdEncoding.EncodedLen(n))
	base64.StdEncoding.Encode(base64Text, raw)
	hexText = make([]byte, hex.EncodedLen(n))
	hex.Encode(hexText, raw)
	decoded = make([]byte, n)
	percentRaw = fillPercent(m, 4)
	for _, w := range workloads {
		if len(w.name) > 9 && w.name[:9] == "encoding/" {
			w.items, w.bytes = uint64(n), uint64(n)
			if w.name == "encoding/percent_encode" {
				w.items, w.bytes = uint64(m), uint64(m)
			}
		}
	}
}

func base64Encode() uint64 {
	base64.StdEncoding.Encode(base64Text, raw)
	return fnvBytes(base64Text)
}

func base64Decode() uint64 {
	n, err := base64.StdEncoding.Decode(decoded, base64Text)
	if err != nil {
		return 0
	}
	return fnvBytes(decoded[:n])
}

func hexEncode() uint64 {
	hex.Encode(hexText, raw)
	return fnvBytes(hexText)
}

func hexDecode() uint64 {
	n, err := hex.Decode(decoded, hexText)
	if err != nil {
		return 0
	}
	return fnvBytes(decoded[:n])
}

func percentEncode() uint64 {
	// QueryEscape allocates its result; the Oak side writes into caller
	// storage. The allocation is part of what Go users pay.
	percentText = url.QueryEscape(string(percentRaw))
	return fnvBytes([]byte(percentText))
}

// ---- hash ------------------------------------------------------------------

var hashInput []byte
var castagnoli = crc32.MakeTable(crc32.Castagnoli)

func hashSetup(scale float64) {
	n := scaled(scale, 32<<20)
	hashInput = fillBytes(n, 5)
	for _, w := range workloads {
		if len(w.name) > 5 && w.name[:5] == "hash/" {
			w.items, w.bytes = uint64(n), uint64(n)
		}
	}
}

func sha256Run() uint64 {
	digest := sha256.Sum256(hashInput)
	return fnvBytes(digest[:])
}

func crc32cRun() uint64 { return uint64(crc32.Checksum(hashInput, castagnoli)) }

// ---- random ----------------------------------------------------------------

var drawCount uint64

type xoshiro struct{ s0, s1, s2, s3 uint64 }

func splitmix64Next(state uint64) uint64 {
	z := state + 11400714819323198485
	z = (z ^ (z >> 30)) * 13787848793156543929
	z = (z ^ (z >> 27)) * 10723151780598845931
	return z ^ (z >> 31)
}

func seedXoshiro(seed uint64) xoshiro {
	golden := uint64(11400714819323198485)
	a := seed + golden
	return xoshiro{splitmix64Next(seed), splitmix64Next(a), splitmix64Next(a + golden), splitmix64Next(a + golden + golden)}
}

func (x *xoshiro) next() uint64 {
	result := bits.RotateLeft64(x.s1*5, 7) * 9
	t := x.s1 << 17
	x.s2 ^= x.s0
	x.s3 ^= x.s1
	x.s1 ^= x.s2
	x.s0 ^= x.s3
	x.s2 ^= t
	x.s3 = bits.RotateLeft64(x.s3, 45)
	return result
}

func randomSetup(scale float64) {
	drawCount = uint64(scaled(scale, 100000000))
	for _, w := range workloads {
		if len(w.name) > 7 && w.name[:7] == "random/" {
			w.items, w.bytes = drawCount, drawCount*8
		}
	}
}

func xoshiroRun() uint64 {
	state := seedXoshiro(6)
	var acc uint64
	for i := uint64(0); i < drawCount; i++ {
		acc ^= state.next()
	}
	return acc
}

func pcgRun() uint64 {
	state := rand.NewPCG(6, 6)
	var acc uint64
	for i := uint64(0); i < drawCount; i++ {
		acc ^= state.Uint64()
	}
	return acc
}

// ---- uuid ------------------------------------------------------------------

var uuidCount int
var uuidText, uuidRaw, uuidCorpusText, uuidOut []byte

func uuidSetup(scale float64) {
	uuidCount = scaled(scale, 1000000)
	uuidText = make([]byte, uuidCount*36)
	uuidRaw = fillBytes(uuidCount*16, 8)
	uuidCorpusText = make([]byte, uuidCount*36)
	uuidOut = make([]byte, uuidCount*16)
	for i := 0; i < uuidCount; i++ {
		uuidEncode(uuidCorpusText[i*36:i*36+36], uuidRaw[i*16:i*16+16])
	}
	for _, w := range workloads {
		switch w.name {
		case "uuid/v7_format", "uuid/format", "uuid/format_simd":
			w.items, w.bytes = uint64(uuidCount), uint64(uuidCount)*36
		case "uuid/parse", "uuid/v4", "uuid/v7_monotonic", "uuid/v4_batch", "uuid/v7_monotonic_batch":
			w.items, w.bytes = uint64(uuidCount), uint64(uuidCount)*16
		}
	}
}

// uuidEncode writes the 8-4-4-4-12 form the way github.com/google/uuid does:
// encoding/hex over the five groups.
func uuidEncode(dst, raw []byte) {
	hex.Encode(dst[0:8], raw[0:4])
	dst[8] = '-'
	hex.Encode(dst[9:13], raw[4:6])
	dst[13] = '-'
	hex.Encode(dst[14:18], raw[6:8])
	dst[18] = '-'
	hex.Encode(dst[19:23], raw[8:10])
	dst[23] = '-'
	hex.Encode(dst[24:36], raw[10:16])
}

// uuidHexValues maps a character to its hexadecimal value, 255 for others
// (the table github.com/google/uuid parses with).
var uuidHexValues = func() (t [256]byte) {
	for i := range t {
		t[i] = 255
	}
	for i := 0; i < 10; i++ {
		t['0'+i] = byte(i)
	}
	for i := 0; i < 6; i++ {
		t['a'+i] = byte(10 + i)
		t['A'+i] = byte(10 + i)
	}
	return t
}()

var uuidTextOffsets = [16]int{0, 2, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 30, 32, 34}

// uuidDecode parses exactly the 36-character hyphenated form.
func uuidDecode(dst, text []byte) bool {
	if len(text) != 36 || text[8] != '-' || text[13] != '-' || text[18] != '-' || text[23] != '-' {
		return false
	}
	for i, x := range uuidTextOffsets {
		hi, lo := uuidHexValues[text[x]], uuidHexValues[text[x+1]]
		if hi == 255 || lo == 255 {
			return false
		}
		dst[i] = hi<<4 | lo
	}
	return true
}

func uuidFormat() uint64 {
	for i := 0; i < uuidCount; i++ {
		uuidEncode(uuidText[i*36:i*36+36], uuidRaw[i*16:i*16+16])
	}
	return fnvBytes(uuidText)
}

func uuidParse() uint64 {
	for i := 0; i < uuidCount; i++ {
		if !uuidDecode(uuidOut[i*16:i*16+16], uuidCorpusText[i*36:i*36+36]) {
			return 0
		}
	}
	return fnvBytes(uuidOut)
}

// Version 4 as stdlib/uuid.oak lays it out: two xoshiro words big-endian,
// then the version and the RFC variant.
func uuidV4() uint64 {
	state := seedXoshiro(9)
	for i := 0; i < uuidCount; i++ {
		raw := uuidOut[i*16 : i*16+16]
		binary.BigEndian.PutUint64(raw[0:8], state.next())
		binary.BigEndian.PutUint64(raw[8:16], state.next())
		raw[6] = raw[6]&0x0F | 0x40
		raw[8] = raw[8]&0x3F | 0x80
	}
	return fnvBytes(uuidOut)
}

const lowerHex = "0123456789abcdef"

// The same layout as stdlib/uuid.oak: 48-bit millisecond timestamp, eight
// bytes then two bytes of xoshiro output written big-endian, version 7 and
// the RFC variant stamped afterwards.
func uuidV7Format() uint64 {
	state := seedXoshiro(7)
	var raw [16]byte
	at := 0
	for i := 0; i < uuidCount; i++ {
		millis := uint64(1700000000000) + uint64(i)
		for j := 0; j < 6; j++ {
			raw[j] = byte(millis >> (8 * (5 - j)))
		}
		binary.BigEndian.PutUint64(raw[6:14], state.next())
		binary.BigEndian.PutUint16(raw[14:16], uint16(state.next()))
		raw[6] = raw[6]&0x0F | 0x70
		raw[8] = raw[8]&0x3F | 0x80
		for j := 0; j < 16; j++ {
			uuidText[at] = lowerHex[raw[j]>>4]
			uuidText[at+1] = lowerHex[raw[j]&15]
			at += 2
			if j == 3 || j == 5 || j == 7 || j == 9 {
				uuidText[at] = '-'
				at++
			}
		}
	}
	return fnvBytes(uuidText[:at])
}

// The monotonic generator of stdlib/uuid.oak (RFC 9562 section 6.2, a 42-bit
// counter after the timestamp): a later clock reading reseeds the counter
// with 41 random bits, anything else increments it, and a full counter
// carries into the timestamp. Eight values per millisecond.
func uuidV7Monotonic() uint64 {
	state := seedXoshiro(10)
	var lastMillis, counter uint64
	for i := 0; i < uuidCount; i++ {
		now := uint64(1700000000000) + uint64(i/8)
		seed := state.next()
		tail := state.next() >> 32
		switch {
		case now > lastMillis:
			lastMillis, counter = now, seed&(1<<41-1)
		case counter < 1<<42-1:
			counter++
		default:
			lastMillis, counter = lastMillis+1, seed&(1<<41-1)
		}
		raw := uuidOut[i*16 : i*16+16]
		binary.BigEndian.PutUint64(raw[0:8], lastMillis<<16|0x7000|counter>>30)
		binary.BigEndian.PutUint64(raw[8:16], 1<<63|(counter&(1<<30-1))<<32|tail)
	}
	return fnvBytes(uuidOut)
}

// ---- strings ---------------------------------------------------------------

var utf8Text, decimalText, decimalOut []byte
var decimalValues []uint64
var matchRows []string
var endPattern = "é/oak"

type stringOrderCorpus struct {
	key   string
	rows  []string
	bytes uint64
}

func newStringOrderCorpus(scale float64, width int) stringOrderCorpus {
	key := []byte(strings.Repeat("m", width))
	copy(key[2:], "é")
	count := scaled(scale, 16384)
	rows := make([]byte, count*width)
	for i := range count {
		row := rows[i*width : (i+1)*width]
		copy(row, key)
		switch i % 4 {
		case 2:
			row[0] = 'a'
		case 3:
			row[width-1] = 'z'
		}
	}
	storage := string(rows)
	c := stringOrderCorpus{key: string(key), rows: make([]string, count)}
	for i := range c.rows {
		n := width
		if i%4 == 1 {
			n--
		}
		c.rows[i] = storage[i*width : i*width+n]
		c.bytes += uint64(n)
	}
	return c
}

func (c stringOrderCorpus) run() uint64 {
	var sum uint64
	for _, row := range c.rows {
		sum = 31*sum + uint64(strings.Compare(row, c.key)+1)
	}
	return sum
}

var shortOrder, longOrder stringOrderCorpus

type utf16Corpus struct {
	text string
	out  []uint16
}

func newUTF16Corpus(scale float64, pattern string) utf16Corpus {
	text := strings.Repeat(pattern, max(1, scaled(scale, 128<<10)/len(pattern)))
	want := utf16.Encode([]rune(text))
	corpus := utf16Corpus{text, make([]uint16, len(want))}
	corpus.convert()
	if !slices.Equal(corpus.out, want) {
		panic("incorrect UTF-16 output")
	}
	return corpus
}

func (c utf16Corpus) convert() uint64 {
	if !utf8.ValidString(c.text) {
		panic("invalid benchmark input")
	}
	out := c.out[:0]
	for _, r := range c.text {
		out = utf16.AppendRune(out, r)
	}
	if len(out) != len(c.out) {
		panic("incorrect UTF-16 length")
	}
	return uint64(len(out))<<32 | uint64(out[len(out)-1])
}

var asciiUTF16, shortASCIIUTF16, mixedUTF16, supplementaryUTF16 utf16Corpus
var supplementaryRunes []rune

func supplementaryUTF32() uint64 {
	text := supplementaryUTF16.text
	if !utf8.ValidString(text) {
		panic("invalid benchmark input")
	}
	n := 0
	for _, r := range text {
		supplementaryRunes[n] = r
		n++
	}
	if n != len(supplementaryRunes) {
		panic("incorrect UTF-32 length")
	}
	return uint64(n)<<32 | uint64(supplementaryRunes[n-1])
}

func stringsSetup(scale float64) {
	shortOrder = newStringOrderCorpus(scale, 15)
	longOrder = newStringOrderCorpus(scale, 257)
	asciiUTF16 = newUTF16Corpus(scale, "A")
	shortASCIIUTF16 = newUTF16Corpus(scale, "aaλ")
	mixedUTF16 = newUTF16Corpus(scale, "hello λ世🙂!")
	supplementaryUTF16 = newUTF16Corpus(scale, "🙂🚀🧭🌍")
	want := []rune(supplementaryUTF16.text)
	supplementaryRunes = make([]rune, len(want))
	supplementaryUTF32()
	if !slices.Equal(supplementaryRunes, want) {
		panic("incorrect UTF-32 output")
	}
	matchRows = make([]string, scaled(scale, 16384))
	row := []byte(strings.Repeat("é", 512))
	for i := range matchRows {
		at := 0
		if i%2 != 0 {
			at = len(row) - len(endPattern)
		}
		copy(row[at:], endPattern)
		if i%4 >= 2 {
			row[at+len(endPattern)-1] = 'x'
		}
		matchRows[i] = string(row)
		copy(row[at:], "ééé")
	}
	utf8Text = fillUTF8(scaled(scale, 32<<20), 8)
	n := scaled(scale, 1000000)
	decimalValues = fillDecimals(n, 9)
	decimalText = writeDecimals(decimalValues)
	decimalOut = make([]byte, 0, n*21)
	for _, w := range workloads {
		switch w.name {
		case "strings/utf16_ascii":
			w.items, w.bytes = uint64(len(asciiUTF16.text)), uint64(len(asciiUTF16.text))
		case "strings/utf16_short_ascii_runs":
			w.items, w.bytes = uint64(len(shortASCIIUTF16.text)), uint64(len(shortASCIIUTF16.text))
		case "strings/utf16_mixed":
			w.items, w.bytes = uint64(len(mixedUTF16.text)), uint64(len(mixedUTF16.text))
		case "strings/utf16_supplementary", "strings/utf32_supplementary":
			w.items, w.bytes = uint64(len(supplementaryUTF16.text)), uint64(len(supplementaryUTF16.text))
		case "strings/match_ends":
			w.items, w.bytes = uint64(len(matchRows)), uint64(len(matchRows)*len(endPattern))
		case "strings/index_rune":
			w.items, w.bytes = uint64(len(matchRows)), uint64(len(matchRows))*uint64(len(matchRows[0]))
		case "strings/order_short":
			w.items, w.bytes = uint64(len(shortOrder.rows)), shortOrder.bytes
		case "strings/order_long":
			w.items, w.bytes = uint64(len(longOrder.rows)), longOrder.bytes
		case "strings/utf8_validate", "strings/utf8_scan":
			w.items, w.bytes = uint64(len(utf8Text)), uint64(len(utf8Text))
		case "strings/parse_u64", "strings/append_u64":
			w.items, w.bytes = uint64(n), uint64(len(decimalText))
		}
	}
}

func matchEnds() uint64 {
	var sum uint64
	for i, row := range matchRows {
		var hit bool
		if i%2 == 0 {
			hit = strings.HasPrefix(row, endPattern)
		} else {
			hit = strings.HasSuffix(row, endPattern)
		}
		sum *= 31
		if hit {
			sum++
		}
	}
	return sum
}

func indexRune() uint64 {
	targets := [...]rune{'/', 'x', 'é', 'ê'}
	var sum uint64
	for i, row := range matchRows {
		sum = 31*sum + uint64(strings.IndexRune(row, targets[(i/4)%4])+1)
	}
	return sum
}

func utf8Validate() uint64 {
	if utf8.Valid(utf8Text) {
		return 1
	}
	return 0
}

func utf8Scan() uint64 {
	var acc uint64
	for at := 0; at < len(utf8Text); {
		r, width := utf8.DecodeRune(utf8Text[at:])
		if r == utf8.RuneError && width <= 1 {
			return 0
		}
		acc += uint64(r)
		at += width
	}
	return acc
}

func parseU64() uint64 {
	acc := uint64(fnvOffset)
	start := 0
	for at := 0; at < len(decimalText); at++ {
		if decimalText[at] == '\n' {
			v, err := strconv.ParseUint(string(decimalText[start:at]), 10, 64)
			if err != nil {
				v = 0
			}
			acc = (acc ^ v) * fnvPrime
			start = at + 1
		}
	}
	return acc
}

func appendU64() uint64 {
	decimalOut = decimalOut[:0]
	for _, v := range decimalValues {
		decimalOut = strconv.AppendUint(decimalOut, v, 10)
		decimalOut = append(decimalOut, '\n')
	}
	return fnvBytes(decimalOut)
}

// ---- strconv ---------------------------------------------------------------

// The strconv workloads read the corpus the strings decimal workloads use.
func strconvSetup(scale float64) {
	n := scaled(scale, 1000000)
	decimalValues = fillDecimals(n, 9)
	decimalText = writeDecimals(decimalValues)
	decimalOut = make([]byte, 0, n*21)
	for _, w := range workloads {
		if strings.HasPrefix(w.name, "strconv/") {
			w.items, w.bytes = uint64(n), uint64(len(decimalText))
		}
	}
}

func parseI64() uint64 {
	acc := uint64(fnvOffset)
	start := 0
	for at := 0; at < len(decimalText); at++ {
		if decimalText[at] == '\n' {
			v, err := strconv.ParseInt(string(decimalText[start:at]), 10, 64)
			if err != nil {
				v = 0
			}
			acc = (acc ^ uint64(v)) * fnvPrime
			start = at + 1
		}
	}
	return acc
}

func appendI64() uint64 {
	decimalOut = decimalOut[:0]
	for _, v := range decimalValues {
		decimalOut = strconv.AppendInt(decimalOut, int64(v), 10)
		decimalOut = append(decimalOut, '\n')
	}
	return fnvBytes(decimalOut)
}

// ---- time ------------------------------------------------------------------

const rfcLayout = "2006-01-02T15:04:05.000000000Z07:00"

var instants []int64
var rfcText, rfcReference []byte

func timeSetup(scale float64) {
	n := scaled(scale, 1000000)
	instants = fillInstants(n, 10)
	rfcText = make([]byte, 0, n*30)
	rfcReference = make([]byte, 0, n*30)
	for _, nanos := range instants {
		rfcReference = time.Unix(0, nanos).UTC().AppendFormat(rfcReference, rfcLayout)
	}
	for _, w := range workloads {
		if len(w.name) > 5 && w.name[:5] == "time/" {
			w.items, w.bytes = uint64(n), uint64(len(rfcReference))
		}
	}
}

func formatRFC3339() uint64 {
	rfcText = rfcText[:0]
	for _, nanos := range instants {
		rfcText = time.Unix(0, nanos).UTC().AppendFormat(rfcText, rfcLayout)
	}
	return fnvBytes(rfcText)
}

func parseRFC3339() uint64 {
	acc := uint64(fnvOffset)
	for at := 0; at+30 <= len(rfcReference); at += 30 {
		t, err := time.Parse(time.RFC3339Nano, string(rfcReference[at:at+30]))
		if err != nil {
			return 0
		}
		acc = (acc ^ uint64(t.UnixNano())) * fnvPrime
	}
	return acc
}

// Parse the same URI, validate its bracketed address, and hash the same
// host and path lengths as the Oak public parser. The corpus excludes zones.
func parseIPv6URLs(urls []string) uint64 {
	checksum := uint64(fnvOffset)
	for _, text := range urls {
		size := 0
		if u, err := url.Parse(text); err == nil {
			host := u.Hostname()
			if ip, err := netip.ParseAddr(host); err == nil && ip.Is6() {
				size = 1 + len(host) + 2 + len(u.Path) // host range includes brackets
			}
		}
		checksum = (checksum ^ uint64(size)) * fnvPrime
	}
	return checksum
}

// Independent reference for the search workload, summing positions directly from each byte.
func sumBitPositions(data []byte, invert byte) uint64 {
	var sum uint64
	for i, b := range data {
		b ^= invert
		if i == len(data)-1 {
			b &= 0x1f
		}
		for b != 0 {
			sum += uint64(i*8 + bits.TrailingZeros8(b) + 1)
			b &= b - 1
		}
	}
	return sum
}

func init() {
	var ascii string
	var graphemeCount *workload
	graphemeCount = register("grapheme/count_ascii_crlf", "go", func(scale float64) {
		ascii = strings.Repeat("ready 12345678\r\n", scaled(scale, 4096))
		graphemeCount.items = uint64(len(ascii))
		graphemeCount.bytes = graphemeCount.items
	}, func() uint64 {
		return uint64(len(ascii) - strings.Count(ascii, "\r\n"))
	})

	var urls []string
	var parseURLs *workload
	parseURLs = register("url/parse_ipv6", "go", func(scale float64) {
		urls = make([]string, scaled(scale, 1<<16))
		parseURLs.items, parseURLs.bytes = uint64(len(urls)), 0
		for i := range urls {
			urls[i] = ipv6URL(i)
			parseURLs.bytes += uint64(len(urls[i]))
		}
	}, func() uint64 { return parseIPv6URLs(urls) })

	var bitsetData, sparseSet, sparseClear []byte
	bitsetSetup := func(scale float64) {
		n := scaled(scale, 1<<20)
		bitsetData = fillBytes(n, 42)
		bitsetData[n-1] |= 0xe0
		sparseSet = make([]byte, n)
		for i := 0; i < n; i += 4096 {
			sparseSet[i] = 1 << ((i / 4096) % 8)
		}
		sparseSet[n-1] ^= 0xe0
		sparseClear = make([]byte, n)
		for i, b := range sparseSet {
			sparseClear[i] = ^b
		}
		for _, w := range workloads {
			if strings.HasPrefix(w.name, "bitset/") {
				w.bytes = uint64(n)
				w.items = w.bytes*8 - 3
			}
		}
	}
	register("bitset/count", "go", bitsetSetup, func() uint64 {
		last := len(bitsetData) - 1
		total := bits.OnesCount8(bitsetData[last] & 0x1f)
		for _, b := range bitsetData[:last] {
			total += bits.OnesCount8(b)
		}
		return uint64(total)
	})
	register("bitset/find_set", "go", bitsetSetup, func() uint64 { return sumBitPositions(sparseSet, 0) })
	register("bitset/find_clear", "go", bitsetSetup, func() uint64 { return sumBitPositions(sparseClear, 255) })
	register("sort/random", "go", sortSetup, func() uint64 { return sortRun(sortRandom) })
	register("sort/sorted", "go", sortSetup, func() uint64 { return sortRun(sortSorted) })
	register("sort/reversed", "go", sortSetup, func() uint64 { return sortRun(sortReversed) })
	register("sort/lower_bound_by", "go", sortSetup, sortLowerBound)
	register("sort/first_true", "go", sortSetup, sortLowerBound)
	register("sort/dedup_unique", "go", sortSetup, func() uint64 { return sortDedup(false) })
	register("sort/dedup_groups", "go", sortSetup, func() uint64 { return sortDedup(true) })
	register("sort/stable_random", "go", sortSetup, func() uint64 { return sortStable(sortRecords) })
	register("sort/stable_sorted", "go", sortSetup, func() uint64 { return sortStable(sortOrderedRecords) })
	register("sort/equal_range_by", "go", sortSetup, sortEqualRange)
	register("bits/count_ones", "go", bitsSetup, bitsCountOnes)
	register("bits/zeros", "go", bitsSetup, bitsZeros)
	register("bits/reverse", "go", bitsSetup, bitsReverse)
	register("bits/rotate", "go", bitsSetup, bitsRotate)
	register("bits/carry", "go", bitsSetup, bitsCarry)
	register("bits/mul_wide", "go", bitsSetup, bitsMulWide)
	register("protobuf/put_fixed64", "go", protobufSetup, putFixed64)
	register("protobuf/next_bytes", "go", protobufSetup, nextBytes)
	register("varint/encode", "go", varintSetup, varintEncode)
	register("varint/decode", "go", varintSetup, varintDecode)
	register("varint/decode_signed", "go", varintSetup, varintDecodeSigned)
	register("encoding/base64_encode", "go", encodingSetup, base64Encode)
	register("encoding/base64_decode", "go", encodingSetup, base64Decode)
	register("encoding/hex_encode", "go", encodingSetup, hexEncode)
	register("encoding/hex_decode", "go", encodingSetup, hexDecode)
	register("encoding/percent_encode", "go", encodingSetup, percentEncode)
	register("hash/sha256", "go", hashSetup, sha256Run)
	register("hash/crc32c", "go", hashSetup, crc32cRun)
	register("random/xoshiro", "go", randomSetup, xoshiroRun)
	register("random/pcg", "go", randomSetup, pcgRun)
	register("uuid/v7_format", "go", uuidSetup, uuidV7Format)
	register("uuid/format", "go", uuidSetup, uuidFormat)
	register("uuid/format_simd", "go", uuidSetup, uuidFormat)
	register("uuid/parse", "go", uuidSetup, uuidParse)
	register("uuid/v4", "go", uuidSetup, uuidV4)
	register("uuid/v7_monotonic", "go", uuidSetup, uuidV7Monotonic)
	// The batch workloads produce the same bytes; the Go loops are already
	// one call over the whole buffer.
	register("uuid/v4_batch", "go", uuidSetup, uuidV4)
	register("uuid/v7_monotonic_batch", "go", uuidSetup, uuidV7Monotonic)
	register("strings/match_ends", "go", stringsSetup, matchEnds)
	register("strings/index_rune", "go", stringsSetup, indexRune)
	register("strings/order_short", "go", stringsSetup, func() uint64 { return shortOrder.run() })
	register("strings/order_long", "go", stringsSetup, func() uint64 { return longOrder.run() })
	register("strings/utf16_ascii", "go", stringsSetup, func() uint64 { return asciiUTF16.convert() })
	register("strings/utf16_short_ascii_runs", "go", stringsSetup, func() uint64 { return shortASCIIUTF16.convert() })
	register("strings/utf16_mixed", "go", stringsSetup, func() uint64 { return mixedUTF16.convert() })
	register("strings/utf16_supplementary", "go", stringsSetup, func() uint64 { return supplementaryUTF16.convert() })
	register("strings/utf32_supplementary", "go", stringsSetup, supplementaryUTF32)
	register("strings/utf8_validate", "go", stringsSetup, utf8Validate)
	register("strings/utf8_scan", "go", stringsSetup, utf8Scan)
	register("strings/parse_u64", "go", stringsSetup, parseU64)
	register("strings/append_u64", "go", stringsSetup, appendU64)
	register("strconv/parse_u64", "go", strconvSetup, parseU64)
	register("strconv/parse_i64", "go", strconvSetup, parseI64)
	register("strconv/format_u64", "go", strconvSetup, appendU64)
	register("strconv/format_i64", "go", strconvSetup, appendI64)
	register("time/format_rfc3339", "go", timeSetup, formatRFC3339)
	register("time/parse_rfc3339", "go", timeSetup, parseRFC3339)
	register("normalize/nfc", "go", normalizeSetup, normalizeNFC)
	register("normalize/nfd", "go", normalizeSetup, normalizeNFD)
	register("normalize/is_nfc_ascii", "go", normalizeSetup, normalizeIsNFCASCII)
	register("cmp/sort_compare", "go", cmpSetup, cmpSortCompare)
	register("cmp/sort_total_f64", "go", cmpSetup, cmpSortTotal)
	register("cmp/clamp", "go", cmpSetup, cmpClamp)
}
