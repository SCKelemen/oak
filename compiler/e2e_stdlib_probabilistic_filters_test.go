package compiler

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"hash/fnv"
	"math"
	"math/bits"
	"math/rand"
	"sort"
	"strings"
	"testing"
)

// End-to-end tests of the probabilistic/filters package
// (stdlib/probabilistic/filters*.oak). Every test compiles an Oak program
// through the C backend, runs it, and compares its standard output byte for
// byte with what a Go model of the filter produces for the same operations:
// one outcome byte per operation and the complete filter storage at every
// checkpoint. The models are written from the papers, not from the Oak
// source, and where the structure allows it they use a different
// representation (bit and counter arrays, a closed form for the probe
// sequence, a canonical-layout builder for the quotient filter), so storage
// equality is a statement about the algorithm rather than about two copies
// of one program. Because the compiled program and the model agree on every
// byte, the semantic checks (no false negatives, false-positive rates,
// multiset invariants) are made once, on the model, in Go.

// ---- shared arithmetic ------------------------------------------------------

const pfGolden = 0x9E3779B97F4A7C15

// pfMix is the SplitMix64 finalizer; TestProbabilisticFiltersMixVectors pins
// it to the published SplitMix64 outputs.
func pfMix(x uint64) uint64 {
	x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9
	x = (x ^ (x >> 27)) * 0x94D049BB133111EB
	return x ^ (x >> 31)
}

func pfKey(seed uint64, i uint32) uint64 { return pfMix(seed + uint64(i)*pfGolden) }

func pfReduce(x, n uint32) uint32 { return uint32((uint64(x) * uint64(n)) >> 32) }

func pfStride(g uint64) uint64 { return (((g >> 32) | (g << 32)) * pfGolden) | 1 }

// pfProbe is the closed form of enhanced double hashing: the i-th probe
// value is g + i d + (i^3 - i) / 6 in the 2^64 ring (Dillinger and Manolios
// 2004, section 5.2), where the Oak code runs the recurrence x += y, y += i.
func pfProbe(g, d uint64, i uint32) uint64 {
	n := uint64(i)
	return g + n*d + (n*n*n-n)/6
}

const (
	pfOkFalse = 0
	pfOkTrue  = 1
	pfErr     = 16 // plus the error code

	pfInvalidConfig      = 1
	pfStorageTooSmall    = 2
	pfIncompatible       = 3
	pfNotPresent         = 4
	pfFull               = 5
	pfScratchTooSmall    = 6
	pfConstructionFailed = 7
)

func pfBool(b bool) byte {
	if b {
		return pfOkTrue
	}
	return pfOkFalse
}

// pfModel is a filter as the tests see it: operations return the outcome
// byte the Oak harness prints, and image is the storage, little-endian.
type pfModel interface {
	add(key uint64) byte
	contains(key uint64) byte
	remove(key uint64) byte
	image() []byte
}

func pfWords(words []uint64) []byte {
	out := make([]byte, 8*len(words))
	for i, w := range words {
		binary.LittleEndian.PutUint64(out[8*i:], w)
	}
	return out
}

func pfCells16(cells []uint16) []byte {
	out := make([]byte, 2*len(cells))
	for i, c := range cells {
		binary.LittleEndian.PutUint16(out[2*i:], c)
	}
	return out
}

// ---- classic Bloom ----------------------------------------------------------

// pfBloom keeps one bool per bit; the image packs them into words.
type pfBloom struct {
	words, probes uint32
	seed          uint64
	bit           []bool
	spare         int // words beyond cfg.words the storage carries, untouched
}

func newPfBloom(words, probes uint32, seed uint64) *pfBloom {
	return &pfBloom{words: words, probes: probes, seed: seed, bit: make([]bool, int(words)*64)}
}

func (m *pfBloom) positions(key uint64) []int {
	g := pfMix(key ^ m.seed)
	d := pfStride(g)
	out := make([]int, m.probes)
	for i := uint32(0); i < m.probes; i++ {
		v := pfProbe(g, d, i)
		out[i] = int(pfReduce(uint32(v>>32), m.words))*64 + int(v&63)
	}
	return out
}

func (m *pfBloom) add(key uint64) byte {
	for _, p := range m.positions(key) {
		m.bit[p] = true
	}
	return pfOkTrue
}

func (m *pfBloom) contains(key uint64) byte {
	for _, p := range m.positions(key) {
		if !m.bit[p] {
			return pfOkFalse
		}
	}
	return pfOkTrue
}

func (m *pfBloom) remove(uint64) byte { panic("bloom has no remove") }

func pfPackBits(bit []bool, spare int) []byte {
	words := make([]uint64, len(bit)/64+spare)
	for i, b := range bit {
		if b {
			words[i/64] |= 1 << (i % 64)
		}
	}
	return pfWords(words)
}

func (m *pfBloom) image() []byte { return pfPackBits(m.bit, m.spare) }

// ---- blocked Bloom ----------------------------------------------------------

type pfBlocked struct {
	blocks uint32
	seed   uint64
	bit    []bool
}

func newPfBlocked(blocks uint32, seed uint64) *pfBlocked {
	return &pfBlocked{blocks: blocks, seed: seed, bit: make([]bool, int(blocks)*512)}
}

func (m *pfBlocked) positions(key uint64) [8]int {
	h := pfMix(key ^ m.seed)
	block := int(pfReduce(uint32(h>>32), m.blocks))
	f := h * pfGolden
	var out [8]int
	for lane := 0; lane < 8; lane++ {
		out[lane] = block*512 + lane*64 + int((f>>(16+6*lane))&63)
	}
	return out
}

func (m *pfBlocked) add(key uint64) byte {
	for _, p := range m.positions(key) {
		m.bit[p] = true
	}
	return pfOkTrue
}

func (m *pfBlocked) contains(key uint64) byte {
	for _, p := range m.positions(key) {
		if !m.bit[p] {
			return pfOkFalse
		}
	}
	return pfOkTrue
}

func (m *pfBlocked) remove(uint64) byte { panic("blocked bloom has no remove") }
func (m *pfBlocked) image() []byte      { return pfPackBits(m.bit, 0) }

// ---- counting Bloom ---------------------------------------------------------

// pfCounting keeps one byte per four-bit counter and removes by trial on a
// copy, where the Oak code decrements in place and rolls back.
type pfCounting struct {
	words, probes uint32
	seed          uint64
	counter       []uint8
}

func newPfCounting(words, probes uint32, seed uint64) *pfCounting {
	return &pfCounting{words: words, probes: probes, seed: seed, counter: make([]uint8, int(words)*16)}
}

func (m *pfCounting) positions(key uint64) []int {
	g := pfMix(key ^ m.seed)
	d := pfStride(g)
	out := make([]int, m.probes)
	for i := uint32(0); i < m.probes; i++ {
		v := pfProbe(g, d, i)
		out[i] = int(pfReduce(uint32(v>>32), m.words))*16 + int(v&15)
	}
	return out
}

func (m *pfCounting) add(key uint64) byte {
	exact := true
	for _, p := range m.positions(key) {
		if m.counter[p] == 15 {
			exact = false
		} else {
			m.counter[p]++
		}
	}
	return pfBool(exact)
}

func (m *pfCounting) contains(key uint64) byte {
	for _, p := range m.positions(key) {
		if m.counter[p] == 0 {
			return pfOkFalse
		}
	}
	return pfOkTrue
}

func (m *pfCounting) remove(key uint64) byte {
	trial := append([]uint8(nil), m.counter...)
	for _, p := range m.positions(key) {
		if trial[p] == 0 {
			return pfErr + pfNotPresent
		}
		if trial[p] != 15 {
			trial[p]--
		}
	}
	m.counter = trial
	return pfOkTrue
}

func (m *pfCounting) image() []byte {
	words := make([]uint64, m.words)
	for i, c := range m.counter {
		words[i/16] |= uint64(c) << (4 * (i % 16))
	}
	return pfWords(words)
}

// ---- cuckoo -----------------------------------------------------------------

// pfCuckoo keeps buckets as four 16-bit lanes and the stash as fields. The
// eviction sequence is part of the specification (the lane comes from a
// linear congruential sequence started at the key's mixed hash), so the
// model follows it; the multiset invariant below is the independent oracle.
type pfCuckoo struct {
	buckets, kicks uint32
	seed           uint64
	lane           [][4]uint16
	stashUsed      bool
	stashFp        uint16
	stashAt        uint32
	// stored counts the fingerprints a key set put in, by (fingerprint,
	// unordered bucket pair): the abstract multiset the table must hold.
	stored map[[3]uint32]int
}

func newPfCuckoo(buckets, kicks uint32, seed uint64) *pfCuckoo {
	return &pfCuckoo{buckets: buckets, kicks: kicks, seed: seed, lane: make([][4]uint16, buckets), stored: map[[3]uint32]int{}}
}

func (m *pfCuckoo) alt(index uint32, fp uint16) uint32 {
	return (index ^ uint32((uint64(fp)*0x5BD1E9955BD1E995)>>32)) & (m.buckets - 1)
}

func (m *pfCuckoo) entry(key uint64) (h uint64, fp uint16, home, other uint32) {
	h = pfMix(key ^ m.seed)
	fp = uint16(((h&0xFFFF)*65535)>>16) + 1
	home = uint32(h>>32) & (m.buckets - 1)
	return h, fp, home, m.alt(home, fp)
}

func (m *pfCuckoo) abstract(fp uint16, index uint32) [3]uint32 {
	other := m.alt(index, fp)
	if other < index {
		index, other = other, index
	}
	return [3]uint32{uint32(fp), index, other}
}

func (m *pfCuckoo) put(index uint32, fp uint16) bool {
	for i := range m.lane[index] {
		if m.lane[index][i] == 0 {
			m.lane[index][i] = fp
			return true
		}
	}
	return false
}

func (m *pfCuckoo) place(fp uint16, index uint32, chooser uint64) bool {
	if m.put(index, fp) {
		return true
	}
	at := m.alt(index, fp)
	if m.put(at, fp) {
		return true
	}
	e := chooser
	for n := uint32(0); n < m.kicks; n++ {
		e = e*6364136223846793005 + 1442695040888963407
		out := e >> 62
		m.lane[at][out], fp = fp, m.lane[at][out]
		at = m.alt(at, fp)
		if m.put(at, fp) {
			return true
		}
	}
	m.stashUsed, m.stashFp, m.stashAt = true, fp, at
	return false
}

func (m *pfCuckoo) add(key uint64) byte {
	if m.stashUsed {
		return pfErr + pfFull
	}
	h, fp, home, _ := m.entry(key)
	m.stored[m.abstract(fp, home)]++
	return pfBool(m.place(fp, home, h))
}

func (m *pfCuckoo) stashMatches(fp uint16, home, other uint32) bool {
	return m.stashUsed && m.stashFp == fp && (m.stashAt == home || m.stashAt == other)
}

func (m *pfCuckoo) contains(key uint64) byte {
	_, fp, home, other := m.entry(key)
	for _, index := range []uint32{home, other} {
		for _, l := range m.lane[index] {
			if l == fp {
				return pfOkTrue
			}
		}
	}
	return pfBool(m.stashMatches(fp, home, other))
}

func (m *pfCuckoo) remove(key uint64) byte {
	_, fp, home, other := m.entry(key)
	for _, index := range []uint32{home, other} {
		for i, l := range m.lane[index] {
			if l == fp {
				m.lane[index][i] = 0
				m.stored[m.abstract(fp, home)]--
				if m.stashUsed {
					word := uint64(m.stashFp) | uint64(m.stashAt)<<16
					m.stashUsed = false
					m.place(m.stashFp, m.stashAt, pfMix(word^m.seed))
				}
				return pfOkTrue
			}
		}
	}
	if m.stashMatches(fp, home, other) {
		m.stashUsed = false
		m.stored[m.abstract(fp, home)]--
		return pfOkTrue
	}
	return pfErr + pfNotPresent
}

func (m *pfCuckoo) image() []byte {
	words := make([]uint64, m.buckets+1)
	for i, b := range m.lane {
		words[i] = uint64(b[0]) | uint64(b[1])<<16 | uint64(b[2])<<32 | uint64(b[3])<<48
	}
	if m.stashUsed {
		words[m.buckets] = uint64(m.stashFp) | uint64(m.stashAt)<<16
	}
	return pfWords(words)
}

// check: the table and the stash hold exactly the abstract multiset, and
// every entry sits in one of its fingerprint's two buckets.
func (m *pfCuckoo) check(t *testing.T) {
	t.Helper()
	held := map[[3]uint32]int{}
	for index, bucket := range m.lane {
		for _, fp := range bucket {
			if fp != 0 {
				held[m.abstract(fp, uint32(index))]++
			}
		}
	}
	if m.stashUsed {
		if m.stashFp == 0 {
			t.Fatalf("cuckoo stash holds the empty fingerprint")
		}
		held[m.abstract(m.stashFp, m.stashAt)]++
	}
	for entry, count := range m.stored {
		if count < 0 || held[entry] != count {
			t.Fatalf("cuckoo entry %v: table holds %d, the multiset %d", entry, held[entry], count)
		}
	}
	for entry, count := range held {
		if m.stored[entry] != count {
			t.Fatalf("cuckoo entry %v: table holds %d, the multiset %d", entry, count, m.stored[entry])
		}
	}
}

// ---- quotient ---------------------------------------------------------------

// pfQuotient is the abstract multiset of fingerprints (quotient, remainder).
// Its image is not produced by simulating insertions: it lays the multiset
// out from the invariants of Bender et al. section 3.1 — runs in quotient
// order, each starting at its canonical slot or right after the previous
// run, remainders sorted within a run — so it is the same whatever the
// operation order was.
type pfQuotient struct {
	qbits, rbits uint32
	seed         uint64
	held         map[[2]uint32]int
	count        uint32
}

func newPfQuotient(qbits, rbits uint32, seed uint64) *pfQuotient {
	return &pfQuotient{qbits: qbits, rbits: rbits, seed: seed, held: map[[2]uint32]int{}}
}

func (m *pfQuotient) fingerprint(key uint64) [2]uint32 {
	h := pfMix(key ^ m.seed)
	q := uint32(h >> (64 - m.qbits))
	r := uint32(h>>(64-m.qbits-m.rbits)) & (1<<m.rbits - 1)
	return [2]uint32{q, r}
}

func (m *pfQuotient) add(key uint64) byte {
	if m.count >= (1<<m.qbits)-1 {
		return pfErr + pfFull
	}
	m.held[m.fingerprint(key)]++
	m.count++
	return pfOkTrue
}

func (m *pfQuotient) contains(key uint64) byte { return pfBool(m.held[m.fingerprint(key)] > 0) }

func (m *pfQuotient) remove(key uint64) byte {
	f := m.fingerprint(key)
	if m.held[f] == 0 {
		return pfErr + pfNotPresent
	}
	m.held[f]--
	m.count--
	return pfOkTrue
}

func (m *pfQuotient) image() []byte {
	slots := 1 << m.qbits
	runs := make([][]uint32, slots)
	for f, n := range m.held {
		for i := 0; i < n; i++ {
			runs[f[0]] = append(runs[f[0]], f[1])
		}
	}
	for _, run := range runs {
		sort.Slice(run, func(i, j int) bool { return run[i] < run[j] })
	}
	// carry[q]: how many entries of earlier quotients spill into slot q.
	// Two passes reach the fixed point because the table is never full.
	carry := make([]int, slots)
	spill := 0
	for pass := 0; pass < 2; pass++ {
		for q := 0; q < slots; q++ {
			carry[q] = spill
			spill += len(runs[q]) - 1
			if spill < 0 {
				spill = 0
			}
		}
	}
	start := 0
	for carry[start] != 0 {
		start++
	}
	cells := make([]uint16, slots+2)
	next := start // first free position, unwrapped
	for step := 0; step < slots; step++ {
		q := start + step
		run := runs[q%slots]
		if len(run) == 0 {
			continue
		}
		cells[q%slots] |= 1 // is_occupied belongs to the canonical slot
		at := q
		if next > at {
			at = next
		}
		for i, r := range run {
			cell := uint16(r << 3)
			if i > 0 {
				cell |= 2 // is_continuation
			}
			if at+i != q {
				cell |= 4 // is_shifted
			}
			cells[(at+i)%slots] |= cell
		}
		next = at + len(run)
	}
	cells[slots] = uint16(m.count)
	cells[slots+1] = uint16(m.count >> 16)
	return pfCells16(cells)
}

// ---- xor --------------------------------------------------------------------

func pfXorIndexes(block uint32, h uint64) [3]uint32 {
	return [3]uint32{
		pfReduce(uint32(h), block),
		pfReduce(uint32(h<<21|h>>43), block) + block,
		pfReduce(uint32(h<<42|h>>22), block) + 2*block,
	}
}

// pfXorBuild is Graf and Lemire's algorithms 2-4 with the queue discipline
// of the Oak code (one FIFO queue, cells scanned in index order), which
// fixes the peeling order and so the fingerprints. ok is false when the
// hypergraph does not peel.
func pfXorBuild(block uint32, seed uint64, keys []uint64) (solution []uint64, ok bool) {
	cells := 3 * block
	acc := make([]uint64, cells)
	count := make([]uint32, cells)
	for _, key := range keys {
		h := pfMix(key ^ seed)
		for _, c := range pfXorIndexes(block, h) {
			acc[c] ^= h
			count[c]++
		}
	}
	var queue []uint32
	for c := uint32(0); c < cells; c++ {
		if count[c] == 1 {
			queue = append(queue, c)
		}
	}
	type peeled struct {
		h  uint64
		at uint32
	}
	var stack []peeled
	for head := 0; head < len(queue); head++ {
		at := queue[head]
		if count[at] != 1 {
			continue
		}
		h := acc[at]
		stack = append(stack, peeled{h, at})
		for _, c := range pfXorIndexes(block, h) {
			acc[c] ^= h
			count[c]--
			if count[c] == 1 {
				queue = append(queue, c)
			}
		}
	}
	if len(stack) != len(keys) {
		return nil, false
	}
	solution = make([]uint64, cells)
	for i := len(stack) - 1; i >= 0; i-- {
		p := stack[i]
		idx := pfXorIndexes(block, p.h)
		solution[p.at] = (p.h ^ p.h>>32) ^ solution[idx[0]] ^ solution[idx[1]] ^ solution[idx[2]]
	}
	return solution, true
}

func pfXorContains(solution []uint64, block uint32, seed uint64, mask uint64, key uint64) bool {
	h := pfMix(key ^ seed)
	idx := pfXorIndexes(block, h)
	return (solution[idx[0]]^solution[idx[1]]^solution[idx[2]])&mask == (h^h>>32)&mask
}

// ---- the Oak harness ----------------------------------------------------------

const pfOakHarness = `package main

import("probabilistic/filters")
import("host")

code: (r: Result[Bool, filters.Error]): u8 {
  failed: u32 = filters.failure(r)
  failed != u32(0) ? { u8(16) + u8_trunc_u32(failed) } | filters.is_true(r) ? { u8(1) } | { u8(0) }
}

count_code: (r: Result[u32, filters.Error]): u64 = r ? | .Ok(n) => u64(n) | .Err(e) => u64(0xFFFFFFFF00000000) + u64(filters.error_code(e))

key: (seed: u64, i: u32): u64 = filters.mix64(seed + u64(i) * u64(0x9E3779B97F4A7C15))

emit: (value: u64): () {
  buf: [8]u8
  j: u32 = u32(0)
  while j < u32(8) {
    buf[j] = u8_trunc_u64((value >> u64(j * u32(8))) & u64(255))
    j = j + u32(1)
  }
  assert(host.host_write_all(host.host_stdout(), view(&buf)))
}

dump8: (cells: []u8): () {
  len(cells) > u32(0) ? { assert(host.host_write_all(host.host_stdout(), cells)) }
}

dump16: (cells: []u16): () {
  buf: [4096]u8
  at: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(cells) {
    buf[at] = u8_trunc_u16(cells[i] & u16(255))
    buf[at + u32(1)] = u8_trunc_u16(cells[i] >> u16(8))
    at = at + u32(2)
    at == u32(4096) ? {
      assert(host.host_write_all(host.host_stdout(), view(&buf)))
      at = u32(0)
    }
    i = i + u32(1)
  }
  at > u32(0) ? {
    whole: []u8 = view(&buf)
    assert(host.host_write_all(host.host_stdout(), subslice(whole, u32(0), at)))
  }
}

dump64: (words: []u64): () {
  buf: [4096]u8
  at: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(words) {
    j: u32 = u32(0)
    while j < u32(8) {
      buf[at + j] = u8_trunc_u64((words[i] >> u64(j * u32(8))) & u64(255))
      j = j + u32(1)
    }
    at = at + u32(8)
    at == u32(4096) ? {
      assert(host.host_write_all(host.host_stdout(), view(&buf)))
      at = u32(0)
    }
    i = i + u32(1)
  }
  at > u32(0) ? {
    whole: []u8 = view(&buf)
    assert(host.host_write_all(host.host_stdout(), subslice(whole, u32(0), at)))
  }
}
`

// pfScript is one generated program: a literal trace of operations, then a
// bulk phase over generated keys. Kinds: 0 add, 1 contains, 2 remove,
// 3 checkpoint (print the storage).
type pfScript struct {
	cell       string // storage element type: u64 or u16
	length     int    // storage array length
	cfgType    string
	cfg        string
	prefix     string // bloom, blocked, counting, cuckoo, quotient
	kinds      []byte
	keys       []uint64
	bulkAdd    uint32 // keys pfKey(seedA, 0..bulkAdd) added after the trace
	bulkMiss   uint32 // keys pfKey(seedB, 0..bulkMiss) queried after that
	seedA      uint64
	seedB      uint64
	bulkRemove bool // then remove the bulk keys again
}

func (s *pfScript) op(kind byte, key uint64) {
	s.kinds = append(s.kinds, kind)
	s.keys = append(s.keys, key)
}

func (s *pfScript) hasRemove() bool {
	return s.prefix == "counting" || s.prefix == "cuckoo" || s.prefix == "quotient"
}

func pfLiteral[T uint8 | uint64](name, cell string, values []T) string {
	var b strings.Builder
	fmt.Fprintf(&b, "  %s: [%d]%s = [%d]%s{ ", name, len(values), cell, len(values), cell)
	for i, v := range values {
		if i > 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(&b, "%d", v)
	}
	b.WriteString(" }\n")
	return b.String()
}

func (s *pfScript) source() string {
	if len(s.kinds) == 0 {
		s.op(3, 0)
	}
	dump := "dump64"
	if s.cell == "u16" {
		dump = "dump16"
	}
	var b strings.Builder
	b.WriteString(pfOakHarness)
	b.WriteString("main: (): i32 {\n")
	b.WriteString(pfLiteral("KINDS", "u8", s.kinds))
	b.WriteString(pfLiteral("KEYS", "u64", s.keys))
	fmt.Fprintf(&b, "  storage: [%d]%s\n  outcomes: [%d]u8\n  cfg: %s = %s\n", s.length, s.cell, len(s.kinds), s.cfgType, s.cfg)
	b.WriteString("  kinds: []u8 = view(&KINDS)\n  keys: []u64 = view(&KEYS)\n  i: u32 = u32(0)\n  while i < len(kinds) {\n    kind: u8 = kinds[i]\n")
	fmt.Fprintf(&b, "    kind == u8(0) ? { outcomes[i] = code(filters.%s_add(span(&storage), cfg, keys[i])) } |\n", s.prefix)
	fmt.Fprintf(&b, "    kind == u8(1) ? { outcomes[i] = code(filters.%s_contains(view(&storage), cfg, keys[i])) } |\n", s.prefix)
	if s.hasRemove() {
		fmt.Fprintf(&b, "    kind == u8(2) ? { outcomes[i] = code(filters.%s_remove(span(&storage), cfg, keys[i])) } |\n", s.prefix)
	}
	fmt.Fprintf(&b, "    { %s(view(&storage)) }\n    i = i + u32(1)\n  }\n  dump8(view(&outcomes))\n", dump)
	fmt.Fprintf(&b, "  stored: u32 = u32(0)\n  j: u32 = u32(0)\n  while j < u32(%d) {\n    filters.failure(filters.%s_add(span(&storage), cfg, key(u64(%d), j))) == u32(0) ? { stored = stored + u32(1) }\n    j = j + u32(1)\n  }\n", s.bulkAdd, s.prefix, s.seedA)
	fmt.Fprintf(&b, "  hits: u32 = u32(0)\n  j = u32(0)\n  while j < u32(%d) {\n    filters.is_true(filters.%s_contains(view(&storage), cfg, key(u64(%d), j))) ? { hits = hits + u32(1) }\n    j = j + u32(1)\n  }\n", s.bulkAdd, s.prefix, s.seedA)
	fmt.Fprintf(&b, "  positives: u32 = u32(0)\n  j = u32(0)\n  while j < u32(%d) {\n    filters.is_true(filters.%s_contains(view(&storage), cfg, key(u64(%d), j))) ? { positives = positives + u32(1) }\n    j = j + u32(1)\n  }\n", s.bulkMiss, s.prefix, s.seedB)
	fmt.Fprintf(&b, "  emit(u64(stored))\n  emit(u64(hits))\n  emit(u64(positives))\n  %s(view(&storage))\n", dump)
	if s.bulkRemove {
		fmt.Fprintf(&b, "  removed: u32 = u32(0)\n  j = u32(0)\n  while j < u32(%d) {\n    filters.is_true(filters.%s_remove(span(&storage), cfg, key(u64(%d), j))) ? { removed = removed + u32(1) }\n    j = j + u32(1)\n  }\n  emit(u64(removed))\n  %s(view(&storage))\n", s.bulkAdd, s.prefix, s.seedA, dump)
	}
	b.WriteString("  0\n}\n")
	return b.String()
}

// pfBulk is what the bulk phase of a script measured, read off the model.
type pfBulk struct {
	stored, hits, positives, removed uint32
}

// expected runs the script on the model and returns the byte stream the
// compiled program must print, with the bulk-phase counts.
func (s *pfScript) expected(m pfModel, afterOp func(index int)) ([]byte, pfBulk) {
	var out bytes.Buffer
	outcomes := make([]byte, len(s.kinds))
	for i, kind := range s.kinds {
		switch kind {
		case 0:
			outcomes[i] = m.add(s.keys[i])
		case 1:
			outcomes[i] = m.contains(s.keys[i])
		case 2:
			outcomes[i] = m.remove(s.keys[i])
		default:
			out.Write(m.image())
		}
		if afterOp != nil {
			afterOp(i)
		}
	}
	out.Write(outcomes)
	var bulk pfBulk
	for j := uint32(0); j < s.bulkAdd; j++ {
		if m.add(pfKey(s.seedA, j)) < pfErr {
			bulk.stored++
		}
	}
	for j := uint32(0); j < s.bulkAdd; j++ {
		if m.contains(pfKey(s.seedA, j)) == pfOkTrue {
			bulk.hits++
		}
	}
	for j := uint32(0); j < s.bulkMiss; j++ {
		if m.contains(pfKey(s.seedB, j)) == pfOkTrue {
			bulk.positives++
		}
	}
	var word [8]byte
	for _, v := range []uint32{bulk.stored, bulk.hits, bulk.positives} {
		binary.LittleEndian.PutUint64(word[:], uint64(v))
		out.Write(word[:])
	}
	out.Write(m.image())
	if s.bulkRemove {
		for j := uint32(0); j < s.bulkAdd; j++ {
			if m.remove(pfKey(s.seedA, j)) == pfOkTrue {
				bulk.removed++
			}
		}
		binary.LittleEndian.PutUint64(word[:], uint64(bulk.removed))
		out.Write(word[:])
		out.Write(m.image())
	}
	return out.Bytes(), bulk
}

func pfRunSource(t *testing.T, name, source string) []byte {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": source,
	})
	stdout, code, abnormal := buildAndRunFrom(t, name, New().WithPackageDir(root))
	if abnormal || code != 0 {
		t.Fatalf("%s exited (%d, abnormal=%v)", name, code, abnormal)
	}
	return []byte(stdout)
}

func pfCompare(t *testing.T, name string, got, want []byte) {
	t.Helper()
	if bytes.Equal(got, want) {
		return
	}
	at := 0
	for at < len(got) && at < len(want) && got[at] == want[at] {
		at++
	}
	t.Fatalf("%s: compiled output differs from the model at byte %d (lengths %d and %d)", name, at, len(got), len(want))
}

// pfRun compiles and runs the script and requires its output to equal the
// model's, byte for byte.
func pfRun(t *testing.T, name string, s *pfScript, m pfModel, afterOp func(index int)) pfBulk {
	t.Helper()
	source := s.source()
	want, bulk := s.expected(m, afterOp)
	pfCompare(t, name, pfRunSource(t, name, source), want)
	return bulk
}

// pfRateOK: the measured count of false positives is within five standard
// deviations plus ten percent of the expectation.
func pfRateOK(t *testing.T, name string, positives, queries uint32, rate float64) {
	t.Helper()
	expected := rate * float64(queries)
	slack := 5*math.Sqrt(expected) + 0.10*expected
	measured := float64(positives) / float64(queries)
	t.Logf("%s: measured false-positive rate %.3e (%d of %d), theory %.3e", name, measured, positives, queries, rate)
	if math.Abs(float64(positives)-expected) > slack {
		t.Fatalf("%s: %d false positives in %d queries, expected %.1f +- %.1f", name, positives, queries, expected, slack)
	}
}

// ---- tests ------------------------------------------------------------------

// SplitMix64 outputs for seed 1234567 (Vigna's reference generator): the
// state advances by the golden gamma and mix64 is its finalizer.
func TestProbabilisticFiltersMixVectors(t *testing.T) {
	want := []uint64{6457827717110365317, 3203168211198807973, 9817491932198370423, 4593380528125082431, 16408922859458223821}
	state := uint64(1234567)
	var src strings.Builder
	src.WriteString("\nimport(\"probabilistic/filters\")\n\nmain: (): i32 {\n")
	for _, w := range want {
		state += pfGolden
		if got := pfMix(state); got != w {
			t.Fatalf("model mix64(%d) = %d, want %d", state, got, w)
		}
		fmt.Fprintf(&src, "  assert(filters.mix64(u64(%d)) == u64(%d))\n", state, w)
	}
	// hash_bytes is FNV-1a (seed xored into the offset basis) finished by mix64.
	for _, text := range []string{"", "a", "foobar", "probabilistic/filters"} {
		h := fnv.New64a()
		h.Write([]byte(text))
		fmt.Fprintf(&src, "  true ? {\n    text: [%d]u8", len(text)+1)
		if len(text) > 0 {
			src.WriteString(" = [" + fmt.Sprint(len(text)+1) + "]u8{ ")
			for _, c := range []byte(text) {
				fmt.Fprintf(&src, "%d, ", c)
			}
			src.WriteString("0 }")
		}
		fmt.Fprintf(&src, "\n    whole: []u8 = view(&text)\n    assert(filters.hash_bytes(subslice(whole, u32(0), u32(%d)), u64(0)) == u64(%d))\n  }\n", len(text), pfMix(h.Sum64()))
	}
	// reduce32 stays below its bound and hits both ends.
	src.WriteString("  assert(filters.reduce32(u32(0), u32(7)) == u32(0) && filters.reduce32(u32(4294967295), u32(7)) == u32(6) && filters.reduce32(u32(2147483648), u32(10)) == u32(5))\n")
	src.WriteString("  42\n}\n")
	runHashProgram(t, "pf_mix", src.String())
}

func TestE2EStdlibProbabilisticFiltersBloom(t *testing.T) {
	rng := rand.New(rand.NewSource(1970))
	for _, c := range []struct {
		words, probes uint32
		ops           int
		bulk          uint32
	}{
		{1, 1, 200, 0}, {1, 32, 60, 0}, {2, 3, 300, 0}, {3, 7, 400, 0}, {64, 7, 2000, 0}, {1000, 13, 3000, 0}, {3125, 7, 0, 20000}, {40000, 10, 0, 200000},
	} {
		name := fmt.Sprintf("pf_bloom_%d_%d", c.words, c.probes)
		seed := rng.Uint64()
		s := &pfScript{cell: "u64", length: int(c.words) + 2, cfgType: "filters.Bloom", prefix: "bloom",
			cfg:     fmt.Sprintf("filters.Bloom { words: u32(%d), probes: u32(%d), seed: u64(%d) }", c.words, c.probes, seed),
			bulkAdd: c.bulk, bulkMiss: c.bulk, seedA: rng.Uint64(), seedB: rng.Uint64()}
		m := newPfBloom(c.words, c.probes, seed)
		m.spare = 2
		var added []uint64
		for i := 0; i < c.ops; i++ {
			switch r := rng.Intn(10); {
			case r < 4:
				key := rng.Uint64()
				added = append(added, key)
				s.op(0, key)
			case r < 6 && len(added) > 0:
				s.op(1, added[rng.Intn(len(added))])
			case r < 9:
				s.op(1, rng.Uint64())
			default:
				s.op(3, 0)
			}
		}
		// No false negatives: every added key is reported present at the end.
		for _, key := range added {
			s.op(1, key)
		}
		bulk := pfRun(t, name, s, m, nil)
		for _, key := range added {
			if m.contains(key) != pfOkTrue {
				t.Fatalf("%s: false negative for key %d", name, key)
			}
		}
		if bulk.stored != c.bulk || bulk.hits != c.bulk {
			t.Fatalf("%s: stored %d and found %d of %d keys", name, bulk.stored, bulk.hits, c.bulk)
		}
		if c.bulk > 0 {
			bits := float64(c.words) * 64
			rate := math.Pow(1-math.Exp(-float64(c.probes)*float64(c.bulk)/bits), float64(c.probes))
			pfRateOK(t, name, bulk.positives, c.bulk, rate)
		}
	}
}

// pfBlockedRate is the split-block expectation: a Poisson number of keys per
// block, each setting one bit in each of eight 64-bit words.
func pfBlockedRate(keys, blocks float64) float64 {
	lambda := keys / blocks
	sum, p := 0.0, math.Exp(-lambda)
	for j := 0; j < 2000; j++ {
		if j > 0 {
			p *= lambda / float64(j)
		}
		sum += p * math.Pow(1-math.Pow(63.0/64.0, float64(j)), 8)
	}
	return sum
}

func TestE2EStdlibProbabilisticFiltersBlocked(t *testing.T) {
	rng := rand.New(rand.NewSource(2007))
	for _, c := range []struct {
		blocks uint32
		ops    int
		bulk   uint32
	}{
		{1, 300, 0}, {2, 300, 0}, {7, 1000, 0}, {100, 3000, 0}, {400, 0, 20000}, {5000, 0, 200000}, {3000, 0, 200000},
	} {
		name := fmt.Sprintf("pf_blocked_%d_%d", c.blocks, c.bulk)
		seed := rng.Uint64()
		s := &pfScript{cell: "u64", length: int(c.blocks) * 8, cfgType: "filters.Blocked", prefix: "blocked",
			cfg:     fmt.Sprintf("filters.Blocked { blocks: u32(%d), seed: u64(%d) }", c.blocks, seed),
			bulkAdd: c.bulk, bulkMiss: c.bulk, seedA: rng.Uint64(), seedB: rng.Uint64()}
		m := newPfBlocked(c.blocks, seed)
		var added []uint64
		for i := 0; i < c.ops; i++ {
			switch r := rng.Intn(10); {
			case r < 4:
				key := rng.Uint64()
				added = append(added, key)
				s.op(0, key)
			case r < 6 && len(added) > 0:
				s.op(1, added[rng.Intn(len(added))])
			case r < 9:
				s.op(1, rng.Uint64())
			default:
				s.op(3, 0)
			}
		}
		for _, key := range added {
			s.op(1, key)
		}
		bulk := pfRun(t, name, s, m, nil)
		for _, key := range added {
			if m.contains(key) != pfOkTrue {
				t.Fatalf("%s: false negative for key %d", name, key)
			}
		}
		if bulk.stored != c.bulk || bulk.hits != c.bulk {
			t.Fatalf("%s: stored %d and found %d of %d keys", name, bulk.stored, bulk.hits, c.bulk)
		}
		if c.bulk > 0 {
			pfRateOK(t, name, bulk.positives, c.bulk, pfBlockedRate(float64(c.bulk), float64(c.blocks)))
		}
	}
}

func TestE2EStdlibProbabilisticFiltersCounting(t *testing.T) {
	rng := rand.New(rand.NewSource(2000))
	for _, c := range []struct {
		words, probes uint32
		ops           int
		bulk          uint32
	}{
		{1, 2, 400, 0}, {1, 32, 200, 0}, {2, 4, 600, 0}, {5, 3, 1500, 0}, {64, 7, 6000, 0}, {12500, 7, 0, 20000}, {100000, 8, 0, 130000},
	} {
		name := fmt.Sprintf("pf_counting_%d_%d", c.words, c.probes)
		seed := rng.Uint64()
		s := &pfScript{cell: "u64", length: int(c.words), cfgType: "filters.Counting", prefix: "counting",
			cfg:     fmt.Sprintf("filters.Counting { words: u32(%d), probes: u32(%d), seed: u64(%d) }", c.words, c.probes, seed),
			bulkAdd: c.bulk, bulkMiss: c.bulk, seedA: rng.Uint64(), seedB: rng.Uint64(), bulkRemove: c.bulk > 0}
		m := newPfCounting(c.words, c.probes, seed)
		// The trace is generated against a second model, `plan`, which is
		// in the state the filter will be in at each operation. held is the
		// exact multiset of keys added and not yet removed.
		plan := newPfCounting(c.words, c.probes, seed)
		held := map[uint64]int{}
		var live []uint64
		saturated := false
		for i := 0; i < c.ops; i++ {
			switch r := rng.Intn(20); {
			case r < 7:
				key := rng.Uint64()
				if r < 2 && len(live) > 0 {
					key = live[rng.Intn(len(live))] // a duplicate
				}
				held[key]++
				live = append(live, key)
				plan.add(key)
				for _, counter := range plan.counter {
					if counter == 15 {
						saturated = true // sticky from here on
					}
				}
				s.op(0, key)
			case r < 12 && len(live) > 0:
				at := rng.Intn(len(live))
				key := live[at]
				live[at] = live[len(live)-1]
				live = live[:len(live)-1]
				held[key]--
				if plan.remove(key) != pfOkTrue {
					t.Fatalf("%s: removing a held key failed in the model", name)
				}
				s.op(2, key)
			case r < 14:
				// A key that is certainly absent: NotPresent, storage unchanged.
				if key := rng.Uint64(); plan.contains(key) == pfOkFalse {
					s.op(2, key)
					s.op(3, 0)
				}
			case r < 16 && len(live) > 0:
				s.op(1, live[rng.Intn(len(live))])
			case r < 19:
				s.op(1, rng.Uint64())
			default:
				s.op(3, 0)
			}
			// No false negatives, with or without saturation.
			if i%37 == 0 {
				for key, n := range held {
					if n > 0 && plan.contains(key) != pfOkTrue {
						t.Fatalf("%s: false negative for key %d after operation %d", name, key, i)
					}
				}
			}
		}
		// Remove everything still held: without saturation the storage is
		// the initial all-zero state again.
		for _, key := range live {
			s.op(2, key)
		}
		s.op(3, 0)
		bulk := pfRun(t, name, s, m, nil)
		if c.ops > 0 && !saturated {
			for i, counter := range m.counter {
				if counter != 0 {
					t.Fatalf("%s: counter %d is %d after removing every key", name, i, counter)
				}
			}
		}
		if c.bulk > 0 {
			if bulk.stored != c.bulk || bulk.hits != c.bulk || bulk.removed != c.bulk {
				t.Fatalf("%s: stored %d, found %d, removed %d of %d keys", name, bulk.stored, bulk.hits, bulk.removed, c.bulk)
			}
			for i, counter := range m.counter {
				if counter != 0 {
					t.Fatalf("%s: counter %d is %d after removing every key", name, i, counter)
				}
			}
			counters := float64(c.words) * 16
			rate := math.Pow(1-math.Exp(-float64(c.probes)*float64(c.bulk)/counters), float64(c.probes))
			pfRateOK(t, name, bulk.positives, c.bulk, rate)
		}
		t.Logf("%s: saturation reached: %v", name, saturated)
	}
}

// One key added more than fifteen times saturates its counters; they stay
// at fifteen through removals, so the key stays present (the documented
// sticky behavior), and other keys never turn into false negatives.
func TestE2EStdlibProbabilisticFiltersCountingSaturation(t *testing.T) {
	seed := uint64(77)
	s := &pfScript{cell: "u64", length: 8, cfgType: "filters.Counting", prefix: "counting",
		cfg: fmt.Sprintf("filters.Counting { words: u32(8), probes: u32(4), seed: u64(%d) }", seed)}
	m := newPfCounting(8, 4, seed)
	for i := 0; i < 20; i++ {
		s.op(0, 1001)
	}
	s.op(0, 2002)
	s.op(3, 0)
	for i := 0; i < 25; i++ {
		s.op(2, 1001)
	}
	s.op(1, 1001)
	s.op(1, 2002)
	s.op(3, 0)
	want, _ := s.expected(m, nil)
	pfCompare(t, "pf_counting_saturation", pfRunSource(t, "pf_counting_saturation", s.source()), want)
	outcomes := want[2*8*8 : 2*8*8+len(s.kinds)]
	for i := 0; i < 20; i++ {
		if (outcomes[i] == pfOkTrue) != (i < 15) {
			t.Fatalf("add %d of one key reported %d", i, outcomes[i])
		}
	}
	for i := 22; i < 47; i++ {
		if outcomes[i] != pfOkTrue {
			t.Fatalf("remove %d of a saturated key reported %d", i-22, outcomes[i])
		}
	}
	if outcomes[47] != pfOkTrue || outcomes[48] != pfOkTrue {
		t.Fatalf("after saturation: contains reported %d and %d", outcomes[47], outcomes[48])
	}
}

func TestE2EStdlibProbabilisticFiltersCuckoo(t *testing.T) {
	rng := rand.New(rand.NewSource(2014))
	for _, c := range []struct {
		buckets, kicks uint32
		ops            int
		fill           float64 // target load of the random trace
		bulk           uint32
	}{
		{1, 0, 200, 0.9, 0}, {1, 8, 200, 1.2, 0}, {2, 4, 400, 1.1, 0}, {4, 0, 600, 0.8, 0}, {8, 16, 2000, 0.97, 0},
		{64, 500, 8000, 0.95, 0}, {1024, 500, 30000, 0.93, 0}, {1024, 2, 30000, 0.99, 0}, {32768, 500, 0, 0, 120000}, {262144, 500, 0, 0, 900000},
	} {
		name := fmt.Sprintf("pf_cuckoo_%d_%d", c.buckets, c.kicks)
		seed := rng.Uint64()
		s := &pfScript{cell: "u64", length: int(c.buckets) + 1, cfgType: "filters.Cuckoo", prefix: "cuckoo",
			cfg:     fmt.Sprintf("filters.Cuckoo { buckets: u32(%d), kicks: u32(%d), seed: u64(%d) }", c.buckets, c.kicks, seed),
			bulkAdd: c.bulk, bulkMiss: 4 * c.bulk, seedA: rng.Uint64(), seedB: rng.Uint64(), bulkRemove: c.bulk > 0}
		m := newPfCuckoo(c.buckets, c.kicks, seed)
		// The trace is generated against a second model so that removals
		// respect the precondition (only keys that were stored) and so the
		// full filter is exercised: adds continue after `.Full`.
		plan := newPfCuckoo(c.buckets, c.kicks, seed)
		var live []uint64
		target := int(c.fill * float64(c.buckets) * 4)
		full, stashed := 0, 0
		for i := 0; i < c.ops; i++ {
			r := rng.Intn(20)
			grow := len(live) < target
			switch {
			case (grow && r < 12) || r < 5:
				key := rng.Uint64()
				if r < 1 && len(live) > 0 {
					key = live[rng.Intn(len(live))]
				}
				switch plan.add(key) {
				case pfErr + pfFull:
					full++
				case pfOkFalse:
					stashed++
					live = append(live, key)
				default:
					live = append(live, key)
				}
				s.op(0, key)
			case r < 12 && len(live) > 0:
				at := rng.Intn(len(live))
				key := live[at]
				live[at] = live[len(live)-1]
				live = live[:len(live)-1]
				if plan.remove(key) != pfOkTrue {
					t.Fatalf("%s: plan could not remove a stored key", name)
				}
				s.op(2, key)
			case r < 15 && len(live) > 0:
				s.op(1, live[rng.Intn(len(live))])
			case r < 19:
				s.op(1, rng.Uint64())
			default:
				s.op(3, 0)
			}
		}
		// Every stored key is still present, then everything is removed and
		// the storage must be the initial state.
		for _, key := range live {
			s.op(1, key)
		}
		firstCheck := len(s.kinds) - len(live)
		for _, key := range live {
			s.op(2, key)
		}
		s.op(3, 0)
		var stream []byte
		check := func(index int) {
			if c.buckets <= 1024 && (index%53 == 0 || index == len(s.kinds)-1) {
				m.check(t)
			}
		}
		stream, bulk := s.expected(m, check)
		pfCompare(t, name, pfRunSource(t, name, s.source()), stream)
		outcomes := stream[len(stream)-len(s.kinds)-3*8-2*len(m.image())-8:]
		if c.bulk == 0 {
			outcomes = stream[len(stream)-len(s.kinds)-3*8-len(m.image()):]
		}
		for i := firstCheck; i < firstCheck+len(live); i++ {
			if outcomes[i] != pfOkTrue {
				t.Fatalf("%s: false negative for stored key %d", name, s.keys[i])
			}
		}
		for i := firstCheck + len(live); i < firstCheck+2*len(live); i++ {
			if outcomes[i] != pfOkTrue {
				t.Fatalf("%s: removing stored key %d reported %d", name, s.keys[i], outcomes[i])
			}
		}
		for i, b := range m.image() {
			if b != 0 {
				t.Fatalf("%s: storage byte %d is %d after removing every key", name, i, b)
			}
		}
		if c.ops > 0 {
			t.Logf("%s: %d adds refused with Full, %d stored through the stash", name, full, stashed)
		}
		if c.bulk > 0 {
			if bulk.stored != c.bulk || bulk.hits != c.bulk || bulk.removed != c.bulk {
				t.Fatalf("%s: stored %d, found %d, removed %d of %d keys", name, bulk.stored, bulk.hits, bulk.removed, c.bulk)
			}
			// Fan et al. section 5.1: a query compares against the entries of
			// two buckets, 8 * load fingerprints out of 65535 values.
			load := float64(c.bulk) / (4 * float64(c.buckets))
			pfRateOK(t, name, bulk.positives, 4*c.bulk, 1-math.Pow(1-1.0/65535, 8*load))
		}
	}
}

func TestE2EStdlibProbabilisticFiltersQuotient(t *testing.T) {
	rng := rand.New(rand.NewSource(2012))
	for _, c := range []struct {
		qbits, rbits uint32
		ops          int
		fill         float64
		every        int // checkpoint the storage every this many operations
		bulk         uint32
	}{
		{1, 1, 200, 1, 1, 0}, {2, 1, 400, 1, 1, 0}, {3, 2, 3000, 1, 1, 0}, {4, 13, 3000, 0.9, 1, 0}, {6, 3, 6000, 1, 1, 0},
		{8, 5, 12000, 0.9, 7, 0}, {12, 13, 40000, 0.8, 501, 0}, {16, 13, 0, 0, 0, 49000}, {20, 9, 0, 0, 0, 780000},
	} {
		name := fmt.Sprintf("pf_quotient_%d_%d", c.qbits, c.rbits)
		seed := rng.Uint64()
		slots := 1 << c.qbits
		s := &pfScript{cell: "u16", length: slots + 2, cfgType: "filters.Quotient", prefix: "quotient",
			cfg:     fmt.Sprintf("filters.Quotient { qbits: u32(%d), rbits: u32(%d), seed: u64(%d) }", c.qbits, c.rbits, seed),
			bulkAdd: c.bulk, bulkMiss: 4 * c.bulk, seedA: rng.Uint64(), seedB: rng.Uint64(), bulkRemove: c.bulk > 0}
		m := newPfQuotient(c.qbits, c.rbits, seed)
		var live []uint64
		target := int(c.fill * float64(slots-1))
		for i := 0; i < c.ops; i++ {
			r := rng.Intn(20)
			grow := len(live) < target
			switch {
			case (grow && r < 12) || r < 5:
				key := rng.Uint64()
				if r < 2 && len(live) > 0 {
					key = live[rng.Intn(len(live))]
				}
				if len(live) < slots-1 {
					live = append(live, key)
				}
				s.op(0, key) // `.Full` when the table holds slots - 1 entries
			case r < 12 && len(live) > 0:
				at := rng.Intn(len(live))
				key := live[at]
				live[at] = live[len(live)-1]
				live = live[:len(live)-1]
				s.op(2, key)
			case r < 13:
				s.op(2, rng.Uint64()) // absent unless its fingerprint collides
			case r < 16 && len(live) > 0:
				s.op(1, live[rng.Intn(len(live))])
			default:
				s.op(1, rng.Uint64())
			}
			if c.every > 0 && i%c.every == 0 {
				s.op(3, 0)
			}
		}
		// A removal of an absent key whose fingerprint collides with a
		// stored one deletes that entry (the documented precondition), so
		// `live` is only an upper bound here; the model is the oracle.
		s.op(3, 0)
		bulk := pfRun(t, name, s, m, nil)
		if c.bulk > 0 {
			if bulk.stored != c.bulk || bulk.hits != c.bulk || bulk.removed != c.bulk {
				t.Fatalf("%s: stored %d, found %d, removed %d of %d keys", name, bulk.stored, bulk.hits, bulk.removed, c.bulk)
			}
			for i, b := range m.image() {
				if b != 0 {
					t.Fatalf("%s: storage byte %d is %d after removing every key", name, i, b)
				}
			}
			rate := 1 - math.Exp(-float64(c.bulk)/math.Pow(2, float64(c.qbits+c.rbits)))
			pfRateOK(t, name, bulk.positives, 4*c.bulk, rate)
		}
	}
}

// Insert-then-delete traces under the stated precondition: after removing
// exactly what was added, in a different order, the quotient filter's
// storage is the initial all-zero state.
func TestE2EStdlibProbabilisticFiltersQuotientRestores(t *testing.T) {
	rng := rand.New(rand.NewSource(99))
	for _, qbits := range []uint32{2, 5, 9} {
		seed := rng.Uint64()
		slots := 1 << qbits
		s := &pfScript{cell: "u16", length: slots + 2, cfgType: "filters.Quotient", prefix: "quotient",
			cfg: fmt.Sprintf("filters.Quotient { qbits: u32(%d), rbits: u32(4), seed: u64(%d) }", qbits, seed)}
		m := newPfQuotient(qbits, 4, seed)
		for round := 0; round < 6; round++ {
			keys := make([]uint64, slots-1)
			for i := range keys {
				keys[i] = rng.Uint64() % uint64(3*slots) // many duplicate fingerprints
				s.op(0, keys[i])
			}
			s.op(0, rng.Uint64()) // one more than fits: `.Full`
			s.op(3, 0)
			rng.Shuffle(len(keys), func(i, j int) { keys[i], keys[j] = keys[j], keys[i] })
			for _, key := range keys {
				s.op(1, key)
				s.op(2, key)
			}
			s.op(3, 0)
		}
		name := fmt.Sprintf("pf_quotient_restore_%d", qbits)
		want, _ := s.expected(m, nil)
		pfCompare(t, name, pfRunSource(t, name, s.source()), want)
		for i, b := range m.image() {
			if b != 0 {
				t.Fatalf("%s: storage byte %d is %d after removing every key", name, i, b)
			}
		}
		outcomes := want[len(want)-len(s.kinds)-3*8-len(m.image()) : len(want)-3*8-len(m.image())]
		for i, kind := range s.kinds {
			switch {
			case kind == 1 && outcomes[i] != pfOkTrue:
				t.Fatalf("%s: false negative at operation %d", name, i)
			case kind == 2 && outcomes[i] != pfOkTrue:
				t.Fatalf("%s: removal %d reported %d", name, i, outcomes[i])
			}
		}
	}
}

func pfXorSource(cell string, bits int, block uint32, seed uint64, keys []uint64, bulkKeys, misses uint32, seedA, seedB uint64, attempts int) string {
	var b strings.Builder
	b.WriteString(pfOakHarness)
	n := len(keys)
	b.WriteString("main: (): i32 {\n")
	if bulkKeys > 0 {
		n = int(bulkKeys)
	} else if n > 0 {
		b.WriteString(pfLiteral("KEYS", "u64", keys))
	}
	dump := map[string]string{"u8": "dump8", "u16": "dump16"}[cell]
	fmt.Fprintf(&b, "  storage: [%d]%s\n  scratch: [%d]u64\n  cfg: filters.Xor = filters.Xor { block: u32(%d), seed: u64(%d) }\n", 3*block, cell, 9*int(block)+2*n, block, seed)
	if bulkKeys > 0 {
		fmt.Fprintf(&b, "  made: [%d]u64\n  g: u32 = u32(0)\n  while g < u32(%d) {\n    made[g] = key(u64(%d), g)\n    g = g + u32(1)\n  }\n  keys: []u64 = view(&made)\n", n, n, seedA)
	} else if n > 0 {
		b.WriteString("  keys: []u64 = view(&KEYS)\n")
	} else {
		b.WriteString("  none: [1]u64\n  whole: []u64 = view(&none)\n  keys: []u64 = subslice(whole, u32(0), u32(0))\n")
	}
	if attempts > 0 {
		fmt.Fprintf(&b, "  filters.xor%d_build_retry(span(&storage), cfg, keys, span(&scratch), u32(%d)) ? | .Ok(found) => {\n    cfg = found\n    emit(u64(1))\n    emit(found.seed)\n  } | .Err(e) => {\n    emit(u64(0))\n    emit(u64(filters.error_code(e)))\n  }\n", bits, attempts)
	} else {
		fmt.Fprintf(&b, "  emit(count_code(filters.xor%d_build(span(&storage), cfg, keys, span(&scratch))))\n", bits)
	}
	fmt.Fprintf(&b, "  %s(view(&storage))\n", dump)
	fmt.Fprintf(&b, "  hits: u32 = u32(0)\n  j: u32 = u32(0)\n  while j < len(keys) {\n    filters.is_true(filters.xor%d_contains(view(&storage), cfg, keys[j])) ? { hits = hits + u32(1) }\n    j = j + u32(1)\n  }\n", bits)
	fmt.Fprintf(&b, "  positives: u32 = u32(0)\n  j = u32(0)\n  while j < u32(%d) {\n    filters.is_true(filters.xor%d_contains(view(&storage), cfg, key(u64(%d), j))) ? { positives = positives + u32(1) }\n    j = j + u32(1)\n  }\n", misses, bits, seedB)
	b.WriteString("  emit(u64(hits))\n  emit(u64(positives))\n  0\n}\n")
	return b.String()
}

func pfXorImage(solution []uint64, bits int) []byte {
	if bits == 8 {
		out := make([]byte, len(solution))
		for i, v := range solution {
			out[i] = byte(v)
		}
		return out
	}
	cells := make([]uint16, len(solution))
	for i, v := range solution {
		cells[i] = uint16(v)
	}
	return pfCells16(cells)
}

func pfEmit(values ...uint64) []byte {
	out := make([]byte, 8*len(values))
	for i, v := range values {
		binary.LittleEndian.PutUint64(out[8*i:], v)
	}
	return out
}

func TestE2EStdlibProbabilisticFiltersXor(t *testing.T) {
	rng := rand.New(rand.NewSource(2020))
	for _, c := range []struct {
		bits   int
		keys   int
		bulk   uint32
		misses uint32
	}{
		{8, 0, 0, 1000}, {8, 1, 0, 1000}, {8, 2, 0, 1000}, {16, 3, 0, 1000}, {8, 50, 0, 20000}, {16, 300, 0, 20000}, {8, 5000, 0, 100000},
		{8, 0, 100000, 400000}, {16, 0, 100000, 3000000},
	} {
		name := fmt.Sprintf("pf_xor%d_%d_%d", c.bits, c.keys, c.bulk)
		cell := map[int]string{8: "u8", 16: "u16"}[c.bits]
		mask := uint64(1)<<c.bits - 1
		seedA, seedB := rng.Uint64(), rng.Uint64()
		var keys []uint64
		if c.bulk > 0 {
			for j := uint32(0); j < c.bulk; j++ {
				keys = append(keys, pfKey(seedA, j))
			}
		} else {
			for len(keys) < c.keys {
				keys = append(keys, rng.Uint64())
			}
		}
		block := uint32((32 + (len(keys)*123+99)/100 + 2) / 3)
		// Find the first seed of the retry sequence that peels, as
		// xor*_build_retry does.
		seed := rng.Uint64()
		tried := seed
		var solution []uint64
		for attempt := 0; ; attempt++ {
			if attempt == 64 {
				t.Fatalf("%s: no seed peeled in 64 attempts", name)
			}
			var ok bool
			if solution, ok = pfXorBuild(block, tried, keys); ok {
				break
			}
			tried = pfMix(tried + pfGolden)
		}
		// Independent of the peeling: every key is contained.
		for _, key := range keys {
			if !pfXorContains(solution, block, tried, mask, key) {
				t.Fatalf("%s: model solution misses key %d", name, key)
			}
		}
		positives := uint32(0)
		for j := uint32(0); j < c.misses; j++ {
			if pfXorContains(solution, block, tried, mask, pfKey(seedB, j)) {
				positives++
			}
		}
		source := pfXorSource(cell, c.bits, block, seed, keys, c.bulk, c.misses, seedA, seedB, 64)
		want := append(pfEmit(1, tried), pfXorImage(solution, c.bits)...)
		want = append(want, pfEmit(uint64(len(keys)), uint64(positives))...)
		pfCompare(t, name, pfRunSource(t, name, source), want)
		if c.misses >= 100000 {
			pfRateOK(t, name, positives, c.misses, 1/float64(mask+1))
		}
	}
}

// A key set with a duplicate never peels: every seed fails, the build
// reports ConstructionFailed, and the fingerprint storage keeps the bytes
// it had. A seed known to fail on distinct keys does the same for one
// attempt and succeeds on retry.
func TestE2EStdlibProbabilisticFiltersXorFailure(t *testing.T) {
	keys := []uint64{11, 22, 33, 44, 55, 66, 22}
	block := uint32((32 + (len(keys)*123+99)/100 + 2) / 3)
	for seed := uint64(0); seed < 8; seed++ {
		if _, ok := pfXorBuild(block, seed, keys); ok {
			t.Fatalf("model peeled a key set with a duplicate")
		}
	}
	var b strings.Builder
	b.WriteString(pfOakHarness)
	b.WriteString("main: (): i32 {\n")
	b.WriteString(pfLiteral("KEYS", "u64", keys))
	fmt.Fprintf(&b, `  storage: [%d]u8
  wide: [%d]u16
  scratch: [%d]u64
  i: u32 = u32(0)
  while i < u32(%d) {
    storage[i] = u8(165)
    wide[i] = u16(42405)
    i = i + u32(1)
  }
  cfg: filters.Xor = filters.Xor { block: u32(%d), seed: u64(3) }
  keys: []u64 = view(&KEYS)
  emit(count_code(filters.xor8_build(span(&storage), cfg, keys, span(&scratch))))
  emit(count_code(filters.xor16_build(span(&wide), cfg, keys, span(&scratch))))
  filters.xor8_build_retry(span(&storage), cfg, keys, span(&scratch), u32(5)) ? | .Ok(found) => { emit(u64(0)) } | .Err(e) => { emit(u64(filters.error_code(e))) }
  filters.xor16_build_retry(span(&wide), cfg, keys, span(&scratch), u32(5)) ? | .Ok(found) => { emit(u64(0)) } | .Err(e) => { emit(u64(filters.error_code(e))) }
  filters.xor8_build_retry(span(&storage), cfg, keys, span(&scratch), u32(0)) ? | .Ok(found) => { emit(u64(0)) } | .Err(e) => { emit(u64(filters.error_code(e))) }
  dump8(view(&storage))
  dump16(view(&wide))
  0
}
`, 3*block, 3*block, 9*int(block)+2*len(keys), 3*block, block)
	failed := uint64(0xFFFFFFFF00000000) + pfConstructionFailed
	want := pfEmit(failed, failed, pfConstructionFailed, pfConstructionFailed, pfConstructionFailed)
	want = append(want, bytes.Repeat([]byte{165}, int(3*block))...)
	want = append(want, bytes.Repeat([]byte{165, 165}, int(3*block))...)
	pfCompare(t, "pf_xor_failure", pfRunSource(t, "pf_xor_failure", b.String()), want)

	// Distinct keys, a seed that fails: find one in the model.
	rng := rand.New(rand.NewSource(5))
	distinct := make([]uint64, 40)
	for i := range distinct {
		distinct[i] = rng.Uint64()
	}
	// A tiny table makes failures common enough to find quickly.
	small := uint32(17)
	seed := uint64(0)
	for {
		if _, ok := pfXorBuild(small, seed, distinct); !ok {
			break
		}
		seed++
		if seed > 100000 {
			t.Fatalf("every seed peeled the small table")
		}
	}
	tried, attempts := seed, 0
	var solution []uint64
	for {
		attempts++
		var ok bool
		if solution, ok = pfXorBuild(small, tried, distinct); ok {
			break
		}
		tried = pfMix(tried + pfGolden)
		if attempts > 4000 {
			t.Fatalf("no seed peeled the small table")
		}
	}
	if attempts < 2 {
		t.Fatalf("expected the first seed to fail")
	}
	source := pfXorSource("u8", 8, small, seed, distinct, 0, 0, 0, 0, attempts)
	want = append(pfEmit(1, tried), pfXorImage(solution, 8)...)
	want = append(want, pfEmit(uint64(len(distinct)), 0)...)
	pfCompare(t, "pf_xor_retry", pfRunSource(t, "pf_xor_retry", source), want)
	// One attempt fewer is not enough and leaves the storage zero.
	source = pfXorSource("u8", 8, small, seed, distinct, 0, 0, 0, 0, attempts-1)
	got := pfRunSource(t, "pf_xor_retry_short", source)
	want = append(pfEmit(0, pfConstructionFailed), make([]byte, 3*small)...)
	if !bytes.HasPrefix(got, want) {
		t.Fatalf("a retry budget one short of the working seed did not fail cleanly")
	}
}

// Union and intersection against the model: the union of two filters is
// bit for bit the filter of the union of the key sets, and the
// intersection keeps every key added to both.
func TestE2EStdlibProbabilisticFiltersUnion(t *testing.T) {
	rng := rand.New(rand.NewSource(31))
	var left, right, both []uint64
	for i := 0; i < 300; i++ {
		left = append(left, rng.Uint64())
		right = append(right, rng.Uint64())
		shared := rng.Uint64()
		left, right, both = append(left, shared), append(right, shared), append(both, shared)
	}
	const words, probes, seed = 96, 5, 4242
	const blocks = 12
	a, b, u := newPfBloom(words, probes, seed), newPfBloom(words, probes, seed), newPfBloom(words, probes, seed)
	ba, bb, bu := newPfBlocked(blocks, seed), newPfBlocked(blocks, seed), newPfBlocked(blocks, seed)
	for _, k := range left {
		a.add(k)
		u.add(k)
		ba.add(k)
		bu.add(k)
	}
	for _, k := range right {
		b.add(k)
		u.add(k)
		bb.add(k)
		bu.add(k)
	}
	and := func(x, y []bool) []bool {
		out := make([]bool, len(x))
		for i := range x {
			out[i] = x[i] && y[i]
		}
		return out
	}
	var src strings.Builder
	src.WriteString(pfOakHarness)
	src.WriteString("main: (): i32 {\n")
	src.WriteString(pfLiteral("LEFT", "u64", left))
	src.WriteString(pfLiteral("RIGHT", "u64", right))
	src.WriteString(pfLiteral("BOTH", "u64", both))
	fmt.Fprintf(&src, `  a: [%[1]d]u64
  b: [%[1]d]u64
  c: [%[1]d]u64
  ba: [%[2]d]u64
  bb: [%[2]d]u64
  bc: [%[2]d]u64
  cfg: filters.Bloom = filters.Bloom { words: u32(%[1]d), probes: u32(%[3]d), seed: u64(%[4]d) }
  bcfg: filters.Blocked = filters.Blocked { blocks: u32(%[5]d), seed: u64(%[4]d) }
  left: []u64 = view(&LEFT)
  right: []u64 = view(&RIGHT)
  both: []u64 = view(&BOTH)
  i: u32 = u32(0)
  while i < len(left) {
    assert(filters.is_true(filters.bloom_add(span(&a), cfg, left[i])))
    assert(filters.is_true(filters.bloom_add(span(&c), cfg, left[i])))
    assert(filters.is_true(filters.blocked_add(span(&ba), bcfg, left[i])))
    assert(filters.is_true(filters.blocked_add(span(&bc), bcfg, left[i])))
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(right) {
    assert(filters.is_true(filters.bloom_add(span(&b), cfg, right[i])))
    assert(filters.is_true(filters.blocked_add(span(&bb), bcfg, right[i])))
    i = i + u32(1)
  }
  emit(count_code(filters.bloom_union(span(&a), cfg, view(&b), cfg)))
  dump64(view(&a))
  emit(count_code(filters.bloom_intersect(span(&c), cfg, view(&b), cfg)))
  dump64(view(&c))
  emit(count_code(filters.blocked_union(span(&ba), bcfg, view(&bb), bcfg)))
  dump64(view(&ba))
  emit(count_code(filters.blocked_intersect(span(&bc), bcfg, view(&bb), bcfg)))
  dump64(view(&bc))
  kept: u32 = u32(0)
  i = u32(0)
  while i < len(both) {
    filters.is_true(filters.bloom_contains(view(&c), cfg, both[i])) && filters.is_true(filters.blocked_contains(view(&bc), bcfg, both[i])) ? { kept = kept + u32(1) }
    i = i + u32(1)
  }
  emit(u64(kept))
  emit(count_code(filters.bloom_reset(span(&a), cfg)))
  emit(count_code(filters.blocked_reset(span(&ba), bcfg)))
  dump64(view(&a))
  dump64(view(&ba))
  0
}
`, words, blocks*8, probes, seed, blocks)
	want := append(pfEmit(words), u.image()...)
	want = append(want, pfEmit(words)...)
	want = append(want, pfPackBits(and(a.bit, b.bit), 0)...)
	want = append(want, pfEmit(blocks*8)...)
	want = append(want, bu.image()...)
	want = append(want, pfEmit(blocks*8)...)
	want = append(want, pfPackBits(and(ba.bit, bb.bit), 0)...)
	want = append(want, pfEmit(uint64(len(both)), words, blocks*8)...)
	want = append(want, make([]byte, 8*(words+blocks*8))...)
	pfCompare(t, "pf_union", pfRunSource(t, "pf_union", src.String()), want)
}

// Sizing helpers against the real-valued formulas they approximate.
func TestE2EStdlibProbabilisticFiltersSizing(t *testing.T) {
	type sizing struct{ keys, oneIn uint32 }
	cases := []sizing{{1, 2}, {10, 100}, {1000, 100}, {1000000, 100}, {1000000, 1000}, {123456, 7}, {50000, 1000000}, {4000000000, 1000}, {7, 4294967295}, {900000, 16777216}, {0, 50}}
	var src strings.Builder
	src.WriteString(pfOakHarness)
	src.WriteString("main: (): i32 {\n")
	for _, c := range cases {
		fmt.Fprintf(&src, "  filters.bloom_sized(u32(%[1]d), u32(%[2]d), u64(5)) ? | .Ok(cfg) => {\n    emit(u64(cfg.words))\n    emit(u64(cfg.probes))\n    assert(cfg.seed == u64(5) && filters.bloom_valid(cfg))\n  } | .Err(e) => {\n    emit(u64(0))\n    emit(u64(filters.error_code(e)))\n  }\n", c.keys, c.oneIn)
		fmt.Fprintf(&src, "  filters.blocked_sized(u32(%[1]d), u32(%[2]d), u64(5)) ? | .Ok(cfg) => {\n    emit(u64(cfg.blocks))\n    assert(filters.blocked_valid(cfg))\n  } | .Err(e) => { emit(u64(0)) }\n", c.keys, c.oneIn)
		fmt.Fprintf(&src, "  filters.counting_sized(u32(%[1]d), u32(%[2]d), u64(5)) ? | .Ok(cfg) => {\n    emit(u64(cfg.words))\n    emit(u64(cfg.probes))\n  } | .Err(e) => {\n    emit(u64(0))\n    emit(u64(0))\n  }\n", c.keys, c.oneIn)
		fmt.Fprintf(&src, "  filters.cuckoo_sized(u32(%[1]d), u64(5)) ? | .Ok(cfg) => {\n    emit(u64(cfg.buckets))\n    assert(filters.cuckoo_valid(cfg) && cfg.kicks == u32(500))\n  } | .Err(e) => { emit(u64(0)) }\n", c.keys)
		fmt.Fprintf(&src, "  filters.quotient_sized(u32(%[1]d), u32(9), u64(5)) ? | .Ok(cfg) => {\n    emit(u64(cfg.qbits))\n    assert(filters.quotient_valid(cfg) && cfg.rbits == u32(9))\n  } | .Err(e) => { emit(u64(0)) }\n", c.keys)
		fmt.Fprintf(&src, "  filters.xor_sized(u32(%[1]d), u64(5)) ? | .Ok(cfg) => {\n    emit(u64(cfg.block))\n    assert(filters.xor_valid(cfg))\n  } | .Err(e) => { emit(u64(0)) }\n", c.keys)
	}
	// log2_q16 on exact powers and a few others.
	for _, x := range []uint32{1, 2, 3, 10, 1000, 65536, 4294967295} {
		fmt.Fprintf(&src, "  emit(u64(filters.log2_q16(u32(%d))))\n", x)
	}
	src.WriteString("  assert(filters.failure(.Err(.InvalidConfig)) == u32(1))\n")
	src.WriteString("  filters.bloom_sized(u32(10), u32(1), u64(0)) ? | .Ok(cfg) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(1)) }\n")
	src.WriteString("  filters.blocked_sized(u32(10), u32(16777217), u64(0)) ? | .Ok(cfg) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(1)) }\n")
	src.WriteString("  filters.quotient_sized(u32(10), u32(14), u64(0)) ? | .Ok(cfg) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(1)) }\n")
	src.WriteString("  filters.quotient_sized(u32(10), u32(0), u64(0)) ? | .Ok(cfg) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(1)) }\n")
	src.WriteString("  0\n}\n")
	got := pfRunSource(t, "pf_sizing", src.String())
	at := 0
	next := func() uint64 {
		if at+8 > len(got) {
			t.Fatalf("sizing output is short")
		}
		v := binary.LittleEndian.Uint64(got[at:])
		at += 8
		return v
	}
	for _, c := range cases {
		n, p := float64(c.keys), 1/float64(c.oneIn)
		ideal := -n * math.Log(p) / (math.Ln2 * math.Ln2)
		words, probes := next(), next()
		bits := float64(words) * 64
		if ideal/64 > 4294967295 {
			if words != 0 || probes != pfInvalidConfig {
				t.Fatalf("bloom_sized(%d, %d) = (%d, %d), want InvalidConfig", c.keys, c.oneIn, words, probes)
			}
		} else {
			if bits < ideal || bits > ideal*1.001+128 {
				t.Fatalf("bloom_sized(%d, %d): %v bits, ideal %v", c.keys, c.oneIn, bits, ideal)
			}
			k := math.Max(1, math.Min(32, math.Round(math.Log2(float64(c.oneIn)))))
			if math.Abs(float64(probes)-k) > 1 {
				t.Fatalf("bloom_sized(%d, %d): %d probes, ideal %v", c.keys, c.oneIn, probes, k)
			}
			// The configuration it returns meets the target at the stated load.
			if c.keys > 0 {
				rate := math.Pow(1-math.Exp(-float64(probes)*n/bits), float64(probes))
				if rate > p*1.02 {
					t.Fatalf("bloom_sized(%d, %d): expected rate %v exceeds the target %v", c.keys, c.oneIn, rate, p)
				}
			}
		}
		blocks := next()
		switch {
		case c.oneIn > 16777216:
			if blocks != 0 {
				t.Fatalf("blocked_sized(%d, %d) accepted a target beyond its table", c.keys, c.oneIn)
			}
		case blocks == 0:
			if c.keys < 1000000000 {
				t.Fatalf("blocked_sized(%d, %d) failed", c.keys, c.oneIn)
			}
		case c.keys > 0:
			rate := pfBlockedRate(n, float64(blocks))
			if c.keys >= 1000 && rate > p*1.03 {
				t.Fatalf("blocked_sized(%d, %d): %d blocks give rate %v, target %v", c.keys, c.oneIn, blocks, rate, p)
			}
			if c.keys >= 100000 && pfBlockedRate(n, float64(blocks)*0.9) < p {
				t.Fatalf("blocked_sized(%d, %d): %d blocks is more than ten percent oversized", c.keys, c.oneIn, blocks)
			}
		}
		cwords, cprobes := next(), next()
		if ideal/64 <= 1073741823 && (cwords != 4*words || cprobes != probes) {
			t.Fatalf("counting_sized(%d, %d) = (%d, %d), bloom (%d, %d)", c.keys, c.oneIn, cwords, cprobes, words, probes)
		}
		buckets := next()
		if c.keys > 4000000000 {
			_ = buckets
		} else if buckets == 0 || buckets&(buckets-1) != 0 || float64(buckets)*4*243/256 < n || (buckets > 1 && float64(buckets/2)*4*243/256 >= n+1) {
			if !(buckets == 0 && n > 4*243.0/256*1073741824) {
				t.Fatalf("cuckoo_sized(%d) = %d buckets", c.keys, buckets)
			}
		}
		qbits := next()
		if qbits == 0 {
			if n <= 0.75*268435456 {
				t.Fatalf("quotient_sized(%d) failed", c.keys)
			}
		} else if math.Ldexp(0.75, int(qbits)) < n-1 || (qbits > 1 && math.Ldexp(0.75, int(qbits)-1) >= n+1) {
			t.Fatalf("quotient_sized(%d) = %d quotient bits", c.keys, qbits)
		}
		block := next()
		cells := 32 + math.Ceil(1.23*n)
		if block != 0 && (float64(3*block) < cells || float64(3*block) > cells+3) {
			t.Fatalf("xor_sized(%d) = block %d, want about %v cells", c.keys, block, cells)
		}
		if block == 0 && cells/3 < 1431655765 {
			t.Fatalf("xor_sized(%d) failed", c.keys)
		}
	}
	for _, x := range []uint32{1, 2, 3, 10, 1000, 65536, 4294967295} {
		got := float64(next()) / 65536
		if want := math.Log2(float64(x)); got > want+1e-9 || got < want-2.0/65536 {
			t.Fatalf("log2_q16(%d) = %v, want %v", x, got, want)
		}
	}
}

// Every error path, each with the storage-unchanged frame: the storage is
// filled with a pattern, the failing call is made, and every cell must
// still hold the pattern. Run compiled and in the interpreter.
func TestE2EStdlibProbabilisticFiltersErrors(t *testing.T) {
	src := `
import("probabilistic/filters")

same64: (cells: []u64, value: u64): Bool {
  ok: Bool = true
  i: u32 = u32(0)
  while i < len(cells) {
    ok = ok && cells[i] == value
    i = i + u32(1)
  }
  ok
}

same16: (cells: []u16, value: u16): Bool {
  ok: Bool = true
  i: u32 = u32(0)
  while i < len(cells) {
    ok = ok && cells[i] == value
    i = i + u32(1)
  }
  ok
}

same8: (cells: []u8, value: u8): Bool {
  ok: Bool = true
  i: u32 = u32(0)
  while i < len(cells) {
    ok = ok && cells[i] == value
    i = i + u32(1)
  }
  ok
}

fill64: (cells: [*]u64, value: u64): () {
  i: u32 = u32(0)
  while i < len(cells) {
    cells[i] = value
    i = i + u32(1)
  }
}

main: (): i32 {
  pattern: u64 = u64(0x0123456789ABCDEF)
  w: [16]u64
  other: [16]u64
  fill64(span(&w), pattern)
  fill64(span(&other), pattern)

  // Classic Bloom: invalid configurations, short storage, incompatible pairs.
  good: filters.Bloom = filters.Bloom { words: u32(16), probes: u32(4), seed: u64(1) }
  no_words: filters.Bloom = filters.Bloom { words: u32(0), probes: u32(4), seed: u64(1) }
  no_probes: filters.Bloom = filters.Bloom { words: u32(16), probes: u32(0), seed: u64(1) }
  many_probes: filters.Bloom = filters.Bloom { words: u32(16), probes: u32(33), seed: u64(1) }
  too_big: filters.Bloom = filters.Bloom { words: u32(17), probes: u32(4), seed: u64(1) }
  other_seed: filters.Bloom = filters.Bloom { words: u32(16), probes: u32(4), seed: u64(2) }
  other_probes: filters.Bloom = filters.Bloom { words: u32(16), probes: u32(5), seed: u64(1) }
  fewer_words: filters.Bloom = filters.Bloom { words: u32(8), probes: u32(4), seed: u64(1) }
  assert(!filters.bloom_valid(no_words) && !filters.bloom_valid(no_probes) && !filters.bloom_valid(many_probes) && filters.bloom_valid(good))
  assert(filters.failure(filters.bloom_add(span(&w), no_words, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_add(span(&w), no_probes, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_add(span(&w), many_probes, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_add(span(&w), too_big, u64(9))) == u32(2))
  assert(filters.failure(filters.bloom_contains(view(&w), no_words, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_contains(view(&w), too_big, u64(9))) == u32(2))
  assert(filters.count_failure(filters.bloom_reset(span(&w), no_probes)) == u32(1))
  assert(filters.count_failure(filters.bloom_reset(span(&w), too_big)) == u32(2))
  assert(filters.count_failure(filters.bloom_union(span(&w), good, view(&other), other_seed)) == u32(3))
  assert(filters.count_failure(filters.bloom_union(span(&w), good, view(&other), other_probes)) == u32(3))
  assert(filters.count_failure(filters.bloom_union(span(&w), good, view(&other), fewer_words)) == u32(3))
  assert(filters.count_failure(filters.bloom_union(span(&w), no_words, view(&other), no_words)) == u32(1))
  assert(filters.count_failure(filters.bloom_union(span(&w), too_big, view(&other), too_big)) == u32(2))
  assert(filters.count_failure(filters.bloom_intersect(span(&w), good, view(&other), other_seed)) == u32(3))
  assert(filters.count_failure(filters.bloom_intersect(span(&w), good, view(&other), no_probes)) == u32(1))
  assert(filters.count_failure(filters.bloom_intersect(span(&w), too_big, view(&other), too_big)) == u32(2))
  assert(same64(view(&w), pattern))

  // Blocked Bloom.
  blocked: filters.Blocked = filters.Blocked { blocks: u32(2), seed: u64(1) }
  no_blocks: filters.Blocked = filters.Blocked { blocks: u32(0), seed: u64(1) }
  huge_blocks: filters.Blocked = filters.Blocked { blocks: u32(0x20000000), seed: u64(1) }
  three_blocks: filters.Blocked = filters.Blocked { blocks: u32(3), seed: u64(1) }
  blocked_seed: filters.Blocked = filters.Blocked { blocks: u32(2), seed: u64(2) }
  assert(filters.blocked_valid(blocked) && !filters.blocked_valid(no_blocks) && !filters.blocked_valid(huge_blocks))
  assert(filters.failure(filters.blocked_add(span(&w), no_blocks, u64(9))) == u32(1))
  assert(filters.failure(filters.blocked_add(span(&w), huge_blocks, u64(9))) == u32(1))
  assert(filters.failure(filters.blocked_add(span(&w), three_blocks, u64(9))) == u32(2))
  assert(filters.failure(filters.blocked_contains(view(&w), no_blocks, u64(9))) == u32(1))
  assert(filters.failure(filters.blocked_contains(view(&w), three_blocks, u64(9))) == u32(2))
  assert(filters.count_failure(filters.blocked_reset(span(&w), no_blocks)) == u32(1))
  assert(filters.count_failure(filters.blocked_reset(span(&w), three_blocks)) == u32(2))
  assert(filters.count_failure(filters.blocked_union(span(&w), blocked, view(&other), blocked_seed)) == u32(3))
  assert(filters.count_failure(filters.blocked_union(span(&w), no_blocks, view(&other), blocked)) == u32(1))
  assert(filters.count_failure(filters.blocked_union(span(&w), three_blocks, view(&other), three_blocks)) == u32(2))
  assert(filters.count_failure(filters.blocked_intersect(span(&w), blocked, view(&other), blocked_seed)) == u32(3))
  assert(filters.count_failure(filters.blocked_intersect(span(&w), blocked, view(&other), no_blocks)) == u32(1))
  assert(filters.count_failure(filters.blocked_intersect(span(&w), three_blocks, view(&other), three_blocks)) == u32(2))
  assert(same64(view(&w), pattern))

  // Counting Bloom: configuration errors, then NotPresent with rollback.
  counting: filters.Counting = filters.Counting { words: u32(16), probes: u32(6), seed: u64(1) }
  counting_none: filters.Counting = filters.Counting { words: u32(0), probes: u32(6), seed: u64(1) }
  counting_probes: filters.Counting = filters.Counting { words: u32(16), probes: u32(40), seed: u64(1) }
  counting_big: filters.Counting = filters.Counting { words: u32(17), probes: u32(6), seed: u64(1) }
  assert(filters.failure(filters.counting_add(span(&w), counting_none, u64(9))) == u32(1))
  assert(filters.failure(filters.counting_add(span(&w), counting_probes, u64(9))) == u32(1))
  assert(filters.failure(filters.counting_add(span(&w), counting_big, u64(9))) == u32(2))
  assert(filters.failure(filters.counting_contains(view(&w), counting_none, u64(9))) == u32(1))
  assert(filters.failure(filters.counting_contains(view(&w), counting_big, u64(9))) == u32(2))
  assert(filters.failure(filters.counting_remove(span(&w), counting_none, u64(9))) == u32(1))
  assert(filters.failure(filters.counting_remove(span(&w), counting_big, u64(9))) == u32(2))
  assert(filters.count_failure(filters.counting_reset(span(&w), counting_none)) == u32(1))
  assert(filters.count_failure(filters.counting_reset(span(&w), counting_big)) == u32(2))
  assert(same64(view(&w), pattern))
  c: [16]u64
  assert(filters.is_true(filters.counting_add(span(&c), counting, u64(100))))
  assert(filters.is_true(filters.counting_add(span(&c), counting, u64(200))))
  before: [16]u64 = c
  // Keys never added: each remove fails part-way and must undo itself.
  k: u64 = u64(1000)
  while k < u64(1400) {
    filters.is_false(filters.counting_contains(view(&c), counting, k)) ? {
      assert(filters.failure(filters.counting_remove(span(&c), counting, k)) == u32(4))
      j: u32 = u32(0)
      while j < u32(16) {
        assert(c[j] == before[j])
        j = j + u32(1)
      }
    }
    k = k + u64(1)
  }

  // Cuckoo.
  cuckoo: filters.Cuckoo = filters.Cuckoo { buckets: u32(8), kicks: u32(4), seed: u64(1) }
  cuckoo_none: filters.Cuckoo = filters.Cuckoo { buckets: u32(0), kicks: u32(4), seed: u64(1) }
  cuckoo_odd: filters.Cuckoo = filters.Cuckoo { buckets: u32(12), kicks: u32(4), seed: u64(1) }
  cuckoo_huge: filters.Cuckoo = filters.Cuckoo { buckets: u32(0x80000000), kicks: u32(4), seed: u64(1) }
  cuckoo_kicks: filters.Cuckoo = filters.Cuckoo { buckets: u32(8), kicks: u32(65536), seed: u64(1) }
  cuckoo_big: filters.Cuckoo = filters.Cuckoo { buckets: u32(16), kicks: u32(4), seed: u64(1) }
  assert(filters.cuckoo_valid(cuckoo) && !filters.cuckoo_valid(cuckoo_none) && !filters.cuckoo_valid(cuckoo_odd) && !filters.cuckoo_valid(cuckoo_huge) && !filters.cuckoo_valid(cuckoo_kicks))
  assert(filters.failure(filters.cuckoo_add(span(&w), cuckoo_none, u64(9))) == u32(1))
  assert(filters.failure(filters.cuckoo_add(span(&w), cuckoo_odd, u64(9))) == u32(1))
  assert(filters.failure(filters.cuckoo_add(span(&w), cuckoo_huge, u64(9))) == u32(1))
  assert(filters.failure(filters.cuckoo_add(span(&w), cuckoo_kicks, u64(9))) == u32(1))
  assert(filters.failure(filters.cuckoo_add(span(&w), cuckoo_big, u64(9))) == u32(2))
  assert(filters.failure(filters.cuckoo_contains(view(&w), cuckoo_odd, u64(9))) == u32(1))
  assert(filters.failure(filters.cuckoo_contains(view(&w), cuckoo_big, u64(9))) == u32(2))
  assert(filters.failure(filters.cuckoo_remove(span(&w), cuckoo_odd, u64(9))) == u32(1))
  assert(filters.failure(filters.cuckoo_remove(span(&w), cuckoo_big, u64(9))) == u32(2))
  assert(filters.count_failure(filters.cuckoo_reset(span(&w), cuckoo_odd)) == u32(1))
  assert(filters.count_failure(filters.cuckoo_reset(span(&w), cuckoo_big)) == u32(2))
  // A storage whose stash word is occupied is full: add changes nothing.
  assert(filters.failure(filters.cuckoo_add(span(&w), cuckoo, u64(9))) == u32(5))
  assert(same64(view(&w), pattern))
  t: [9]u64
  assert(filters.failure(filters.cuckoo_remove(span(&t), cuckoo, u64(9))) == u32(4))
  assert(same64(view(&t), u64(0)))
  // Fill until the stash is used, then Full with the storage unchanged.
  k = u64(0)
  stashed: Bool = false
  while !stashed {
    r: Result[Bool, filters.Error] = filters.cuckoo_add(span(&t), cuckoo, k)
    assert(filters.failure(r) == u32(0))
    stashed = filters.is_false(r)
    k = k + u64(1)
  }
  assert(t[8] != u64(0))
  full: [9]u64 = t
  assert(filters.failure(filters.cuckoo_add(span(&t), cuckoo, u64(777777))) == u32(5))
  j: u32 = u32(0)
  while j < u32(9) {
    assert(t[j] == full[j])
    j = j + u32(1)
  }
  // Nothing was lost: every key added so far is present.
  n: u64 = u64(0)
  while n < k {
    assert(filters.is_true(filters.cuckoo_contains(view(&t), cuckoo, n)))
    n = n + u64(1)
  }

  // Quotient.
  cells: [18]u16
  j = u32(0)
  while j < u32(18) {
    cells[j] = u16(0x5A5A)
    j = j + u32(1)
  }
  quotient: filters.Quotient = filters.Quotient { qbits: u32(4), rbits: u32(6), seed: u64(1) }
  q_zero: filters.Quotient = filters.Quotient { qbits: u32(0), rbits: u32(6), seed: u64(1) }
  q_wide: filters.Quotient = filters.Quotient { qbits: u32(29), rbits: u32(6), seed: u64(1) }
  r_zero: filters.Quotient = filters.Quotient { qbits: u32(4), rbits: u32(0), seed: u64(1) }
  r_wide: filters.Quotient = filters.Quotient { qbits: u32(4), rbits: u32(14), seed: u64(1) }
  q_big: filters.Quotient = filters.Quotient { qbits: u32(5), rbits: u32(6), seed: u64(1) }
  assert(filters.quotient_valid(quotient) && !filters.quotient_valid(q_zero) && !filters.quotient_valid(q_wide) && !filters.quotient_valid(r_zero) && !filters.quotient_valid(r_wide))
  assert(filters.failure(filters.quotient_add(span(&cells), q_zero, u64(9))) == u32(1))
  assert(filters.failure(filters.quotient_add(span(&cells), q_wide, u64(9))) == u32(1))
  assert(filters.failure(filters.quotient_add(span(&cells), r_zero, u64(9))) == u32(1))
  assert(filters.failure(filters.quotient_add(span(&cells), r_wide, u64(9))) == u32(1))
  assert(filters.failure(filters.quotient_add(span(&cells), q_big, u64(9))) == u32(2))
  assert(filters.failure(filters.quotient_contains(view(&cells), r_zero, u64(9))) == u32(1))
  assert(filters.failure(filters.quotient_contains(view(&cells), q_big, u64(9))) == u32(2))
  assert(filters.failure(filters.quotient_remove(span(&cells), r_wide, u64(9))) == u32(1))
  assert(filters.failure(filters.quotient_remove(span(&cells), q_big, u64(9))) == u32(2))
  assert(filters.count_failure(filters.quotient_count(view(&cells), q_zero)) == u32(1))
  assert(filters.count_failure(filters.quotient_count(view(&cells), q_big)) == u32(2))
  assert(filters.count_failure(filters.quotient_reset(span(&cells), q_zero)) == u32(1))
  assert(filters.count_failure(filters.quotient_reset(span(&cells), q_big)) == u32(2))
  assert(same16(view(&cells), u16(0x5A5A)))
  assert(filters.count_or(filters.quotient_reset(span(&cells), quotient), u32(0)) == u32(18))
  assert(same16(view(&cells), u16(0)))
  assert(filters.failure(filters.quotient_remove(span(&cells), quotient, u64(9))) == u32(4))
  assert(same16(view(&cells), u16(0)))
  k = u64(0)
  while k < u64(15) {
    assert(filters.is_true(filters.quotient_add(span(&cells), quotient, k)))
    k = k + u64(1)
  }
  assert(filters.count_or(filters.quotient_count(view(&cells), quotient), u32(0)) == u32(15))
  held: [18]u16 = cells
  assert(filters.failure(filters.quotient_add(span(&cells), quotient, u64(99))) == u32(5))
  // Absent keys: NotPresent and the table unchanged.
  k = u64(5000)
  while k < u64(5200) {
    filters.is_false(filters.quotient_contains(view(&cells), quotient, k)) ? {
      assert(filters.failure(filters.quotient_remove(span(&cells), quotient, k)) == u32(4))
    }
    k = k + u64(1)
  }
  j = u32(0)
  while j < u32(18) {
    assert(cells[j] == held[j])
    j = j + u32(1)
  }

  // Xor: configuration, storage and scratch checks leave everything alone.
  keys: [5]u64 = [5]u64{ 1, 2, 3, 4, 5 }
  bytes: [39]u8
  wide: [39]u16
  j = u32(0)
  while j < u32(39) {
    bytes[j] = u8(0x5A)
    wide[j] = u16(0x5A5A)
    j = j + u32(1)
  }
  scratch: [127]u64
  xor: filters.Xor = filters.Xor { block: u32(13), seed: u64(1) }
  xor_none: filters.Xor = filters.Xor { block: u32(0), seed: u64(1) }
  xor_huge: filters.Xor = filters.Xor { block: u32(0x55555556), seed: u64(1) }
  xor_big: filters.Xor = filters.Xor { block: u32(14), seed: u64(1) }
  assert(filters.xor_valid(xor) && !filters.xor_valid(xor_none) && !filters.xor_valid(xor_huge))
  assert(filters.count_failure(filters.xor8_build(span(&bytes), xor_none, view(&keys), span(&scratch))) == u32(1))
  assert(filters.count_failure(filters.xor8_build(span(&bytes), xor_huge, view(&keys), span(&scratch))) == u32(1))
  assert(filters.count_failure(filters.xor8_build(span(&bytes), xor_big, view(&keys), span(&scratch))) == u32(2))
  assert(filters.count_failure(filters.xor16_build(span(&wide), xor_none, view(&keys), span(&scratch))) == u32(1))
  assert(filters.count_failure(filters.xor16_build(span(&wide), xor_big, view(&keys), span(&scratch))) == u32(2))
  true ? {
    short: [*]u64 = span(&scratch)
    assert(filters.count_failure(filters.xor8_build(span(&bytes), xor, view(&keys), short[u32(0):u32(126)])) == u32(6))
    assert(filters.count_failure(filters.xor16_build(span(&wide), xor, view(&keys), short[u32(0):u32(126)])) == u32(6))
  }
  assert(filters.failure(filters.xor8_contains(view(&bytes), xor_none, u64(1))) == u32(1))
  assert(filters.failure(filters.xor8_contains(view(&bytes), xor_big, u64(1))) == u32(2))
  assert(filters.failure(filters.xor16_contains(view(&wide), xor_none, u64(1))) == u32(1))
  assert(filters.failure(filters.xor16_contains(view(&wide), xor_big, u64(1))) == u32(2))
  filters.xor8_build_retry(span(&bytes), xor_none, view(&keys), span(&scratch), u32(3)) ? | .Ok(found) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(1)) }
  filters.xor16_build_retry(span(&wide), xor_big, view(&keys), span(&scratch), u32(3)) ? | .Ok(found) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(2)) }
  assert(same8(view(&bytes), u8(0x5A)) && same16(view(&wide), u16(0x5A5A)))
  assert(filters.xor_scratch_words(xor, u32(5)) == u64(127))
  // And a build that works, on both widths, through the interpreter too.
  filters.xor8_build_retry(span(&bytes), xor, view(&keys), span(&scratch), u32(20)) ? | .Err(e) => { assert(false) } | .Ok(found) => {
    j = u32(0)
    while j < u32(5) {
      assert(filters.is_true(filters.xor8_contains(view(&bytes), found, keys[j])))
      j = j + u32(1)
    }
  }
  filters.xor16_build_retry(span(&wide), xor, view(&keys), span(&scratch), u32(20)) ? | .Err(e) => { assert(false) } | .Ok(found) => {
    j = u32(0)
    while j < u32(5) {
      assert(filters.is_true(filters.xor16_contains(view(&wide), found, keys[j])))
      j = j + u32(1)
    }
  }
  42
}
`
	runHashProgram(t, "pf_errors", src)
}

// The interpreter agrees with the model too: a short trace per filter with
// the expected storage embedded as assertions.
func TestE2EStdlibProbabilisticFiltersInterpreted(t *testing.T) {
	rng := rand.New(rand.NewSource(8))
	var src strings.Builder
	src.WriteString("\nimport(\"probabilistic/filters\")\n\ncode: (r: Result[Bool, filters.Error]): u8 {\n  failed: u32 = filters.failure(r)\n  failed != u32(0) ? { u8(16) + u8_trunc_u32(failed) } | filters.is_true(r) ? { u8(1) } | { u8(0) }\n}\n\nmain: (): i32 {\n")
	trace := func(tag, cell string, length int, cfgType, cfg, prefix string, m pfModel, removes bool, ops int) {
		fmt.Fprintf(&src, "  true ? {\n    storage: [%d]%s\n    cfg: %s = %s\n", length, cell, cfgType, cfg)
		var live []uint64
		for i := 0; i < ops; i++ {
			r := rng.Intn(10)
			switch {
			case r < 5 || len(live) == 0:
				key := rng.Uint64() % 64
				outcome := m.add(key)
				if outcome < pfErr {
					live = append(live, key)
				}
				fmt.Fprintf(&src, "    assert(code(filters.%s_add(span(&storage), cfg, u64(%d))) == u8(%d))\n", prefix, key, outcome)
			case r < 7 && removes:
				at := rng.Intn(len(live))
				key := live[at]
				live = append(live[:at], live[at+1:]...)
				fmt.Fprintf(&src, "    assert(code(filters.%s_remove(span(&storage), cfg, u64(%d))) == u8(%d))\n", prefix, key, m.remove(key))
			default:
				key := rng.Uint64() % 96
				fmt.Fprintf(&src, "    assert(code(filters.%s_contains(view(&storage), cfg, u64(%d))) == u8(%d))\n", prefix, key, m.contains(key))
			}
		}
		image := m.image()
		width := map[string]int{"u64": 8, "u16": 2}[cell]
		for i := 0; i < length; i++ {
			var v uint64
			for b := width - 1; b >= 0; b-- {
				v = v<<8 | uint64(image[i*width+b])
			}
			fmt.Fprintf(&src, "    assert(storage[%d] == %s(%d))\n", i, cell, v)
		}
		src.WriteString("  }\n")
		_ = tag
	}
	trace("bloom", "u64", 3, "filters.Bloom", "filters.Bloom { words: u32(3), probes: u32(5), seed: u64(11) }", "bloom", newPfBloom(3, 5, 11), false, 40)
	trace("blocked", "u64", 16, "filters.Blocked", "filters.Blocked { blocks: u32(2), seed: u64(12) }", "blocked", newPfBlocked(2, 12), false, 40)
	trace("counting", "u64", 2, "filters.Counting", "filters.Counting { words: u32(2), probes: u32(3), seed: u64(13) }", "counting", newPfCounting(2, 3, 13), true, 60)
	trace("cuckoo", "u64", 5, "filters.Cuckoo", "filters.Cuckoo { buckets: u32(4), kicks: u32(6), seed: u64(14) }", "cuckoo", newPfCuckoo(4, 6, 14), true, 80)
	trace("quotient", "u16", 18, "filters.Quotient", "filters.Quotient { qbits: u32(4), rbits: u32(3), seed: u64(15) }", "quotient", newPfQuotient(4, 3, 15), true, 80)
	src.WriteString("  42\n}\n")
	runHashProgram(t, "pf_interpreted", src.String())
}

// The qualified import is the only way in: the package is not part of the
// flat import(std) prelude, and the flat `filters` package is untouched.
func TestE2EStdlibProbabilisticFiltersNotInPrelude(t *testing.T) {
	_, err := New().WithSource("pf_flat.oak", "import(std)\nmain: (): i32 {\n  cfg: Blocked = Blocked { blocks: u32(1), seed: u64(0) }\n  0\n}\n").EmitC().Get()
	if err == nil {
		t.Fatalf("import(std) exposed the probabilistic/filters package")
	}
	code, abnormal := buildAndRun(t, "pf_legacy_filters", "import(std)\nmain: (): i32 {\n  bits: [8]u8\n  cfg: BloomConfig = BloomConfig { cells: u32(64), probes: u32(3), seed: u64(1), blocked: false }\n  r: Result[Bool, FilterError] = bloom_insert(span(&bits), cfg, u64(5))\n  fresh: Bool = r ? | .Ok(b) => b | .Err(e) => false\n  fresh ? { 42 } | { 0 }\n}\n")
	if abnormal || code != 42 {
		t.Fatalf("the flat filters package no longer works: exit=(%d,%v)", code, abnormal)
	}
}

// cuckoo_contains_batch answers exactly what cuckoo_contains answers: for
// every batch length around the chunk size, on a filter that holds a
// stashed fingerprint as well, the per-key bytes and the count equal the
// model's single-key answers and bytes of `out` past the batch are
// untouched; a short `out` or a bad configuration fails without writing.
// count_ones is the population count of the storage.
func TestE2EStdlibProbabilisticFiltersBatch(t *testing.T) {
	rng := rand.New(rand.NewSource(64))
	const buckets, kicks = 64, 8
	seed, seedA, seedB := rng.Uint64(), rng.Uint64(), rng.Uint64()
	cuckoo := newPfCuckoo(buckets, kicks, seed)
	// Fill until the stash is used, so the batch path's stash test runs.
	stored := uint32(0)
	for {
		outcome := cuckoo.add(pfKey(seedA, stored))
		stored++
		if outcome == pfOkFalse {
			break
		}
	}
	// Query key j: a stored key when j is even, an absent one when odd.
	query := func(j uint32) uint64 {
		if j%2 == 0 {
			return pfKey(seedA, (j/2)%stored)
		}
		return pfKey(seedB, j)
	}
	lengths := []uint32{0, 1, 2, 31, 32, 33, 63, 64, 65, 1000}
	var src strings.Builder
	src.WriteString(pfOakHarness)
	fmt.Fprintf(&src, `query: (j: u32): u64 = j %% u32(2) == u32(0) ? key(u64(%[1]d), (j / u32(2)) %% u32(%[2]d)) | key(u64(%[3]d), j)

main: (): i32 {
  cuckoo: [%[4]d]u64
  queries: [1000]u64
  out: [1008]u8
  cfg: filters.Cuckoo = filters.Cuckoo { buckets: u32(%[5]d), kicks: u32(%[6]d), seed: u64(%[7]d) }
  i: u32 = u32(0)
  while i < u32(%[2]d) {
    assert(filters.failure(filters.cuckoo_add(span(&cuckoo), cfg, key(u64(%[1]d), i))) == u32(0))
    i = i + u32(1)
  }
  assert(cuckoo[%[5]d] != u64(0))
  i = u32(0)
  while i < u32(1000) {
    queries[i] = query(i)
    i = i + u32(1)
  }
  emit(filters.count_ones(view(&cuckoo)))
`, seedA, stored, seedB, buckets+1, buckets, kicks, seed)
	for _, n := range lengths {
		fmt.Fprintf(&src, "  true ? {\n    j: u32 = u32(0)\n    while j < u32(1008) {\n      out[j] = u8(7)\n      j = j + u32(1)\n    }\n    all: []u64 = view(&queries)\n    emit(count_code(filters.cuckoo_contains_batch(view(&cuckoo), cfg, subslice(all, u32(0), u32(%d)), span(&out))))\n  }\n  dump8(view(&out))\n", n)
	}
	src.WriteString(`  true ? {
    all: []u64 = view(&queries)
    few: [*]u8 = span(&out)
    emit(count_code(filters.cuckoo_contains_batch(view(&cuckoo), cfg, all, few[u32(0):u32(999)])))
    emit(count_code(filters.cuckoo_contains_batch(view(&cuckoo), filters.Cuckoo { buckets: u32(3), kicks: u32(1), seed: u64(0) }, all, few)))
    emit(count_code(filters.cuckoo_contains_batch(view(&cuckoo), filters.Cuckoo { buckets: u32(128), kicks: u32(1), seed: u64(0) }, all, few)))
  }
  dump8(view(&out))
  0
}
`)
	ones := uint64(0)
	for _, b := range cuckoo.image() {
		for ; b != 0; b &= b - 1 {
			ones++
		}
	}
	want := pfEmit(ones)
	var last []byte
	for _, n := range lengths {
		answers := make([]byte, 0, n)
		count := uint64(0)
		for j := uint32(0); j < n; j++ {
			a := cuckoo.contains(query(j))
			answers = append(answers, a)
			count += uint64(a)
		}
		if n == 1000 && (count < 500 || count > 505) {
			t.Fatalf("batch of 1000: %d present, want the 500 stored keys and at most a few false positives", count)
		}
		last = append(answers, bytes.Repeat([]byte{7}, 1008-len(answers))...)
		want = append(want, pfEmit(count)...)
		want = append(want, last...)
	}
	short := uint64(0xFFFFFFFF00000000) + pfStorageTooSmall
	invalid := uint64(0xFFFFFFFF00000000) + pfInvalidConfig
	want = append(want, pfEmit(short, invalid, short)...)
	want = append(want, last...)
	pfCompare(t, "pf_batch", pfRunSource(t, "pf_batch", src.String()), want)
}

// ---- binary fuse ------------------------------------------------------------

// pfFuseGeometry is the reference geometry of FastFilter/xor_singleheader
// (binary_fuse_calculate_segment_length, binary_fuse_calculate_size_factor,
// binary_fuse8_allocate) in floating point, as published; the Oak package
// computes it in Q16 integers.
func pfFuseGeometry(n uint32) (length, count uint32) {
	length = 4
	if n > 0 {
		length = 1 << uint(math.Floor(math.Log(float64(n))/math.Log(3.33)+2.25))
	}
	if length > 262144 {
		length = 262144
	}
	capacity := uint32(0)
	if n > 1 {
		factor := math.Max(1.125, 0.875+0.25*math.Log(1000000.0)/math.Log(float64(n)))
		capacity = uint32(math.Round(float64(n) * factor))
	}
	segments := (capacity + length - 1) / length
	if segments <= 2 {
		return length, 1
	}
	return length, segments - 2
}

// pfFuseIndexes is binary_fuse8_hash_batch: the high 64 bits of the
// 128-bit product hash * (segment_count * segment_length) (math/bits here,
// two 32-bit partial products in the Oak code), then one and two segments
// on, each xored with segment-length bits of the hash.
func pfFuseIndexes(length, count uint32, h uint64) [3]uint32 {
	hi, _ := bits.Mul64(h, uint64(count)*uint64(length))
	h0 := uint32(hi)
	return [3]uint32{h0, (h0 + length) ^ (uint32(h>>18) & (length - 1)), (h0 + 2*length) ^ (uint32(h) & (length - 1))}
}

// pfPeel solves the three-cell xor system for any index function with the
// queue discipline of the Oak code (one FIFO queue, cells scanned in index
// order). ok is false when the hypergraph does not peel.
func pfPeel(cells uint32, indexes func(h uint64) [3]uint32, seed uint64, keys []uint64) (solution []uint64, ok bool) {
	acc := make([]uint64, cells)
	count := make([]uint32, cells)
	for _, key := range keys {
		h := pfMix(key ^ seed)
		for _, c := range indexes(h) {
			acc[c] ^= h
			count[c]++
		}
	}
	var queue []uint32
	for c := uint32(0); c < cells; c++ {
		if count[c] == 1 {
			queue = append(queue, c)
		}
	}
	type peeled struct {
		h  uint64
		at uint32
	}
	var stack []peeled
	for head := 0; head < len(queue); head++ {
		at := queue[head]
		if count[at] != 1 {
			continue
		}
		h := acc[at]
		stack = append(stack, peeled{h, at})
		for _, c := range indexes(h) {
			acc[c] ^= h
			count[c]--
			if count[c] == 1 {
				queue = append(queue, c)
			}
		}
	}
	if len(stack) != len(keys) {
		return nil, false
	}
	solution = make([]uint64, cells)
	for i := len(stack) - 1; i >= 0; i-- {
		p := stack[i]
		idx := indexes(p.h)
		solution[p.at] = (p.h ^ p.h>>32) ^ solution[idx[0]] ^ solution[idx[1]] ^ solution[idx[2]]
	}
	return solution, true
}

func pfFuseContains(solution []uint64, length, count uint32, seed, mask, key uint64) bool {
	h := pfMix(key ^ seed)
	idx := pfFuseIndexes(length, count, h)
	return (solution[idx[0]]^solution[idx[1]]^solution[idx[2]])&mask == (h^h>>32)&mask
}

// pfFuseSource: size with fuse_sized (or use the given geometry when
// length is nonzero), build with retry, print the outcome, the geometry,
// the seed that worked, the fingerprints, and the hit and miss counts.
func pfFuseSource(cell string, bits int, keys []uint64, bulkKeys uint32, length, count uint32, seed uint64, misses uint32, seedA, seedB uint64, attempts int) string {
	var b strings.Builder
	b.WriteString(pfOakHarness)
	n := len(keys)
	b.WriteString("main: (): i32 {\n")
	if bulkKeys > 0 {
		n = int(bulkKeys)
	} else if n > 0 {
		b.WriteString(pfLiteral("KEYS", "u64", keys))
	}
	cells := int(count+2) * int(length)
	dump := map[string]string{"u8": "dump8", "u16": "dump16"}[cell]
	fmt.Fprintf(&b, "  storage: [%d]%s\n  scratch: [%d]u64\n  cfg: filters.Fuse = filters.Fuse { segment_length: u32(%d), segment_count: u32(%d), seed: u64(%d) }\n", cells, cell, 3*cells+2*n, length, count, seed)
	fmt.Fprintf(&b, "  filters.fuse_sized(u32(%d), u64(%d)) ? | .Ok(sized) => {\n    emit(u64(sized.segment_length))\n    emit(u64(sized.segment_count))\n  } | .Err(e) => {\n    emit(u64(0))\n    emit(u64(0))\n  }\n", n, seed)
	fmt.Fprintf(&b, "  assert(filters.fuse_valid(cfg) && filters.fuse_cells(cfg) == u32(%d) && filters.fuse_scratch_words(cfg, u32(%d)) == u64(%d))\n", cells, n, 3*cells+2*n)
	b.WriteString("  i: u32 = u32(0)\n  while i < len(storage) {\n    storage[i] = " + cell + "(90)\n    i = i + u32(1)\n  }\n")
	if bulkKeys > 0 {
		fmt.Fprintf(&b, "  made: [%d]u64\n  g: u32 = u32(0)\n  while g < u32(%d) {\n    made[g] = key(u64(%d), g)\n    g = g + u32(1)\n  }\n  keys: []u64 = view(&made)\n", n, n, seedA)
	} else if n > 0 {
		b.WriteString("  keys: []u64 = view(&KEYS)\n")
	} else {
		b.WriteString("  none: [1]u64\n  whole: []u64 = view(&none)\n  keys: []u64 = subslice(whole, u32(0), u32(0))\n")
	}
	fmt.Fprintf(&b, "  filters.fuse%d_build_retry(span(&storage), cfg, keys, span(&scratch), u32(%d)) ? | .Ok(found) => {\n    cfg = found\n    emit(u64(1))\n    emit(found.seed)\n  } | .Err(e) => {\n    emit(u64(0))\n    emit(u64(filters.error_code(e)))\n  }\n", bits, attempts)
	fmt.Fprintf(&b, "  %s(view(&storage))\n", dump)
	fmt.Fprintf(&b, "  hits: u32 = u32(0)\n  j: u32 = u32(0)\n  while j < len(keys) {\n    filters.is_true(filters.fuse%d_contains(view(&storage), cfg, keys[j])) ? { hits = hits + u32(1) }\n    j = j + u32(1)\n  }\n", bits)
	fmt.Fprintf(&b, "  positives: u32 = u32(0)\n  j = u32(0)\n  while j < u32(%d) {\n    filters.is_true(filters.fuse%d_contains(view(&storage), cfg, key(u64(%d), j))) ? { positives = positives + u32(1) }\n    j = j + u32(1)\n  }\n", misses, bits, seedB)
	b.WriteString("  emit(u64(hits))\n  emit(u64(positives))\n  0\n}\n")
	return b.String()
}

// Binary fuse filters: for key sets of 0, 1, 2, a few dozen, and up to
// 100,000 keys, and several seeds each, the compiled build picks the same
// seed and writes the same fingerprints as the Go model (the published
// geometry and index mapping, an independent 128-bit product), every key is
// contained, and the measured false-positive rate and bits per key are the
// published ones.
func TestE2EStdlibProbabilisticFiltersFuse(t *testing.T) {
	rng := rand.New(rand.NewSource(2022))
	for _, c := range []struct {
		bits   int
		keys   int
		bulk   uint32
		misses uint32
		seeds  int
	}{
		{8, 0, 0, 500, 2}, {16, 0, 0, 500, 1}, {8, 1, 0, 500, 3}, {16, 1, 0, 500, 2}, {8, 2, 0, 500, 3}, {16, 2, 0, 500, 2}, {8, 3, 0, 500, 3},
		{8, 7, 0, 500, 3}, {8, 30, 0, 5000, 4}, {16, 48, 0, 5000, 3}, {8, 100, 0, 5000, 3}, {8, 1000, 0, 20000, 2}, {16, 5000, 0, 20000, 2},
		{8, 0, 100000, 400000, 1}, {16, 0, 100000, 3000000, 1},
	} {
		for round := 0; round < c.seeds; round++ {
			name := fmt.Sprintf("pf_fuse%d_%d_%d_%d", c.bits, c.keys, c.bulk, round)
			cell := map[int]string{8: "u8", 16: "u16"}[c.bits]
			mask := uint64(1)<<c.bits - 1
			seedA, seedB := rng.Uint64(), rng.Uint64()
			var keys []uint64
			if c.bulk > 0 {
				for j := uint32(0); j < c.bulk; j++ {
					keys = append(keys, pfKey(seedA, j))
				}
			} else {
				for len(keys) < c.keys {
					keys = append(keys, rng.Uint64())
				}
			}
			length, count := pfFuseGeometry(uint32(len(keys)))
			cells := (count + 2) * length
			indexes := func(h uint64) [3]uint32 { return pfFuseIndexes(length, count, h) }
			seed := rng.Uint64()
			tried := seed
			var solution []uint64
			for attempt := 0; ; attempt++ {
				if attempt == 200 {
					t.Fatalf("%s: no seed peeled in 200 attempts", name)
				}
				var ok bool
				if solution, ok = pfPeel(cells, indexes, tried, keys); ok {
					break
				}
				tried = pfMix(tried + pfGolden)
			}
			for _, key := range keys {
				if !pfFuseContains(solution, length, count, tried, mask, key) {
					t.Fatalf("%s: model solution misses key %d", name, key)
				}
				idx := pfFuseIndexes(length, count, pfMix(key^tried))
				if idx[0] >= cells || idx[1] >= cells || idx[2] >= cells || idx[0]/length+1 != idx[1]/length || idx[1]/length+1 != idx[2]/length {
					t.Fatalf("%s: indexes %v are not in three consecutive segments of %d cells", name, idx, cells)
				}
			}
			positives := uint32(0)
			for j := uint32(0); j < c.misses; j++ {
				if pfFuseContains(solution, length, count, tried, mask, pfKey(seedB, j)) {
					positives++
				}
			}
			source := pfFuseSource(cell, c.bits, keys, c.bulk, length, count, seed, c.misses, seedA, seedB, 200)
			want := append(pfEmit(uint64(length), uint64(count), 1, tried), pfXorImage(solution, c.bits)...)
			want = append(want, pfEmit(uint64(len(keys)), uint64(positives))...)
			pfCompare(t, name, pfRunSource(t, name, source), want)
			if c.misses >= 100000 {
				pfRateOK(t, name, positives, c.misses, 1/float64(mask+1))
				perKey := float64(cells) * float64(c.bits) / float64(len(keys))
				// The published 9.0 (18.0) bits per key is the limit for a
				// million keys or more; at 100,000 the size factor is 1.175.
				t.Logf("%s: %.2f bits per key with the reference geometry", name, perKey)
				if perKey > 9.6*float64(c.bits)/8 {
					t.Fatalf("%s: %.2f bits per key", name, perKey)
				}
			}
		}
	}
}

// fuse_sized against the published floating-point geometry over a sweep of
// key counts, including every power of 3.33 boundary region sampled
// densely at small sizes. The Q16 logarithm may round a boundary the other
// way; the test reports how often and requires a valid, sufficient
// geometry everywhere.
func TestE2EStdlibProbabilisticFiltersFuseSizing(t *testing.T) {
	var counts []uint32
	for n := uint32(0); n <= 3000; n++ {
		counts = append(counts, n)
	}
	rng := rand.New(rand.NewSource(333))
	for i := 0; i < 3000; i++ {
		counts = append(counts, uint32(rng.Int63n(1<<uint(12+rng.Intn(20)))))
	}
	counts = append(counts, 1000000, 100000000, 4294967295, 124116, 124117, 124118, 259545, 413309, 413310, 413313, 413314, 14933, 15789)
	var src strings.Builder
	src.WriteString(pfOakHarness)
	src.WriteString("main: (): i32 {\n")
	src.WriteString(pfLiteral("COUNTS", "u64", func() []uint64 {
		out := make([]uint64, len(counts))
		for i, n := range counts {
			out[i] = uint64(n)
		}
		return out
	}()))
	src.WriteString("  i: u32 = u32(0)\n  while i < len(COUNTS) {\n    filters.fuse_sized(u32_trunc_u64(COUNTS[i]), u64(9)) ? | .Ok(cfg) => {\n      assert(filters.fuse_valid(cfg) && cfg.seed == u64(9))\n      emit((u64(cfg.segment_count) << u64(32)) + u64(cfg.segment_length))\n    } | .Err(e) => { emit(u64(0)) }\n    i = i + u32(1)\n  }\n  0\n}\n")
	got := pfRunSource(t, "pf_fuse_sizing", src.String())
	if len(got) != 8*len(counts) {
		t.Fatalf("sizing output has %d bytes, want %d", len(got), 8*len(counts))
	}
	differ := 0
	for i, n := range counts {
		packed := binary.LittleEndian.Uint64(got[8*i:])
		length, count := uint32(packed), uint32(packed>>32)
		wantLength, wantCount := pfFuseGeometry(n)
		if packed == 0 {
			// Refused: the reference geometry does not fit a u32 cell count.
			if float64(n)*1.125+2*float64(wantLength) <= 4294967295 {
				t.Fatalf("fuse_sized(%d) failed", n)
			}
			continue
		}
		if length != wantLength || count != wantCount {
			differ++
			t.Logf("fuse_sized(%d) = (%d, %d), reference (%d, %d)", n, length, count, wantLength, wantCount)
			// A different rounding must still be a sound geometry: a power
			// of two within a factor of two of the reference, and at least
			// 1.125 n cells in the hashed part plus the two extra segments.
			if length == 0 || length&(length-1) != 0 || (length != wantLength && length != 2*wantLength && 2*length != wantLength) {
				t.Fatalf("fuse_sized(%d): segment length %d, reference %d", n, length, wantLength)
			}
			if n > 1 && float64(count+2)*float64(length) < 1.124*float64(n) {
				t.Fatalf("fuse_sized(%d): %d segments of %d cells is too small", n, count, length)
			}
		}
	}
	t.Logf("fuse_sized differs from the floating-point reference geometry on %d of %d key counts", differ, len(counts))
	if differ*200 > len(counts) {
		t.Fatalf("fuse_sized differs from the reference on %d of %d key counts", differ, len(counts))
	}
}

// Failure paths of the fuse builds: a duplicate key never peels, a
// configuration error or short storage or scratch is reported, and in every
// case the fingerprint storage keeps its bytes.
func TestE2EStdlibProbabilisticFiltersFuseFailure(t *testing.T) {
	src := `
import("probabilistic/filters")

main: (): i32 {
  keys: [7]u64 = [7]u64{ 11, 22, 33, 44, 55, 66, 22 }
  narrow: [24]u8
  wide: [24]u16
  j: u32 = u32(0)
  while j < u32(24) {
    narrow[j] = u8(0x5A)
    wide[j] = u16(0x5A5A)
    j = j + u32(1)
  }
  scratch: [86]u64
  cfg: filters.Fuse = filters.Fuse { segment_length: u32(8), segment_count: u32(1), seed: u64(3) }
  assert(filters.fuse_valid(cfg) && filters.fuse_cells(cfg) == u32(24) && filters.fuse_scratch_words(cfg, u32(7)) == u64(86))
  odd: filters.Fuse = filters.Fuse { segment_length: u32(12), segment_count: u32(1), seed: u64(3) }
  tiny: filters.Fuse = filters.Fuse { segment_length: u32(2), segment_count: u32(1), seed: u64(3) }
  huge: filters.Fuse = filters.Fuse { segment_length: u32(524288), segment_count: u32(1), seed: u64(3) }
  none: filters.Fuse = filters.Fuse { segment_length: u32(8), segment_count: u32(0), seed: u64(3) }
  many: filters.Fuse = filters.Fuse { segment_length: u32(8), segment_count: u32(16382), seed: u64(3) }
  big: filters.Fuse = filters.Fuse { segment_length: u32(8), segment_count: u32(2), seed: u64(3) }
  assert(!filters.fuse_valid(odd) && !filters.fuse_valid(tiny) && !filters.fuse_valid(huge) && !filters.fuse_valid(none) && !filters.fuse_valid(many) && filters.fuse_valid(big))
  // Duplicate key: every seed fails.
  assert(filters.count_failure(filters.fuse8_build(span(&narrow), cfg, view(&keys), span(&scratch))) == u32(7))
  assert(filters.count_failure(filters.fuse16_build(span(&wide), cfg, view(&keys), span(&scratch))) == u32(7))
  filters.fuse8_build_retry(span(&narrow), cfg, view(&keys), span(&scratch), u32(20)) ? | .Ok(found) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(7)) }
  filters.fuse16_build_retry(span(&wide), cfg, view(&keys), span(&scratch), u32(20)) ? | .Ok(found) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(7)) }
  filters.fuse8_build_retry(span(&narrow), cfg, view(&keys), span(&scratch), u32(0)) ? | .Ok(found) => { assert(false) } | .Err(e) => { assert(filters.error_code(e) == u32(7)) }
  // Configuration, storage and scratch errors.
  assert(filters.count_failure(filters.fuse8_build(span(&narrow), odd, view(&keys), span(&scratch))) == u32(1))
  assert(filters.count_failure(filters.fuse8_build(span(&narrow), none, view(&keys), span(&scratch))) == u32(1))
  assert(filters.count_failure(filters.fuse16_build(span(&wide), huge, view(&keys), span(&scratch))) == u32(1))
  assert(filters.count_failure(filters.fuse8_build(span(&narrow), big, view(&keys), span(&scratch))) == u32(2))
  assert(filters.count_failure(filters.fuse16_build(span(&wide), big, view(&keys), span(&scratch))) == u32(2))
  true ? {
    short: [*]u64 = span(&scratch)
    assert(filters.count_failure(filters.fuse8_build(span(&narrow), cfg, view(&keys), short[u32(0):u32(85)])) == u32(6))
    assert(filters.count_failure(filters.fuse16_build(span(&wide), cfg, view(&keys), short[u32(0):u32(85)])) == u32(6))
  }
  assert(filters.failure(filters.fuse8_contains(view(&narrow), tiny, u64(1))) == u32(1))
  assert(filters.failure(filters.fuse8_contains(view(&narrow), big, u64(1))) == u32(2))
  assert(filters.failure(filters.fuse16_contains(view(&wide), many, u64(1))) == u32(1))
  assert(filters.failure(filters.fuse16_contains(view(&wide), big, u64(1))) == u32(2))
  j = u32(0)
  while j < u32(24) {
    assert(narrow[j] == u8(0x5A) && wide[j] == u16(0x5A5A))
    j = j + u32(1)
  }
  // Six distinct keys build (with reseeding) on both widths and are found.
  whole: []u64 = view(&keys)
  six: []u64 = subslice(whole, u32(0), u32(6))
  filters.fuse8_build_retry(span(&narrow), cfg, six, span(&scratch), u32(200)) ? | .Err(e) => { assert(false) } | .Ok(found) => {
    j = u32(0)
    while j < u32(6) {
      assert(filters.is_true(filters.fuse8_contains(view(&narrow), found, six[j])))
      j = j + u32(1)
    }
  }
  filters.fuse16_build_retry(span(&wide), cfg, six, span(&scratch), u32(200)) ? | .Err(e) => { assert(false) } | .Ok(found) => {
    j = u32(0)
    while j < u32(6) {
      assert(filters.is_true(filters.fuse16_contains(view(&wide), found, six[j])))
      j = j + u32(1)
    }
  }
  42
}
`
	runHashProgram(t, "pf_fuse_failure", src)
}
