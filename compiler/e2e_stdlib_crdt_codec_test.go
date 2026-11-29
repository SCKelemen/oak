package compiler

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// The canonical encoding of the crdt package (stdlib/crdt_codec.oak)
// against a Go codec written from the format's specification
// (docs/spec/106-crdt.md section 14), in both directions.
//
// The Go side is deliberately not a transcription of the Oak code. Its
// decoder materializes a state leniently, then accepts the bytes exactly
// when that state is valid (crdtCodecValid, the package's `*_valid` rules
// restated) and its encoding is the input, byte for byte: "accepted" is by
// definition "the encoding of a valid state". The Oak decoder never
// materializes anything before it has decided; it walks the bytes.
//
// States come from the models' traces (the dot store with clouds left by
// out-of-order deltas, sequences with tombstones and concurrent siblings,
// the sorted sets) and from boundary values. For every state the corpus
// holds: the encoding Oak must produce (Go's bytes, compared in the Oak
// driver); Go's bytes for Oak to decode back into the state; the same with
// storage one too short (`Full`) and for another replica count
// (`ShapeMismatch`); mutations of the bytes (bit flips, truncations,
// extensions, replaced, inserted and deleted bytes), each with the verdict
// of the Go decoder, which Oak must share; and mutations of the state,
// which Oak must refuse to encode exactly when the Go rules call them
// invalid. After every accepted decode the driver also re-encodes the
// decoded state and requires the input bytes back, and after every refused
// call that the destination is untouched.
//
// The driver is self-checking, so the same program runs compiled and in
// the interpreter.

const (
	crdtCodecG = iota + 1
	crdtCodecPN
	crdtCodecB
	crdtCodecLww
	crdtCodecReg
	crdtCodecGSet
	crdtCodecLwwSet
	crdtCodecDots
	crdtCodecSeq
)

const crdtDotSeqMax = 1<<48 - 1

// crdtCodecState is a state of any type as words. n is the vector length
// (the word count for the counters), c the cloud count, m the record count.
//
//	counters  n words
//	lww       ts, actor, value
//	reg       value
//	gset      m elements
//	lwwset    m records of key, add, rm
//	dots      n vector words, c cloud dots, m records of key, dot
//	seq       n vector words, m records of id, parent, right, value, flags
type crdtCodecState struct {
	kind    int
	n, c, m int
	words   []uint64
}

func (s crdtCodecState) vv() []uint64    { return s.words[:s.n] }
func (s crdtCodecState) cloud() []uint64 { return s.words[s.n : s.n+s.c] }
func (s crdtCodecState) record(i, width int) []uint64 {
	base := s.n + s.c
	if s.kind == crdtCodecGSet || s.kind == crdtCodecLwwSet {
		base = 0
	}
	return s.words[base+i*width : base+(i+1)*width]
}

func crdtBoundedShape(words int) bool {
	n := 0
	for n*(n+1) < words {
		n++
	}
	return n*(n+1) == words
}

// crdtCodecValid restates the validity rules: 0, or the error an encoder
// reports for the state.
func crdtCodecValid(s crdtCodecState) uint64 {
	invalid := func(bad bool) uint64 {
		if bad {
			return crdtInvalid
		}
		return crdtOk
	}
	switch s.kind {
	case crdtCodecPN:
		if s.n%2 != 0 {
			return crdtShapeMismatch
		}
	case crdtCodecB:
		if !crdtBoundedShape(s.n) {
			return crdtShapeMismatch
		}
	case crdtCodecGSet:
		for i := 1; i < s.m; i++ {
			if s.words[i-1] >= s.words[i] {
				return crdtInvalid
			}
		}
	case crdtCodecLwwSet:
		for i := 0; i < s.m; i++ {
			e := s.record(i, 3)
			if e[1] == 0 && e[2] == 0 {
				return crdtInvalid
			}
			if i > 0 && s.record(i-1, 3)[0] >= e[0] {
				return crdtInvalid
			}
		}
	case crdtCodecDots:
		return invalid(!crdtCodecDotsValid(s))
	case crdtCodecSeq:
		return invalid(!crdtCodecSeqValid(s))
	}
	return crdtOk
}

func crdtCodecDotsValid(s crdtCodecState) bool {
	vv, cloud := s.vv(), s.cloud()
	if s.n > 65536 {
		return false
	}
	for _, w := range vv {
		if w > crdtDotSeqMax {
			return false
		}
	}
	inCloud := map[uint64]bool{}
	for i, d := range cloud {
		actor, seq := d>>48, d&crdtDotSeqMax
		if actor >= uint64(s.n) || (i > 0 && cloud[i-1] >= d) || seq <= vv[actor]+1 {
			return false
		}
		inCloud[d] = true
	}
	for i := 0; i < s.m; i++ {
		e := s.record(i, 2)
		actor, seq := e[1]>>48, e[1]&crdtDotSeqMax
		if seq == 0 || actor >= uint64(s.n) || (seq > vv[actor] && !inCloud[e[1]]) {
			return false
		}
		if i > 0 {
			p := s.record(i-1, 2)
			if p[0] > e[0] || (p[0] == e[0] && p[1] >= e[1]) {
				return false
			}
		}
	}
	return true
}

func crdtCodecSeqValid(s crdtCodecState) bool {
	vv := s.vv()
	if s.n > 65536 || s.m > 1<<31-1 {
		return false
	}
	for _, w := range vv {
		if w > crdtDotSeqMax {
			return false
		}
	}
	held := map[uint64]bool{}
	for i := 0; i < s.m; i++ {
		held[s.record(i, 5)[0]] = true
	}
	for i := 0; i < s.m; i++ {
		node := s.record(i, 5)
		id, parent, right, flags := node[0], node[1], node[2], node[4]
		actor, seq := id>>48, id&crdtDotSeqMax
		if seq == 0 || flags > 3 || parent == id || right == id {
			return false
		}
		if actor >= uint64(s.n) || seq > vv[actor] {
			return false
		}
		if i > 0 && s.record(i-1, 5)[0] >= id {
			return false
		}
		// A parent or right origin by the same actor was created earlier.
		if (parent>>48 == actor && parent >= id) || (right>>48 == actor && right >= id) {
			return false
		}
		if flags&1 != 0 {
			if right != 0 && right == parent {
				return false
			}
		} else if parent == 0 || right != parent {
			return false
		}
		if (parent != 0 && !held[parent]) || (right != 0 && !held[right]) {
			return false
		}
	}
	return true
}

// crdtCodecRef is ref(x) for the node of rank i: 0 for none, 2d - 1 for
// the node d ranks before, 2d for the node d ranks after.
func crdtCodecRef(rank map[uint64]int, i int, id uint64) uint64 {
	if id == 0 {
		return 0
	}
	r := rank[id]
	if r < i {
		return uint64(i-r)*2 - 1
	}
	return uint64(r-i) * 2
}

// crdtCodecEncode is the encoding of a valid state, from the specification.
func crdtCodecEncode(s crdtCodecState) []byte {
	b, _ := crdtCodecEncodeWith(s, nil)
	return b
}

// crdtCodecEncodeWith writes the encoding with each integer passed through
// `tamper` (its index among the integers written, its value) first, and
// returns the number of integers: the way the tests spell an encoding that
// is wrong in exactly one field. On a state that is not valid it writes
// what the layout dictates, wrapped differences and all.
func crdtCodecEncodeWith(s crdtCodecState, tamper func(i int, v uint64) uint64) ([]byte, int) {
	b := []byte{1, byte(s.kind)}
	integers := 0
	change := func(v uint64) uint64 {
		if tamper != nil {
			v = tamper(integers, v)
		}
		integers++
		return v
	}
	uv := func(v uint64) { b = binary.AppendUvarint(b, change(v)) }
	switch s.kind {
	case crdtCodecG, crdtCodecPN, crdtCodecB:
		uv(uint64(s.n))
		for _, w := range s.words {
			uv(w)
		}
	case crdtCodecLww, crdtCodecReg:
		for _, w := range s.words {
			uv(w)
		}
	case crdtCodecGSet:
		uv(uint64(s.m))
		for i, w := range s.words {
			if i == 0 {
				uv(w)
			} else {
				uv(w - s.words[i-1] - 1)
			}
		}
	case crdtCodecLwwSet:
		uv(uint64(s.m))
		for i := 0; i < s.m; i++ {
			e := s.record(i, 3)
			if i == 0 {
				uv(e[0])
			} else {
				uv(e[0] - s.record(i-1, 3)[0] - 1)
			}
			uv(e[1])
			uv(e[2])
		}
	case crdtCodecDots:
		uv(uint64(s.n))
		uv(uint64(s.c))
		uv(uint64(s.m))
		for _, w := range s.words[:s.n+s.c] {
			b = binary.LittleEndian.AppendUint64(b, change(w))
		}
		key := uint64(0)
		for i := 0; i < s.m; i++ {
			e := s.record(i, 2)
			uv(e[0] - key)
			uv(e[1] >> 48)
			uv(e[1] & crdtDotSeqMax)
			key = e[0]
		}
	case crdtCodecSeq:
		uv(uint64(s.n))
		uv(uint64(s.m))
		rank := map[uint64]int{}
		for i := 0; i < s.m; i++ {
			rank[s.record(i, 5)[0]] = i
		}
		i := 0
		for actor := 0; actor < s.n; actor++ {
			end := i
			for end < s.m && s.record(end, 5)[0]>>48 == uint64(actor) {
				end++
			}
			uv(s.words[actor])
			uv(uint64(end - i))
			prev := uint64(0)
			for ; i < end; i++ {
				node := s.record(i, 5)
				// link: 16 * ref(parent), the two "follows" bits, the flags.
				seq := node[0] & crdtDotSeqMax
				link := crdtCodecRef(rank, i, node[1])*16 + node[4]
				skip := seq - prev - 1
				if skip != 0 {
					link += 4
				}
				origin := node[4]&1 != 0 && node[2] != 0
				if origin {
					link += 8
				}
				uv(link)
				if skip != 0 {
					uv(skip - 1)
				}
				if origin {
					uv(crdtCodecRef(rank, i, node[2]) - 1)
				}
				uv(node[3])
				prev = seq
			}
		}
	}
	return b, integers
}

// crdtWireReader reads canonical LEB128 integers and fixed words; any
// malformed or over-long integer or a read past the end sets bad.
type crdtWireReader struct {
	b   []byte
	at  int
	bad bool
}

func (r *crdtWireReader) uv() uint64 {
	if r.bad {
		return 0
	}
	v, n := binary.Uvarint(r.b[r.at:])
	if n <= 0 || (n > 1 && r.b[r.at+n-1] == 0) {
		r.bad = true
		return 0
	}
	r.at += n
	return v
}

func (r *crdtWireReader) word() uint64 {
	if r.bad || len(r.b)-r.at < 8 {
		r.bad = true
		return 0
	}
	v := binary.LittleEndian.Uint64(r.b[r.at:])
	r.at += 8
	return v
}

// crdtCodecParse materializes whatever state the bytes spell, without
// judging it; ok is false only when no state can be built at all (a bad
// integer, a count the input cannot hold, a sum past its width, a rank
// outside the nodes).
func crdtCodecParse(kind int, b []byte) (crdtCodecState, bool) {
	s := crdtCodecState{kind: kind}
	if len(b) < 2 || b[0] != 1 || b[1] != byte(kind) {
		return s, false
	}
	r := &crdtWireReader{b: b, at: 2}
	count := func() int {
		v := r.uv()
		if v > uint64(len(b)) {
			r.bad = true
			return 0
		}
		return int(v)
	}
	// next is the element one gap after prev in a strictly increasing run.
	next := func(i int, prev, gap uint64) uint64 {
		if i == 0 {
			return gap
		}
		if prev == ^uint64(0) || gap > ^uint64(0)-prev-1 {
			r.bad = true
			return 0
		}
		return prev + gap + 1
	}
	switch kind {
	case crdtCodecG, crdtCodecPN, crdtCodecB:
		s.n = count()
		for i := 0; i < s.n && !r.bad; i++ {
			s.words = append(s.words, r.uv())
		}
	case crdtCodecLww:
		s.words = []uint64{r.uv(), r.uv(), r.uv()}
	case crdtCodecReg:
		s.words = []uint64{r.uv()}
	case crdtCodecGSet:
		s.m = count()
		prev := uint64(0)
		for i := 0; i < s.m && !r.bad; i++ {
			prev = next(i, prev, r.uv())
			s.words = append(s.words, prev)
		}
	case crdtCodecLwwSet:
		s.m = count()
		prev := uint64(0)
		for i := 0; i < s.m && !r.bad; i++ {
			prev = next(i, prev, r.uv())
			s.words = append(s.words, prev, r.uv(), r.uv())
		}
	case crdtCodecDots:
		s.n, s.c, s.m = count(), count(), count()
		for i := 0; i < s.n+s.c && !r.bad; i++ {
			s.words = append(s.words, r.word())
		}
		key := uint64(0)
		for i := 0; i < s.m && !r.bad; i++ {
			delta, actor, seq := r.uv(), r.uv(), r.uv()
			if delta > ^uint64(0)-key || actor > 65535 || seq > crdtDotSeqMax {
				r.bad = true
			}
			key += delta
			s.words = append(s.words, key, actor<<48|seq)
		}
	case crdtCodecSeq:
		s.n, s.m = count(), count()
		type row struct {
			id, parent, right, value, flags uint64
			leftChild                       bool
		}
		var rows []row
		// at is the rank a reference names from rank i: -1 for none.
		at := func(i int, code uint64) int {
			if code == 0 {
				return -1
			}
			d := code / 2
			if d > uint64(len(b)) {
				r.bad = true
				return -1
			}
			target := i + int(d)
			if code%2 == 1 {
				target = i - int(d) - 1
			}
			if target < 0 || target >= s.m {
				r.bad = true
				return -1
			}
			return target
		}
		for actor := 0; actor < s.n && !r.bad; actor++ {
			s.words = append(s.words, r.uv())
			block := count()
			seq := uint64(0)
			for j := 0; j < block && !r.bad; j++ {
				link := r.uv()
				skip, origin := uint64(0), uint64(0)
				if link&4 != 0 {
					skip = r.uv() + 1
				}
				if link&8 != 0 {
					origin = r.uv() + 1
				}
				// A written field of 2^64 - 1 stands for no value at all.
				seq += skip + 1
				if skip > crdtDotSeqMax || (skip == 0 && link&4 != 0) || (origin == 0 && link&8 != 0) || seq > crdtDotSeqMax || actor > 65535 || link>>4 > uint64(len(b))*2+2 {
					r.bad = true
					break
				}
				// A right origin under a left child has no state: refused.
				if link&8 != 0 && link&1 == 0 {
					r.bad = true
					break
				}
				rows = append(rows, row{id: uint64(actor)<<48 | seq, parent: link >> 4, right: origin, value: r.uv(), flags: link & 3, leftChild: link&1 == 0})
			}
		}
		if len(rows) != s.m {
			r.bad = true
		}
		for i := 0; i < len(rows) && !r.bad; i++ {
			one := rows[i]
			node := []uint64{one.id, 0, 0, one.value, one.flags}
			if p := at(i, one.parent); p >= 0 {
				node[1] = rows[p].id
			}
			if one.leftChild {
				node[2] = node[1]
			} else if q := at(i, one.right); q >= 0 {
				node[2] = rows[q].id
			}
			s.words = append(s.words, node...)
		}
	}
	return s, !r.bad && r.at == len(b)
}

// crdtCodecDecode accepts exactly the encodings of valid states.
func crdtCodecDecode(kind int, b []byte) (crdtCodecState, bool) {
	s, ok := crdtCodecParse(kind, b)
	if !ok || crdtCodecValid(s) != crdtOk || !bytes.Equal(crdtCodecEncode(s), b) {
		return crdtCodecState{}, false
	}
	return s, true
}

// A case of the driver: an encode (state in, bytes and code expected) or a
// decode (bytes in, state and code expected) with the storage it is given.
type crdtCodecCase struct {
	decode        bool
	state         crdtCodecState
	wire          []byte
	code          uint64
	dn, cap, cap2 int
	note          string
}

const crdtCodecPreludeCompiled = `package main
import("crdt")
putchar: (ch: c.Int): c.Int = c.extern("putchar")

report: (failed: u32): () {
  _ = putchar(c.Int(99))
  _ = putchar(c.Int(97))
  _ = putchar(c.Int(115))
  _ = putchar(c.Int(101))
  _ = putchar(c.Int(32))
  scale: u32 = u32(1000000000)
  shown: Bool = false
  while scale != u32(0) {
    digit: u32 = (failed / scale) % u32(10)
    shown = shown || digit != u32(0) || scale == u32(1)
    shown ? { _ = putchar(c.Int(i32_bits_u32(digit + u32(48)))) }
    scale = scale / u32(10)
  }
  _ = putchar(c.Int(10))
}
`

const crdtCodecPreludeInterpreted = `package main
import("crdt")

report: (failed: u32): () { }
`

const crdtCodecDriver = `
SENT: u64 = 11936128518282651045

err_code: (e: crdt.Error): u64 {
  e ?
    | .ShapeMismatch => u64(1)
    | .ActorOutOfRange => u64(2)
    | .Overflow => u64(3)
    | .Full => u64(4)
    | .Invalid => u64(5)
    | .Insufficient => u64(6)
}

code_u32: (r: Result[u32, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_u32: (r: Result[u32, crdt.Error]): u32 = r ? | .Ok(v) => v | .Err(e) => u32(0)
code_u64: (r: Result[u64, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_u64: (r: Result[u64, crdt.Error]): u64 = r ? | .Ok(v) => v | .Err(e) => u64(0)
code_size: (r: Result[crdt.DotSize, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_size: (r: Result[crdt.DotSize, crdt.Error]): crdt.DotSize = r ? | .Ok(v) => v | .Err(e) => crdt.DotSize { count: u32(0), cloud: u32(0) }

same_bytes: (a: []u8, b: []u8): Bool {
  ok: Bool = len(a) == len(b)
  i: u32 = 0
  while ok && i < len(a) {
    ok = a[i] == b[i]
    i = i + u32(1)
  }
  ok
}

// bytes_are: every byte from 'from' on is the fill byte.
bytes_are: (src: []u8, from: u32): Bool {
  ok: Bool = true
  i: u32 = from
  while ok && i < len(src) {
    ok = src[i] == u8(170)
    i = i + u32(1)
  }
  ok
}

same_words: (a: []u64, b: []u64): Bool {
  ok: Bool = len(a) == len(b)
  i: u32 = 0
  while ok && i < len(a) {
    ok = a[i] == b[i]
    i = i + u32(1)
  }
  ok
}

words_are: (src: []u64, from: u32): Bool {
  ok: Bool = true
  i: u32 = from
  while ok && i < len(src) {
    ok = src[i] == SENT
    i = i + u32(1)
  }
  ok
}

// The records of a state against 'count' records of words, and nothing but
// the sentinel after them.
elems_match: (items: []crdt.LwwElem, st: []u64, count: u32): Bool {
  ok: Bool = count <= len(items)
  i: u32 = 0
  while ok && i < len(items) {
    ok = i < count ? (items[i].key == st[i * u32(3)] && items[i].add == st[i * u32(3) + u32(1)] && items[i].rm == st[i * u32(3) + u32(2)]) | (items[i].key == SENT && items[i].add == SENT && items[i].rm == SENT)
    i = i + u32(1)
  }
  ok
}

dotted_match: (items: []crdt.Dotted, st: []u64, count: u32): Bool {
  ok: Bool = count <= len(items)
  i: u32 = 0
  while ok && i < len(items) {
    ok = i < count ? (items[i].key == st[i * u32(2)] && items[i].dot == st[i * u32(2) + u32(1)]) | (items[i].key == SENT && items[i].dot == SENT)
    i = i + u32(1)
  }
  ok
}

nodes_match: (items: []crdt.SeqNode, st: []u64, count: u32): Bool {
  ok: Bool = count <= len(items)
  i: u32 = 0
  while ok && i < len(items) {
    b: u32 = i * u32(5)
    ok = i < count ? (items[i].id == st[b] && items[i].parent == st[b + u32(1)] && items[i].right == st[b + u32(2)] && items[i].value == st[b + u32(3)] && items[i].flags == st[b + u32(4)]) | (items[i].id == SENT && items[i].parent == SENT && items[i].right == SENT && items[i].value == SENT && items[i].flags == SENT)
    i = i + u32(1)
  }
  ok
}

// run_encode: encode the state 'st' (n vector words, c cloud dots, m
// records) into 'cap' bytes and compare with the expected code and bytes;
// the size function must agree and a refused call must write nothing.
run_encode: (kind: u64, st: []u64, n: u32, c: u32, m: u32, expect: []u8, want: u64, cap: u32): Bool {
  buf: [$B]u8
  elems: [$CAP]crdt.LwwElem
  entries: [$CAP]crdt.Dotted
  nodes: [$CAP]crdt.SeqNode
  i: u32 = 0
  while i < u32($B) {
    buf[i] = u8(170)
    i = i + u32(1)
  }
  i = u32(0)
  while i < m && kind == u64(7) {
    elems[i] = crdt.LwwElem { key: st[i * u32(3)], add: st[i * u32(3) + u32(1)], rm: st[i * u32(3) + u32(2)] }
    i = i + u32(1)
  }
  i = u32(0)
  while i < m && kind == u64(8) {
    entries[i] = crdt.Dotted { key: st[n + c + i * u32(2)], dot: st[n + c + i * u32(2) + u32(1)] }
    i = i + u32(1)
  }
  i = u32(0)
  while i < m && kind == u64(9) {
    b: u32 = n + i * u32(5)
    nodes[i] = crdt.SeqNode { id: st[b], parent: st[b + u32(1)], right: st[b + u32(2)], value: st[b + u32(3)], flags: st[b + u32(4)] }
    i = i + u32(1)
  }
  code: u64 = 99
  written: u32 = 0
  size_code: u64 = 0
  size: u64 = 0
  true ? {
    dst: [*]u8 = span(&buf)[u32(0):cap]
    kind == u64(1) ? {
      size = crdt.gcounter_encoded_size(st[u32(0):n])
      res: Result[u32, crdt.Error] = crdt.gcounter_encode(dst, st[u32(0):n])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(2) ? {
      sz: Result[u64, crdt.Error] = crdt.pncounter_encoded_size(st[u32(0):n])
      size_code = code_u64(sz)
      size = value_u64(sz)
      res: Result[u32, crdt.Error] = crdt.pncounter_encode(dst, st[u32(0):n])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(3) ? {
      sz: Result[u64, crdt.Error] = crdt.bcounter_encoded_size(st[u32(0):n])
      size_code = code_u64(sz)
      size = value_u64(sz)
      res: Result[u32, crdt.Error] = crdt.bcounter_encode(dst, st[u32(0):n])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(4) ? {
      reg: crdt.Lww = crdt.Lww { ts: st[0], actor: st[1], value: st[2] }
      size = crdt.lww_encoded_size(reg)
      res: Result[u32, crdt.Error] = crdt.lww_encode(dst, reg)
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(5) ? {
      size = crdt.reg_encoded_size(st[0])
      res: Result[u32, crdt.Error] = crdt.reg_encode(dst, st[0])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(6) ? {
      sz: Result[u64, crdt.Error] = crdt.gset_encoded_size(st[u32(0):m])
      size_code = code_u64(sz)
      size = value_u64(sz)
      res: Result[u32, crdt.Error] = crdt.gset_encode(dst, st[u32(0):m])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(7) ? {
      sz: Result[u64, crdt.Error] = crdt.lwwset_encoded_size(view(&elems)[u32(0):m])
      size_code = code_u64(sz)
      size = value_u64(sz)
      res: Result[u32, crdt.Error] = crdt.lwwset_encode(dst, view(&elems)[u32(0):m])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(8) ? {
      sz: Result[u64, crdt.Error] = crdt.dots_encoded_size(view(&entries)[u32(0):m], st[u32(0):n], st[n:n + c])
      size_code = code_u64(sz)
      size = value_u64(sz)
      res: Result[u32, crdt.Error] = crdt.dots_encode(dst, view(&entries)[u32(0):m], st[u32(0):n], st[n:n + c])
      code = code_u32(res)
      written = value_u32(res)
    }
    kind == u64(9) ? {
      sz: Result[u64, crdt.Error] = crdt.seq_encoded_size(view(&nodes)[u32(0):m], st[u32(0):n])
      size_code = code_u64(sz)
      size = value_u64(sz)
      res: Result[u32, crdt.Error] = crdt.seq_encode(dst, view(&nodes)[u32(0):m], st[u32(0):n])
      code = code_u32(res)
      written = value_u32(res)
    }
  }
  out: []u8 = view(&buf)
  // Full is the encoder's alone: the size function still answers.
  sized: Bool = want == u64(4) || want == u64(0) ? (size_code == u64(0) && size == u64(len(expect))) | size_code == want
  code == want && sized && (code == u64(0) ? (written == len(expect) && same_bytes(out[u32(0):written], expect) && bytes_are(out, written)) | bytes_are(out, u32(0)))
}

// run_decode: decode 'src' into storage of dn vector words, 'cap' records
// and 'cap2' cloud dots, all filled with a sentinel first. A refused call
// must leave every word the sentinel; an accepted one must produce the
// expected state 'exp' (n, c, m), a state the package calls valid, touch
// nothing past it, and encode back to exactly 'src'.
run_decode: (kind: u64, src: []u8, want: u64, exp: []u64, n: u32, c: u32, m: u32, dn: u32, cap: u32, cap2: u32): Bool {
  words: [$W]u64
  cloud: [$W]u64
  elems: [$CAP]crdt.LwwElem
  entries: [$CAP]crdt.Dotted
  nodes: [$CAP]crdt.SeqNode
  buf: [$B]u8
  i: u32 = 0
  while i < u32($W) {
    words[i] = SENT
    cloud[i] = SENT
    i = i + u32(1)
  }
  i = u32(0)
  while i < u32($CAP) {
    elems[i] = crdt.LwwElem { key: SENT, add: SENT, rm: SENT }
    entries[i] = crdt.Dotted { key: SENT, dot: SENT }
    nodes[i] = crdt.SeqNode { id: SENT, parent: SENT, right: SENT, value: SENT, flags: SENT }
    i = i + u32(1)
  }
  code: u64 = 99
  good: Bool = false
  recode: u64 = 99
  again: u32 = 0
  // What the call may have written: vector words, cloud dots, records.
  used: u32 = 0
  used_cloud: u32 = 0
  used_elems: u32 = 0
  used_entries: u32 = 0
  used_nodes: u32 = 0
  kind <= u64(3) ? {
    true ? {
      w: [*]u64 = span(&words)
      res: Result[u32, crdt.Error] = kind == u64(1) ? crdt.gcounter_decode(w[u32(0):dn], src) | (kind == u64(2) ? crdt.pncounter_decode(w[u32(0):dn], src) | crdt.bcounter_decode(w[u32(0):dn], src))
      code = code_u32(res)
      used = value_u32(res)
    }
    code == u64(0) ? {
      got: []u64 = view(&words)
      good = used == n && same_words(got[u32(0):used], exp[u32(0):n])
      rr: Result[u32, crdt.Error] = kind == u64(1) ? crdt.gcounter_encode(span(&buf), got[u32(0):used]) | (kind == u64(2) ? crdt.pncounter_encode(span(&buf), got[u32(0):used]) | crdt.bcounter_encode(span(&buf), got[u32(0):used]))
      recode = code_u32(rr)
      again = value_u32(rr)
    }
  }
  kind == u64(4) ? {
    crdt.lww_decode(src) ?
      | .Ok(v) => {
        code = u64(0)
        good = v.ts == exp[0] && v.actor == exp[1] && v.value == exp[2]
        rr: Result[u32, crdt.Error] = crdt.lww_encode(span(&buf), v)
        recode = code_u32(rr)
        again = value_u32(rr)
      }
      | .Err(e) => { code = err_code(e) }
  }
  kind == u64(5) ? {
    res: Result[u64, crdt.Error] = crdt.reg_decode(src)
    code = code_u64(res)
    code == u64(0) ? {
      good = value_u64(res) == exp[0]
      rr: Result[u32, crdt.Error] = crdt.reg_encode(span(&buf), value_u64(res))
      recode = code_u32(rr)
      again = value_u32(rr)
    }
  }
  kind == u64(6) ? {
    true ? {
      w: [*]u64 = span(&words)
      res: Result[u32, crdt.Error] = crdt.gset_decode(w[u32(0):cap], src)
      code = code_u32(res)
      used = value_u32(res)
    }
    code == u64(0) ? {
      got: []u64 = view(&words)
      good = used == m && same_words(got[u32(0):used], exp[u32(0):m]) && crdt.gset_valid(got[u32(0):used])
      rr: Result[u32, crdt.Error] = crdt.gset_encode(span(&buf), got[u32(0):used])
      recode = code_u32(rr)
      again = value_u32(rr)
    }
  }
  kind == u64(7) ? {
    true ? {
      w: [*]crdt.LwwElem = span(&elems)
      res: Result[u32, crdt.Error] = crdt.lwwset_decode(w[u32(0):cap], src)
      code = code_u32(res)
      used_elems = value_u32(res)
    }
    code == u64(0) ? {
      got: []crdt.LwwElem = view(&elems)
      good = used_elems == m && crdt.lwwset_valid(got[u32(0):used_elems])
      rr: Result[u32, crdt.Error] = crdt.lwwset_encode(span(&buf), got[u32(0):used_elems])
      recode = code_u32(rr)
      again = value_u32(rr)
    }
  }
  kind == u64(8) ? {
    true ? {
      w: [*]crdt.Dotted = span(&entries)
      v: [*]u64 = span(&words)
      k: [*]u64 = span(&cloud)
      res: Result[crdt.DotSize, crdt.Error] = crdt.dots_decode(w[u32(0):cap], v[u32(0):dn], k[u32(0):cap2], src)
      code = code_size(res)
      used_entries = value_size(res).count
      used_cloud = value_size(res).cloud
    }
    code == u64(0) ? {
      used = dn
      got: []crdt.Dotted = view(&entries)
      vv: []u64 = view(&words)
      cl: []u64 = view(&cloud)
      good = dn == n && used_entries == m && used_cloud == c && same_words(vv[u32(0):dn], exp[u32(0):n]) && same_words(cl[u32(0):used_cloud], exp[n:n + c])
      good = good && crdt.dots_valid(got[u32(0):used_entries], vv[u32(0):dn], cl[u32(0):used_cloud])
      rr: Result[u32, crdt.Error] = crdt.dots_encode(span(&buf), got[u32(0):used_entries], vv[u32(0):dn], cl[u32(0):used_cloud])
      recode = code_u32(rr)
      again = value_u32(rr)
    }
  }
  kind == u64(9) ? {
    true ? {
      w: [*]crdt.SeqNode = span(&nodes)
      v: [*]u64 = span(&words)
      res: Result[u32, crdt.Error] = crdt.seq_decode(w[u32(0):cap], v[u32(0):dn], src)
      code = code_u32(res)
      used_nodes = value_u32(res)
    }
    code == u64(0) ? {
      used = dn
      got: []crdt.SeqNode = view(&nodes)
      vv: []u64 = view(&words)
      good = dn == n && used_nodes == m && same_words(vv[u32(0):dn], exp[u32(0):n]) && crdt.seq_valid(got[u32(0):used_nodes], vv[u32(0):dn])
      rr: Result[u32, crdt.Error] = crdt.seq_encode(span(&buf), got[u32(0):used_nodes], vv[u32(0):dn])
      recode = code_u32(rr)
      again = value_u32(rr)
    }
  }
  // The records against the expected ones, and the sentinel everywhere a
  // call may not have written (everywhere, when it was refused).
  frame: Bool = words_are(view(&words), used) && words_are(view(&cloud), used_cloud)
  frame = frame && elems_match(view(&elems), exp, used_elems)
  frame = frame && dotted_match(view(&entries), exp[(kind == u64(8) ? n + c | u32(0)):len(exp)], used_entries)
  frame = frame && nodes_match(view(&nodes), exp[(kind == u64(9) ? n | u32(0)):len(exp)], used_nodes)
  code == want && frame && (code != u64(0) || (good && recode == u64(0) && again == len(src) && same_bytes(view(&buf)[u32(0):again], src)))
}

run: (): u32 {
  cases: [$NCW]u64 = [$NCW]u64{ $CASES }
  data: [$ND]u64 = [$ND]u64{ $DATA }
  wire: [$NB]u8 = [$NB]u8{ $WIRE }
  failed: u32 = 0
  t: u32 = 0
  while failed == u32(0) && t < u32($NC) {
    b: u32 = t * u32(12)
    kind: u64 = cases[b + u32(1)]
    off: u32 = u32_trunc_u64(cases[b + u32(2)])
    n: u32 = u32_trunc_u64(cases[b + u32(3)])
    c: u32 = u32_trunc_u64(cases[b + u32(4)])
    m: u32 = u32_trunc_u64(cases[b + u32(5)])
    words: u32 = u32_trunc_u64(cases[b + u32(6)])
    woff: u32 = u32_trunc_u64(cases[b + u32(7)])
    wlen: u32 = u32_trunc_u64(cases[b + u32(8)])
    st: []u64 = view(&data)[off:off + words]
    bytes: []u8 = view(&wire)[woff:woff + wlen]
    ok: Bool = cases[b] == u64(0) ? run_encode(kind, st, n, c, m, bytes, cases[b + u32(9)], u32_trunc_u64(cases[b + u32(10)])) | run_decode(kind, bytes, cases[b + u32(9)], st, n, c, m, u32_trunc_u64(cases[b + u32(10)]) >> u32(16), u32_trunc_u64(cases[b + u32(10)]) & u32(65535), u32_trunc_u64(cases[b + u32(11)]))
    !ok ? { failed = t + u32(1) }
    t = t + u32(1)
  }
  failed
}

main: (): i32 {
  failed: u32 = run()
  failed != u32(0) ? { report(failed) }
  failed == u32(0) ? 42 | 1
}
`

func crdtCodecProgram(prelude string, cases []crdtCodecCase) string {
	var table, data, wire []string
	nd, nb := 0, 0
	maxWords, maxRecords, maxBytes := 1, 1, 16
	grow := func(limit *int, v int) {
		if v > *limit {
			*limit = v
		}
	}
	for _, c := range cases {
		op := 0
		shape := c.cap
		if c.decode {
			op = 1
			shape = c.dn<<16 | c.cap
			grow(&maxWords, c.dn)
			grow(&maxWords, c.cap2)
			grow(&maxRecords, c.cap)
			if c.state.kind == crdtCodecGSet {
				grow(&maxWords, c.cap)
			}
		}
		grow(&maxWords, c.state.n)
		grow(&maxWords, c.state.c)
		grow(&maxRecords, c.state.m)
		grow(&maxBytes, len(c.wire)+8)
		grow(&maxBytes, c.cap)
		kind := c.state.kind
		table = append(table, fmt.Sprintf("%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d",
			op, kind, nd, c.state.n, c.state.c, c.state.m, len(c.state.words), nb, len(c.wire), c.code, shape, c.cap2))
		for _, w := range c.state.words {
			data = append(data, fmt.Sprint(w))
		}
		for _, b := range c.wire {
			wire = append(wire, fmt.Sprint(b))
		}
		nd += len(c.state.words)
		nb += len(c.wire)
	}
	// Empty literals are not arrays; one spare element each.
	data = append(data, "0")
	wire = append(wire, "0")
	r := strings.NewReplacer(
		"$NCW", fmt.Sprint(12*len(cases)),
		"$NC", fmt.Sprint(len(cases)),
		"$ND", fmt.Sprint(nd+1),
		"$NB", fmt.Sprint(nb+1),
		"$CASES", strings.Join(table, ", "),
		"$DATA", strings.Join(data, ", "),
		"$WIRE", strings.Join(wire, ", "),
		"$CAP", fmt.Sprint(maxRecords),
		"$W", fmt.Sprint(maxWords),
		"$B", fmt.Sprint(maxBytes),
	)
	return prelude + r.Replace(crdtCodecDriver)
}

// crdtCodecCorpus builds the cases around valid states.
type crdtCodecCorpus struct {
	random *rand.Rand
	cases  []crdtCodecCase
	seen   map[string]bool
	// derived: the state being added is itself a mutation of a state.
	derived bool
	// Counters the test uses to show the corpus exercised what it claims.
	accepted, refused, invalidStates int
}

// magnitude draws a word at or near the edges of the encodings' widths.
func (c *crdtCodecCorpus) magnitude() uint64 {
	edges := []uint64{0, 1, 127, 128, 16383, 16384, 1<<32 - 1, 1 << 32, crdtDotSeqMax, crdtDotSeqMax + 1, 1 << 63, ^uint64(0) - 1, ^uint64(0)}
	switch c.random.Intn(4) {
	case 0:
		return edges[c.random.Intn(len(edges))]
	case 1:
		return uint64(c.random.Intn(300))
	case 2:
		return c.random.Uint64() >> uint(c.random.Intn(64))
	}
	return uint64(c.random.Intn(5))
}

func (c *crdtCodecCorpus) mutateBytes(b []byte) []byte {
	out := append([]byte(nil), b...)
	interesting := []byte{0x00, 0x01, 0x7f, 0x80, 0x81, 0xff}
	pick := func() byte {
		if c.random.Intn(2) == 0 {
			return interesting[c.random.Intn(len(interesting))]
		}
		return byte(c.random.Intn(256))
	}
	if len(out) == 0 {
		return append(out, pick())
	}
	at := c.random.Intn(len(out))
	switch c.random.Intn(7) {
	case 0:
		out[at] ^= 1 << uint(c.random.Intn(8))
	case 1:
		out = out[:at]
	case 2:
		for i := c.random.Intn(3); i >= 0; i-- {
			out = append(out, pick())
		}
	case 3:
		out[at] = pick()
	case 4:
		out = append(out[:at], append([]byte{pick()}, out[at:]...)...)
	case 5:
		out = append(out[:at], out[at+1:]...)
	default:
		out[at] += byte(1 + 2*c.random.Intn(2))
	}
	return out
}

// tamper changes one integer of an encoding.
func (c *crdtCodecCorpus) tamper(v uint64) uint64 {
	switch c.random.Intn(8) {
	case 0:
		return v + 1
	case 1:
		return v - 1
	case 2:
		return v + 1<<48
	case 3:
		return v ^ 1<<63
	case 4:
		return v ^ 1<<uint(c.random.Intn(6))
	case 5:
		return v + uint64(c.random.Intn(6))
	case 6:
		return ^v
	}
	return c.magnitude()
}

// mutateState changes one word, duplicates or exchanges two records, or
// moves a vector word next to a cloud dot of its actor.
func (c *crdtCodecCorpus) mutateState(s crdtCodecState) crdtCodecState {
	out := s
	out.words = append([]uint64(nil), s.words...)
	if len(out.words) == 0 {
		return out
	}
	width, base := 1, 0
	switch s.kind {
	case crdtCodecLwwSet:
		width = 3
	case crdtCodecDots:
		width, base = 2, s.n+s.c
	case crdtCodecSeq:
		width, base = 5, s.n
	}
	if s.m >= 2 && c.random.Intn(3) == 0 {
		i, j := c.random.Intn(s.m), c.random.Intn(s.m)
		a, b := out.words[base+i*width:base+(i+1)*width], out.words[base+j*width:base+(j+1)*width]
		if c.random.Intn(2) == 0 {
			copy(a, b)
		} else {
			for k := range a {
				a[k], b[k] = b[k], a[k]
			}
		}
		return out
	}
	if s.kind == crdtCodecDots && s.c > 0 && c.random.Intn(2) == 0 {
		dot := out.words[s.n+c.random.Intn(s.c)]
		out.words[dot>>48] = dot&crdtDotSeqMax - uint64(c.random.Intn(3))
		return out
	}
	at := c.random.Intn(len(out.words))
	switch c.random.Intn(4) {
	case 0:
		out.words[at] = c.magnitude()
	case 1:
		out.words[at] += uint64(c.random.Intn(3)) - 1
	case 2:
		out.words[at] = out.words[c.random.Intn(len(out.words))]
	default:
		other := c.random.Intn(len(out.words))
		out.words[at], out.words[other] = out.words[other], out.words[at]
	}
	return out
}

func (c *crdtCodecCorpus) records(s crdtCodecState) int {
	if s.kind == crdtCodecGSet || s.kind == crdtCodecLwwSet || s.kind == crdtCodecDots || s.kind == crdtCodecSeq {
		return s.m
	}
	return 0
}

// addDecode adds the decode of `wire` with the Go decoder's verdict, into
// storage that fits whatever it holds.
func (c *crdtCodecCorpus) addDecode(kind int, wire []byte, note string) {
	state, ok := crdtCodecDecode(kind, wire)
	if !ok {
		c.refused++
		c.cases = append(c.cases, crdtCodecCase{decode: true, state: crdtCodecState{kind: kind}, wire: wire, code: crdtInvalid,
			dn: c.random.Intn(4), cap: c.random.Intn(4), cap2: c.random.Intn(4), note: note})
		return
	}
	c.accepted++
	c.cases = append(c.cases, crdtCodecCase{decode: true, state: state, wire: wire, dn: state.n,
		cap: c.records(state) + c.random.Intn(2), cap2: state.c + c.random.Intn(2), note: note})
}

// add puts a state and everything derived from it into the corpus.
func (c *crdtCodecCorpus) add(s crdtCodecState, mutations int) {
	if code := crdtCodecValid(s); code != crdtOk {
		c.invalidStates++
		c.cases = append(c.cases, crdtCodecCase{state: s, code: code, cap: 64, note: "invalid state"})
		// What an encoder that did not check would have written: refused,
		// unless the bytes happen to spell some other, valid state.
		c.addDecode(s.kind, crdtCodecEncode(s), "the bytes of an invalid state")
		return
	}
	wire := crdtCodecEncode(s)
	if key := string(wire); c.seen[key] {
		return
	} else {
		c.seen[key] = true
	}
	if back, ok := crdtCodecDecode(s.kind, wire); !ok || fmt.Sprint(back.words) != fmt.Sprint(s.words) {
		panic(fmt.Sprintf("the Go codec does not round-trip %v", s))
	}
	c.cases = append(c.cases, crdtCodecCase{state: s, wire: wire, cap: len(wire) + c.random.Intn(3), note: "encode"})
	c.cases = append(c.cases, crdtCodecCase{state: s, wire: wire, code: crdtFull, cap: c.random.Intn(len(wire)), note: "encode, short buffer"})
	records := c.records(s)
	c.accepted++
	c.cases = append(c.cases, crdtCodecCase{decode: true, state: s, wire: wire, dn: s.n, cap: records, cap2: s.c, note: "decode"})
	if records > 0 {
		c.cases = append(c.cases, crdtCodecCase{decode: true, state: crdtCodecState{kind: s.kind}, wire: wire, code: crdtFull, dn: s.n, cap: records - 1, cap2: s.c, note: "decode, short storage"})
	}
	if s.c > 0 {
		c.cases = append(c.cases, crdtCodecCase{decode: true, state: crdtCodecState{kind: s.kind}, wire: wire, code: crdtFull, dn: s.n, cap: records, cap2: s.c - 1, note: "decode, short cloud"})
	}
	if s.kind <= crdtCodecB || s.kind >= crdtCodecDots {
		other := s.n + 1
		if s.n > 0 && c.random.Intn(2) == 0 {
			other = s.n - 1
		}
		c.cases = append(c.cases, crdtCodecCase{decode: true, state: crdtCodecState{kind: s.kind}, wire: wire, code: crdtShapeMismatch, dn: other, cap: records, cap2: s.c, note: "decode, other replica count"})
	}
	// The bytes of one type are not an encoding of another.
	wrong := append([]byte(nil), wire...)
	wrong[1] = byte(1 + (int(wrong[1])+c.random.Intn(8))%9)
	c.addDecode(s.kind, wrong, "another type's tag")
	_, integers := crdtCodecEncodeWith(s, nil)
	for i := 0; i < mutations; i++ {
		c.addDecode(s.kind, c.mutateBytes(wire), "mutated bytes")
		// The encoding with one integer changed and every other as written.
		at := c.random.Intn(integers)
		changed, _ := crdtCodecEncodeWith(s, func(i int, v uint64) uint64 {
			if i == at {
				return c.tamper(v)
			}
			return v
		})
		c.addDecode(s.kind, changed, "one integer changed")
	}
	if c.derived {
		return
	}
	// Two changed states: refused by the encoder, or valid states of their
	// own (which are not changed again).
	c.derived = true
	for i := 0; i < 2; i++ {
		c.add(c.mutateState(s), mutations/4)
	}
	c.derived = false
}

func crdtCodecDotsState(s *crdtDots, n int) crdtCodecState {
	entries, vv, cloud := s.sorted(), s.vector(n), s.cloud(n)
	out := crdtCodecState{kind: crdtCodecDots, n: n, c: len(cloud), m: len(entries)}
	out.words = append(append(out.words, vv...), cloud...)
	for _, e := range entries {
		out.words = append(out.words, e.key, e.dot)
	}
	return out
}

func crdtCodecSeqState(s crdtSeqState, n int, slack uint64) crdtCodecState {
	out := crdtCodecState{kind: crdtCodecSeq, n: n, m: len(s)}
	for _, w := range s.vector(n) {
		out.words = append(out.words, w+slack)
	}
	for _, id := range s.sortedIDs() {
		node := s[id]
		out.words = append(out.words, node.id, node.parent, node.right, node.value, crdtSeqFlags(node))
	}
	return out
}

// crdtCodecBasicCorpus: the counters, the registers and the sorted sets.
func crdtCodecBasicCorpus(random *rand.Rand, rounds, mutations int) *crdtCodecCorpus {
	c := &crdtCodecCorpus{random: random, seen: map[string]bool{}}
	words := func(n int) []uint64 {
		out := make([]uint64, n)
		for i := range out {
			out[i] = c.magnitude()
		}
		return out
	}
	for round := 0; round < rounds; round++ {
		n := random.Intn(7)
		c.add(crdtCodecState{kind: crdtCodecG, n: n, words: words(n)}, mutations)
		n = random.Intn(7)
		c.add(crdtCodecState{kind: crdtCodecPN, n: n, words: words(n)}, mutations)
		n = []int{0, 2, 6, 12, 1, 3, 5, 7}[random.Intn(8)]
		c.add(crdtCodecState{kind: crdtCodecB, n: n, words: words(n)}, mutations)
		c.add(crdtCodecState{kind: crdtCodecLww, words: words(3)}, mutations)
		c.add(crdtCodecState{kind: crdtCodecReg, words: words(1)}, mutations)
		// Sets: dense small keys, and keys at the edges of the range.
		set := map[uint64]bool{}
		for i := random.Intn(9); i > 0; i-- {
			if random.Intn(3) == 0 {
				set[c.magnitude()] = true
			} else {
				set[uint64(random.Intn(40))] = true
			}
		}
		keys := crdtSortedKeys(set)
		c.add(crdtCodecState{kind: crdtCodecGSet, m: len(keys), words: keys}, mutations)
		elems := crdtCodecState{kind: crdtCodecLwwSet, m: len(keys)}
		for _, key := range keys {
			add, rm := c.magnitude(), c.magnitude()
			if add == 0 && rm == 0 {
				add = 1
			}
			elems.words = append(elems.words, key, add, rm)
		}
		c.add(elems, mutations)
	}
	// The sets a model trace reaches.
	model := newCrdtBasicModel(3, 9)
	for i, o := range crdtBasicTrace(random, 3, 9, 20*rounds, false) {
		model.step(o)
		if i%10 != 0 {
			continue
		}
		state := model.states[o.r]
		keys := crdtSortedKeys(state.gset)
		c.add(crdtCodecState{kind: crdtCodecGSet, m: len(keys), words: keys}, mutations)
		c.add(crdtCodecState{kind: crdtCodecG, n: 3, words: append([]uint64(nil), state.g...)}, mutations)
		c.add(crdtCodecState{kind: crdtCodecPN, n: 6, words: append(append([]uint64(nil), state.p...), state.n...)}, mutations)
		c.add(crdtCodecState{kind: crdtCodecLww, words: []uint64{state.lww.ts, state.lww.actor, state.lww.value}}, mutations)
		elems := crdtCodecState{kind: crdtCodecLwwSet}
		for _, key := range crdtSortedKeys(state.lwwset) {
			elems.words = append(elems.words, key, state.lwwset[key].add, state.lwwset[key].rm)
			elems.m++
		}
		c.add(elems, mutations)
	}
	return c
}

// crdtCodecDotsCorpus: states of every dot-store type on traces whose
// deltas arrive late, twice and out of order, so that clouds are common.
func crdtCodecDotsCorpus(random *rand.Rand, length, every, mutations int) *crdtCodecCorpus {
	c := &crdtCodecCorpus{random: random, seen: map[string]bool{}}
	for kind := 0; kind <= 6; kind++ {
		replicas := 3 + kind%3
		cfg := crdtDotsConfig{replicas: replicas, capacity: 40, cloudCap: 400, deadCap: 40}
		model := newCrdtDotsModel(cfg)
		for i, o := range crdtDotsTrace(random, cfg, kind, length, 5, 0, false) {
			model.step(o)
			if i%every == 0 {
				c.add(crdtCodecDotsState(model.states[o.r], replicas), mutations)
			}
		}
	}
	c.add(crdtCodecState{kind: crdtCodecDots}, mutations)
	// The widest dots: the last actor's last sequence number, in the vector
	// and in the cloud.
	last := uint64(2)<<48 | crdtDotSeqMax
	c.add(crdtCodecState{kind: crdtCodecDots, n: 3, m: 2, words: []uint64{0, 5, crdtDotSeqMax, ^uint64(0), last, ^uint64(0), 1<<48 | 5}}, mutations)
	c.add(crdtCodecState{kind: crdtCodecDots, n: 3, c: 2, m: 1, words: []uint64{0, 5, crdtDotSeqMax - 2, 7, last, 0, last}}, mutations)
	return c
}

// crdtCodecSeqCorpus: sequences on gossip traces (concurrent siblings,
// tombstones, parents of every actor), with and without a vector ahead of
// the nodes.
func crdtCodecSeqCorpus(random *rand.Rand, length, every, mutations int) *crdtCodecCorpus {
	c := &crdtCodecCorpus{random: random, seen: map[string]bool{}}
	for _, replicas := range []int{3, 4, 5} {
		cfg := crdtSeqConfig{replicas: replicas, capacity: length}
		model := newCrdtSeqModel(cfg)
		for i, o := range crdtSeqTrace(random, cfg, length, length/3, 0, false, true) {
			model.step(o)
			if i%every == 0 {
				c.add(crdtCodecSeqState(model.states[o.r], replicas, uint64(random.Intn(2)*random.Intn(200))), mutations)
			}
		}
	}
	c.add(crdtCodecState{kind: crdtCodecSeq}, mutations)
	// The last sequence number of the last actor, under the root.
	c.add(crdtCodecState{kind: crdtCodecSeq, n: 2, m: 2, words: []uint64{0, crdtDotSeqMax,
		1<<48 | 1, 0, 0, ^uint64(0), 1,
		1<<48 | crdtDotSeqMax, 1<<48 | 1, 1<<48 | 1, 0, 2}}, mutations)
	return c
}

func crdtCodecRunCompiled(t *testing.T, name string, corpus *crdtCodecCorpus) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": crdtCodecProgram(crdtCodecPreludeCompiled, corpus.cases),
	})
	stdout, code, abnormal := buildAndRunFrom(t, name, New().WithPackageDir(root))
	if abnormal || code != 42 {
		detail := ""
		var failed int
		if _, err := fmt.Sscanf(stdout, "case %d", &failed); err == nil && failed >= 1 && failed <= len(corpus.cases) {
			c := corpus.cases[failed-1]
			detail = fmt.Sprintf("\ncase %d (%s): decode=%v kind=%d want code %d\n state %v (n=%d c=%d m=%d)\n bytes %x\n storage dn=%d cap=%d cap2=%d",
				failed-1, c.note, c.decode, c.state.kind, c.code, c.state.words, c.state.n, c.state.c, c.state.m, c.wire, c.dn, c.cap, c.cap2)
		}
		t.Fatalf("%s: exit=(%d, abnormal=%v) %s%s", name, code, abnormal, tailLines(stdout, 3), detail)
	}
}

func crdtCodecRunInterpreted(t *testing.T, name string, corpus *crdtCodecCorpus) {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": crdtCodecProgram(crdtCodecPreludeInterpreted, corpus.cases),
	})
	model, err := New().WithPackageDir(root).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating program: %s", e.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("run()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if e, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in run(): %s", e.Message)
	}
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}
	if integer.Value != 0 {
		c := corpus.cases[integer.Value-1]
		t.Fatalf("%s: interpreted case %d (%s) failed: decode=%v kind=%d want code %d state %v bytes %x", name, integer.Value-1, c.note, c.decode, c.state.kind, c.code, c.state.words, c.wire)
	}
}

func crdtCodecLog(t *testing.T, corpus *crdtCodecCorpus) {
	t.Helper()
	t.Logf("%d cases: %d accepted decodes, %d refused, %d states refused by the encoder", len(corpus.cases), corpus.accepted, corpus.refused, corpus.invalidStates)
	if corpus.accepted == 0 || corpus.refused == 0 || corpus.invalidStates == 0 {
		t.Fatalf("the corpus does not exercise acceptance, refusal and invalid states")
	}
}

func TestE2EStdlibCrdtCodec(t *testing.T) {
	corpora := map[string]func(random *rand.Rand, interpreted bool) *crdtCodecCorpus{
		"basic": func(random *rand.Rand, interpreted bool) *crdtCodecCorpus {
			if interpreted {
				return crdtCodecBasicCorpus(random, 2, 2)
			}
			return crdtCodecBasicCorpus(random, 40, 16)
		},
		"dots": func(random *rand.Rand, interpreted bool) *crdtCodecCorpus {
			if interpreted {
				return crdtCodecDotsCorpus(random, 40, 23, 2)
			}
			return crdtCodecDotsCorpus(random, 400, 9, 16)
		},
		"seq": func(random *rand.Rand, interpreted bool) *crdtCodecCorpus {
			if interpreted {
				return crdtCodecSeqCorpus(random, 30, 17, 2)
			}
			return crdtCodecSeqCorpus(random, 160, 7, 20)
		},
	}
	names := make([]string, 0, len(corpora))
	for name := range corpora {
		names = append(names, name)
	}
	sort.Strings(names)
	for i, name := range names {
		build := corpora[name]
		t.Run("compiled_"+name, func(t *testing.T) {
			t.Parallel()
			corpus := build(rand.New(rand.NewSource(int64(9100+i))), false)
			crdtCodecLog(t, corpus)
			crdtCodecRunCompiled(t, "crdt_codec_"+name, corpus)
		})
		t.Run("interpreted_"+name, func(t *testing.T) {
			t.Parallel()
			corpus := build(rand.New(rand.NewSource(int64(9200+i))), true)
			crdtCodecLog(t, corpus)
			crdtCodecRunInterpreted(t, "crdt_codec_"+name+"_interpreted", corpus)
		})
	}
}

// TestE2EStdlibCrdtCodecMutations is the Go side alone, on many more
// mutations than the drivers carry: whatever the Go decoder accepts is
// valid and encodes back to the input. It keeps the oracle the Oak
// decoders are compared with honest.
func TestE2EStdlibCrdtCodecMutations(t *testing.T) {
	random := rand.New(rand.NewSource(9300))
	// One mutation per corpus builder is enough to make the builders keep
	// the states of the traces: with none they kept only the hand-written
	// ones, and the dot store and the sequence went nearly untested here.
	states, total, accepted := map[int]int{}, map[int]int{}, map[int]int{}
	for _, corpus := range []*crdtCodecCorpus{crdtCodecBasicCorpus(random, 10, 1), crdtCodecDotsCorpus(random, 300, 5, 1), crdtCodecSeqCorpus(random, 160, 5, 1)} {
		for _, c := range corpus.cases {
			if c.decode || c.code != crdtOk {
				continue
			}
			kind := c.state.kind
			states[kind]++
			_, integers := crdtCodecEncodeWith(c.state, nil)
			for i := 0; i < 200; i++ {
				// Byte-level mutations, one to three of them, or the
				// encoding with one integer changed.
				mutated := corpus.mutateBytes(c.wire)
				for extra := random.Intn(3); extra > 0; extra-- {
					mutated = corpus.mutateBytes(mutated)
				}
				if i%4 == 3 {
					at := random.Intn(integers)
					mutated, _ = crdtCodecEncodeWith(c.state, func(i int, v uint64) uint64 {
						if i == at {
							return corpus.tamper(v)
						}
						return v
					})
				}
				total[kind]++
				state, ok := crdtCodecDecode(kind, mutated)
				if !ok {
					continue
				}
				accepted[kind]++
				if crdtCodecValid(state) != crdtOk || !bytes.Equal(crdtCodecEncode(state), mutated) {
					t.Fatalf("kind %d: accepted %x, which is not the encoding of a valid state", kind, mutated)
				}
			}
		}
	}
	for kind := crdtCodecG; kind <= crdtCodecSeq; kind++ {
		t.Logf("type %d: %d states, %d mutated encodings, %d accepted", kind, states[kind], total[kind], accepted[kind])
		if accepted[kind] == 0 || accepted[kind] == total[kind] {
			t.Fatalf("type %d: mutations must be both accepted and refused", kind)
		}
	}
	if states[crdtCodecDots] < 100 || states[crdtCodecSeq] < 60 {
		t.Fatalf("the dot store and the sequence have %d and %d states; the trace corpora are missing", states[crdtCodecDots], states[crdtCodecSeq])
	}
}

// crdtCodecLimitsProgram: the replica-count limit of the dot-based types,
// on encodings too large for the corpus drivers. 65536 actors with no
// records is the encoding of a state (for a vector of another length than
// the one offered: ShapeMismatch); 65537 actors is not the encoding of any
// state (Invalid), although every byte of it is well formed.
const crdtCodecLimitsProgram = `package main
import("crdt")

err_code: (e: crdt.Error): u32 {
  e ?
    | .ShapeMismatch => u32(1)
    | .ActorOutOfRange => u32(2)
    | .Overflow => u32(3)
    | .Full => u32(4)
    | .Invalid => u32(5)
    | .Insufficient => u32(6)
}

code_u32: (r: Result[u32, crdt.Error]): u32 = r ? | .Ok(v) => u32(0) | .Err(e) => err_code(e)
code_size: (r: Result[crdt.DotSize, crdt.Error]): u32 = r ? | .Ok(v) => u32(0) | .Err(e) => err_code(e)

// put_count writes the three-byte LEB128 of a count from 16384 to 2097151.
put_count: (dst: [*]u8, at: u32, n: u32): () {
  dst[at] = u8_trunc_u32((n & u32(127)) | u32(128))
  dst[at + u32(1)] = u8_trunc_u32(((n >> u32(7)) & u32(127)) | u32(128))
  dst[at + u32(2)] = u8_trunc_u32(n >> u32(14))
}

// A sequence of n actors and no nodes: header, n, 0 nodes, then per actor
// a vector word of 0 and a block of 0 nodes.
seq_actors: (n: u32, vv: [*]u64): u32 {
  buf: [131100]u8
  none: [1]crdt.SeqNode
  buf[0] = u8(1)
  buf[1] = u8(9)
  put_count(span(&buf), u32(2), n)
  nodes: [*]crdt.SeqNode = span(&none)
  code_u32(crdt.seq_decode(nodes[u32(0):u32(0)], vv, view(&buf)[u32(0):u32(6) + u32(2) * n]))
}

// A dot store of n actors, no cloud and no entries: header, n, 0, 0, then
// n vector words of 0.
dots_actors: (n: u32, vv: [*]u64): u32 {
  buf: [524320]u8
  none: [1]crdt.Dotted
  empty: [1]u64
  buf[0] = u8(1)
  buf[1] = u8(8)
  put_count(span(&buf), u32(2), n)
  entries: [*]crdt.Dotted = span(&none)
  cloud: [*]u64 = span(&empty)
  code_size(crdt.dots_decode(entries[u32(0):u32(0)], vv, cloud[u32(0):u32(0)], view(&buf)[u32(0):u32(7) + u32(8) * n]))
}

main: (): i32 {
  one: [1]u64
  one[0] = u64(77)
  seq_fits: u32 = seq_actors(u32(65536), span(&one))
  seq_over: u32 = seq_actors(u32(65537), span(&one))
  dots_fits: u32 = dots_actors(u32(65536), span(&one))
  dots_over: u32 = dots_actors(u32(65537), span(&one))
  seq_fits == u32(1) && seq_over == u32(5) && dots_fits == u32(1) && dots_over == u32(5) && one[0] == u64(77) ? 42 | 1
}
`

func TestE2EStdlibCrdtCodecLimits(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/crdt_codec_limits\noak 0.1.0\n",
		"main.oak": crdtCodecLimitsProgram,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("compiled crdt codec limits program: exit=(%d, abnormal=%v)", code, abnormal)
	}
	model, err := New().WithPackageDir(root).Check().Get()
	if err != nil {
		t.Fatalf("check failed: %v", err)
	}
	env := object.NewEnvironment()
	env.SetCheckedTypes(model.TypeChecker)
	if result := evaluator.Eval(model.Tree.Root, env); result != nil {
		if e, isErr := result.(*object.Error); isErr {
			t.Fatalf("interpreter error evaluating program: %s", e.Message)
		}
	}
	call := parser.New(layout.New(scanner.New("main()"))).ParseProgram()
	result := evaluator.Eval(call, env)
	if e, isErr := result.(*object.Error); isErr {
		t.Fatalf("interpreter error in main(): %s", e.Message)
	}
	if integer, ok := result.(*object.Integer); !ok || integer.Value != 42 {
		t.Fatalf("interpreted crdt codec limits program returned %s", result.Inspect())
	}
}
