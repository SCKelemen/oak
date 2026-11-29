package compiler

import (
	"fmt"
	"math/rand"
	"sort"
	"strings"
	"testing"
)

// The crdt package (stdlib/crdt.oak, stdlib/crdt_dots.oak) against
// independent Go models with the textbook semantics: maps and sets of dots,
// joined by definition, rendered into the package's canonical layout. One
// compiled Oak driver per configuration executes a generated trace of
// operations over 3 to 5 replicas (local mutations, full-state merges in
// random order, deltas delivered late, twice, and out of order) and prints
// the touched replica's whole state after every operation; the test
// compares every line with the model, so a wrong result code, a wrong value,
// a non-canonical layout, or a store on a failed call is caught at the
// operation that caused it. Replicas that have seen the same set of updates
// must print the same bytes.

// crdtRun compiles a main package that imports crdt and returns its stdout.
func crdtRun(t *testing.T, name, src string) string {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": src,
	})
	stdout, code, abnormal := buildAndRunFrom(t, name, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("%s: exit=(%d, abnormal=%v)\n%s", name, code, abnormal, tailLines(stdout, 5))
	}
	return stdout
}

func tailLines(s string, n int) string {
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}

// crdtCompareLines reports the first line where the driver and the model
// disagree, with the operation that produced it.
func crdtCompareLines(t *testing.T, name string, got string, want []string, describe func(i int) string) {
	t.Helper()
	lines := strings.Split(strings.TrimRight(got, "\n"), "\n")
	for i := 0; i < len(want) && i < len(lines); i++ {
		if lines[i] != want[i] {
			t.Fatalf("%s: operation %d (%s)\n got  %s\n want %s", name, i, describe(i), lines[i], want[i])
		}
	}
	if len(lines) != len(want) {
		t.Fatalf("%s: %d output lines, want %d", name, len(lines), len(want))
	}
}

func crdtLine(words []uint64) string {
	var b strings.Builder
	for _, w := range words {
		fmt.Fprintf(&b, "%016x ", w)
	}
	return b.String()
}

// The package's error codes as the drivers print them: 0 is Ok, then the
// variants of crdt.Error in declaration order.
const (
	crdtOk = iota
	crdtShapeMismatch
	crdtActorOutOfRange
	crdtOverflow
	crdtFull
	crdtInvalid
	crdtInsufficient
)

const crdtDriverPrelude = `package main
import("crdt")
putchar: (ch: c.Int): c.Int = c.extern("putchar")

emit: (v: u64): () {
  shift: u64 = 64
  i: u32 = 0
  while i < 16 {
    shift = shift - 4
    d: u64 = (v >> shift) & 15
    ch: u64 = d < 10 ? d + 48 | d + 87
    _ = putchar(c.Int(i32_bits_u32(u32_trunc_u64(ch))))
    i = i + 1
  }
  _ = putchar(c.Int(32))
}

newline: (): () { _ = putchar(c.Int(10)) }

flag: (b: Bool): u64 = b ? u64(1) | u64(0)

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
value_u32: (r: Result[u32, crdt.Error], fallback: u32): u32 = r ? | .Ok(v) => v | .Err(e) => fallback
code_u64: (r: Result[u64, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_u64: (r: Result[u64, crdt.Error], fallback: u64): u64 = r ? | .Ok(v) => v | .Err(e) => fallback
code_bool: (r: Result[Bool, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_bool: (r: Result[Bool, crdt.Error]): Bool = r ? | .Ok(v) => v | .Err(e) => false
code_size: (r: Result[crdt.DotSize, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_size: (r: Result[crdt.DotSize, crdt.Error], fallback: crdt.DotSize): crdt.DotSize = r ? | .Ok(v) => v | .Err(e) => fallback
code_delta: (r: Result[crdt.Delta, crdt.Error]): u64 = r ? | .Ok(v) => u64(0) | .Err(e) => err_code(e)
value_delta: (r: Result[crdt.Delta, crdt.Error], fallback: crdt.Delta): crdt.Delta = r ? | .Ok(v) => v | .Err(e) => fallback

copy_words: (dst: [*]u64, doff: u32, src: []u64, soff: u32, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[doff + i] = src[soff + i]
    i = i + u32(1)
  }
}

copy_dotted: (dst: [*]crdt.Dotted, doff: u32, src: []crdt.Dotted, soff: u32, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[doff + i] = src[soff + i]
    i = i + u32(1)
  }
}
`

// crdtDotsDriver is the dot-store driver. Replica r owns the slices
// [r*CAP, (r+1)*CAP) of the entry array, [r*R, (r+1)*R) of the vectors and
// [r*CC, (r+1)*CC) of the clouds; every operation loads the replica into
// working arrays, runs the package call, stores the result back, and prints
// code, two operation-specific words, dots_valid, the sizes, the entries,
// the vector and the cloud. Placeholders are replaced by crdtDotsProgram.
const crdtDotsDriver = `
// The observed-remove map (operations 18 to 27): x packs the map key in its
// high 32 bits and the embedded value, element or amount in its low 32.
map_k: (x: u64): u32 = u32_trunc_u64(x >> u64(32))
map_low: (x: u64): u32 = u32_trunc_u64(x & u64(4294967295))

map_plain: (op: u64, e: [*]crdt.Dotted, c: u32, vv: [*]u64, actor: u32, x: u64): Result[u32, crdt.Error] {
  op == u64(18) ? crdt.ormap_put(e, c, vv, actor, map_k(x), map_low(x)) | (op == u64(20) ? crdt.ormap_remove(e, c, map_k(x)) | (op == u64(22) ? crdt.ormap_set_add(e, c, vv, actor, map_k(x), map_low(x)) | (op == u64(24) ? crdt.ormap_set_remove(e, c, map_k(x), map_low(x)) | crdt.ormap_counter_inc(e, c, vv, actor, map_k(x), map_low(x)))))
}

map_delta: (op: u64, e: [*]crdt.Dotted, c: u32, vv: [*]u64, actor: u32, x: u64, dead: [*]crdt.Dotted): Result[crdt.Delta, crdt.Error] {
  op == u64(19) ? crdt.ormap_put_delta(e, c, vv, actor, map_k(x), map_low(x), dead) | (op == u64(21) ? crdt.ormap_remove_delta(e, c, map_k(x), dead) | (op == u64(23) ? crdt.ormap_set_add_delta(e, c, vv, actor, map_k(x), map_low(x), dead) | (op == u64(25) ? crdt.ormap_set_remove_delta(e, c, map_k(x), map_low(x), dead) | crdt.ormap_counter_inc_delta(e, c, vv, actor, map_k(x), map_low(x), dead))))
}

main: (): i32 {
  ent: [$RCAP]crdt.Dotted
  cnt: [$R]u32
  vvs: [$RR]u64
  cld: [$RCC]u64
  ccn: [$R]u32
  dlive: [$D]crdt.Dotted
  dhas: [$D]u32
  ddead: [$DDC]crdt.Dotted
  ddn: [$D]u32
  nd: u32 = 0
  we: [$CAP]crdt.Dotted
  wv: [$R]u64
  wc: [$CC]u64
  se: [$CAP]crdt.Dotted
  sv: [$R]u64
  sc: [$CC]u64
  de: [$CAP]crdt.Dotted
  dv: [$R]u64
  dc: [$CC]u64
  wdead: [$DC]crdt.Dotted
  trace: [$TLEN]u64 = [$TLEN]u64{ $TRACE }
  t: u32 = 0
  while t < u32($NOPS) {
    op: u64 = trace[t * u32(4)]
    r: u32 = u32_trunc_u64(trace[t * u32(4) + u32(1)])
    x: u64 = trace[t * u32(4) + u32(2)]
    y: u64 = trace[t * u32(4) + u32(3)]
    s: u32 = op == u64(4) || op == u64(10) || op == u64(12) ? u32_trunc_u64(x) | u32(0)
    c: u32 = cnt[r]
    cc: u32 = ccn[r]
    code: u64 = 0
    q1: u64 = 0
    q2: u64 = 0
    true ? {
      copy_dotted(span(&we), u32(0), view(&ent), r * u32($CAP), u32($CAP))
      copy_words(span(&wv), u32(0), view(&vvs), r * u32($R), u32($R))
      copy_words(span(&wc), u32(0), view(&cld), r * u32($CC), u32($CC))
      copy_dotted(span(&se), u32(0), view(&ent), s * u32($CAP), u32($CAP))
      copy_words(span(&sv), u32(0), view(&vvs), s * u32($R), u32($R))
      copy_words(span(&sc), u32(0), view(&cld), s * u32($CC), u32($CC))
    }
    op == u64(0) ? {
      res: Result[u32, crdt.Error] = crdt.awset_add(span(&we), c, span(&wv), u32_trunc_u64(y), x)
      code = code_u32(res)
      c = value_u32(res, c)
    }
    op == u64(1) ? {
      res: Result[u32, crdt.Error] = crdt.awset_remove(span(&we), c, x)
      code = code_u32(res)
      c = value_u32(res, c)
    }
    op == u64(6) ? {
      res: Result[u32, crdt.Error] = crdt.mvreg_write(span(&we), c, span(&wv), u32_trunc_u64(y), x)
      code = code_u32(res)
      c = value_u32(res, c)
    }
    op == u64(8) ? {
      res: Result[u32, crdt.Error] = crdt.ewflag_enable(span(&we), c, span(&wv), u32_trunc_u64(y))
      code = code_u32(res)
      c = value_u32(res, c)
      q1 = flag(crdt.ewflag_value(c))
      q2 = flag(crdt.dwflag_value(c))
    }
    op == u64(9) ? {
      res: Result[u32, crdt.Error] = crdt.ewflag_disable(span(&we), c)
      code = code_u32(res)
      c = value_u32(res, c)
      q1 = flag(crdt.ewflag_value(c))
      q2 = flag(crdt.dwflag_value(c))
    }
    op == u64(13) || op == u64(14) ? {
      res: Result[u32, crdt.Error] = op == u64(13) ? crdt.rwset_add(span(&we), c, span(&wv), u32_trunc_u64(y), x) | crdt.rwset_remove(span(&we), c, span(&wv), u32_trunc_u64(y), x)
      code = code_u32(res)
      c = value_u32(res, c)
    }
    op == u64(18) || op == u64(20) || op == u64(22) || op == u64(24) || op == u64(26) ? {
      res: Result[u32, crdt.Error] = map_plain(op, span(&we), c, span(&wv), u32_trunc_u64(y), x)
      code = code_u32(res)
      c = value_u32(res, c)
    }
    op == u64(2) || op == u64(3) || op == u64(7) || op == u64(15) || op == u64(16) || op == u64(19) || op == u64(21) || op == u64(23) || op == u64(25) || op == u64(27) ? {
      none: crdt.Delta = crdt.Delta { count: c, live: crdt.Dotted { key: u64(0), dot: u64(0) }, has_live: false, dead: u32(0) }
      res: Result[crdt.Delta, crdt.Error] = op == u64(2) ? crdt.awset_add_delta(span(&we), c, span(&wv), u32_trunc_u64(y), x, span(&wdead)) | (op == u64(3) ? crdt.awset_remove_delta(span(&we), c, x, span(&wdead)) | (op == u64(7) ? crdt.mvreg_write_delta(span(&we), c, span(&wv), u32_trunc_u64(y), x, span(&wdead)) | (op == u64(15) ? crdt.rwset_add_delta(span(&we), c, span(&wv), u32_trunc_u64(y), x, span(&wdead)) | (op == u64(16) ? crdt.rwset_remove_delta(span(&we), c, span(&wv), u32_trunc_u64(y), x, span(&wdead)) | map_delta(op, span(&we), c, span(&wv), u32_trunc_u64(y), x, span(&wdead))))))
      code = code_delta(res)
      delta: crdt.Delta = value_delta(res, none)
      c = delta.count
      code == u64(0) ? {
        dlive[nd] = delta.live
        dhas[nd] = delta.has_live ? u32(1) | u32(0)
        ddn[nd] = delta.dead
        copy_dotted(span(&ddead), nd * u32($DC), view(&wdead), u32(0), delta.dead)
        nd = nd + u32(1)
        q1 = flag(delta.has_live)
        q2 = u64(delta.dead)
      }
    }
    op == u64(4) || op == u64(10) || op == u64(12) ? {
      cap: u32 = op == u64(10) ? u32_trunc_u64(y) | u32($CAP)
      ccap: u32 = op == u64(12) ? u32_trunc_u64(y) | u32($CC)
      before: crdt.DotSize = crdt.DotSize { count: c, cloud: cc }
      true ? {
        a: []crdt.Dotted = view(&we)
        ac: []u64 = view(&wc)
        b: []crdt.Dotted = view(&se)
        bc: []u64 = view(&sc)
        d: [*]crdt.Dotted = span(&de)
        dcl: [*]u64 = span(&dc)
        res: Result[crdt.DotSize, crdt.Error] = crdt.dots_merge(d[u32(0):cap], span(&dv), dcl[u32(0):ccap], a[u32(0):c], view(&wv), ac[u32(0):cc], b[u32(0):cnt[s]], view(&sv), bc[u32(0):ccn[s]])
        code = code_size(res)
        after: crdt.DotSize = value_size(res, before)
        c = after.count
        cc = after.cloud
      }
      code == u64(0) ? {
        copy_dotted(span(&we), u32(0), view(&de), u32(0), u32($CAP))
        copy_words(span(&wv), u32(0), view(&dv), u32(0), u32($R))
        copy_words(span(&wc), u32(0), view(&dc), u32(0), u32($CC))
      } | {
        // A failed merge must not have written the destination: the next
        // merge starts from zeroed scratch, so stale stores would show.
        i: u32 = 0
        while i < u32($CAP) {
          assert(de[i].key == u64(0) && de[i].dot == u64(0))
          i = i + u32(1)
        }
      }
      i: u32 = 0
      while i < u32($CAP) {
        de[i] = crdt.Dotted { key: u64(0), dot: u64(0) }
        i = i + u32(1)
      }
      i = u32(0)
      while i < u32($CC) {
        code != u64(0) ? { assert(dc[i] == u64(0)) }
        dc[i] = u64(0)
        i = i + u32(1)
      }
      i = u32(0)
      while i < u32($R) {
        code != u64(0) ? { assert(dv[i] == u64(0)) }
        dv[i] = u64(0)
        i = i + u32(1)
      }
    }
    op == u64(5) ? {
      id: u32 = u32_trunc_u64(x)
      pool: []crdt.Dotted = view(&ddead)
      before: crdt.DotSize = crdt.DotSize { count: c, cloud: cc }
      res: Result[crdt.DotSize, crdt.Error] = crdt.dots_apply_delta(span(&we), before, span(&wv), span(&wc), dhas[id] != u32(0), dlive[id], pool[id * u32($DC):id * u32($DC) + ddn[id]])
      code = code_size(res)
      after: crdt.DotSize = value_size(res, before)
      c = after.count
      cc = after.cloud
    }
    op == u64(11) ? {
      a: []crdt.Dotted = view(&we)
      q1 = flag(crdt.awset_contains(a[u32(0):c], x))
      q2 = u64(crdt.awset_cardinality(a[u32(0):c]))
    }
    op == u64(17) ? {
      a: []crdt.Dotted = view(&we)
      q1 = flag(crdt.rwset_contains(a[u32(0):c], x))
    }
    op == u64(28) ? {
      a: []crdt.Dotted = view(&we)
      q1 = flag(crdt.ormap_contains(a[u32(0):c], map_k(x)))
      q2 = crdt.ormap_counter_value(a[u32(0):c], map_k(x))
    }
    op == u64(29) ? {
      a: []crdt.Dotted = view(&we)
      rg: crdt.Range = crdt.ormap_range(a[u32(0):c], map_k(x))
      q1 = u64(rg.lo)
      q2 = u64(rg.hi)
    }
    true ? {
      copy_dotted(span(&ent), r * u32($CAP), view(&we), u32(0), u32($CAP))
      copy_words(span(&vvs), r * u32($R), view(&wv), u32(0), u32($R))
      copy_words(span(&cld), r * u32($CC), view(&wc), u32(0), u32($CC))
    }
    cnt[r] = c
    ccn[r] = cc
    emit(code)
    emit(q1)
    emit(q2)
    true ? {
      a: []crdt.Dotted = view(&we)
      ac: []u64 = view(&wc)
      emit(flag(crdt.dots_valid(a[u32(0):c], view(&wv), ac[u32(0):cc])))
    }
    emit(u64(c))
    emit(u64(cc))
    i: u32 = 0
    while i < c {
      emit(we[i].key)
      emit(we[i].dot)
      i = i + u32(1)
    }
    i = u32(0)
    while i < u32($R) {
      emit(wv[i])
      i = i + u32(1)
    }
    i = u32(0)
    while i < cc {
      emit(wc[i])
      i = i + u32(1)
    }
    newline()
    t = t + u32(1)
  }
  42
}
`

type crdtOp struct{ op, r, x, y uint64 }

func crdtTraceLiteral(ops []crdtOp) string {
	var b strings.Builder
	for i, o := range ops {
		if i != 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(&b, "%d, %d, %d, %d", o.op, o.r, o.x, o.y)
	}
	return b.String()
}

type crdtDotsConfig struct {
	replicas, capacity, cloudCap, deadCap int
}

func crdtDotsProgram(cfg crdtDotsConfig, ops []crdtOp) string {
	deltas := 1
	for _, o := range ops {
		if o.op == 2 || o.op == 3 || o.op == 7 || o.op == 15 || o.op == 16 || (o.op >= 19 && o.op <= 27 && o.op%2 == 1) {
			deltas++
		}
	}
	r := strings.NewReplacer(
		"$RCAP", fmt.Sprint(cfg.replicas*cfg.capacity),
		"$RCC", fmt.Sprint(cfg.replicas*cfg.cloudCap),
		"$RR", fmt.Sprint(cfg.replicas*cfg.replicas),
		"$DDC", fmt.Sprint(deltas*cfg.deadCap),
		"$CAP", fmt.Sprint(cfg.capacity),
		"$CC", fmt.Sprint(cfg.cloudCap),
		"$DC", fmt.Sprint(cfg.deadCap),
		"$D", fmt.Sprint(deltas),
		"$R", fmt.Sprint(cfg.replicas),
		"$TLEN", fmt.Sprint(4*len(ops)),
		"$NOPS", fmt.Sprint(len(ops)),
		"$TRACE", crdtTraceLiteral(ops),
	)
	return crdtDriverPrelude + r.Replace(crdtDotsDriver)
}

// ---------------------------------------------------------------------------
// The dot-store model: a set of (key, dot) entries and a set of dots, joined
// as in Almeida, Shoker, Baquero 2018, section 7.2.
// ---------------------------------------------------------------------------

type crdtEntry struct{ key, dot uint64 }

type crdtDots struct {
	entries map[crdtEntry]bool
	ctx     map[uint64]bool
}

func newCrdtDots() *crdtDots {
	return &crdtDots{entries: map[crdtEntry]bool{}, ctx: map[uint64]bool{}}
}

func crdtDot(actor int, seq uint64) uint64 { return uint64(actor)<<48 | seq }

func (s *crdtDots) clone() *crdtDots {
	c := newCrdtDots()
	for e := range s.entries {
		c.entries[e] = true
	}
	for d := range s.ctx {
		c.ctx[d] = true
	}
	return c
}

// vector is the contiguous prefix per actor; cloud is every other dot.
func (s *crdtDots) vector(n int) []uint64 {
	vv := make([]uint64, n)
	for a := 0; a < n; a++ {
		for s.ctx[crdtDot(a, vv[a]+1)] {
			vv[a]++
		}
	}
	return vv
}

func (s *crdtDots) cloud(n int) []uint64 {
	vv := s.vector(n)
	var cloud []uint64
	for d := range s.ctx {
		if d&(1<<48-1) > vv[d>>48] {
			cloud = append(cloud, d)
		}
	}
	sort.Slice(cloud, func(i, j int) bool { return cloud[i] < cloud[j] })
	return cloud
}

func (s *crdtDots) sorted() []crdtEntry {
	list := make([]crdtEntry, 0, len(s.entries))
	for e := range s.entries {
		list = append(list, e)
	}
	sort.Slice(list, func(i, j int) bool {
		if list[i].key != list[j].key {
			return list[i].key < list[j].key
		}
		return list[i].dot < list[j].dot
	})
	return list
}

func (s *crdtDots) withKey(key uint64) []crdtEntry {
	var list []crdtEntry
	for _, e := range s.sorted() {
		if e.key == key {
			list = append(list, e)
		}
	}
	return list
}

// crdtJoinDots is the join by definition: entries in both, or in one and
// unseen by the other's context; contexts united.
func crdtJoinDots(a, b *crdtDots) *crdtDots {
	out := newCrdtDots()
	for e := range a.entries {
		if b.entries[e] || !b.ctx[e.dot] {
			out.entries[e] = true
		}
	}
	for e := range b.entries {
		if a.entries[e] || !a.ctx[e.dot] {
			out.entries[e] = true
		}
	}
	for d := range a.ctx {
		out.ctx[d] = true
	}
	for d := range b.ctx {
		out.ctx[d] = true
	}
	return out
}

func (s *crdtDots) words(n int, code, q1, q2 uint64) []uint64 {
	entries, vv, cloud := s.sorted(), s.vector(n), s.cloud(n)
	words := []uint64{code, q1, q2, 1, uint64(len(entries)), uint64(len(cloud))}
	for _, e := range entries {
		words = append(words, e.key, e.dot)
	}
	words = append(words, vv...)
	return append(words, cloud...)
}

type crdtDelta struct {
	live    *crdtEntry
	dead    []crdtEntry
	eventID int
}

// crdtDotsModel runs a trace over the model and returns the expected output
// lines and, per replica, the set of update events it has seen.
type crdtDotsModel struct {
	cfg    crdtDotsConfig
	states []*crdtDots
	seen   []map[int]bool
	deltas []crdtDelta
	events int
}

func newCrdtDotsModel(cfg crdtDotsConfig) *crdtDotsModel {
	m := &crdtDotsModel{cfg: cfg}
	for i := 0; i < cfg.replicas; i++ {
		m.states = append(m.states, newCrdtDots())
		m.seen = append(m.seen, map[int]bool{})
	}
	return m
}

// assign is the model of dots_assign: replace `removed` by one entry under
// the actor's next dot.
func (m *crdtDotsModel) assign(r int, actor uint64, key uint64, removed []crdtEntry, record bool) (uint64, *crdtDelta) {
	s := m.states[r]
	if actor >= uint64(m.cfg.replicas) {
		return crdtActorOutOfRange, nil
	}
	if (len(removed) == 0 && len(s.entries) == m.cfg.capacity) || (record && len(removed) > m.cfg.deadCap) {
		return crdtFull, nil
	}
	for _, e := range removed {
		delete(s.entries, e)
	}
	live := crdtEntry{key, crdtDot(int(actor), s.vector(m.cfg.replicas)[actor]+1)}
	s.entries[live] = true
	s.ctx[live.dot] = true
	m.seen[r][m.events] = true
	m.events++
	return crdtOk, &crdtDelta{live: &live, dead: removed, eventID: m.events - 1}
}

func (m *crdtDotsModel) clear(r int, removed []crdtEntry, record bool) (uint64, *crdtDelta) {
	s := m.states[r]
	if record && len(removed) > m.cfg.deadCap {
		return crdtFull, nil
	}
	for _, e := range removed {
		delete(s.entries, e)
	}
	m.seen[r][m.events] = true
	m.events++
	return crdtOk, &crdtDelta{dead: removed, eventID: m.events - 1}
}

// rwEvent is the model of the remove-wins set's add (polarity 1) and remove
// (polarity 0): the element's entries under both of its keys are replaced
// by one entry under key 2*elem + polarity.
func (m *crdtDotsModel) rwEvent(r int, actor, elem, polarity uint64, record bool) (uint64, *crdtDelta) {
	if elem >= 1<<63 {
		return crdtInvalid, nil
	}
	s := m.states[r]
	removed := append(s.withKey(2*elem), s.withKey(2*elem+1)...)
	return m.assign(r, actor, 2*elem+polarity, removed, record)
}

func (m *crdtDotsModel) step(o crdtOp) string {
	n := m.cfg.replicas
	r := int(o.r)
	s := m.states[r]
	var code, q1, q2 uint64
	var delta *crdtDelta
	switch o.op {
	case 0:
		code, _ = m.assign(r, o.y, o.x, s.withKey(o.x), false)
	case 1:
		code, _ = m.clear(r, s.withKey(o.x), false)
	case 2:
		code, delta = m.assign(r, o.y, o.x, s.withKey(o.x), true)
	case 3:
		code, delta = m.clear(r, s.withKey(o.x), true)
	case 6:
		code, _ = m.assign(r, o.y, o.x, s.sorted(), false)
	case 7:
		code, delta = m.assign(r, o.y, o.x, s.sorted(), true)
	case 8:
		code, _ = m.assign(r, o.y, 0, s.sorted(), false)
	case 9:
		code, _ = m.clear(r, s.withKey(0), false)
	case 4, 10, 12:
		capacity, cloudCap := m.cfg.capacity, m.cfg.cloudCap
		if o.op == 10 {
			capacity = int(o.y)
		}
		if o.op == 12 {
			cloudCap = int(o.y)
		}
		other := m.states[o.x]
		joined := crdtJoinDots(s, other)
		union := map[uint64]bool{}
		for _, d := range s.cloud(n) {
			union[d] = true
		}
		for _, d := range other.cloud(n) {
			union[d] = true
		}
		if len(joined.entries) > capacity || len(union) > cloudCap {
			code = crdtFull
		} else {
			m.states[r] = joined
			for id := range m.seen[o.x] {
				m.seen[r][id] = true
			}
		}
	case 5:
		d := m.deltas[o.x]
		vv := s.vector(n)
		extends := func(dot uint64) bool { return dot&(1<<48-1)-vv[dot>>48] == 1 }
		fresh := d.live != nil && !s.ctx[d.live.dot]
		need := 0
		if fresh && !extends(d.live.dot) {
			need++
		}
		frees := false
		for _, e := range d.dead {
			if !s.ctx[e.dot] && !extends(e.dot) {
				need++
			}
			frees = frees || s.entries[e]
		}
		if need > m.cfg.cloudCap-len(s.cloud(n)) || (fresh && len(s.entries) == m.cfg.capacity && !frees) {
			code = crdtFull
		} else {
			ds := newCrdtDots()
			if d.live != nil {
				ds.entries[*d.live] = true
				ds.ctx[d.live.dot] = true
			}
			for _, e := range d.dead {
				ds.ctx[e.dot] = true
			}
			m.states[r] = crdtJoinDots(s, ds)
			m.seen[r][d.eventID] = true
		}
	case 11:
		if len(s.withKey(o.x)) != 0 {
			q1 = 1
		}
		keys := map[uint64]bool{}
		for e := range s.entries {
			keys[e.key] = true
		}
		q2 = uint64(len(keys))
	case 13, 14:
		code, _ = m.rwEvent(r, o.y, o.x, 14-o.op, false)
	case 15, 16:
		code, delta = m.rwEvent(r, o.y, o.x, 16-o.op, true)
	case 17:
		if o.x < 1<<63 && len(s.withKey(2*o.x)) == 0 && len(s.withKey(2*o.x+1)) != 0 {
			q1 = 1
		}
	case 18, 19, 20, 21, 22, 23, 24, 25, 26, 27:
		code, delta = m.mapStep(r, o)
	case 28, 29:
		q1, q2 = m.mapQuery(r, o)
	}
	if delta != nil {
		m.deltas = append(m.deltas, *delta)
		if delta.live != nil {
			q1 = 1
		}
		q2 = uint64(len(delta.dead))
	}
	if o.op == 8 || o.op == 9 {
		if len(m.states[r].entries) != 0 {
			q1 = 1
		} else {
			q2 = 1
		}
	}
	return crdtLine(m.states[r].words(n, code, q1, q2))
}

// crdtSeenKey canonicalizes a seen-set for grouping replicas.
func crdtSeenKey(seen map[int]bool) string {
	ids := make([]int, 0, len(seen))
	for id := range seen {
		ids = append(ids, id)
	}
	sort.Ints(ids)
	return fmt.Sprint(ids)
}

// crdtDotsTrace generates a trace. `kind` selects the mutators: 0 the
// observed-remove set, 1 the multi-value register, 2 the flags, 3 the
// remove-wins set, 4 to 6 the observed-remove map of registers, of sets
// and of counters (crdtMapOp, e2e_stdlib_crdt_ormap_test.go). Deltas are
// delivered at random later points, possibly several times and in any
// order; every `syncEvery` operations all replicas merge pairwise twice.
func crdtDotsTrace(random *rand.Rand, cfg crdtDotsConfig, kind, length, keys, syncEvery int, tight bool) []crdtOp {
	var ops []crdtOp
	deltas := 0
	// The generator runs the model alongside to know which delta operations
	// succeed (only those get a pool slot).
	model := newCrdtDotsModel(cfg)
	push := func(o crdtOp) {
		before := len(model.deltas)
		model.step(o)
		deltas += len(model.deltas) - before
		ops = append(ops, o)
	}
	replica := func() uint64 { return uint64(random.Intn(cfg.replicas)) }
	for len(ops) < length {
		r := replica()
		key := uint64(random.Intn(keys)) + 1
		switch p := random.Intn(100); {
		case p < 22:
			switch kind {
			case 0:
				push(crdtOp{uint64(random.Intn(2)) * 2, r, key, r})
			case 1:
				push(crdtOp{6 + uint64(random.Intn(2)), r, key, r})
			case 3:
				push(crdtOp{13 + uint64(random.Intn(2))*2, r, key, r})
			case 4, 5, 6:
				push(crdtMapOp(random, kind, 0, r, key))
			default:
				push(crdtOp{8, r, 0, r})
			}
		case p < 40:
			switch kind {
			case 0:
				push(crdtOp{1 + uint64(random.Intn(2))*2, r, key, 0})
			case 1:
				push(crdtOp{7, r, key, r})
			case 3:
				push(crdtOp{14 + uint64(random.Intn(2))*2, r, key, r})
			case 4, 5, 6:
				push(crdtMapOp(random, kind, 1, r, key))
			default:
				push(crdtOp{9, r, 0, 0})
			}
		case p < 62:
			push(crdtOp{4, r, replica(), 0})
		case p < 90:
			if deltas > 0 {
				// Bias toward recent deltas, but any may be redelivered.
				id := random.Intn(deltas)
				if random.Intn(3) != 0 && deltas > 6 {
					id = deltas - 1 - random.Intn(6)
				}
				push(crdtOp{5, r, uint64(id), 0})
			}
		case p < 96:
			if kind == 3 {
				push(crdtOp{17, r, key, 0})
			} else if kind >= 4 {
				push(crdtMapOp(random, kind, 2, r, key))
			} else {
				push(crdtOp{11, r, key, 0})
			}
		default:
			if tight {
				push(crdtOp{10 + uint64(random.Intn(2))*2, r, replica(), uint64(random.Intn(4))})
			}
		}
		if syncEvery > 0 && len(ops)%syncEvery == 0 {
			for round := 0; round < 2; round++ {
				for i := 0; i < cfg.replicas; i++ {
					for j := 0; j < cfg.replicas; j++ {
						if i != j {
							push(crdtOp{4, uint64(i), uint64(j), 0})
						}
					}
				}
			}
		}
	}
	return ops
}

func crdtDotsDescribe(ops []crdtOp) func(int) string {
	names := map[uint64]string{0: "awset_add", 1: "awset_remove", 2: "awset_add_delta", 3: "awset_remove_delta", 4: "dots_merge", 5: "dots_apply_delta", 6: "mvreg_write", 7: "mvreg_write_delta", 8: "ewflag_enable", 9: "ewflag_disable", 10: "dots_merge(entry cap)", 11: "query", 12: "dots_merge(cloud cap)", 13: "rwset_add", 14: "rwset_remove", 15: "rwset_add_delta", 16: "rwset_remove_delta", 17: "rwset_contains", 18: "ormap_put", 19: "ormap_put_delta", 20: "ormap_remove", 21: "ormap_remove_delta", 22: "ormap_set_add", 23: "ormap_set_add_delta", 24: "ormap_set_remove", 25: "ormap_set_remove_delta", 26: "ormap_counter_inc", 27: "ormap_counter_inc_delta", 28: "ormap_contains/counter_value", 29: "ormap_range"}
	return func(i int) string {
		return fmt.Sprintf("%s r=%d x=%d y=%d", names[ops[i].op], ops[i].r, ops[i].x, ops[i].y)
	}
}

// crdtCheckConvergence groups replicas by the set of updates they have seen
// and requires each group's final printed states to be identical bytes
// (everything after the three operation-specific words).
func crdtCheckConvergence(t *testing.T, name string, lines []string, ops []crdtOp, seen []map[int]bool) int {
	t.Helper()
	last := map[uint64]string{}
	for i, o := range ops {
		last[o.r] = lines[i][3*17:]
	}
	groups := map[string]string{}
	for r, state := range last {
		key := crdtSeenKey(seen[r])
		if prior, ok := groups[key]; ok && prior != state {
			t.Fatalf("%s: replicas that saw the same updates differ:\n%s\n%s", name, prior, state)
		}
		groups[key] = state
	}
	return len(groups)
}

func TestE2EStdlibCrdtDots(t *testing.T) {
	kinds := []string{"awset", "mvreg", "flag"}
	for kind, kindName := range kinds {
		for _, replicas := range []int{3, 4, 5} {
			for _, tight := range []bool{false, true} {
				name := fmt.Sprintf("crdt_%s_%d_%v", kindName, replicas, tight)
				t.Run(name, func(t *testing.T) {
					t.Parallel()
					random := rand.New(rand.NewSource(int64(1000*kind + 10*replicas + len(name))))
					keys := 7
					// Roomy: no merge or delta can fail, so the final sync
					// must converge. Tight: Full is frequent.
					cfg := crdtDotsConfig{replicas: replicas, capacity: keys*replicas + 2, cloudCap: 400, deadCap: keys*replicas + 2}
					if tight {
						cfg = crdtDotsConfig{replicas: replicas, capacity: 6, cloudCap: 3, deadCap: 2}
					}
					ops := crdtDotsTrace(random, cfg, kind, 500, keys, 97, tight)
					if !tight {
						// Final anti-entropy: everyone merges everyone, twice.
						for round := 0; round < 2; round++ {
							for i := 0; i < replicas; i++ {
								for j := 0; j < replicas; j++ {
									if i != j {
										ops = append(ops, crdtOp{4, uint64(i), uint64(j), 0})
									}
								}
							}
						}
					}
					model := newCrdtDotsModel(cfg)
					want := make([]string, len(ops))
					failures, clouded := 0, 0
					for i, o := range ops {
						want[i] = model.step(o)
						if !strings.HasPrefix(want[i], "0000000000000000 ") {
							failures++
						}
						if len(model.states[o.r].cloud(replicas)) != 0 {
							clouded++
						}
					}
					t.Logf("%d operations, %d deltas, %d failed calls, %d states with a non-empty cloud", len(ops), len(model.deltas), failures, clouded)
					if kind != 2 && clouded == 0 {
						t.Fatalf("no out-of-order delta left a dot in a cloud")
					}
					if tight && failures == 0 {
						t.Fatalf("tight trace exercised no failure path")
					}
					if !tight && failures != 0 {
						t.Fatalf("roomy trace has %d failures; convergence would be vacuous", failures)
					}
					got := crdtRun(t, name, crdtDotsProgram(cfg, ops))
					crdtCompareLines(t, name, got, want, crdtDotsDescribe(ops))
					groups := crdtCheckConvergence(t, name, strings.Split(strings.TrimRight(got, "\n"), "\n"), ops, model.seen)
					if !tight && groups != 1 {
						t.Fatalf("after full anti-entropy the replicas form %d groups, want 1", groups)
					}
				})
			}
		}
	}
}
