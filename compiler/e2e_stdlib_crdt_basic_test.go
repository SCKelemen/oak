package compiler

import (
	"fmt"
	"math/rand"
	"sort"
	"strings"
	"testing"
)

// Counters, registers, clocks, and the sorted sets of the crdt package
// against Go models (see e2e_stdlib_crdt_test.go for the harness).

// crdtBasicDriver keeps, per replica: a G-Counter, a PN-Counter, an LWW
// register stamped by a hybrid logical clock, max and min registers, a
// G-Set, a 2P-Set, and an LWW-Element-Set. After every operation it prints
// code, two operation words, the clock, and then the replica's whole state.
const crdtBasicDriver = `
copy_elems: (dst: [*]crdt.LwwElem, doff: u32, src: []crdt.LwwElem, soff: u32, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[doff + i] = src[soff + i]
    i = i + u32(1)
  }
}

zero_words: (dst: [*]u64): () {
  i: u32 = 0
  while i < len(dst) {
    dst[i] = u64(0)
    i = i + u32(1)
  }
}

all_zero: (src: []u64): Bool {
  ok: Bool = true
  i: u32 = 0
  while i < len(src) {
    ok = ok && src[i] == u64(0)
    i = i + u32(1)
  }
  ok
}

main: (): i32 {
  gc: [$RR]u64
  pn: [$R2R]u64
  lww: [$R]crdt.Lww
  hlc: [$R]u64
  mx: [$R]u64
  mn: [$R]u64
  gs: [$RCAP]u64
  gsn: [$R]u32
  ta: [$RCAP]u64
  tan: [$R]u32
  tr: [$RCAP]u64
  trn: [$R]u32
  ls: [$RCAP]crdt.LwwElem
  lsn: [$R]u32
  wg: [$R]u64
  wp: [$2R]u64
  wgs: [$CAP]u64
  wta: [$CAP]u64
  wtr: [$CAP]u64
  wls: [$CAP]crdt.LwwElem
  sg: [$R]u64
  sp: [$2R]u64
  sgs: [$CAP]u64
  sta: [$CAP]u64
  str: [$CAP]u64
  sls: [$CAP]crdt.LwwElem
  dgs: [$CAP]u64
  dls: [$CAP]crdt.LwwElem
  short: [$RM1]u64
  trace: [$TLEN]u64 = [$TLEN]u64{ $TRACE }
  init: u32 = 0
  while init < u32($R) {
    mn[init] = u64(18446744073709551615)
    init = init + u32(1)
  }
  t: u32 = 0
  while t < u32($NOPS) {
    op: u64 = trace[t * u32(4)]
    r: u32 = u32_trunc_u64(trace[t * u32(4) + u32(1)])
    x: u64 = trace[t * u32(4) + u32(2)]
    y: u64 = trace[t * u32(4) + u32(3)]
    merges: Bool = op == u64(1) || op == u64(2) || op == u64(5) || op == u64(6) || op == u64(8) || op == u64(10) || op == u64(12) || op == u64(15) || op == u64(18) || op == u64(20)
    s: u32 = merges ? u32_trunc_u64(x) | u32(0)
    code: u64 = 0
    q1: u64 = 0
    q2: u64 = 0
    true ? {
      copy_words(span(&wg), u32(0), view(&gc), r * u32($R), u32($R))
      copy_words(span(&wp), u32(0), view(&pn), r * u32($2R), u32($2R))
      copy_words(span(&wgs), u32(0), view(&gs), r * u32($CAP), u32($CAP))
      copy_words(span(&wta), u32(0), view(&ta), r * u32($CAP), u32($CAP))
      copy_words(span(&wtr), u32(0), view(&tr), r * u32($CAP), u32($CAP))
      copy_elems(span(&wls), u32(0), view(&ls), r * u32($CAP), u32($CAP))
      copy_words(span(&sg), u32(0), view(&gc), s * u32($R), u32($R))
      copy_words(span(&sp), u32(0), view(&pn), s * u32($2R), u32($2R))
      copy_words(span(&sgs), u32(0), view(&gs), s * u32($CAP), u32($CAP))
      copy_words(span(&sta), u32(0), view(&ta), s * u32($CAP), u32($CAP))
      copy_words(span(&str), u32(0), view(&tr), s * u32($CAP), u32($CAP))
      copy_elems(span(&sls), u32(0), view(&ls), s * u32($CAP), u32($CAP))
    }
    op == u64(0) ? {
      res: Result[u64, crdt.Error] = crdt.gcounter_inc(span(&wg), u32_trunc_u64(y), x)
      code = code_u64(res)
      q1 = value_u64(res, u64(0))
    }
    op == u64(1) ? {
      res: Result[u32, crdt.Error] = crdt.gcounter_merge(span(&wg), view(&sg))
      code = code_u32(res)
      q1 = u64(value_u32(res, u32(0)))
    }
    op == u64(2) ? {
      res: Result[Bool, crdt.Error] = crdt.gcounter_apply_delta(span(&wg), u32_trunc_u64(y), sg[s])
      code = code_bool(res)
      q1 = flag(value_bool(res))
    }
    op == u64(3) ? {
      res: Result[u64, crdt.Error] = crdt.pncounter_inc(span(&wp), u32_trunc_u64(y), x)
      code = code_u64(res)
      q1 = value_u64(res, u64(0))
    }
    op == u64(4) ? {
      res: Result[u64, crdt.Error] = crdt.pncounter_dec(span(&wp), u32_trunc_u64(y), x)
      code = code_u64(res)
      q1 = value_u64(res, u64(0))
    }
    op == u64(5) ? {
      res: Result[u32, crdt.Error] = crdt.pncounter_merge(span(&wp), view(&sp))
      code = code_u32(res)
      q1 = u64(value_u32(res, u32(0)))
    }
    op == u64(6) ? {
      negative: Bool = y != u64(0)
      res: Result[Bool, crdt.Error] = crdt.pncounter_apply_delta(span(&wp), s, negative, negative ? sp[u32($R) + s] | sp[s])
      code = code_bool(res)
      q1 = flag(value_bool(res))
    }
    op == u64(7) ? {
      res: Result[u64, crdt.Error] = crdt.hlc_now(hlc[r], y)
      code = code_u64(res)
      code == u64(0) ? {
        hlc[r] = value_u64(res, u64(0))
        lww[r] = crdt.lww_set(lww[r], hlc[r], u64(r), x)
      }
      q1 = crdt.hlc_physical(hlc[r])
      q2 = crdt.hlc_logical(hlc[r])
    }
    op == u64(8) ? {
      res: Result[u64, crdt.Error] = crdt.hlc_recv(hlc[r], lww[s].ts, y)
      code = code_u64(res)
      code == u64(0) ? { hlc[r] = value_u64(res, u64(0)) }
      q1 = flag(crdt.lww_less(lww[r], lww[s]))
      lww[r] = crdt.lww_merge(lww[r], lww[s])
    }
    op == u64(9) ? {
      mx[r] = crdt.max_merge(mx[r], x)
      mn[r] = crdt.min_merge(mn[r], x)
    }
    op == u64(10) ? {
      mx[r] = crdt.max_merge(mx[r], mx[s])
      mn[r] = crdt.min_merge(mn[r], mn[s])
    }
    op == u64(11) ? {
      res: Result[u32, crdt.Error] = crdt.gset_add(span(&wgs), gsn[r], x)
      code = code_u32(res)
      gsn[r] = value_u32(res, gsn[r])
    }
    op == u64(12) ? {
      cap: u32 = y == u64(0) ? u32($CAP) | u32_trunc_u64(y)
      n: u32 = gsn[r]
      true ? {
        a: []u64 = view(&wgs)
        b: []u64 = view(&sgs)
        d: [*]u64 = span(&dgs)
        res: Result[u32, crdt.Error] = crdt.gset_merge(d[u32(0):cap], a[u32(0):n], b[u32(0):gsn[s]])
        code = code_u32(res)
        n = value_u32(res, n)
      }
      code == u64(0) ? { copy_words(span(&wgs), u32(0), view(&dgs), u32(0), u32($CAP)) } | { assert(all_zero(view(&dgs))) }
      zero_words(span(&dgs))
      gsn[r] = n
    }
    op == u64(13) ? {
      res: Result[u32, crdt.Error] = crdt.gset_add(span(&wta), tan[r], x)
      code = code_u32(res)
      tan[r] = value_u32(res, tan[r])
    }
    op == u64(14) ? {
      a: []u64 = view(&wta)
      res: Result[u32, crdt.Error] = crdt.twopset_remove(a[u32(0):tan[r]], span(&wtr), trn[r], x)
      code = code_u32(res)
      trn[r] = value_u32(res, trn[r])
    }
    op == u64(15) ? {
      n: u32 = tan[r]
      true ? {
        a: []u64 = view(&wta)
        b: []u64 = view(&sta)
        res: Result[u32, crdt.Error] = crdt.gset_merge(span(&dgs), a[u32(0):n], b[u32(0):tan[s]])
        code = code_u32(res)
        n = value_u32(res, n)
      }
      code == u64(0) ? { copy_words(span(&wta), u32(0), view(&dgs), u32(0), u32($CAP)) }
      zero_words(span(&dgs))
      tan[r] = n
      n = trn[r]
      true ? {
        a: []u64 = view(&wtr)
        b: []u64 = view(&str)
        res: Result[u32, crdt.Error] = crdt.gset_merge(span(&dgs), a[u32(0):n], b[u32(0):trn[s]])
        q1 = code_u32(res)
        n = value_u32(res, n)
      }
      q1 == u64(0) ? { copy_words(span(&wtr), u32(0), view(&dgs), u32(0), u32($CAP)) }
      zero_words(span(&dgs))
      trn[r] = n
    }
    op == u64(16) ? {
      res: Result[u32, crdt.Error] = crdt.lwwset_add(span(&wls), lsn[r], x, y)
      code = code_u32(res)
      lsn[r] = value_u32(res, lsn[r])
    }
    op == u64(17) ? {
      res: Result[u32, crdt.Error] = crdt.lwwset_remove(span(&wls), lsn[r], x, y)
      code = code_u32(res)
      lsn[r] = value_u32(res, lsn[r])
    }
    op == u64(18) ? {
      cap: u32 = y == u64(0) ? u32($CAP) | u32_trunc_u64(y)
      n: u32 = lsn[r]
      true ? {
        a: []crdt.LwwElem = view(&wls)
        b: []crdt.LwwElem = view(&sls)
        d: [*]crdt.LwwElem = span(&dls)
        res: Result[u32, crdt.Error] = crdt.lwwset_merge(d[u32(0):cap], a[u32(0):n], b[u32(0):lsn[s]])
        code = code_u32(res)
        n = value_u32(res, n)
      }
      i: u32 = 0
      while i < u32($CAP) {
        code != u64(0) ? { assert(dls[i].key == u64(0) && dls[i].add == u64(0) && dls[i].rm == u64(0)) }
        code == u64(0) ? { wls[i] = dls[i] }
        dls[i] = crdt.LwwElem { key: u64(0), add: u64(0), rm: u64(0) }
        i = i + u32(1)
      }
      lsn[r] = n
    }
    op == u64(19) ? {
      a: []u64 = view(&wgs)
      ta_view: []u64 = view(&wta)
      tr_view: []u64 = view(&wtr)
      l: []crdt.LwwElem = view(&wls)
      q1 = flag(crdt.gset_contains(a[u32(0):gsn[r]], x)) + u64(2) * flag(crdt.twopset_contains(ta_view[u32(0):tan[r]], tr_view[u32(0):trn[r]], x)) + u64(4) * flag(crdt.lwwset_contains(l[u32(0):lsn[r]], x))
      a_len: Result[u32, crdt.Error] = crdt.pncounter_actors(view(&wp))
      q2 = u64(value_u32(a_len, u32(0)))
    }
    op == u64(20) ? {
      // Mismatched replica counts: nothing may be written.
      res: Result[u32, crdt.Error] = crdt.gcounter_merge(span(&wg), view(&short))
      code = code_u32(res)
      join: Result[u32, crdt.Error] = crdt.vv_join(span(&short), view(&wg), view(&sg))
      q1 = code_u32(join)
      le: Result[Bool, crdt.Error] = crdt.vv_le(view(&wg), view(&sg))
      q2 = flag(value_bool(le))
      assert(all_zero(view(&short)))
    }
    true ? {
      copy_words(span(&gc), r * u32($R), view(&wg), u32(0), u32($R))
      copy_words(span(&pn), r * u32($2R), view(&wp), u32(0), u32($2R))
      copy_words(span(&gs), r * u32($CAP), view(&wgs), u32(0), u32($CAP))
      copy_words(span(&ta), r * u32($CAP), view(&wta), u32(0), u32($CAP))
      copy_words(span(&tr), r * u32($CAP), view(&wtr), u32(0), u32($CAP))
      copy_elems(span(&ls), r * u32($CAP), view(&wls), u32(0), u32($CAP))
    }
    emit(code)
    emit(q1)
    emit(q2)
    emit(hlc[r])
    i: u32 = 0
    while i < u32($R) {
      emit(wg[i])
      i = i + u32(1)
    }
    emit(crdt.gcounter_value(view(&wg)))
    i = u32(0)
    while i < u32($2R) {
      emit(wp[i])
      i = i + u32(1)
    }
    pv: Result[i64, crdt.Error] = crdt.pncounter_value(view(&wp))
    emit(pv ? | .Ok(v) => u64_bits_i64(v) | .Err(e) => u64(7))
    emit(lww[r].ts)
    emit(lww[r].actor)
    emit(lww[r].value)
    emit(mx[r])
    emit(mn[r])
    emit(u64(gsn[r]))
    i = u32(0)
    while i < gsn[r] {
      emit(wgs[i])
      i = i + u32(1)
    }
    emit(u64(tan[r]))
    i = u32(0)
    while i < tan[r] {
      emit(wta[i])
      i = i + u32(1)
    }
    emit(u64(trn[r]))
    i = u32(0)
    while i < trn[r] {
      emit(wtr[i])
      i = i + u32(1)
    }
    emit(u64(lsn[r]))
    i = u32(0)
    while i < lsn[r] {
      emit(wls[i].key)
      emit(wls[i].add)
      emit(wls[i].rm)
      i = i + u32(1)
    }
    true ? {
      a: []u64 = view(&wgs)
      ta_view: []u64 = view(&wta)
      tr_view: []u64 = view(&wtr)
      l: []crdt.LwwElem = view(&wls)
      emit(flag(crdt.gset_valid(a[u32(0):gsn[r]]) && crdt.gset_valid(ta_view[u32(0):tan[r]]) && crdt.gset_valid(tr_view[u32(0):trn[r]]) && crdt.lwwset_valid(l[u32(0):lsn[r]])))
    }
    newline()
    t = t + u32(1)
  }
  42
}
`

func crdtBasicProgram(replicas, capacity int, ops []crdtOp) string {
	r := strings.NewReplacer(
		"$RCAP", fmt.Sprint(replicas*capacity),
		"$R2R", fmt.Sprint(replicas*2*replicas),
		"$RR", fmt.Sprint(replicas*replicas),
		"$RM1", fmt.Sprint(replicas-1),
		"$2R", fmt.Sprint(2*replicas),
		"$CAP", fmt.Sprint(capacity),
		"$R", fmt.Sprint(replicas),
		"$TLEN", fmt.Sprint(4*len(ops)),
		"$NOPS", fmt.Sprint(len(ops)),
		"$TRACE", crdtTraceLiteral(ops),
	)
	return crdtDriverPrelude + r.Replace(crdtBasicDriver)
}

type crdtLww struct{ ts, actor, value uint64 }

func (a crdtLww) less(b crdtLww) bool {
	if a.ts != b.ts {
		return a.ts < b.ts
	}
	if a.actor != b.actor {
		return a.actor < b.actor
	}
	return a.value < b.value
}

type crdtStamp struct{ add, rm uint64 }

// crdtBasic is one replica of the model.
type crdtBasic struct {
	g       []uint64
	p, n    []uint64
	lww     crdtLww
	hlc     uint64
	mx, mn  uint64
	gset    map[uint64]bool
	added   map[uint64]bool
	removed map[uint64]bool
	lwwset  map[uint64]crdtStamp
}

func crdtSortedKeys[V any](m map[uint64]V) []uint64 {
	keys := make([]uint64, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return keys[i] < keys[j] })
	return keys
}

func crdtSatSum(words []uint64) uint64 {
	total := uint64(0)
	for _, w := range words {
		if w > ^uint64(0)-total {
			return ^uint64(0)
		}
		total += w
	}
	return total
}

// crdtPNValue is P - N clamped to the i64 range, as two's complement bits.
func crdtPNValue(p, n uint64) uint64 {
	const maxI64 = uint64(1<<63 - 1)
	if p >= n {
		if p-n > maxI64 {
			return maxI64
		}
		return p - n
	}
	if n-p > maxI64 {
		return maxI64 + 1
	}
	return -(n - p)
}

func crdtCheckedInc(words []uint64, index int, amount uint64) (uint64, uint64) {
	if amount > ^uint64(0)-words[index] {
		return crdtOverflow, 0
	}
	words[index] += amount
	return crdtOk, words[index]
}

func crdtUnionFits[V any](a, b map[uint64]V, capacity int) bool {
	size := len(a)
	for k := range b {
		if _, ok := a[k]; !ok {
			size++
		}
	}
	return size <= capacity
}

type crdtBasicModel struct {
	replicas, capacity int
	states             []*crdtBasic
}

func newCrdtBasicModel(replicas, capacity int) *crdtBasicModel {
	m := &crdtBasicModel{replicas: replicas, capacity: capacity}
	for i := 0; i < replicas; i++ {
		m.states = append(m.states, &crdtBasic{
			g: make([]uint64, replicas), p: make([]uint64, replicas), n: make([]uint64, replicas),
			mn: ^uint64(0), gset: map[uint64]bool{}, added: map[uint64]bool{}, removed: map[uint64]bool{}, lwwset: map[uint64]crdtStamp{},
		})
	}
	return m
}

func crdtHlcNow(state, physical uint64) (uint64, uint64) {
	if physical >= 1<<48 || state == ^uint64(0) {
		return crdtOverflow, state
	}
	return crdtOk, max(state+1, physical<<16)
}

func (m *crdtBasicModel) setAdd(set map[uint64]bool, key uint64) uint64 {
	if !set[key] && len(set) == m.capacity {
		return crdtFull
	}
	set[key] = true
	return crdtOk
}

func (m *crdtBasicModel) step(o crdtOp) string {
	s := m.states[o.r]
	var code, q1, q2 uint64
	switch o.op {
	case 0:
		if o.y >= uint64(m.replicas) {
			code = crdtActorOutOfRange
		} else {
			code, q1 = crdtCheckedInc(s.g, int(o.y), o.x)
		}
	case 1:
		for i, w := range m.states[o.x].g {
			s.g[i] = max(s.g[i], w)
		}
		q1 = uint64(m.replicas)
	case 2:
		if o.y >= uint64(m.replicas) {
			code = crdtActorOutOfRange
		} else if word := m.states[o.x].g[o.x]; s.g[o.y] < word {
			s.g[o.y] = word
			q1 = 1
		}
	case 3, 4:
		words := s.p
		if o.op == 4 {
			words = s.n
		}
		if o.y >= uint64(m.replicas) {
			code = crdtActorOutOfRange
		} else {
			code, q1 = crdtCheckedInc(words, int(o.y), o.x)
		}
	case 5:
		for i := range s.p {
			s.p[i] = max(s.p[i], m.states[o.x].p[i])
			s.n[i] = max(s.n[i], m.states[o.x].n[i])
		}
		q1 = uint64(2 * m.replicas)
	case 6:
		mine, theirs := s.p, m.states[o.x].p
		if o.y != 0 {
			mine, theirs = s.n, m.states[o.x].n
		}
		if mine[o.x] < theirs[o.x] {
			mine[o.x] = theirs[o.x]
			q1 = 1
		}
	case 7:
		var ts uint64
		code, ts = crdtHlcNow(s.hlc, o.y)
		if code == crdtOk {
			s.hlc = ts
			if written := (crdtLww{ts, o.r, o.x}); s.lww.less(written) {
				s.lww = written
			}
		}
		q1, q2 = s.hlc>>16, s.hlc&0xffff
	case 8:
		other := m.states[o.x].lww
		var ts uint64
		code, ts = crdtHlcNow(max(s.hlc, other.ts), o.y)
		if code == crdtOk {
			s.hlc = ts
		}
		if s.lww.less(other) {
			q1 = 1
			s.lww = other
		}
	case 9:
		s.mx, s.mn = max(s.mx, o.x), min(s.mn, o.x)
	case 10:
		s.mx, s.mn = max(s.mx, m.states[o.x].mx), min(s.mn, m.states[o.x].mn)
	case 11:
		code = m.setAdd(s.gset, o.x)
	case 12:
		capacity := m.capacity
		if o.y != 0 {
			capacity = int(o.y)
		}
		if !crdtUnionFits(s.gset, m.states[o.x].gset, capacity) {
			code = crdtFull
		} else {
			for k := range m.states[o.x].gset {
				s.gset[k] = true
			}
		}
	case 13:
		code = m.setAdd(s.added, o.x)
	case 14:
		if !s.added[o.x] {
			code = crdtInvalid
		} else {
			code = m.setAdd(s.removed, o.x)
		}
	case 15:
		if !crdtUnionFits(s.added, m.states[o.x].added, m.capacity) {
			code = crdtFull
		} else {
			for k := range m.states[o.x].added {
				s.added[k] = true
			}
		}
		if !crdtUnionFits(s.removed, m.states[o.x].removed, m.capacity) {
			q1 = crdtFull
		} else {
			for k := range m.states[o.x].removed {
				s.removed[k] = true
			}
		}
	case 16, 17:
		stamp, present := s.lwwset[o.x]
		switch {
		case o.y == 0:
			code = crdtInvalid
		case !present && len(s.lwwset) == m.capacity:
			code = crdtFull
		case o.op == 16:
			stamp.add = max(stamp.add, o.y)
			s.lwwset[o.x] = stamp
		default:
			stamp.rm = max(stamp.rm, o.y)
			s.lwwset[o.x] = stamp
		}
	case 18:
		capacity := m.capacity
		if o.y != 0 {
			capacity = int(o.y)
		}
		if !crdtUnionFits(s.lwwset, m.states[o.x].lwwset, capacity) {
			code = crdtFull
		} else {
			for k, theirs := range m.states[o.x].lwwset {
				mine := s.lwwset[k]
				s.lwwset[k] = crdtStamp{max(mine.add, theirs.add), max(mine.rm, theirs.rm)}
			}
		}
	case 19:
		if s.gset[o.x] {
			q1 |= 1
		}
		if s.added[o.x] && !s.removed[o.x] {
			q1 |= 2
		}
		if stamp, ok := s.lwwset[o.x]; ok && stamp.add != 0 && stamp.add >= stamp.rm {
			q1 |= 4
		}
		q2 = uint64(m.replicas)
	case 20:
		code, q1 = crdtShapeMismatch, crdtShapeMismatch
		q2 = 1
		for i, w := range s.g {
			if w > m.states[o.x].g[i] {
				q2 = 0
			}
		}
	}
	words := []uint64{code, q1, q2, s.hlc}
	words = append(words, s.g...)
	words = append(words, crdtSatSum(s.g))
	words = append(words, s.p...)
	words = append(words, s.n...)
	words = append(words, crdtPNValue(crdtSatSum(s.p), crdtSatSum(s.n)))
	words = append(words, s.lww.ts, s.lww.actor, s.lww.value, s.mx, s.mn)
	for _, set := range []map[uint64]bool{s.gset, s.added, s.removed} {
		keys := crdtSortedKeys(set)
		words = append(words, uint64(len(keys)))
		words = append(words, keys...)
	}
	keys := crdtSortedKeys(s.lwwset)
	words = append(words, uint64(len(keys)))
	for _, k := range keys {
		words = append(words, k, s.lwwset[k].add, s.lwwset[k].rm)
	}
	return crdtLine(append(words, 1))
}

func crdtBasicTrace(random *rand.Rand, replicas, keys, length int, tight bool) []crdtOp {
	var ops []crdtOp
	replica := func() uint64 { return uint64(random.Intn(replicas)) }
	amount := func() uint64 {
		switch random.Intn(12) {
		case 0:
			return 1<<63 + uint64(random.Intn(5)) // two of these overflow a word, saturate a sum
		case 1:
			return 1 << 62
		case 2:
			return 0
		}
		return uint64(random.Intn(1000))
	}
	physical := func(at int) uint64 {
		switch random.Intn(40) {
		case 0:
			return 1 << 48 // out of range
		case 1:
			return 0 // a clock far behind
		}
		// Skewed clocks: each read is off by a different amount.
		return uint64(1000 + at/7 + random.Intn(5)*3)
	}
	for len(ops) < length {
		r, key := replica(), uint64(random.Intn(keys))+1
		actor := r
		if random.Intn(50) == 0 {
			actor = uint64(replicas) // out of range
		}
		limit := uint64(0)
		if tight && random.Intn(3) == 0 {
			limit = uint64(1 + random.Intn(4))
		}
		switch random.Intn(21) {
		case 0:
			ops = append(ops, crdtOp{0, r, amount(), actor})
		case 1:
			ops = append(ops, crdtOp{1, r, replica(), 0})
		case 2:
			source := replica()
			ops = append(ops, crdtOp{2, r, source, source})
		case 3, 4:
			ops = append(ops, crdtOp{uint64(3 + random.Intn(2)), r, amount(), actor})
		case 5:
			ops = append(ops, crdtOp{5, r, replica(), 0})
		case 6:
			ops = append(ops, crdtOp{6, r, replica(), uint64(random.Intn(2))})
		case 7:
			ops = append(ops, crdtOp{7, r, uint64(random.Intn(100)), physical(len(ops))})
		case 8:
			ops = append(ops, crdtOp{8, r, replica(), physical(len(ops))})
		case 9:
			ops = append(ops, crdtOp{9, r, random.Uint64(), 0})
		case 10:
			ops = append(ops, crdtOp{10, r, replica(), 0})
		case 11:
			ops = append(ops, crdtOp{11, r, key, 0})
		case 12:
			ops = append(ops, crdtOp{12, r, replica(), limit})
		case 13:
			ops = append(ops, crdtOp{13, r, key, 0})
		case 14:
			ops = append(ops, crdtOp{14, r, key, 0})
		case 15:
			ops = append(ops, crdtOp{15, r, replica(), 0})
		case 16, 17:
			ops = append(ops, crdtOp{uint64(16 + random.Intn(2)), r, key, uint64(random.Intn(30))})
		case 18:
			ops = append(ops, crdtOp{18, r, replica(), limit})
		case 19:
			ops = append(ops, crdtOp{19, r, key, 0})
		case 20:
			ops = append(ops, crdtOp{20, r, replica(), 0})
		}
	}
	return ops
}

func TestE2EStdlibCrdtBasic(t *testing.T) {
	names := map[uint64]string{0: "gcounter_inc", 1: "gcounter_merge", 2: "gcounter_apply_delta", 3: "pncounter_inc", 4: "pncounter_dec", 5: "pncounter_merge", 6: "pncounter_apply_delta", 7: "hlc_now+lww_set", 8: "hlc_recv+lww_merge", 9: "max/min", 10: "max/min merge", 11: "gset_add", 12: "gset_merge", 13: "2p add", 14: "twopset_remove", 15: "2p merge", 16: "lwwset_add", 17: "lwwset_remove", 18: "lwwset_merge", 19: "query", 20: "shape mismatch"}
	for _, replicas := range []int{3, 4, 5} {
		for _, tight := range []bool{false, true} {
			name := fmt.Sprintf("crdt_basic_%d_%v", replicas, tight)
			t.Run(name, func(t *testing.T) {
				t.Parallel()
				random := rand.New(rand.NewSource(int64(77*replicas + len(name))))
				keys, capacity := 9, 9
				if tight {
					capacity = 5
				}
				ops := crdtBasicTrace(random, replicas, keys, 700, tight)
				if !tight {
					// Final anti-entropy over every merge operation, twice.
					for round := 0; round < 2; round++ {
						for i := 0; i < replicas; i++ {
							for j := 0; j < replicas; j++ {
								if i != j {
									for _, merge := range []uint64{1, 5, 10, 12, 15, 18} {
										ops = append(ops, crdtOp{merge, uint64(i), uint64(j), 0})
									}
									ops = append(ops, crdtOp{8, uint64(i), uint64(j), 2000})
								}
							}
						}
					}
				}
				model := newCrdtBasicModel(replicas, capacity)
				want := make([]string, len(ops))
				codes := map[string]int{}
				for i, o := range ops {
					want[i] = model.step(o)
					codes[want[i][:16]]++
				}
				t.Logf("%d operations, result codes %v", len(ops), codes)
				for code := crdtShapeMismatch; code <= crdtInvalid; code++ {
					if (tight || code != crdtFull) && codes[fmt.Sprintf("%016x", code)] == 0 {
						t.Fatalf("trace never produced error code %d", code)
					}
				}
				got := crdtRun(t, name, crdtBasicProgram(replicas, capacity, ops))
				describe := func(i int) string {
					return fmt.Sprintf("%s r=%d x=%d y=%d", names[ops[i].op], ops[i].r, ops[i].x, ops[i].y)
				}
				crdtCompareLines(t, name, got, want, describe)
				if !tight {
					// After anti-entropy every replica holds the same lattice
					// state: everything after the clock word.
					lines := strings.Split(strings.TrimRight(got, "\n"), "\n")
					last := map[uint64]string{}
					for i, o := range ops {
						last[o.r] = lines[i][4*17:]
					}
					for r := 1; r < replicas; r++ {
						if last[uint64(r)] != last[0] {
							t.Fatalf("replicas 0 and %d did not converge:\n%s\n%s", r, last[0], last[uint64(r)])
						}
					}
				}
			})
		}
	}
}
