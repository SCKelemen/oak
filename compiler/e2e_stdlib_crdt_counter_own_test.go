package compiler

import (
	"testing"

	"github.com/SCKelemen/oak/evaluator"
	"github.com/SCKelemen/oak/layout"
	"github.com/SCKelemen/oak/object"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
)

// crdtCounterOwnProgram pins what the counter-valued map does around the
// precondition of ormap_counter_inc that the code does not check: the
// acting actor holds at most one live entry under the key (`OwnOnce` in
// spec/lean/Oak/Stdlib/CrdtMapCounterRefinement.lean; docs/spec/106-crdt.md
// sections 6, 7 and 8). Every scenario uses the public API only, map key 3,
// and exact numbers. It runs compiled and interpreted and must return 42.
//
// Each scenario says whether what it pins is INTENDED (inside what the
// specification promises) or OUTSIDE THE CONTRACT (the observed result of a
// caller error, pinned so that a change of it is a decision, not an
// accident).
const crdtCounterOwnProgram = `package main
import("crdt")

ok_u32: (r: Result[u32, crdt.Error]): u32 = r ? | .Ok(v) => v | .Err(e) => u32(4294967295)
ok_size: (r: Result[crdt.DotSize, crdt.Error]): crdt.DotSize = r ? | .Ok(v) => v | .Err(e) => crdt.DotSize { count: u32(99), cloud: u32(99) }
ok_delta: (r: Result[crdt.Delta, crdt.Error]): crdt.Delta = r ? | .Ok(v) => v | .Err(e) => crdt.Delta { count: u32(99), live: crdt.Dotted { key: u64(0), dot: u64(0) }, has_live: false, dead: u32(99) }
ok_log: (r: Result[crdt.SyncLog, crdt.Error]): crdt.SyncLog = r ? | .Ok(v) => v | .Err(e) => crdt.SyncLog { next: u64(99), base: u64(99), slots: u32(99) }
ok_sent: (r: Result[crdt.SyncSent, crdt.Error]): crdt.SyncSent = r ? | .Ok(v) => v | .Err(e) => crdt.SyncSent { bytes: u32(0), hi: u64(99), full: true }
ok_receipt: (r: Result[crdt.SyncReceipt, crdt.Error]): crdt.SyncReceipt = r ? | .Ok(v) => v | .Err(e) => crdt.SyncReceipt { count: u32(99), log: crdt.SyncLog { next: u64(99), base: u64(99), slots: u32(99) }, seen: u64(99), refused: false }

// The entry of map key 3 whose count is 'count'.
c_key: (count: u64): u64 = (u64(3) << u64(32)) | count

// Entry i is the contribution 'count' under the dot (actor, seq).
c_at: (e: []crdt.Dotted, i: u32, count: u64, actor: u32, seq: u64): Bool = i < len(e) && e[i].key == c_key(count) && e[i].dot == crdt.dot_pack(actor, seq)

c_value: (e: []crdt.Dotted): u64 = crdt.ormap_counter_value(e, u32(3))

// How many live entries of key 3 carry a dot of 'actor'.
c_own: (e: []crdt.Dotted, actor: u32): u32 {
  r: crdt.Range = crdt.ormap_range(e, u32(3))
  n: u32 = 0
  i: u32 = r.lo
  while i < r.hi {
    crdt.dot_actor(e[i].dot) == actor ? { n = n + u32(1) }
    i = i + u32(1)
  }
  n
}

c_same: (x: []crdt.Dotted, y: []crdt.Dotted): Bool {
  ok: Bool = len(x) == len(y)
  i: u32 = 0
  while ok && i < len(x) {
    ok = x[i].key == y[i].key && x[i].dot == y[i].dot
    i = i + u32(1)
  }
  ok
}

c_put: (dst: [*]crdt.Dotted, src: []crdt.Dotted): u32 {
  i: u32 = 0
  while i < len(src) {
    dst[i] = src[i]
    i = i + u32(1)
  }
  len(src)
}

c_inc: (e: [*]crdt.Dotted, n: u32, vv: [*]u64, actor: u32, amount: u32, dead: [*]crdt.Dotted): crdt.Delta = ok_delta(crdt.ormap_counter_inc_delta(e, n, vv, actor, u32(3), amount, dead))

c_apply: (e: [*]crdt.Dotted, size: crdt.DotSize, vv: [*]u64, cloud: [*]u64, d: crdt.Delta, dead: []crdt.Dotted): crdt.DotSize = ok_size(crdt.dots_apply_delta(e, size, vv, cloud, d.has_live, d.live, dead[u32(0):d.dead]))

// The full-state join of two states without clouds, into dst.
c_join: (dst: [*]crdt.Dotted, dv: [*]u64, x: []crdt.Dotted, xv: []u64, y: []crdt.Dotted, yv: []u64): u32 {
  dc: [1]u64
  none: [1]u64
  size: crdt.DotSize = ok_size(crdt.dots_merge(dst, dv, span(&dc), x, xv, view(&none)[u32(0):u32(0)], y, yv, view(&none)[u32(0):u32(0)]))
  assert(size.cloud == u32(0))
  size.count
}

// (a) INTENDED. A replica that applies its own increments in order holds
// one entry of its own actor under the key at every step, across a key
// removal too, and the value is the sum of the increments since the
// removal: 5, 7, 0, 3, 4.
own_in_order: (): Bool {
  a: [4]crdt.Dotted
  av: [2]u64
  na: u32 = ok_u32(crdt.ormap_counter_inc(span(&a), u32(0), span(&av), u32(0), u32(3), u32(5)))
  assert(na == u32(1) && c_at(view(&a)[u32(0):na], u32(0), u64(5), u32(0), u64(1)) && c_value(view(&a)[u32(0):na]) == u64(5))
  na = ok_u32(crdt.ormap_counter_inc(span(&a), na, span(&av), u32(0), u32(3), u32(2)))
  assert(na == u32(1) && c_at(view(&a)[u32(0):na], u32(0), u64(7), u32(0), u64(2)) && c_value(view(&a)[u32(0):na]) == u64(7))
  na = ok_u32(crdt.ormap_remove(span(&a), na, u32(3)))
  assert(na == u32(0) && av[0] == u64(2) && c_value(view(&a)[u32(0):na]) == u64(0))
  na = ok_u32(crdt.ormap_counter_inc(span(&a), na, span(&av), u32(0), u32(3), u32(3)))
  assert(na == u32(1) && c_at(view(&a)[u32(0):na], u32(0), u64(3), u32(0), u64(3)) && c_value(view(&a)[u32(0):na]) == u64(3))
  na = ok_u32(crdt.ormap_counter_inc(span(&a), na, span(&av), u32(0), u32(3), u32(1)))
  assert(na == u32(1) && c_at(view(&a)[u32(0):na], u32(0), u64(4), u32(0), u64(4)) && c_value(view(&a)[u32(0):na]) == u64(4))
  c_own(view(&a)[u32(0):na], u32(0)) == u32(1)
}

// (b) INTENDED. Full-state merges alone never leave two entries of one
// actor: B takes A's state after the increment of 5, A removes the key and
// increments by 2, B merges A's state again. A's context covers the dot of
// the 5 and A no longer holds it, so the join drops it: B reads 2.
merge_only: (): Bool {
  a: [4]crdt.Dotted
  av: [2]u64
  b: [4]crdt.Dotted
  bv: [2]u64
  m: [4]crdt.Dotted
  mv: [2]u64
  na: u32 = ok_u32(crdt.ormap_counter_inc(span(&a), u32(0), span(&av), u32(0), u32(3), u32(5)))
  nb: u32 = c_join(span(&m), span(&mv), view(&b)[u32(0):u32(0)], view(&bv), view(&a)[u32(0):na], view(&av))
  nb = c_put(span(&b), view(&m)[u32(0):nb])
  bv[0] = mv[0]
  bv[1] = mv[1]
  assert(nb == u32(1) && c_value(view(&b)[u32(0):nb]) == u64(5))
  na = ok_u32(crdt.ormap_remove(span(&a), na, u32(3)))
  na = ok_u32(crdt.ormap_counter_inc(span(&a), na, span(&av), u32(0), u32(3), u32(2)))
  nb = c_join(span(&m), span(&mv), view(&b)[u32(0):nb], view(&bv), view(&a)[u32(0):na], view(&av))
  nb = c_put(span(&b), view(&m)[u32(0):nb])
  bv[0] = mv[0]
  bv[1] = mv[1]
  assert(nb == u32(1) && c_own(view(&b)[u32(0):nb], u32(0)) == u32(1) && c_value(view(&b)[u32(0):nb]) == u64(2))
  c_same(view(&a)[u32(0):na], view(&b)[u32(0):nb]) && bv[0] == u64(2)
}

// (c) INTENDED. An increment's delta lists the entry it replaced, so two
// increments of one actor delivered in the wrong order leave one entry.
replace_out_of_order: (): Bool {
  a: [4]crdt.Dotted
  av: [2]u64
  b: [4]crdt.Dotted
  bv: [2]u64
  bc: [2]u64
  x1: [1]crdt.Dotted
  x2: [1]crdt.Dotted
  d1: crdt.Delta = c_inc(span(&a), u32(0), span(&av), u32(0), u32(5), span(&x1))
  d2: crdt.Delta = c_inc(span(&a), d1.count, span(&av), u32(0), u32(2), span(&x2))
  assert(d1.count == u32(1) && d1.dead == u32(0) && d2.count == u32(1) && d2.dead == u32(1) && x2[0].key == c_key(u64(5)))
  sb: crdt.DotSize = c_apply(span(&b), crdt.DotSize { count: u32(0), cloud: u32(0) }, span(&bv), span(&bc), d2, view(&x2))
  assert(sb.count == u32(1) && sb.cloud == u32(0) && bv[0] == u64(2))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d1, view(&x1))
  sb.count == u32(1) && sb.cloud == u32(0) && c_value(view(&b)[u32(0):sb.count]) == u64(7) && c_same(view(&a)[u32(0):d2.count], view(&b)[u32(0):sb.count])
}

// (c) INTENDED (docs/spec/106-crdt.md section 7). A key removal consumes no
// dot, so the increment after it lists nothing: a replica that has the
// increment of 5 and the increment of 2 but not the removal between them
// holds two entries of actor 0 and reads 7, where actor 0 reads 2. The
// state is valid, and is the join of the deltas the replica has. It is not
// the acting actor's replica, so OwnOnce is not at stake: B increments as
// actor 1. Nothing is lost or counted twice once the removal arrives, in
// either order, with duplicates, or by a full-state merge when the
// removal's delta is dropped for good.
removal_in_flight: (): Bool {
  a: [6]crdt.Dotted
  av: [2]u64
  ac: [2]u64
  b: [6]crdt.Dotted
  bv: [2]u64
  bc: [2]u64
  c: [6]crdt.Dotted
  cv: [2]u64
  cc: [2]u64
  m: [6]crdt.Dotted
  mv: [2]u64
  x1: [1]crdt.Dotted
  x2: [2]crdt.Dotted
  x3: [1]crdt.Dotted
  x4: [1]crdt.Dotted
  y1: [1]crdt.Dotted
  zero: crdt.DotSize = crdt.DotSize { count: u32(0), cloud: u32(0) }
  // Actor 0: +5, remove the key, +2, +1. It reads 3.
  d1: crdt.Delta = c_inc(span(&a), u32(0), span(&av), u32(0), u32(5), span(&x1))
  d2: crdt.Delta = ok_delta(crdt.ormap_remove_delta(span(&a), d1.count, u32(3), span(&x2)))
  assert(d2.count == u32(0) && d2.dead == u32(1) && !d2.has_live && av[0] == u64(1))
  d3: crdt.Delta = c_inc(span(&a), d2.count, span(&av), u32(0), u32(2), span(&x3))
  assert(d3.count == u32(1) && d3.dead == u32(0) && d3.live.key == c_key(u64(2)) && d3.live.dot == crdt.dot_pack(u32(0), u64(2)))
  d4: crdt.Delta = c_inc(span(&a), d3.count, span(&av), u32(0), u32(1), span(&x4))
  assert(d4.count == u32(1) && d4.dead == u32(1) && c_value(view(&a)[u32(0):d4.count]) == u64(3))
  // B: +5 and +2, the removal still in flight. Two entries of actor 0.
  sb: crdt.DotSize = c_apply(span(&b), zero, span(&bv), span(&bc), d1, view(&x1))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d3, view(&x3))
  assert(sb.count == u32(2) && sb.cloud == u32(0) && bv[0] == u64(2))
  assert(c_at(view(&b)[u32(0):sb.count], u32(0), u64(2), u32(0), u64(2)) && c_at(view(&b)[u32(0):sb.count], u32(1), u64(5), u32(0), u64(1)))
  assert(crdt.dots_valid(view(&b)[u32(0):sb.count], view(&bv), view(&bc)[u32(0):sb.cloud]))
  assert(c_own(view(&b)[u32(0):sb.count], u32(0)) == u32(2) && c_value(view(&b)[u32(0):sb.count]) == u64(7))
  // Duplicates change nothing.
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d1, view(&x1))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d3, view(&x3))
  assert(sb.count == u32(2) && c_value(view(&b)[u32(0):sb.count]) == u64(7))
  // B adds 4 as actor 1: 11. Actor 0's next increment arrives: 12.
  e1: crdt.Delta = c_inc(span(&b), sb.count, span(&bv), u32(1), u32(4), span(&y1))
  sb = crdt.DotSize { count: e1.count, cloud: sb.cloud }
  assert(sb.count == u32(3) && e1.dead == u32(0) && c_value(view(&b)[u32(0):sb.count]) == u64(11))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d4, view(&x4))
  assert(sb.count == u32(3) && c_own(view(&b)[u32(0):sb.count], u32(0)) == u32(2) && c_value(view(&b)[u32(0):sb.count]) == u64(12))
  // The removal arrives: one entry of actor 0, and 3 + 4 = 7.
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d2, view(&x2))
  assert(sb.count == u32(2) && sb.cloud == u32(0) && c_own(view(&b)[u32(0):sb.count], u32(0)) == u32(1) && c_value(view(&b)[u32(0):sb.count]) == u64(7))
  // Actor 0 takes B's increment: the same entries, the same value.
  sa: crdt.DotSize = c_apply(span(&a), crdt.DotSize { count: d4.count, cloud: u32(0) }, span(&av), span(&ac), e1, view(&y1))
  assert(sa.count == u32(2) && sa.cloud == u32(0) && c_value(view(&a)[u32(0):sa.count]) == u64(7))
  assert(c_same(view(&a)[u32(0):sa.count], view(&b)[u32(0):sb.count]) && av[0] == bv[0] && av[1] == bv[1])
  // C: the +2 before the +5 (its dot waits in the cloud), then the +1, and
  // the removal's delta never: C reads 5 + 3 = 8 until a full-state merge
  // with actor 0, which drops the 5.
  sc: crdt.DotSize = c_apply(span(&c), zero, span(&cv), span(&cc), d3, view(&x3))
  assert(sc.count == u32(1) && sc.cloud == u32(1) && cv[0] == u64(0))
  sc = c_apply(span(&c), sc, span(&cv), span(&cc), d1, view(&x1))
  assert(sc.count == u32(2) && sc.cloud == u32(0) && cv[0] == u64(2) && c_own(view(&c)[u32(0):sc.count], u32(0)) == u32(2))
  sc = c_apply(span(&c), sc, span(&cv), span(&cc), d4, view(&x4))
  assert(sc.count == u32(2) && sc.cloud == u32(0) && c_value(view(&c)[u32(0):sc.count]) == u64(8))
  nm: u32 = c_join(span(&m), span(&mv), view(&c)[u32(0):sc.count], view(&cv), view(&a)[u32(0):sa.count], view(&av))
  assert(nm == u32(2) && c_value(view(&m)[u32(0):nm]) == u64(7) && c_same(view(&m)[u32(0):nm], view(&a)[u32(0):sa.count]))
  nm = c_join(span(&m), span(&mv), view(&a)[u32(0):sa.count], view(&av), view(&c)[u32(0):sc.count], view(&cv))
  nm == u32(2) && c_same(view(&m)[u32(0):nm], view(&a)[u32(0):sa.count]) && mv[0] == u64(3) && mv[1] == u64(1)
}

// (e) OUTSIDE THE CONTRACT: an actor that loses state and keeps its actor
// index (sections 8 and 15.2 require a new index). Actor 0 increments by 5,
// 1 and 1 (it reads 7, and so does B), is restored from the backup taken
// after the 5, and joins the delta of its own third increment, which lists
// the entry of 6 and not the entry of 5. The restored replica now holds two
// entries of its own actor, 5 and 7, in a state dots_valid accepts, and
// reads 12. This is the state of the Lean instance
// ormap_counter_event_two_own. An increment by 1 replaces the first entry
// in key order (the 5, by 6) and keeps the 7: 13, where the increments sum
// to 8. The replicas converge, on 13. No increment is lost; the 5 of the
// backup is counted twice, and stays counted twice under every later
// increment (14, 15) until the key is removed.
restart_then_own_delta: (): Bool {
  a: [4]crdt.Dotted
  av: [2]u64
  s: [4]crdt.Dotted
  sv: [2]u64
  sc: [2]u64
  b: [4]crdt.Dotted
  bv: [2]u64
  bc: [2]u64
  m: [4]crdt.Dotted
  mv: [2]u64
  x1: [1]crdt.Dotted
  x2: [1]crdt.Dotted
  x3: [1]crdt.Dotted
  x4: [1]crdt.Dotted
  x5: [1]crdt.Dotted
  d1: crdt.Delta = c_inc(span(&a), u32(0), span(&av), u32(0), u32(5), span(&x1))
  ns: u32 = c_put(span(&s), view(&a)[u32(0):d1.count])
  sv[0] = av[0]
  d2: crdt.Delta = c_inc(span(&a), d1.count, span(&av), u32(0), u32(1), span(&x2))
  d3: crdt.Delta = c_inc(span(&a), d2.count, span(&av), u32(0), u32(1), span(&x3))
  assert(d3.count == u32(1) && c_value(view(&a)[u32(0):d3.count]) == u64(7) && x3[0].key == c_key(u64(6)))
  sb: crdt.DotSize = c_apply(span(&b), crdt.DotSize { count: u32(0), cloud: u32(0) }, span(&bv), span(&bc), d1, view(&x1))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d2, view(&x2))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d3, view(&x3))
  assert(sb.count == u32(1) && c_value(view(&b)[u32(0):sb.count]) == u64(7))
  // A full-state merge with B would repair the restored replica (s, sv):
  // B has seen the dot of the 5 and does not hold it.
  nm: u32 = c_join(span(&m), span(&mv), view(&s)[u32(0):ns], view(&sv), view(&b)[u32(0):sb.count], view(&bv))
  assert(nm == u32(1) && mv[0] == u64(3) && c_value(view(&m)[u32(0):nm]) == u64(7))
  // Instead it joins the third increment's delta.
  ss: crdt.DotSize = c_apply(span(&s), crdt.DotSize { count: ns, cloud: u32(0) }, span(&sv), span(&sc), d3, view(&x3))
  assert(ss.count == u32(2) && ss.cloud == u32(0) && sv[0] == u64(3))
  assert(c_at(view(&s)[u32(0):ss.count], u32(0), u64(5), u32(0), u64(1)) && c_at(view(&s)[u32(0):ss.count], u32(1), u64(7), u32(0), u64(3)))
  assert(crdt.dots_valid(view(&s)[u32(0):ss.count], view(&sv), view(&sc)[u32(0):ss.cloud]))
  assert(c_own(view(&s)[u32(0):ss.count], u32(0)) == u32(2) && c_value(view(&s)[u32(0):ss.count]) == u64(12))
  // It increments by 1: the entries 6 and 7, value 13 (the model: 8).
  g: crdt.Delta = c_inc(span(&s), ss.count, span(&sv), u32(0), u32(1), span(&x4))
  assert(g.count == u32(2) && g.dead == u32(1) && x4[0].key == c_key(u64(5)) && sv[0] == u64(4))
  assert(c_at(view(&s)[u32(0):g.count], u32(0), u64(6), u32(0), u64(4)) && c_at(view(&s)[u32(0):g.count], u32(1), u64(7), u32(0), u64(3)))
  assert(c_value(view(&s)[u32(0):g.count]) == u64(13))
  // B joins that delta: the same two entries. The full-state join agrees.
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), g, view(&x4))
  assert(sb.count == u32(2) && sb.cloud == u32(0) && c_value(view(&b)[u32(0):sb.count]) == u64(13))
  assert(c_same(view(&b)[u32(0):sb.count], view(&s)[u32(0):g.count]) && bv[0] == sv[0])
  nm = c_join(span(&m), span(&mv), view(&b)[u32(0):sb.count], view(&bv), view(&s)[u32(0):g.count], view(&sv))
  assert(nm == u32(2) && c_value(view(&m)[u32(0):nm]) == u64(13))
  // Later increments each add their amount and leave two entries: 14, 15.
  h: crdt.Delta = c_inc(span(&s), g.count, span(&sv), u32(0), u32(1), span(&x5))
  assert(h.count == u32(2) && c_at(view(&s)[u32(0):h.count], u32(0), u64(7), u32(0), u64(3)) && c_at(view(&s)[u32(0):h.count], u32(1), u64(7), u32(0), u64(5)))
  assert(c_value(view(&s)[u32(0):h.count]) == u64(14))
  h = c_inc(span(&s), h.count, span(&sv), u32(0), u32(1), span(&x5))
  assert(h.count == u32(2) && c_at(view(&s)[u32(0):h.count], u32(0), u64(7), u32(0), u64(5)) && c_at(view(&s)[u32(0):h.count], u32(1), u64(8), u32(0), u64(6)))
  assert(c_value(view(&s)[u32(0):h.count]) == u64(15))
  // A key removal clears both; the next increment holds one entry again.
  n: u32 = ok_u32(crdt.ormap_remove(span(&s), h.count, u32(3)))
  assert(n == u32(0))
  n = ok_u32(crdt.ormap_counter_inc(span(&s), n, span(&sv), u32(0), u32(3), u32(1)))
  n == u32(1) && c_own(view(&s)[u32(0):n], u32(0)) == u32(1) && c_value(view(&s)[u32(0):n]) == u64(1)
}

// (e) OUTSIDE THE CONTRACT: the same state loss, and the restored replica
// increments before it hears from anyone. Actor 0 increments by 5 and 1 (B
// reads 6), is restored from the backup taken after the 5, and increments
// by 3: its new entry, 8, reuses the dot (0, 2), which at B names the entry
// 6. There are never two entries, and the increments (5 + 1 + 3 = 9) are
// lost instead: B ignores the delta (it has seen that dot) and stays at 6
// while actor 0 reads 8, with equal vectors; a full-state merge drops both
// entries, each side having seen the dot without holding the other's entry,
// and the counter reads 0.
restart_reuses_dot: (): Bool {
  a: [4]crdt.Dotted
  av: [2]u64
  s: [4]crdt.Dotted
  sv: [2]u64
  b: [4]crdt.Dotted
  bv: [2]u64
  bc: [2]u64
  m: [4]crdt.Dotted
  mv: [2]u64
  x1: [1]crdt.Dotted
  x2: [1]crdt.Dotted
  x3: [1]crdt.Dotted
  d1: crdt.Delta = c_inc(span(&a), u32(0), span(&av), u32(0), u32(5), span(&x1))
  ns: u32 = c_put(span(&s), view(&a)[u32(0):d1.count])
  sv[0] = av[0]
  d2: crdt.Delta = c_inc(span(&a), d1.count, span(&av), u32(0), u32(1), span(&x2))
  sb: crdt.DotSize = c_apply(span(&b), crdt.DotSize { count: u32(0), cloud: u32(0) }, span(&bv), span(&bc), d1, view(&x1))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), d2, view(&x2))
  assert(sb.count == u32(1) && c_at(view(&b)[u32(0):sb.count], u32(0), u64(6), u32(0), u64(2)))
  g: crdt.Delta = c_inc(span(&s), ns, span(&sv), u32(0), u32(3), span(&x3))
  assert(g.count == u32(1) && c_at(view(&s)[u32(0):g.count], u32(0), u64(8), u32(0), u64(2)) && c_value(view(&s)[u32(0):g.count]) == u64(8))
  sb = c_apply(span(&b), sb, span(&bv), span(&bc), g, view(&x3))
  assert(sb.count == u32(1) && sb.cloud == u32(0) && c_value(view(&b)[u32(0):sb.count]) == u64(6))
  assert(bv[0] == sv[0] && !c_same(view(&b)[u32(0):sb.count], view(&s)[u32(0):g.count]))
  nm: u32 = c_join(span(&m), span(&mv), view(&b)[u32(0):sb.count], view(&bv), view(&s)[u32(0):g.count], view(&sv))
  assert(nm == u32(0) && mv[0] == u64(2) && c_value(view(&m)[u32(0):nm]) == u64(0))
  nm = c_join(span(&m), span(&mv), view(&s)[u32(0):g.count], view(&sv), view(&b)[u32(0):sb.count], view(&bv))
  nm == u32(0)
}

// (d) The anti-entropy layer. INTENDED: actor 0 records +5, the key
// removal and +2; the interval that starts at the +2 is refused by a
// replica that has not applied the removal, and the whole interval leaves
// one entry and the value 2. OUTSIDE THE CONTRACT (section 15.2: a store
// restored from an older backup, with a 'seen' ahead of it): actor 0
// restored to the state after the +5, still believing it has applied two
// of B's changes, accepts B's third (its own +2, relayed) because every dot
// of it extends the vector by one. It then holds the entries 2 and 5 of its
// own actor and reads 7; an increment by 1 replaces the 2 by 3 and keeps
// the 5: 8, where it read 2 before the loss and the model says 3.
through_sync: (): Bool {
  a: [4]crdt.Dotted
  av: [2]u64
  alog: [8]crdt.SyncSlot
  s: [4]crdt.Dotted
  sv: [2]u64
  slog: [8]crdt.SyncSlot
  b: [4]crdt.Dotted
  bv: [2]u64
  blog: [8]crdt.SyncSlot
  scratch: [4]crdt.Dotted
  scratch_vv: [2]u64
  msg: [128]u8
  dead: [2]crdt.Dotted
  la: crdt.SyncLog = crdt.sync_open(u64(0))
  lb: crdt.SyncLog = crdt.sync_open(u64(0))
  d: crdt.Delta = c_inc(span(&a), u32(0), span(&av), u32(0), u32(5), span(&dead))
  la = ok_log(crdt.sync_record(span(&alog), la, d, view(&dead)))
  ns: u32 = c_put(span(&s), view(&a)[u32(0):d.count])
  sv[0] = av[0]
  d = ok_delta(crdt.ormap_remove_delta(span(&a), d.count, u32(3), span(&dead)))
  la = ok_log(crdt.sync_record(span(&alog), la, d, view(&dead)))
  d = c_inc(span(&a), d.count, span(&av), u32(0), u32(2), span(&dead))
  la = ok_log(crdt.sync_record(span(&alog), la, d, view(&dead)))
  na: u32 = d.count
  assert(la.next == u64(3) && la.slots == u32(3) && c_value(view(&a)[u32(0):na]) == u64(2))
  // The interval [2, 3) alone: refused, nothing changes.
  sent: crdt.SyncSent = ok_sent(crdt.sync_send(span(&msg), view(&alog)[u32(0):la.slots], la, u32(0), u64(2), crdt.SyncEcho { lo: u64(0), hi: u64(0) }, view(&a)[u32(0):na], view(&av)))
  assert(sent.bytes != u32(0) && !sent.full && sent.hi == u64(3))
  got: crdt.SyncReceipt = ok_receipt(crdt.sync_receive(span(&b), u32(0), span(&bv), span(&blog), lb, u32(0), u64(0), view(&msg)[u32(0):sent.bytes], span(&scratch), span(&scratch_vv)))
  assert(got.refused && got.count == u32(0) && got.seen == u64(0) && bv[0] == u64(0))
  // The interval [0, 3): one entry, the value 2, and B relays three changes.
  sent = ok_sent(crdt.sync_send(span(&msg), view(&alog)[u32(0):la.slots], la, u32(0), u64(0), crdt.SyncEcho { lo: u64(0), hi: u64(0) }, view(&a)[u32(0):na], view(&av)))
  assert(sent.bytes != u32(0) && !sent.full && sent.hi == u64(3))
  got = ok_receipt(crdt.sync_receive(span(&b), u32(0), span(&bv), span(&blog), lb, u32(0), u64(0), view(&msg)[u32(0):sent.bytes], span(&scratch), span(&scratch_vv)))
  lb = got.log
  nb: u32 = got.count
  assert(!got.refused && nb == u32(1) && got.seen == u64(3) && lb.next == u64(3) && lb.slots == u32(3))
  assert(c_own(view(&b)[u32(0):nb], u32(0)) == u32(1) && c_value(view(&b)[u32(0):nb]) == u64(2) && c_same(view(&a)[u32(0):na], view(&b)[u32(0):nb]))
  // The restored replica, with seen = 2 for B, takes B's interval [2, 3).
  ls: crdt.SyncLog = crdt.sync_open(la.next)
  sent = ok_sent(crdt.sync_send(span(&msg), view(&blog)[u32(0):lb.slots], lb, u32(0), u64(2), crdt.SyncEcho { lo: u64(0), hi: u64(0) }, view(&b)[u32(0):nb], view(&bv)))
  assert(sent.bytes != u32(0) && !sent.full && sent.hi == u64(3))
  got = ok_receipt(crdt.sync_receive(span(&s), ns, span(&sv), span(&slog), ls, u32(0), u64(2), view(&msg)[u32(0):sent.bytes], span(&scratch), span(&scratch_vv)))
  assert(!got.refused && got.count == u32(2) && got.seen == u64(3) && sv[0] == u64(2))
  assert(c_at(view(&s)[u32(0):got.count], u32(0), u64(2), u32(0), u64(2)) && c_at(view(&s)[u32(0):got.count], u32(1), u64(5), u32(0), u64(1)))
  assert(c_own(view(&s)[u32(0):got.count], u32(0)) == u32(2) && c_value(view(&s)[u32(0):got.count]) == u64(7))
  d = c_inc(span(&s), got.count, span(&sv), u32(0), u32(1), span(&dead))
  assert(d.count == u32(2) && d.dead == u32(1) && dead[0].key == c_key(u64(2)))
  assert(c_at(view(&s)[u32(0):d.count], u32(0), u64(3), u32(0), u64(3)) && c_at(view(&s)[u32(0):d.count], u32(1), u64(5), u32(0), u64(1)))
  c_value(view(&s)[u32(0):d.count]) == u64(8)
}

main: (): i32 {
  assert(own_in_order())
  assert(merge_only())
  assert(replace_out_of_order())
  assert(removal_in_flight())
  assert(restart_then_own_delta())
  assert(restart_reuses_dot())
  assert(through_sync())
  42
}
`

// TestE2EStdlibCrdtCounterOwnOnce: the counter-valued map with and without
// the one-entry-per-actor precondition of its increment, compiled and
// interpreted.
func TestE2EStdlibCrdtCounterOwnOnce(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/crdt_counter_own\noak 0.1.0\n",
		"main.oak": crdtCounterOwnProgram,
	})
	code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root))
	if abnormal || code != 42 {
		t.Fatalf("compiled crdt counter program: exit=(%d, abnormal=%v)", code, abnormal)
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
	integer, ok := result.(*object.Integer)
	if !ok {
		t.Fatalf("interpreter returned %s", result.Inspect())
	}
	if integer.Value != 42 {
		t.Fatalf("interpreted crdt counter program returned %d", integer.Value)
	}
}
