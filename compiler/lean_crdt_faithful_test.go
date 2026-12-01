package compiler

import (
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestLeanCrdtFaithful runs the committed Lean extraction of the crdt
// package (spec/lean/Oak/Stdlib/CrdtExtracted.lean) and the compiled Oak
// package on one generated corpus and compares their output line for line:
// version-vector merges and counters, the LWW order and the hybrid logical
// clock, the sorted-set merges with and without room, and the dot store's
// merge, delta mutators (add-wins and remove-wins sets, the map's counter
// increment and key removal) and in-place delta
// application on valid states with non-empty clouds, and the sequence's
// inserts, deletes, merge (with and without room), index rebuild, read and
// delta application, and the canonical encoding: every decoder on bytes
// that are and are not encodings, into storage of every fit, and every
// encoder on what was decoded. The theorems of Oak/Stdlib/Crdt*Laws.lean that are
// stated over the extraction are about the code this test shows the
// extraction to agree with; for the sorted merges and the dot store, whose
// laws are proved on hand models, it is the executable link between the
// extraction and the compiled package (the Go-model traces of
// e2e_stdlib_crdt_test.go link the package to the models). Like
// TestLeanStdlibFaithful it needs the Lean toolchain and is skipped without
// it.
func TestLeanCrdtFaithful(t *testing.T) {
	skipInShort(t)
	lake := findLake()
	if lake == "" {
		t.Skip("lake not found (PATH or ~/.elan/bin); the faithfulness check needs the Lean toolchain")
	}
	root, err := filepath.Abs(filepath.Join("..", "spec", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	oak, lean, lines := crdtFaithfulPrograms(rand.New(rand.NewSource(20261129)))
	if dump := os.Getenv("OAK_FAITHFUL_DUMP"); dump != "" {
		_ = os.MkdirAll(dump, 0o755)
		_ = os.WriteFile(filepath.Join(dump, "crdt_main.oak"), []byte(oak), 0o644)
		_ = os.WriteFile(filepath.Join(dump, "crdt_faithful.lean"), []byte(lean), 0o644)
	}
	stdout := crdtRun(t, "crdt_faithful", oak)

	build := exec.Command(lake, "build", "Oak.Stdlib.CrdtExtracted")
	build.Dir = root
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	driver := filepath.Join(t.TempDir(), "crdt_faithful.lean")
	if err := os.WriteFile(driver, []byte(lean), 0o644); err != nil {
		t.Fatal(err)
	}
	run := exec.Command(lake, "env", "lean", "--run", driver)
	run.Dir = root
	leanOut, err := run.CombinedOutput()
	if err != nil {
		t.Fatalf("lake env lean --run: %v\n%s", err, leanOut)
	}
	oakLines := strings.Split(strings.TrimRight(stdout, "\n"), "\n")
	leanLines := strings.Split(strings.TrimRight(string(leanOut), "\n"), "\n")
	if len(oakLines) != lines || len(leanLines) != lines {
		t.Fatalf("line counts: oak %d, lean %d, want %d\n--- lean\n%s", len(oakLines), len(leanLines), lines, tailLines(string(leanOut), 8))
	}
	for i := range oakLines {
		if oakLines[i] != leanLines[i] {
			t.Fatalf("line %d differs\n  oak:  %s\n  lean: %s", i+1, oakLines[i], leanLines[i])
		}
	}
}

const crdtFaithfulOak = `
words: (xs: []u64): () {
  i: u32 = 0
  while i < len(xs) {
    emit(xs[i])
    i = i + u32(1)
  }
}

dotted: (xs: []crdt.Dotted): () {
  i: u32 = 0
  while i < len(xs) {
    emit(xs[i].key)
    emit(xs[i].dot)
    i = i + u32(1)
  }
}

fill: (dst: [*]crdt.Dotted, pairs: []u64, n: u32): () {
  i: u32 = 0
  while i < n {
    dst[i] = crdt.Dotted { key: pairs[i * u32(2)], dot: pairs[i * u32(2) + u32(1)] }
    i = i + u32(1)
  }
}

run_vv: (a: [*]u64, b: []u64, actor: u32, amount: u64, delta: u64): () {
  merged: Result[u32, crdt.Error] = crdt.vv_merge(a, b)
  emit(code_u32(merged))
  emit(u64(value_u32(merged, u32(0))))
  i: u32 = 0
  while i < len(a) {
    emit(a[i])
    i = i + u32(1)
  }
  inc: Result[u64, crdt.Error] = crdt.gcounter_inc(a, actor, amount)
  emit(code_u64(inc))
  emit(value_u64(inc, u64(0)))
  applied: Result[Bool, crdt.Error] = crdt.gcounter_apply_delta(a, actor, delta)
  emit(code_bool(applied))
  emit(flag(value_bool(applied)))
  i = u32(0)
  while i < len(a) {
    emit(a[i])
    i = i + u32(1)
  }
  newline()
}

pn_bits: (r: Result[i64, crdt.Error]): u64 = r ? | .Ok(v) => u64_bits_i64(v) | .Err(e) => u64(7)

run_value: (state: []u64): () {
  emit(crdt.vv_sum(state))
  emit(pn_bits(crdt.pncounter_value(state)))
  newline()
}

run_lww: (a: crdt.Lww, b: crdt.Lww, state: u64, remote: u64, physical: u64): () {
  m: crdt.Lww = crdt.lww_merge(a, b)
  emit(flag(crdt.lww_less(a, b)))
  emit(m.ts)
  emit(m.actor)
  emit(m.value)
  now: Result[u64, crdt.Error] = crdt.hlc_now(state, physical)
  emit(code_u64(now))
  emit(value_u64(now, u64(0)))
  recv: Result[u64, crdt.Error] = crdt.hlc_recv(state, remote, physical)
  emit(code_u64(recv))
  emit(value_u64(recv, u64(0)))
  newline()
}

run_gset: (dst: [*]u64, a: []u64, na: u32, b: []u64, nb: u32, key: u64): () {
  merged: Result[u32, crdt.Error] = crdt.gset_merge(dst, a[u32(0):na], b[u32(0):nb])
  n: u32 = value_u32(merged, u32(0))
  emit(code_u32(merged))
  emit(u64(n))
  i: u32 = 0
  while i < len(dst) {
    emit(dst[i])
    i = i + u32(1)
  }
  added: Result[u32, crdt.Error] = crdt.gset_add(dst, n, key)
  emit(code_u32(added))
  emit(u64(value_u32(added, u32(0))))
  i = u32(0)
  while i < len(dst) {
    emit(dst[i])
    i = i + u32(1)
  }
  newline()
}

// Build a set through the package's own mutators: triples (key, ts, remove).
build_lwwset: (a: [*]crdt.LwwElem, at: []u64, n: u32): u32 {
  i: u32 = 0
  count: u32 = 0
  while i < n {
    count = value_u32(at[i * u32(3) + u32(2)] != u64(0) ? crdt.lwwset_remove(a, count, at[i * u32(3)], at[i * u32(3) + u32(1)]) | crdt.lwwset_add(a, count, at[i * u32(3)], at[i * u32(3) + u32(1)]), count)
    i = i + u32(1)
  }
  count
}

run_lwwset: (dst: [*]crdt.LwwElem, a: []crdt.LwwElem, ca: u32, b: []crdt.LwwElem, cb: u32, key: u64, ts: u64): () {
  merged: Result[u32, crdt.Error] = crdt.lwwset_merge(dst, a[u32(0):ca], b[u32(0):cb])
  n: u32 = value_u32(merged, u32(0))
  emit(code_u32(merged))
  emit(u64(n))
  touched: Result[u32, crdt.Error] = crdt.lwwset_add(dst, n, key, ts)
  emit(code_u32(touched))
  emit(u64(value_u32(touched, u32(0))))
  i: u32 = 0
  while i < len(dst) {
    emit(dst[i].key)
    emit(dst[i].add)
    emit(dst[i].rm)
    i = i + u32(1)
  }
  newline()
}

run_dots: (dst: [*]crdt.Dotted, dv: [*]u64, dc: [*]u64, a: []crdt.Dotted, na: u32, av: []u64, ac: []u64, nac: u32, b: []crdt.Dotted, nb: u32, bv: []u64, bc: []u64, nbc: u32): () {
  merged: Result[crdt.DotSize, crdt.Error] = crdt.dots_merge(dst, dv, dc, a[u32(0):na], av, ac[u32(0):nac], b[u32(0):nb], bv, bc[u32(0):nbc])
  size: crdt.DotSize = value_size(merged, crdt.DotSize { count: u32(0), cloud: u32(0) })
  emit(code_size(merged))
  emit(u64(size.count))
  emit(u64(size.cloud))
  i: u32 = 0
  while i < len(dst) {
    emit(dst[i].key)
    emit(dst[i].dot)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(dv) {
    emit(dv[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(dc) {
    emit(dc[i])
    i = i + u32(1)
  }
  newline()
}

run_delta: (e: [*]crdt.Dotted, ep: []u64, n: u32, vv: [*]u64, cloud: [*]u64, nc: u32, has_live: Bool, live: crdt.Dotted, dead: []crdt.Dotted, nd: u32, actor: u32, key: u64, scratch: [*]crdt.Dotted): () {
  fill(e, ep, n)
  applied: Result[crdt.DotSize, crdt.Error] = crdt.dots_apply_delta(e, crdt.DotSize { count: n, cloud: nc }, vv, cloud, has_live, live, dead[u32(0):nd])
  size: crdt.DotSize = value_size(applied, crdt.DotSize { count: n, cloud: nc })
  emit(code_size(applied))
  emit(u64(size.count))
  emit(u64(size.cloud))
  // Then a local add and a local remove with their deltas.
  none: crdt.Delta = crdt.Delta { count: size.count, live: crdt.Dotted { key: u64(0), dot: u64(0) }, has_live: false, dead: u32(0) }
  added: Result[crdt.Delta, crdt.Error] = crdt.awset_add_delta(e, size.count, vv, actor, key, scratch)
  d: crdt.Delta = value_delta(added, none)
  emit(code_delta(added))
  emit(u64(d.count))
  emit(d.live.key)
  emit(d.live.dot)
  emit(flag(d.has_live))
  emit(u64(d.dead))
  none.count = d.count
  removed: Result[crdt.Delta, crdt.Error] = crdt.awset_remove_delta(e, d.count, key + u64(1), scratch)
  r: crdt.Delta = value_delta(removed, none)
  emit(code_delta(removed))
  emit(u64(r.count))
  emit(u64(r.dead))
  // Then the remove-wins mutators on the same store: an add of element
  // key / 2 (keys 2 * elem and 2 * elem + 1 are among the live ones), a
  // and a remove of key * 2^62 (Invalid for keys 2 and 3).
  none.count = r.count
  rw_added: Result[crdt.Delta, crdt.Error] = crdt.rwset_add_delta(e, r.count, vv, actor, key >> u64(1), scratch)
  w: crdt.Delta = value_delta(rw_added, none)
  emit(code_delta(rw_added))
  emit(u64(w.count))
  emit(w.live.key)
  emit(w.live.dot)
  emit(u64(w.dead))
  none.count = w.count
  rw_removed: Result[crdt.Delta, crdt.Error] = crdt.rwset_remove_delta(e, w.count, vv, actor, key << u64(62), scratch)
  q: crdt.Delta = value_delta(rw_removed, none)
  emit(code_delta(rw_removed))
  emit(u64(q.count))
  emit(q.live.key)
  emit(u64(q.dead))
  // Then the map mutators on the same store, read as a map of counters:
  // every key below 2^32 is an entry of map key 0. An increment of map key
  // 0 by the actor, and a removal of map key 0 (Full when it holds more
  // entries than the scratch).
  none.count = q.count
  map_added: Result[crdt.Delta, crdt.Error] = crdt.ormap_counter_inc_delta(e, q.count, vv, actor, u32(0), u32_trunc_u64(key), scratch)
  m: crdt.Delta = value_delta(map_added, none)
  emit(code_delta(map_added))
  emit(u64(m.count))
  emit(m.live.key)
  emit(m.live.dot)
  emit(u64(m.dead))
  none.count = m.count
  map_removed: Result[crdt.Delta, crdt.Error] = crdt.ormap_remove_delta(e, m.count, u32(0), scratch)
  g: crdt.Delta = value_delta(map_removed, none)
  emit(code_delta(map_removed))
  emit(u64(g.count))
  emit(u64(g.dead))
  i: u32 = 0
  while i < len(e) {
    emit(e[i].key)
    emit(e[i].dot)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(vv) {
    emit(vv[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(cloud) {
    emit(cloud[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(scratch) {
    emit(scratch[i].key)
    emit(scratch[i].dot)
    i = i + u32(1)
  }
  newline()
}

// The sequence. A document is built through the package's own mutators
// from pairs (position, delete?), as one actor.
build_seq: (nodes: [*]crdt.SeqNode, vv: [*]u64, index: [*]u32, actor: u32, ops: []u64, n: u32): u32 {
  count: u32 = 0
  i: u32 = 0
  while i < n {
    position: u32 = u32_trunc_u64(ops[i * u32(2)])
    ops[i * u32(2) + u32(1)] != u64(0) ? {
      _ = crdt.seq_delete(nodes, count, index, position)
    } | {
      crdt.seq_insert(nodes, count, vv, index, actor, position, u64(actor) * u64(100) + u64(i)) ?
        | .Ok(node) => { count = count + u32(1) }
        | .Err(e) => { count = count }
    }
    i = i + u32(1)
  }
  count
}

emit_nodes: (nodes: []crdt.SeqNode): () {
  i: u32 = 0
  while i < len(nodes) {
    emit(nodes[i].id)
    emit(nodes[i].parent)
    emit(nodes[i].right)
    emit(nodes[i].value)
    emit(nodes[i].flags)
    i = i + u32(1)
  }
}

run_seq_merge: (dst: [*]crdt.SeqNode, dv: [*]u64, dx: [*]u32, a: []crdt.SeqNode, ca: u32, av: []u64, b: []crdt.SeqNode, cb: u32, bv: []u64): u32 {
  merged: Result[u32, crdt.Error] = crdt.seq_merge(dst, dv, dx, a[u32(0):ca], av, b[u32(0):cb], bv)
  emit(code_u32(merged))
  emit(u64(value_u32(merged, u32(0))))
  emit(u64(dx[0]))
  i: u32 = 0
  while i < len(dst) {
    emit(dst[i].id)
    emit(dst[i].parent)
    emit(dst[i].right)
    emit(dst[i].value)
    emit(dst[i].flags)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(dv) {
    emit(dv[i])
    i = i + u32(1)
  }
  value_u32(merged, u32(0))
}

run_seq_index: (nodes: []crdt.SeqNode, n: u32, index: [*]u32, scratch: [*]u32): () {
  indexed: Result[u32, crdt.Error] = crdt.seq_index(nodes[u32(0):n], index, scratch)
  emit(code_u32(indexed))
  emit(u64(value_u32(indexed, u32(0))))
}

run_seq_show: (nodes: []crdt.SeqNode, n: u32, vv: []u64, index: []u32, out: [*]u64): () {
  emit(flag(crdt.seq_valid(nodes[u32(0):n], vv)))
  shown: Result[u32, crdt.Error] = crdt.seq_len(nodes[u32(0):n], index)
  emit(code_u32(shown))
  emit(u64(value_u32(shown, u32(0))))
  read: Result[u32, crdt.Error] = crdt.seq_read(nodes[u32(0):n], index, out)
  emit(code_u32(read))
  emit(u64(value_u32(read, u32(0))))
  i: u32 = 0
  while i < len(out) {
    emit(out[i])
    i = i + u32(1)
  }
  emit_nodes(nodes[u32(0):n])
  i = u32(0)
  while i < len(vv) {
    emit(vv[i])
    i = i + u32(1)
  }
}

// The nodes of b, in array order, applied to a state as deltas.
run_seq_apply: (nodes: [*]crdt.SeqNode, count: u32, vv: [*]u64, index: [*]u32, b: []crdt.SeqNode, cb: u32): u32 {
  c: u32 = count
  i: u32 = 0
  while i < cb {
    applied: Result[u32, crdt.Error] = crdt.seq_apply_insert(nodes, c, vv, index, b[i])
    emit(code_u32(applied))
    emit(u64(value_u32(applied, u32(0))))
    c = value_u32(applied, c)
    i = i + u32(1)
  }
  c
}

// The canonical encoding. A decode prints its result and the whole of its
// destination; an encode prints the size function's result, its own, and
// the whole of its 64-byte buffer.
bytes_out: (xs: []u8): () {
  i: u32 = 0
  while i < len(xs) {
    emit(u64(u32(xs[i])))
    i = i + u32(1)
  }
}

run_dec_words: (kind: u32, dst: [*]u64, src: []u8): () {
  decoded: Result[u32, crdt.Error] = kind == u32(1) ? crdt.gcounter_decode(dst, src) | (kind == u32(2) ? crdt.pncounter_decode(dst, src) | crdt.bcounter_decode(dst, src))
  emit(code_u32(decoded))
  emit(u64(value_u32(decoded, u32(0))))
  i: u32 = 0
  while i < len(dst) {
    emit(dst[i])
    i = i + u32(1)
  }
}

run_enc_words: (kind: u32, state: []u64): () {
  out: [64]u8
  kind == u32(1) ? {
    emit(u64(0))
    emit(crdt.gcounter_encoded_size(state))
  } | {
    sized: Result[u64, crdt.Error] = kind == u32(2) ? crdt.pncounter_encoded_size(state) | crdt.bcounter_encoded_size(state)
    emit(code_u64(sized))
    emit(value_u64(sized, u64(0)))
  }
  encoded: Result[u32, crdt.Error] = kind == u32(1) ? crdt.gcounter_encode(span(&out), state) | (kind == u32(2) ? crdt.pncounter_encode(span(&out), state) | crdt.bcounter_encode(span(&out), state))
  emit(code_u32(encoded))
  emit(u64(value_u32(encoded, u32(0))))
  bytes_out(view(&out))
}

run_registers: (src: []u8): () {
  crdt.lww_decode(src) ?
    | .Ok(v) => {
      emit(u64(0))
      emit(v.ts)
      emit(v.actor)
      emit(v.value)
    }
    | .Err(e) => {
      emit(err_code(e))
      emit(u64(0))
      emit(u64(0))
      emit(u64(0))
    }
  one: Result[u64, crdt.Error] = crdt.reg_decode(src)
  emit(code_u64(one))
  emit(value_u64(one, u64(0)))
}

run_dec_gset: (dst: [*]u64, src: []u8): u32 {
  decoded: Result[u32, crdt.Error] = crdt.gset_decode(dst, src)
  emit(code_u32(decoded))
  emit(u64(value_u32(decoded, u32(0))))
  i: u32 = 0
  while i < len(dst) {
    emit(dst[i])
    i = i + u32(1)
  }
  value_u32(decoded, u32(0))
}

run_enc_gset: (items: []u64): () {
  out: [64]u8
  sized: Result[u64, crdt.Error] = crdt.gset_encoded_size(items)
  emit(code_u64(sized))
  emit(value_u64(sized, u64(0)))
  encoded: Result[u32, crdt.Error] = crdt.gset_encode(span(&out), items)
  emit(code_u32(encoded))
  emit(u64(value_u32(encoded, u32(0))))
  bytes_out(view(&out))
}

run_dec_dots: (entries: [*]crdt.Dotted, vv: [*]u64, cloud: [*]u64, src: []u8): crdt.DotSize {
  decoded: Result[crdt.DotSize, crdt.Error] = crdt.dots_decode(entries, vv, cloud, src)
  size: crdt.DotSize = value_size(decoded, crdt.DotSize { count: u32(0), cloud: u32(0) })
  emit(code_size(decoded))
  emit(u64(size.count))
  emit(u64(size.cloud))
  i: u32 = 0
  while i < len(entries) {
    emit(entries[i].key)
    emit(entries[i].dot)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(vv) {
    emit(vv[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(cloud) {
    emit(cloud[i])
    i = i + u32(1)
  }
  size
}

run_enc_dots: (entries: []crdt.Dotted, vv: []u64, cloud: []u64): () {
  out: [64]u8
  sized: Result[u64, crdt.Error] = crdt.dots_encoded_size(entries, vv, cloud)
  emit(code_u64(sized))
  emit(value_u64(sized, u64(0)))
  encoded: Result[u32, crdt.Error] = crdt.dots_encode(span(&out), entries, vv, cloud)
  emit(code_u32(encoded))
  emit(u64(value_u32(encoded, u32(0))))
  bytes_out(view(&out))
}

run_dec_seq: (nodes: [*]crdt.SeqNode, vv: [*]u64, src: []u8): u32 {
  decoded: Result[u32, crdt.Error] = crdt.seq_decode(nodes, vv, src)
  emit(code_u32(decoded))
  emit(u64(value_u32(decoded, u32(0))))
  i: u32 = 0
  while i < len(nodes) {
    emit(nodes[i].id)
    emit(nodes[i].parent)
    emit(nodes[i].right)
    emit(nodes[i].value)
    emit(nodes[i].flags)
    i = i + u32(1)
  }
  i = u32(0)
  while i < len(vv) {
    emit(vv[i])
    i = i + u32(1)
  }
  value_u32(decoded, u32(0))
}

run_enc_seq: (nodes: []crdt.SeqNode, vv: []u64): () {
  out: [64]u8
  sized: Result[u64, crdt.Error] = crdt.seq_encoded_size(nodes, vv)
  emit(code_u64(sized))
  emit(value_u64(sized, u64(0)))
  encoded: Result[u32, crdt.Error] = crdt.seq_encode(span(&out), nodes, vv)
  emit(code_u32(encoded))
  emit(u64(value_u32(encoded, u32(0))))
  bytes_out(view(&out))
}
`

const crdtFaithfulLean = `import Oak.Stdlib.CrdtExtracted
open Oak.Stdlib.Crdt

set_option maxRecDepth 65536

def fuel : Nat := 100000

def hx (v : UInt64) : String :=
  let digits := String.ofList (Nat.toDigits 16 v.toNat)
  "".pushn '0' (16 - digits.length) ++ digits ++ " "

def hxs (xs : Array UInt64) : String := String.join (xs.toList.map hx)
def ds (xs : Array Dotted) : String := String.join (xs.toList.map (fun e => hx e.key ++ hx e.dot))
def ls (xs : Array LwwElem) : String := String.join (xs.toList.map (fun e => hx e.key ++ hx e.add ++ hx e.rm))
def hb (b : Bool) : String := hx (if b then 1 else 0)
def h32 (v : UInt32) : String := hx v.toUInt64

def ec : Error → UInt64
  | .ShapeMismatch => 1 | .ActorOutOfRange => 2 | .Overflow => 3 | .Full => 4 | .Invalid => 5 | .Insufficient => 6

def r32 : Result_u32_Error → String
  | .Ok v => hx 0 ++ h32 v
  | .Err e => hx (ec e) ++ hx 0
def v32 (fallback : UInt32) : Result_u32_Error → UInt32
  | .Ok v => v
  | .Err _ => fallback
def r64 : Result_u64_Error → String
  | .Ok v => hx 0 ++ hx v
  | .Err e => hx (ec e) ++ hx 0
def rbool : Result_Bool_Error → String
  | .Ok v => hx 0 ++ hb v
  | .Err e => hx (ec e) ++ hx 0
def rsize (fallback : DotSize) : Result_DotSize_Error → String × DotSize
  | .Ok v => (hx 0 ++ h32 v.count ++ h32 v.cloud, v)
  | .Err e => (hx (ec e) ++ h32 fallback.count ++ h32 fallback.cloud, fallback)
def vdelta (fallback : Delta) : Result_Delta_Error → UInt64 × Delta
  | .Ok v => (0, v)
  | .Err e => (ec e, fallback)
def pnBits : Result_i64_Error → UInt64
  | .Ok v => v.toUInt64
  | .Err _ => 7

def zeros (n : Nat) : Array UInt64 := Array.replicate n 0
def blank (n : Nat) : Array Dotted := Array.replicate n { key := 0, dot := 0 }
def pad (xs : Array Dotted) (n : Nat) : Array Dotted := xs ++ blank (n - xs.size)
def padw (xs : Array UInt64) (n : Nat) : Array UInt64 := xs ++ zeros (n - xs.size)

def caseVV (a b : Array UInt64) (actor : UInt32) (amount delta : UInt64) : String := Id.run do
  let some (merged, a1) := vv_merge a b fuel | return "none"
  let some (inc, a2) := gcounter_inc a1 actor amount fuel | return "none"
  let some (applied, a3) := gcounter_apply_delta a2 actor delta fuel | return "none"
  return r32 merged ++ hxs a1 ++ r64 inc ++ rbool applied ++ hxs a3

def caseValue (state : Array UInt64) : String := Id.run do
  let some total := vv_sum state fuel | return "none"
  let some value := pncounter_value state fuel | return "none"
  return hx total ++ hx (pnBits value)

def caseLww (a b : Lww) (state remote physical : UInt64) : String := Id.run do
  let some less := lww_less a b fuel | return "none"
  let some m := lww_merge a b fuel | return "none"
  let some now := hlc_now state physical fuel | return "none"
  let some recv := hlc_recv state remote physical fuel | return "none"
  return hb less ++ hx m.ts ++ hx m.actor ++ hx m.value ++ r64 now ++ r64 recv

def caseGset (cap : Nat) (a b : Array UInt64) (key : UInt64) : String := Id.run do
  let some (merged, dst) := gset_merge (zeros cap) a b fuel | return "none"
  let n := v32 0 merged
  let some (added, dst2) := gset_add dst n key fuel | return "none"
  return r32 merged ++ hxs dst ++ r32 added ++ hxs dst2

def lwwBuild (cap : Nat) (ops : Array (UInt64 × UInt64 × Bool)) : Option (Array LwwElem × UInt32) := do
  let mut items : Array LwwElem := Array.replicate cap { key := 0, add := 0, rm := 0 }
  let mut count : UInt32 := 0
  for (key, ts, remove) in ops do
    let (r, next) ← if remove then lwwset_remove items count key ts fuel else lwwset_add items count key ts fuel
    items := next
    count := v32 count r
  pure (items, count)

def caseLwwset (cap acap bcap : Nat) (a b : Array (UInt64 × UInt64 × Bool)) (key ts : UInt64) : String := Id.run do
  let some (ea, ca) := lwwBuild acap a | return "none"
  let some (eb, cb) := lwwBuild bcap b | return "none"
  let dst : Array LwwElem := Array.replicate cap { key := 0, add := 0, rm := 0 }
  let some (merged, out) := lwwset_merge dst (ea.extract 0 ca.toNat) (eb.extract 0 cb.toNat) fuel | return "none"
  let n := v32 0 merged
  let some (touched, out2) := lwwset_add out n key ts fuel | return "none"
  return r32 merged ++ r32 touched ++ ls out2

def caseDots (cap ccap : Nat) (a : Array Dotted) (av ac : Array UInt64) (b : Array Dotted) (bv bc : Array UInt64) : String := Id.run do
  let some (merged, dst, dv, dc) := dots_merge (blank cap) (zeros av.size) (zeros ccap) a av ac b bv bc fuel | return "none"
  let (text, _) := rsize { count := 0, cloud := 0 } merged
  return text ++ ds dst ++ hxs dv ++ hxs dc

def caseDelta (cap ccap : Nat) (e : Array Dotted) (vv cloud : Array UInt64) (hasLive : Bool) (live : Dotted)
    (dead : Array Dotted) (actor : UInt32) (key : UInt64) (scratchCap : Nat) : String := Id.run do
  let before : DotSize := { count := e.size.toUInt32, cloud := cloud.size.toUInt32 }
  let some (applied, e1, vv1, c1) := dots_apply_delta (pad e cap) before vv (padw cloud ccap) hasLive live dead fuel | return "none"
  let (text, size) := rsize before applied
  let none1 : Delta := { count := size.count, live := { key := 0, dot := 0 }, has_live := false, dead := 0 }
  let some (added, e2, vv2, s2) := awset_add_delta e1 size.count vv1 actor key (blank scratchCap) fuel | return "none"
  let (acode, d) := vdelta none1 added
  let none2 : Delta := { none1 with count := d.count }
  let some (removed, e3, s3) := awset_remove_delta e2 d.count (key + 1) s2 fuel | return "none"
  let (rcode, r) := vdelta none2 removed
  let some (rwAdded, e4, vv3, s4) := rwset_add_delta e3 r.count vv2 actor (key >>> 1) s3 fuel | return "none"
  let (wcode, w) := vdelta { none1 with count := r.count } rwAdded
  let some (rwRemoved, e5, vv4, s5) := rwset_remove_delta e4 w.count vv3 actor (key <<< 62) s4 fuel | return "none"
  let (qcode, q) := vdelta { none1 with count := w.count } rwRemoved
  let some (mapAdded, e6, vv5, s6) := ormap_counter_inc_delta e5 q.count vv4 actor 0 key.toUInt32 s5 fuel | return "none"
  let (mcode, m) := vdelta { none1 with count := q.count } mapAdded
  let some (mapRemoved, e7, s7) := ormap_remove_delta e6 m.count 0 s6 fuel | return "none"
  let (gcode, g) := vdelta { none1 with count := m.count } mapRemoved
  return text ++ hx acode ++ h32 d.count ++ hx d.live.key ++ hx d.live.dot ++ hb d.has_live ++ h32 d.dead ++
    hx rcode ++ h32 r.count ++ h32 r.dead ++
    hx wcode ++ h32 w.count ++ hx w.live.key ++ hx w.live.dot ++ h32 w.dead ++
    hx qcode ++ h32 q.count ++ hx q.live.key ++ h32 q.dead ++
    hx mcode ++ h32 m.count ++ hx m.live.key ++ hx m.live.dot ++ h32 m.dead ++
    hx gcode ++ h32 g.count ++ h32 g.dead ++ ds e7 ++ hxs vv5 ++ hxs c1 ++ ds s7

def blankNode : SeqNode := { id_ := 0, parent := 0, right := 0, value := 0, flags := 0 }
def ns (xs : Array SeqNode) : String :=
  String.join (xs.toList.map (fun n => hx n.id_ ++ hx n.parent ++ hx n.right ++ hx n.value ++ hx n.flags))
def zeros32 (n : Nat) : Array UInt32 := Array.replicate n 0

def seqBuild (actor : UInt32) (ops : Array (UInt32 × Bool)) :
    Option (Array SeqNode × Array UInt64 × Array UInt32 × UInt32) := do
  let mut nodes := Array.replicate 16 blankNode
  let mut vv := zeros 2
  let mut index := zeros32 66
  let mut count : UInt32 := 0
  let mut i : UInt64 := 0
  for (position, remove) in ops do
    if remove then
      let (_, n2, x2) ← seq_delete nodes count index position fuel
      nodes := n2
      index := x2
    else
      let (r, n2, v2, x2) ← seq_insert nodes count vv index actor position (actor.toUInt64 * 100 + i) fuel
      nodes := n2
      vv := v2
      index := x2
      match r with
      | .Ok _ => count := count + 1
      | .Err _ => pure ()
    i := i + 1
  pure (nodes, vv, index, count)

def seqShow (nodes : Array SeqNode) (n : UInt32) (vv : Array UInt64) (index : Array UInt32) (cap : Nat) :
    Option String := do
  let live := nodes.extract 0 n.toNat
  let valid ← seq_valid live vv fuel
  let shown ← seq_len live index fuel
  let (read, out) ← seq_read live index (zeros cap) fuel
  pure (hb valid ++ r32 shown ++ r32 read ++ hxs out ++ ns live ++ hxs vv)

def caseSeq (cap : Nat) (a b : Array (UInt32 × Bool)) : String := Id.run do
  let some (na, va, xa, ca) := seqBuild 0 a | return "none"
  let some (nb, vb, _, cb) := seqBuild 1 b | return "none"
  let some (merged, dst, dv, mx) :=
    seq_merge (Array.replicate cap blankNode) (zeros 2) (zeros32 (4 * cap + 2)) (na.extract 0 ca.toNat) va (nb.extract 0 cb.toNat) vb fuel
    | return "none"
  let n := v32 0 merged
  let some (indexed, dx, _) :=
    seq_index (dst.extract 0 n.toNat) mx (zeros32 (6 * cap + 2)) fuel | return "none"
  let some shown := seqShow dst n dv dx cap | return "none"
  let mut nodes := na
  let mut vv := va
  let mut index := xa
  let mut count := ca
  let mut text := ""
  for node in nb.extract 0 cb.toNat do
    let some (r, n2, v2, x2) := seq_apply_insert nodes count vv index node fuel | return "none"
    nodes := n2
    vv := v2
    index := x2
    text := text ++ r32 r
    count := v32 count r
  let some shown2 := seqShow nodes count vv index 16 | return "none"
  return r32 merged ++ hx (mx.getD 0 0).toUInt64 ++ ns dst ++ hxs dv ++ r32 indexed ++ shown ++ text ++ shown2

def bytes (n : Nat) : Array UInt8 := Array.replicate n 0
def hbs (xs : Array UInt8) : String := String.join (xs.toList.map (fun b => hx b.toUInt64))

def caseCodecWords (kind n : Nat) (src : Array UInt8) : String := Id.run do
  let some (decoded, dst) :=
    (if kind == 1 then gcounter_decode (zeros n) src fuel
     else if kind == 2 then pncounter_decode (zeros n) src fuel
     else bcounter_decode (zeros n) src fuel) | return "none"
  let some sized :=
    (if kind == 1 then (gcounter_encoded_size dst fuel).map (fun size => hx 0 ++ hx size)
     else if kind == 2 then (pncounter_encoded_size dst fuel).map r64
     else (bcounter_encoded_size dst fuel).map r64) | return "none"
  let some (encoded, out) :=
    (if kind == 1 then gcounter_encode (bytes 64) dst fuel
     else if kind == 2 then pncounter_encode (bytes 64) dst fuel
     else bcounter_encode (bytes 64) dst fuel) | return "none"
  return r32 decoded ++ hxs dst ++ sized ++ r32 encoded ++ hbs out

def caseCodecReg (src : Array UInt8) : String := Id.run do
  let some three := lww_decode src fuel | return "none"
  let some one := reg_decode src fuel | return "none"
  let text := match three with
    | .Ok v => hx 0 ++ hx v.ts ++ hx v.actor ++ hx v.value
    | .Err e => hx (ec e) ++ hx 0 ++ hx 0 ++ hx 0
  return text ++ r64 one

def caseEncodeGset (items : Array UInt64) : String := Id.run do
  let some sized := gset_encoded_size items fuel | return "none"
  let some (encoded, out) := gset_encode (bytes 64) items fuel | return "none"
  return r64 sized ++ r32 encoded ++ hbs out

def caseCodecGset (cap : Nat) (src : Array UInt8) : String := Id.run do
  let some (decoded, dst) := gset_decode (zeros cap) src fuel | return "none"
  return r32 decoded ++ hxs dst ++ caseEncodeGset (dst.extract 0 (v32 0 decoded).toNat)

def caseCodecDots (cap n ccap : Nat) (src : Array UInt8) : String := Id.run do
  let some (decoded, entries, vv, cloud) := dots_decode (blank cap) (zeros n) (zeros ccap) src fuel | return "none"
  let (text, size) := rsize { count := 0, cloud := 0 } decoded
  let live := entries.extract 0 size.count.toNat
  let liveCloud := cloud.extract 0 size.cloud.toNat
  let some sized := dots_encoded_size live vv liveCloud fuel | return "none"
  let some (encoded, out) := dots_encode (bytes 64) live vv liveCloud fuel | return "none"
  return text ++ ds entries ++ hxs vv ++ hxs cloud ++ r64 sized ++ r32 encoded ++ hbs out

def caseCodecSeq (cap n : Nat) (src : Array UInt8) : String := Id.run do
  let some (decoded, nodes, vv) := seq_decode (Array.replicate cap blankNode) (zeros n) src fuel | return "none"
  let live := nodes.extract 0 (v32 0 decoded).toNat
  let some sized := seq_encoded_size live vv fuel | return "none"
  let some (encoded, out) := seq_encode (bytes 64) live vv fuel | return "none"
  return r32 decoded ++ ns nodes ++ hxs vv ++ r64 sized ++ r32 encoded ++ hbs out

def mergeCases : IO Unit := do
`

func crdtFaithfulPrograms(random *rand.Rand) (oak, lean string, lines int) {
	var o, l, calls strings.Builder
	o.WriteString(crdtDriverPrelude)
	o.WriteString(crdtFaithfulOak)
	l.WriteString(crdtFaithfulLean)
	oakWords := func(xs []uint64) string {
		// Oak arrays have at least one element; the live length travels
		// separately.
		if len(xs) == 0 {
			return "[1]u64{ 0 }"
		}
		parts := make([]string, len(xs))
		for i, x := range xs {
			parts[i] = fmt.Sprint(x)
		}
		return fmt.Sprintf("[%d]u64{ %s }", len(xs), strings.Join(parts, ", "))
	}
	leanWords := func(xs []uint64) string {
		parts := make([]string, len(xs))
		for i, x := range xs {
			parts[i] = fmt.Sprint(x)
		}
		return "(#[" + strings.Join(parts, ", ") + "] : Array UInt64)"
	}
	pairs := func(entries []crdtEntry) []uint64 {
		var flat []uint64
		for _, e := range entries {
			flat = append(flat, e.key, e.dot)
		}
		return flat
	}
	leanDotted := func(entries []crdtEntry) string {
		parts := make([]string, len(entries))
		for i, e := range entries {
			parts[i] = fmt.Sprintf("{ key := %d, dot := %d }", e.key, e.dot)
		}
		return "(#[" + strings.Join(parts, ", ") + "] : Array Dotted)"
	}
	begin := func() {
		fmt.Fprintf(&o, "case_%d: (): () {\n", lines)
		fmt.Fprintf(&calls, "  case_%d()\n", lines)
	}
	end := func() {
		o.WriteString("}\n")
		lines++
	}
	vector := func(n int) []uint64 {
		xs := make([]uint64, n)
		for i := range xs {
			switch random.Intn(6) {
			case 0:
				xs[i] = ^uint64(0) - uint64(random.Intn(3))
			case 1:
				xs[i] = 1 << 63
			default:
				xs[i] = uint64(random.Intn(50))
			}
		}
		return xs
	}
	// Version vectors and counters.
	for i := 0; i < 40; i++ {
		n := 1 + random.Intn(6)
		m := n
		if random.Intn(5) == 0 {
			m = 1 + random.Intn(6)
		}
		a, b := vector(n), vector(m)
		actor, amount, delta := uint64(random.Intn(n+1)), vector(1)[0], vector(1)[0]
		begin()
		fmt.Fprintf(&o, "  a: [%d]u64 = %s\n  b: [%d]u64 = %s\n  run_vv(span(&a), view(&b), u32(%d), u64(%d), u64(%d))\n", n, oakWords(a), m, oakWords(b), actor, amount, delta)
		end()
		fmt.Fprintf(&l, "  IO.println (caseVV %s %s %d %d %d)\n", leanWords(a), leanWords(b), actor, amount, delta)
		begin()
		fmt.Fprintf(&o, "  a: [%d]u64 = %s\n  run_value(view(&a))\n", n, oakWords(a))
		end()
		fmt.Fprintf(&l, "  IO.println (caseValue %s)\n", leanWords(a))
	}
	// LWW order, with ties, and clocks at their limits.
	for i := 0; i < 40; i++ {
		f := func() uint64 { return uint64(random.Intn(3)) }
		a, b := [3]uint64{f(), f(), f()}, [3]uint64{f(), f(), f()}
		state, remote := uint64(random.Intn(4))<<16|uint64(random.Intn(3))*32767, uint64(random.Intn(4))<<16|uint64(random.Intn(3))*32767
		physical := uint64(random.Intn(5))
		switch random.Intn(8) {
		case 0:
			state = ^uint64(0)
		case 1:
			remote = ^uint64(0) - 1
		case 2:
			physical = 1 << 48
		}
		begin()
		fmt.Fprintf(&o, "  run_lww(crdt.Lww { ts: u64(%d), actor: u64(%d), value: u64(%d) }, crdt.Lww { ts: u64(%d), actor: u64(%d), value: u64(%d) }, u64(%d), u64(%d), u64(%d))\n", a[0], a[1], a[2], b[0], b[1], b[2], state, remote, physical)
		end()
		fmt.Fprintf(&l, "  IO.println (caseLww { ts := %d, actor := %d, value := %d } { ts := %d, actor := %d, value := %d } %d %d %d)\n", a[0], a[1], a[2], b[0], b[1], b[2], state, remote, physical)
	}
	// Sorted sets: merges that fit, that need the counting pass, and that
	// do not fit.
	sortedSet := func(n int) []uint64 {
		set := map[uint64]bool{}
		for len(set) < n {
			set[uint64(1+random.Intn(12))] = true
		}
		return crdtSortedKeys(set)
	}
	for i := 0; i < 40; i++ {
		a, b := sortedSet(random.Intn(7)), sortedSet(random.Intn(7))
		capacity := 1 + random.Intn(14)
		key := uint64(1 + random.Intn(13))
		begin()
		fmt.Fprintf(&o, "  dst: [%d]u64\n  a: [%d]u64 = %s\n  b: [%d]u64 = %s\n  run_gset(span(&dst), view(&a), u32(%d), view(&b), u32(%d), u64(%d))\n", capacity, max(len(a), 1), oakWords(a), max(len(b), 1), oakWords(b), len(a), len(b), key)
		end()
		fmt.Fprintf(&l, "  IO.println (caseGset %d %s %s %d)\n", capacity, leanWords(a), leanWords(b), key)
	}
	for i := 0; i < 30; i++ {
		ops := func() ([]uint64, string) {
			n := random.Intn(7)
			var flat []uint64
			var leanOps []string
			for j := 0; j < n; j++ {
				key, ts, remove := uint64(1+random.Intn(8)), uint64(random.Intn(5)), random.Intn(3) == 0
				flag := uint64(0)
				if remove {
					flag = 1
				}
				flat = append(flat, key, ts, flag)
				leanOps = append(leanOps, fmt.Sprintf("(%d, %d, %v)", key, ts, remove))
			}
			return flat, "(#[" + strings.Join(leanOps, ", ") + "] : Array (UInt64 × UInt64 × Bool))"
		}
		a, leanA := ops()
		b, leanB := ops()
		capacity := 1 + random.Intn(12)
		key, ts := uint64(1+random.Intn(9)), uint64(random.Intn(6))
		begin()
		fmt.Fprintf(&o, "  dst: [%d]crdt.LwwElem\n  a: [8]crdt.LwwElem\n  b: [8]crdt.LwwElem\n  at: [%d]u64 = %s\n  bt: [%d]u64 = %s\n  ca: u32 = build_lwwset(span(&a), view(&at), u32(%d))\n  cb: u32 = build_lwwset(span(&b), view(&bt), u32(%d))\n  run_lwwset(span(&dst), view(&a), ca, view(&b), cb, u64(%d), u64(%d))\n", capacity, max(len(a), 1), oakWords(a), max(len(b), 1), oakWords(b), len(a)/3, len(b)/3, key, ts)
		end()
		fmt.Fprintf(&l, "  IO.println (caseLwwset %d 8 8 %s %s %d %d)\n", capacity, leanA, leanB, key, ts)
	}
	// The sequence: two documents built concurrently by two actors (some
	// positions past the end, so Invalid is exercised), merged into a
	// destination with and without room, indexed and read; then the second
	// document's nodes applied to the first as deltas, which must read the
	// same.
	for i := 0; i < 30; i++ {
		ops := func() ([]uint64, string, int) {
			n := random.Intn(7)
			shown := 0
			var flat []uint64
			var leanOps []string
			for j := 0; j < n; j++ {
				remove := random.Intn(4) == 0
				var position int
				flag := uint64(0)
				if remove {
					flag = 1
					position = random.Intn(shown + 1)
					if position < shown {
						shown--
					}
				} else {
					position = random.Intn(shown + 2)
					if position <= shown {
						shown++
					}
				}
				flat = append(flat, uint64(position), flag)
				leanOps = append(leanOps, fmt.Sprintf("(%d, %v)", position, remove))
			}
			return flat, "(#[" + strings.Join(leanOps, ", ") + "] : Array (UInt32 × Bool))", n
		}
		a, leanA, na := ops()
		b, leanB, nb := ops()
		capacity := 1 + random.Intn(12)
		begin()
		fmt.Fprintf(&o, "  dst: [%d]crdt.SeqNode\n  dv: [2]u64\n  dx: [%d]u32\n  sc: [%d]u32\n  out: [%d]u64\n", capacity, 4*capacity+2, 6*capacity+2, capacity)
		fmt.Fprintf(&o, "  a: [16]crdt.SeqNode\n  av: [2]u64\n  ax: [66]u32\n  b: [16]crdt.SeqNode\n  bv: [2]u64\n  bx: [66]u32\n  out2: [16]u64\n")
		fmt.Fprintf(&o, "  at: [%d]u64 = %s\n  bt: [%d]u64 = %s\n", max(len(a), 1), oakWords(a), max(len(b), 1), oakWords(b))
		fmt.Fprintf(&o, "  ca: u32 = build_seq(span(&a), span(&av), span(&ax), u32(0), view(&at), u32(%d))\n  cb: u32 = build_seq(span(&b), span(&bv), span(&bx), u32(1), view(&bt), u32(%d))\n", na, nb)
		fmt.Fprintf(&o, "  n: u32 = run_seq_merge(span(&dst), span(&dv), span(&dx), view(&a), ca, view(&av), view(&b), cb, view(&bv))\n  run_seq_index(view(&dst), n, span(&dx), span(&sc))\n  run_seq_show(view(&dst), n, view(&dv), view(&dx), span(&out))\n")
		fmt.Fprintf(&o, "  m: u32 = run_seq_apply(span(&a), ca, span(&av), span(&ax), view(&b), cb)\n  run_seq_show(view(&a), m, view(&av), view(&ax), span(&out2))\n  newline()\n")
		end()
		fmt.Fprintf(&l, "  IO.println (caseSeq %d %s %s)\n", capacity, leanA, leanB)
	}
	// The dot store: states and deltas taken from a model run with late and
	// reordered deltas, so clouds are populated.
	cfg := crdtDotsConfig{replicas: 3, capacity: 12, cloudCap: 12, deadCap: 4}
	model := newCrdtDotsModel(cfg)
	trace := crdtDotsTrace(rand.New(rand.NewSource(random.Int63())), cfg, 0, 400, 4, 0, false)
	type snapshot struct {
		entries []crdtEntry
		vv      []uint64
		cloud   []uint64
	}
	snap := func(r int) snapshot {
		s := model.states[r]
		return snapshot{s.sorted(), s.vector(3), s.cloud(3)}
	}
	for step, op := range trace {
		model.step(op)
		if step%6 != 5 {
			continue
		}
		a, b := snap(random.Intn(3)), snap(random.Intn(3))
		capacity, cloudCap := 1+random.Intn(16), random.Intn(8)
		begin()
		fmt.Fprintf(&o, "  dst: [%d]crdt.Dotted\n  dv: [3]u64\n  dc: [%d]u64\n  a: [%d]crdt.Dotted\n  b: [%d]crdt.Dotted\n", capacity, max(cloudCap, 1), max(len(a.entries), 1), max(len(b.entries), 1))
		fmt.Fprintf(&o, "  ap: [%d]u64 = %s\n  av: [3]u64 = %s\n  ac: [%d]u64 = %s\n", max(2*len(a.entries), 1), oakWords(pairs(a.entries)), oakWords(a.vv), max(len(a.cloud), 1), oakWords(a.cloud))
		fmt.Fprintf(&o, "  bp: [%d]u64 = %s\n  bv: [3]u64 = %s\n  bc: [%d]u64 = %s\n", max(2*len(b.entries), 1), oakWords(pairs(b.entries)), oakWords(b.vv), max(len(b.cloud), 1), oakWords(b.cloud))
		fmt.Fprintf(&o, "  true ? {\n    fill(span(&a), view(&ap), u32(%d))\n    fill(span(&b), view(&bp), u32(%d))\n  }\n  cloud: [*]u64 = span(&dc)\n  run_dots(span(&dst), span(&dv), cloud[u32(0):u32(%d)], view(&a), u32(%d), view(&av), view(&ac), u32(%d), view(&b), u32(%d), view(&bv), view(&bc), u32(%d))\n", len(a.entries), len(b.entries), cloudCap, len(a.entries), len(a.cloud), len(b.entries), len(b.cloud))
		end()
		fmt.Fprintf(&l, "  IO.println (caseDots %d %d %s %s %s %s %s %s)\n", capacity, cloudCap, leanDotted(a.entries), leanWords(a.vv), leanWords(a.cloud), leanDotted(b.entries), leanWords(b.vv), leanWords(b.cloud))
		if len(model.deltas) == 0 {
			continue
		}
		d := model.deltas[random.Intn(len(model.deltas))]
		s := snap(random.Intn(3))
		capacity, cloudCap = len(s.entries)+random.Intn(3), len(s.cloud)+random.Intn(4)
		live, hasLive := crdtEntry{}, d.live != nil
		if hasLive {
			live = *d.live
		}
		actor, key := random.Intn(4), uint64(1+random.Intn(4))
		begin()
		fmt.Fprintf(&o, "  e: [%d]crdt.Dotted\n  ep: [%d]u64 = %s\n  vv: [3]u64 = %s\n  cloud: [%d]u64 = %s\n", max(capacity, 1), max(2*len(s.entries), 1), oakWords(pairs(s.entries)), oakWords(s.vv), max(cloudCap, 1), oakWords(append(append([]uint64{}, s.cloud...), make([]uint64, cloudCap-len(s.cloud))...)))
		fmt.Fprintf(&o, "  dead: [%d]crdt.Dotted\n  dp: [%d]u64 = %s\n  scratch: [2]crdt.Dotted\n", max(len(d.dead), 1), max(2*len(d.dead), 1), oakWords(pairs(d.dead)))
		fmt.Fprintf(&o, "  true ? { fill(span(&dead), view(&dp), u32(%d)) }\n  es: [*]crdt.Dotted = span(&e)\n  cs: [*]u64 = span(&cloud)\n  run_delta(es[u32(0):u32(%d)], view(&ep), u32(%d), span(&vv), cs[u32(0):u32(%d)], u32(%d), %v, crdt.Dotted { key: u64(%d), dot: u64(%d) }, view(&dead), u32(%d), u32(%d), u64(%d), span(&scratch))\n", len(d.dead), capacity, len(s.entries), cloudCap, len(s.cloud), hasLive, live.key, live.dot, len(d.dead), actor, key)
		end()
		fmt.Fprintf(&l, "  IO.println (caseDelta %d %d %s %s %s %v { key := %d, dot := %d } %s %d %d 2)\n", capacity, cloudCap, leanDotted(s.entries), leanWords(s.vv), leanWords(s.cloud), hasLive, live.key, live.dot, leanDotted(d.dead), actor, key)
	}
	// The canonical encoding: Go-encoded states (crdtCodecEncode), valid and
	// not, their bytes as written, mutated, or with one integer changed,
	// decoded into storage that fits, is one short, or is for another
	// replica count; whatever was decoded is encoded again.
	// Lean elaborates one definition within a fixed budget, and a byte
	// array literal is dear, so the cases of the encoding are definitions
	// of their own, sixteen cases each.
	var codecLines []string
	codec := &crdtCodecCorpus{random: random, seen: map[string]bool{}}
	oakBytes := func(b []byte) string {
		if len(b) == 0 {
			return "[1]u8{ 0 }"
		}
		parts := make([]string, len(b))
		for i, x := range b {
			parts[i] = fmt.Sprint(x)
		}
		return fmt.Sprintf("[%d]u8{ %s }", len(b), strings.Join(parts, ", "))
	}
	leanBytes := func(b []byte) string {
		parts := make([]string, len(b))
		for i, x := range b {
			parts[i] = fmt.Sprint(x)
		}
		return "(#[" + strings.Join(parts, ", ") + "] : Array UInt8)"
	}
	spell := func(state crdtCodecState) []byte {
		wire, integers := crdtCodecEncodeWith(state, nil)
		switch random.Intn(3) {
		case 0:
			return codec.mutateBytes(wire)
		case 1:
			at := random.Intn(integers)
			wire, _ = crdtCodecEncodeWith(state, func(i int, v uint64) uint64 {
				if i == at {
					return codec.tamper(v)
				}
				return v
			})
		}
		return wire
	}
	// room is storage for `need` records: enough, one short, or more.
	room := func(need int) int {
		switch random.Intn(5) {
		case 0:
			return max(need-1, 0)
		case 1:
			return need + 1 + random.Intn(2)
		}
		return need
	}
	for i := 0; i < 36; i++ {
		kind := 1 + i%3
		n := random.Intn(7)
		src := spell(crdtCodecState{kind: kind, n: n, words: vector(n)})
		dn := room(n)
		begin()
		fmt.Fprintf(&o, "  dst: [%d]u64\n  src: [%d]u8 = %s\n  true ? {\n    d: [*]u64 = span(&dst)\n    run_dec_words(u32(%d), d[u32(0):u32(%d)], view(&src)[u32(0):u32(%d)])\n  }\n  run_enc_words(u32(%d), view(&dst)[u32(0):u32(%d)])\n  newline()\n", max(dn, 1), max(len(src), 1), oakBytes(src), kind, dn, len(src), kind, dn)
		end()
		codecLines = append(codecLines, fmt.Sprintf("  IO.println (caseCodecWords %d %d %s)\n", kind, dn, leanBytes(src)))
	}
	for i := 0; i < 20; i++ {
		state := crdtCodecState{kind: crdtCodecLww, words: vector(3)}
		if i%2 == 1 {
			state = crdtCodecState{kind: crdtCodecReg, words: vector(1)}
		}
		src := spell(state)
		begin()
		fmt.Fprintf(&o, "  src: [%d]u8 = %s\n  run_registers(view(&src)[u32(0):u32(%d)])\n  newline()\n", max(len(src), 1), oakBytes(src), len(src))
		end()
		codecLines = append(codecLines, fmt.Sprintf("  IO.println (caseCodecReg %s)\n", leanBytes(src)))
	}
	for i := 0; i < 36; i++ {
		items := sortedSet(random.Intn(7))
		if len(items) > 0 && random.Intn(4) == 0 {
			items[len(items)-1] = ^uint64(0) - uint64(random.Intn(2))
		}
		state := crdtCodecState{kind: crdtCodecGSet, m: len(items), words: items}
		if random.Intn(4) == 0 {
			state = codec.mutateState(state)
		}
		src := spell(state)
		capacity := room(len(items))
		begin()
		fmt.Fprintf(&o, "  dst: [%d]u64\n  src: [%d]u8 = %s\n  n: u32 = u32(0)\n  true ? {\n    d: [*]u64 = span(&dst)\n    n = run_dec_gset(d[u32(0):u32(%d)], view(&src)[u32(0):u32(%d)])\n  }\n  run_enc_gset(view(&dst)[u32(0):n])\n  newline()\n", max(capacity, 1), max(len(src), 1), oakBytes(src), capacity, len(src))
		end()
		codecLines = append(codecLines, fmt.Sprintf("  IO.println (caseCodecGset %d %s)\n", capacity, leanBytes(src)))
		// The state itself, valid or not, to the encoder.
		begin()
		fmt.Fprintf(&o, "  a: [%d]u64 = %s\n  run_enc_gset(view(&a)[u32(0):u32(%d)])\n  newline()\n", max(len(state.words), 1), oakWords(state.words), len(state.words))
		end()
		codecLines = append(codecLines, fmt.Sprintf("  IO.println (caseEncodeGset %s)\n", leanWords(state.words)))
	}
	// Dot stores and sequences small enough for the 64-byte buffer, from
	// model traces, so that clouds, tombstones and concurrent siblings
	// occur.
	codecDots := newCrdtDotsModel(cfg)
	for step, op := range crdtDotsTrace(rand.New(rand.NewSource(random.Int63())), cfg, 0, 240, 3, 0, false) {
		codecDots.step(op)
		if step%6 != 5 {
			continue
		}
		state := crdtCodecDotsState(codecDots.states[op.r], 3)
		if random.Intn(4) == 0 {
			state = codec.mutateState(state)
		}
		src := spell(state)
		capacity, dn, cloudCap := room(state.m), 3, room(state.c)
		if random.Intn(6) == 0 {
			dn = 2 + 2*random.Intn(2)
		}
		begin()
		fmt.Fprintf(&o, "  e: [%d]crdt.Dotted\n  v: [%d]u64\n  c: [%d]u64\n  src: [%d]u8 = %s\n  size: crdt.DotSize = crdt.DotSize { count: u32(0), cloud: u32(0) }\n", max(capacity, 1), dn, max(cloudCap, 1), max(len(src), 1), oakBytes(src))
		fmt.Fprintf(&o, "  true ? {\n    es: [*]crdt.Dotted = span(&e)\n    cs: [*]u64 = span(&c)\n    size = run_dec_dots(es[u32(0):u32(%d)], span(&v), cs[u32(0):u32(%d)], view(&src)[u32(0):u32(%d)])\n  }\n  run_enc_dots(view(&e)[u32(0):size.count], view(&v), view(&c)[u32(0):size.cloud])\n  newline()\n", capacity, cloudCap, len(src))
		end()
		codecLines = append(codecLines, fmt.Sprintf("  IO.println (caseCodecDots %d %d %d %s)\n", capacity, dn, cloudCap, leanBytes(src)))
	}
	seqCfg := crdtSeqConfig{replicas: 3, capacity: 40}
	codecSeq := newCrdtSeqModel(seqCfg)
	for step, op := range crdtSeqTrace(rand.New(rand.NewSource(random.Int63())), seqCfg, 200, 14, 0, false, true) {
		codecSeq.step(op)
		if step%5 != 4 {
			continue
		}
		state := crdtCodecSeqState(codecSeq.states[op.r], 3, uint64(random.Intn(2)*random.Intn(9)))
		if random.Intn(4) == 0 {
			state = codec.mutateState(state)
		}
		src := spell(state)
		capacity, dn := room(state.m), 3
		if random.Intn(6) == 0 {
			dn = 2 + 2*random.Intn(2)
		}
		begin()
		fmt.Fprintf(&o, "  nodes: [%d]crdt.SeqNode\n  v: [%d]u64\n  src: [%d]u8 = %s\n  n: u32 = u32(0)\n", max(capacity, 1), dn, max(len(src), 1), oakBytes(src))
		fmt.Fprintf(&o, "  true ? {\n    ns: [*]crdt.SeqNode = span(&nodes)\n    n = run_dec_seq(ns[u32(0):u32(%d)], span(&v), view(&src)[u32(0):u32(%d)])\n  }\n  run_enc_seq(view(&nodes)[u32(0):n], view(&v))\n  newline()\n", capacity, len(src))
		end()
		codecLines = append(codecLines, fmt.Sprintf("  IO.println (caseCodecSeq %d %d %s)\n", capacity, dn, leanBytes(src)))
	}
	var parts strings.Builder
	for i := 0; i < len(codecLines); i += 16 {
		fmt.Fprintf(&l, "\ndef codecCases%d : IO Unit := do\n%s", i/16, strings.Join(codecLines[i:min(i+16, len(codecLines))], ""))
		fmt.Fprintf(&parts, "  codecCases%d\n", i/16)
	}
	l.WriteString("\ndef main : IO Unit := do\n  mergeCases\n" + parts.String())
	o.WriteString("main: (): i32 {\n")
	o.WriteString(calls.String())
	o.WriteString("  42\n}\n")
	return o.String(), l.String(), lines
}
