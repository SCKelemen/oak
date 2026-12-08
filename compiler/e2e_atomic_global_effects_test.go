package compiler

// Atomic storage held in globals and lent across calls
// (docs/spec/65-machine-memory.md section 1, "Borrowing cells across a
// call"; docs/spec/50-borrowing.md section 2). An atomic operation accesses
// the cell it names and nothing else: a callee that reaches the cell
// through the span it was lent touches no global of its own, while a callee
// that names the global is still held to the loan its caller keeps
// (borrowchecker/global_effects.go).

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// atomicGlobalPrograms are accepted and return 42. The first is the program
// of the report, a global array of cells lent to a function that performs
// an atomic operation.
var atomicGlobalPrograms = []struct{ name, source string }{
	{"cells lent as a span", `cells: [1]Atomic[u32]

bump: (c: [*]Atomic[u32]): u32 {
  atomic_fetch_add_relaxed(c[0], u32(1))
}

main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = bump(c)
  prior == u32(0) && atomic_load_relaxed(c[0]) == u32(1) ? 42 | 7
}
`},
	{"cell in a record of a global array", `Node: type = struct { next: Atomic[u32], value: u32 }
nodes: [4]Node

link: (ns: [*]Node, i: u32, to: u32): u32 {
  ns[i].value = to
  atomic_exchange_acq_rel(ns[i].next, to)
}

main: (): i32 {
  ns: [*]Node = span(&nodes)
  first: u32 = link(ns, u32(1), u32(2))
  second: u32 = link(ns, u32(1), u32(3))
  first == u32(0) && second == u32(2) && ns[1].value == u32(3) ? 42 | 7
}
`},
	{"cell array field of a global record", `Queue: type = struct { head: Atomic[u32], slots: [4]Atomic[u32] }
q: Queue

put: (s: [*]Atomic[u32], i: u32, v: u32): () {
  atomic_store_release(s[i], v)
}

get: (s: [*]Atomic[u32], i: u32): u32 {
  atomic_load_acquire(s[i])
}

main: (): i32 {
  s: [*]Atomic[u32] = span(&q.slots)
  put(s, u32(2), u32(42))
  i32_bits_u32(get(s, u32(2)))
}
`},
	{"one more call level, a loop and a branch", `cells: [4]Atomic[u32]

fill: (c: [*]Atomic[u32], n: u32): () {
  i: u32 = 0
  while i < n {
    i & u32(1) == u32(0) ? { atomic_store_relaxed(c[i], i + u32(10)) } | { atomic_store_seq_cst(c[i], i) }
    i = i + 1
  }
}

sum: (c: [*]Atomic[u32]): u32 {
  fill(c, len(c))
  atomic_load_relaxed(c[0]) + atomic_load_relaxed(c[1]) + atomic_load_relaxed(c[2]) + atomic_load_relaxed(c[3])
}

main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  sum(c) == u32(26) ? 42 | 7
}
`},
	{"compare-exchange through the span", `cells: [1]Atomic[u32]

claim: (c: [*]Atomic[u32], limit: u32): Bool {
  seen: u32 = atomic_load_relaxed(c[0])
  seen >= limit ? {
    false
  } | {
    atomic_compare_exchange_acq_rel_relaxed(c[0], seen, seen + u32(1)) == seen
  }
}

main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  a: Bool = claim(c, u32(2))
  b: Bool = claim(c, u32(2))
  d: Bool = claim(c, u32(2))
  a && b && !d ? 42 | 7
}
`},
	{"other globals beside a lent array", `counter: Atomic[u32]
flags: [2]Atomic[u32]
data: [4]u32

tick: (): u32 {
  atomic_fetch_add_relaxed(counter, u32(1))
}

raise: (i: u32): () {
  atomic_store_release(flags[i & u32(1)], u32(40))
  atomic_fence_seq_cst()
}

main: (): i32 {
  s: [*]u32 = span(&data)
  s[0] = tick()
  s[1] = tick()
  raise(u32(1))
  s[2] = atomic_load_acquire(flags[1])
  i32_bits_u32(s[0] + s[1] * u32(2) + s[2])
}
`},
}

func TestE2EAtomicGlobalStorage(t *testing.T) {
	for _, program := range atomicGlobalPrograms {
		t.Run(program.name, func(t *testing.T) {
			if got := interpretChecked(t, program.source); got != 42 {
				t.Fatalf("interpreter: main() = %d, want 42", got)
			}
			if exit, abnormal := buildAndRun(t, "atomic_global", program.source); abnormal || exit != 42 {
				t.Fatalf("compiled: exit %d abnormal=%v, want 42", exit, abnormal)
			}
		})
	}
}

// Each fixture is checked twice: as written (Check), where a call is judged
// by its callee's summary, and as built (EmitC), where a leaf helper is
// first spliced into its caller and its operation is judged there. The two
// must agree.
func TestAtomicGlobalBorrowAcrossCalls(t *testing.T) {
	const (
		cells = "cells: [4]Atomic[u32]\n"
		slot  = "Slot: type = struct { seq: Atomic[u32], pad: [4]u8 }\nslot: Slot\n"
	)
	for _, c := range []struct{ name, source, diagnostic string }{
		{"callee names the global under the caller's span", cells + `poke: (): u32 {
  atomic_fetch_add_relaxed(cells[0], u32(1))
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = poke()
  42
}`, "OAK-B0102"},
		{"callee loads the named global under the caller's span", cells + `peek: (): u32 {
  atomic_load_acquire(cells[0])
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = peek()
  42
}`, "OAK-B0102"},
		{"one more call level", cells + `poke: (): u32 {
  atomic_fetch_add_relaxed(cells[0], u32(1))
}
relay: (): u32 {
  poke()
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = relay()
  42
}`, "OAK-B0102"},
		{"operation in a loop", cells + `fill: (n: u32): () {
  i: u32 = 0
  while i < n {
    atomic_store_relaxed(cells[i], i)
    i = i + 1
  }
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  fill(u32(4))
  42
}`, "OAK-B0102"},
		{"operation in a branch", cells + `flip: (on: Bool): () {
  on ? { atomic_store_relaxed(cells[0], u32(1)) } | { atomic_store_relaxed(cells[1], u32(0)) }
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  flip(true)
  42
}`, "OAK-B0102"},
		{"callee uses the lent span and names the global", cells + `both: (c: [*]Atomic[u32]): u32 {
  atomic_load_relaxed(c[0]) + atomic_load_relaxed(cells[0])
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = both(c)
  42
}`, "OAK-B0102"},
		{"callee stores to the named owner under a view", slot + `stamp: (): () {
  atomic_store_relaxed(slot.seq, u32(1))
}
main: (): i32 {
  v: []u8 = view(&slot.pad)
  stamp()
  i32(v[0]) + 42
}`, "OAK-B0103"},
		{"callee loads the named owner under a view", slot + `seen: (): u32 {
  atomic_load_acquire(slot.seq)
}
main: (): i32 {
  v: []u8 = view(&slot.pad)
  s: u32 = seen()
  i32(v[0]) + i32_bits_u32(s) + 42
}`, ""},
		{"callee reaches the cell through the lent span", cells + `bump: (c: [*]Atomic[u32]): u32 {
  atomic_fetch_add_relaxed(c[0], u32(1))
}
main: (): i32 {
  c: [*]Atomic[u32] = span(&cells)
  prior: u32 = bump(c)
  42
}`, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			_, written := New().WithSource("atomic_global.oak", c.source).Check().Get()
			_, built := New().WithSource("atomic_global.oak", c.source).EmitC().Get()
			for lane, err := range map[string]error{"as written": written, "as built": built} {
				if c.diagnostic == "" {
					if err != nil {
						t.Fatalf("%s: %v", lane, err)
					}
				} else if err == nil || !strings.Contains(err.Error(), c.diagnostic) {
					t.Fatalf("%s: want %s, got %v", lane, c.diagnostic, err)
				}
			}
		})
	}
}

// ringsGlobalStorageProgram keeps every ring family's cursor, sequence cells
// and elements in globals and lends them as spans, the storage shape the
// README example documents.
const ringsGlobalStorageProgram = `package main

import("rings")

unwrap_or[T]: (item: Option[T], fallback: T): T = item ?
  | .Some(value) => value
  | .None => fallback

spsc_state: [1]rings.SpscCursor
spsc_data: [4]u32
mpsc_state: [1]rings.MpscCursor
mpsc_cells: [8]rings.SeqCell
mpsc_data: [8]u32
mpmc_state: [1]rings.MpmcCursor
mpmc_cells: [8]rings.SeqCell
mpmc_data: [8]u32
node_state: [1]rings.IntrusiveCursor
node_slots: [5]rings.IntrusiveNode

main: (): i32 {
  sc: [*]rings.SpscCursor = span(&spsc_state)
  sd: [*]u32 = span(&spsc_data)
  assert(rings.spsc_push[u32](sc, sd, u32(11)))
  assert(rings.spsc_push[u32](sc, sd, u32(12)))
  assert(rings.spsc_count(sc) == u32(2))
  a: u32 = unwrap_or[u32](rings.spsc_pop[u32](sc, sd), u32(0))
  b: u32 = unwrap_or[u32](rings.spsc_pop[u32](sc, sd), u32(0))
  assert(a == u32(11) && b == u32(12))

  mc: [*]rings.MpscCursor = span(&mpsc_state)
  ms: [*]rings.SeqCell = span(&mpsc_cells)
  md: [*]u32 = span(&mpsc_data)
  rings.mpsc_init(mc, ms)
  assert(rings.mpsc_push[u32](mc, ms, md, u32(21)))
  assert(rings.mpsc_push[u32](mc, ms, md, u32(22)))
  c: u32 = unwrap_or[u32](rings.mpsc_pop[u32](mc, ms, md), u32(0))
  d: u32 = unwrap_or[u32](rings.mpsc_pop[u32](mc, ms, md), u32(0))
  assert(c == u32(21) && d == u32(22))

  qc: [*]rings.MpmcCursor = span(&mpmc_state)
  qs: [*]rings.SeqCell = span(&mpmc_cells)
  qd: [*]u32 = span(&mpmc_data)
  rings.mpmc_init(qc, qs)
  assert(rings.mpmc_push[u32](qc, qs, qd, u32(31)))
  e: u32 = unwrap_or[u32](rings.mpmc_pop[u32](qc, qs, qd), u32(0))
  assert(e == u32(31))

  lc: [*]rings.IntrusiveCursor = span(&node_state)
  ln: [*]rings.IntrusiveNode = span(&node_slots)
  rings.intrusive_init(lc, ln)
  rings.intrusive_push(lc, ln, u32(1))
  rings.intrusive_push(lc, ln, u32(2))
  first: u32 = rings.intrusive_pop(lc, ln) ?
    | .Item(id) => id
    | .Empty => u32(100)
    | .Busy => u32(200)
  assert(first == u32(1))
  42
}
`

func TestE2ERingsOverGlobalStorage(t *testing.T) {
	module := func() string {
		return writeModule(t, map[string]string{
			"oak.mod":  "module example.com/rings_globals\noak 0.1.0\n",
			"main.oak": ringsGlobalStorageProgram,
		})
	}
	if _, err := New().WithPackageDir(module()).Check().Get(); err != nil {
		t.Fatalf("check failed: %v", err)
	}
	if exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(module())); abnormal || exit != 42 {
		t.Fatalf("compiled: exit %d abnormal=%v, want 42", exit, abnormal)
	}
}

// ringsReadmeDriver runs the producer of the rings example in
// stdlib/README.md and takes its items back out of the same global ring.
const ringsReadmeDriver = `package main

import("rings")

unwrap_or[T]: (item: Option[T], fallback: T): T = item ?
  | .Some(value) => value
  | .None => fallback

main: (): i32 {
  produce(u32(3))
  cursor: [*]rings.SpscCursor = span(&state)
  storage: [*]u32 = span(&data)
  a: u32 = unwrap_or[u32](rings.spsc_pop[u32](cursor, storage), u32(99))
  b: u32 = unwrap_or[u32](rings.spsc_pop[u32](cursor, storage), u32(99))
  c: u32 = unwrap_or[u32](rings.spsc_pop[u32](cursor, storage), u32(99))
  d: u32 = unwrap_or[u32](rings.spsc_pop[u32](cursor, storage), u32(99))
  a == u32(0) && b == u32(1) && c == u32(2) && d == u32(99) ? 42 | 7
}
`

// The rings example of stdlib/README.md, exactly as the README shows it: the
// cursor and the element array are globals, lent as spans to the ring
// operations. It must pass the checker on its own, and its producer must
// fill the ring it names.
func TestE2ERingsReadmeExample(t *testing.T) {
	readme, err := os.ReadFile(filepath.Join("..", "stdlib", "README.md"))
	if err != nil {
		t.Fatal(err)
	}
	const heading = "## Concurrent rings (`import(\"rings\")`)"
	_, section, found := strings.Cut(string(readme), heading)
	if !found {
		t.Fatalf("stdlib/README.md no longer has the section %q", heading)
	}
	_, block, found := strings.Cut(section, "```oak\n")
	example, _, closed := strings.Cut(block, "```")
	if !found || !closed {
		t.Fatal("stdlib/README.md: the rings section has no oak code block")
	}
	const manifest = "module example.com/rings_readme\noak 0.1.0\n"
	alone := writeModule(t, map[string]string{"oak.mod": manifest, "main.oak": example})
	if _, err := New().WithPackageDir(alone).Check().Get(); err != nil {
		t.Fatalf("the README example does not check:\n%s\n%v", example, err)
	}
	if _, err := New().WithPackageDir(alone).EmitC().Get(); err != nil {
		t.Fatalf("the README example does not build:\n%s\n%v", example, err)
	}
	driven := map[string]string{"oak.mod": manifest, "main.oak": example, "drive.oak": ringsReadmeDriver}
	if got := interpretModule(t, writeModule(t, driven)); got != 42 {
		t.Fatalf("interpreter: main() = %d, want 42", got)
	}
	if exit, abnormal := buildPackageAndRun(t, New().WithPackageDir(writeModule(t, driven))); abnormal || exit != 42 {
		t.Fatalf("compiled: exit %d abnormal=%v, want 42", exit, abnormal)
	}
}
