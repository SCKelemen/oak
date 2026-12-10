package modelcheck

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

// The standard library's single-producer ring (stdlib/rings.oak): every
// schedule within the bound delivers every item in order and no slot is
// read without the push that wrote it happening before
// (Oak.Rings.spsc_payload_race_free).
const stdlibRing = `package main

import(std)
import("rings")

cursor: [1]rings.SpscCursor
storage: [2]u32

pub produce: (c: [*]rings.SpscCursor, s: [*]u32, n: u32): () {
  i: u32 = 0
  while i < n {
    rings.spsc_push[u32](c, s, i + u32(1)) ? { i = i + 1 }
  }
}

pub consume: (c: [*]rings.SpscCursor, s: [*]u32, n: u32): () {
  expect: u32 = 1
  while expect <= n {
    v: u32 = option_or[u32](rings.spsc_pop[u32](c, s), u32(0))
    v == u32(0) ? { expect = expect } | {
      assert(v == expect)
      expect = expect + 1
    }
  }
}

main: (): i32 = 0
`

func TestStandardSpscRing(t *testing.T) {
	dir := t.TempDir()
	for name, body := range map[string]string{"oak.mod": "module example.com/rings\noak 0.1.0\n", "main.oak": stdlibRing} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	m, err := compiler.New().WithPackageDir(dir).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	report, err := Explore(m, Options{Threads: []string{
		"produce(span(&cursor), span(&storage), u32(3))",
		"consume(span(&cursor), span(&storage), u32(3))",
	}})
	if err != nil {
		t.Fatal(err)
	}
	if report.Failure != nil || !report.Complete {
		t.Fatalf("%d executions: %+v", report.Executions, report.Failure)
	}
}

// A hand-written ring whose slot hand-off is published by the order
// pair ORDER_REL/ORDER_ACQ: correct with release and acquire, racy with
// relaxed. The checker must tell the two apart.
const handRing = `head: [1]Atomic[u32]
tail: [1]Atomic[u32]
slots: [2]u32

push: (v: u32): Bool {
  t: u32 = atomic_load_relaxed(tail[0])
  h: u32 = atomic_load_ORDER_ACQ(head[0])
  t - h == u32(2) ? { false } | {
    slots[t & u32(1)] = v
    atomic_store_ORDER_REL(tail[0], t + u32(1))
    true
  }
}

pop: (): u32 {
  h: u32 = atomic_load_relaxed(head[0])
  t: u32 = atomic_load_ORDER_ACQ(tail[0])
  t == h ? { u32(0) } | {
    v: u32 = slots[h & u32(1)]
    atomic_store_ORDER_REL(head[0], h + u32(1))
    v
  }
}

producer: (): () {
  i: u32 = 1
  while i <= u32(3) {
    push(i) ? { i = i + 1 }
  }
}

consumer: (): () {
  expect: u32 = 1
  while expect <= u32(3) {
    v: u32 = pop()
    v == u32(0) ? { expect = expect } | {
      assert(v == expect)
      expect = expect + 1
    }
  }
}

main: (): i32 = 0
`

func TestHandRingNeedsReleaseAcquire(t *testing.T) {
	ring := func(release, acquire string) string {
		return strings.NewReplacer("ORDER_REL", release, "ORDER_ACQ", acquire).Replace(handRing)
	}
	correct := explore(t, ring("release", "acquire"), Options{Threads: []string{"producer", "consumer"}})
	if correct.Failure != nil || !correct.Complete {
		t.Fatalf("release/acquire ring: %d executions: %+v", correct.Executions, correct.Failure)
	}
	broken := explore(t, ring("relaxed", "relaxed"), Options{Threads: []string{"producer", "consumer"}})
	if broken.Failure == nil || broken.Failure.Kind != "data race" || !strings.Contains(broken.Failure.Message, "write") {
		t.Fatalf("relaxed ring: got %+v, want a data race on a slot", broken)
	}
}

// The standard library's multi-producer ring: two producers claim slots by
// compare-exchange, and the consumer sees each producer's items in its
// order with no slot read before its write happens before.
const stdlibMpscRing = `package main

import(std)
import("rings")

cursor: [1]rings.MpscCursor
seqs: [2]rings.SeqCell
storage: [2]u32

pub setup: (c: [*]rings.MpscCursor, q: [*]rings.SeqCell): () {
  rings.mpsc_init(c, q)
}

pub produce: (c: [*]rings.MpscCursor, q: [*]rings.SeqCell, s: [*]u32, id: u32, n: u32): () {
  k: u32 = 1
  while k <= n {
    rings.mpsc_push[u32](c, q, s, (id << u32(8)) | k) ? { k = k + 1 }
  }
}

pub consume: (c: [*]rings.MpscCursor, q: [*]rings.SeqCell, s: [*]u32, total: u32): () {
  last: [4]u32
  taken: u32 = 0
  while taken < total {
    v: u32 = option_or[u32](rings.mpsc_pop[u32](c, q, s), u32(0))
    v == u32(0) ? { taken = taken } | {
      id: u32 = v >> u32(8)
      k: u32 = v & u32(255)
      assert(k == last[id] + u32(1))
      last[id] = k
      taken = taken + 1
    }
  }
}

main: (): i32 = 0
`

func TestStandardMpscRing(t *testing.T) {
	dir := t.TempDir()
	for name, body := range map[string]string{"oak.mod": "module example.com/rings\noak 0.1.0\n", "main.oak": stdlibMpscRing} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	m, err := compiler.New().WithPackageDir(dir).SemanticModel().Get()
	if err != nil {
		t.Fatal(err)
	}
	report, err := Explore(m, Options{
		Setup: "setup(span(&cursor), span(&seqs))",
		Threads: []string{
			"produce(span(&cursor), span(&seqs), span(&storage), u32(1), u32(2))",
			"produce(span(&cursor), span(&seqs), span(&storage), u32(2), u32(2))",
			"consume(span(&cursor), span(&seqs), span(&storage), u32(4))",
		},
		PreemptionBound: 1,
	})
	if err != nil {
		t.Fatal(err)
	}
	if report.Failure != nil || !report.Complete {
		t.Fatalf("%d executions: %+v", report.Executions, report.Failure)
	}
	t.Logf("%d executions", report.Executions)
}
