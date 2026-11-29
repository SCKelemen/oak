package main

import (
	"bytes"
	"math/rand"
	"testing"
)

// Every permutation of six variables follows a reference sift by pairwise swaps,
// including the one-based inverse map and all words outside the path.
func TestOakSATHeapSifts(t *testing.T) {
	source := lratSourceRegion(t, oakSATSource, "SatLayout: type", "sat_lit_true:") +
		lratSourceRegion(t, oakSATSource, "sat_heap_swap:", "sat_heap_insert:") + `
reference_before: (l: SatLayout, m: [*]u32, a: u32, b: u32): Bool {
  x: u32 = m[l.activity_at + a]
  y: u32 = m[l.activity_at + b]
  x > y || (x == y && a < b)
}
reference_up: (l: SatLayout, m: [*]u32, at: u32): () {
  i: u32 = at
  done: Bool = false
  while i > u32(0) && !done {
    parent: u32 = (i - u32(1)) / u32(4)
    reference_before(l, m, m[l.heap_at + i], m[l.heap_at + parent]) ? {
      sat_heap_swap(l, m, i, parent)
      i = parent
    } | { done = true }
  }
}
reference_down: (l: SatLayout, m: [*]u32, n: u32, at: u32): () {
  i: u32 = at
  done: Bool = false
  while i * u32(4) + u32(1) < n && !done {
    child: u32 = i * u32(4) + u32(1)
    j: u32 = child + u32(1)
    while j < n && j <= i * u32(4) + u32(4) {
      reference_before(l, m, m[l.heap_at + j], m[l.heap_at + child]) ? { child = j }
      j = j + u32(1)
    }
    reference_before(l, m, m[l.heap_at + child], m[l.heap_at + i]) ? {
      sat_heap_swap(l, m, i, child)
      i = child
    } | { done = true }
  }
}
same_arena: (a: []u32, b: []u32): () {
  i: u32 = 0
  while i < len(a) { assert(a[i] == b[i]); i = i + u32(1) }
}
check: (l: SatLayout, order: u32, priorities: u32): () {
  arena: [256]u32
  i: u32 = 0
  while i < u32(256) { arena[i] = u32(1000) + i; i = i + u32(1) }
  i = u32(0)
  while i < u32(6) {
    arena[l.heap_at + i] = i
    arena[l.activity_at + i] = priorities == u32(0) ? { u32(7) } | {
      priorities == u32(1) ? { i } | { u32(4294967295) - i % u32(3) }
    }
    i = i + u32(1)
  }
  code: u32 = order
  i = u32(6)
  while i > u32(0) {
    chosen: u32 = code % i
    code = code / i
    i = i - u32(1)
    tmp: u32 = arena[l.heap_at + i]
    arena[l.heap_at + i] = arena[l.heap_at + chosen]
    arena[l.heap_at + chosen] = tmp
  }
  i = u32(0)
  while i < u32(6) {
    arena[l.heap_pos_at + arena[l.heap_at + i]] = i + u32(1)
    i = i + u32(1)
  }
  at: u32 = 0
  while at < u32(6) {
    actual: [256]u32 = arena
    expected: [256]u32 = arena
    reference_up(l, span(&expected), at)
    sat_heap_up(span(&actual), l.heap_at, l.heap_pos_at, l.activity_at, at)
    same_arena(view(&actual), view(&expected))
    n: u32 = 0
    while n <= u32(6) {
      actual = arena
      expected = arena
      reference_down(l, span(&expected), n, at)
      sat_heap_down(span(&actual), l.heap_at, l.heap_pos_at, l.activity_at, n, at)
      same_arena(view(&actual), view(&expected))
      n = n + u32(1)
    }
    at = at + u32(1)
  }
}
main: (): i32 {
  l: SatLayout = sat_layout(u32(6), u32(2), u32(8), u32(0))
  order: u32 = 0
  while order < u32(720) {
    check(l, order, u32(0))
    check(l, order, u32(1))
    check(l, order, u32(2))
    order = order + u32(1)
  }
  0
}
`
	lratEntryRun(t, lratEntryBinary(t, source), nil)
}

// Choose by scanning the active set. This oracle does not use heap positions,
// heap shape, or sift operations. The Oak driver checks the inverse map after
// each mutation, including rescaling when many priorities become equal.
func TestOakSATHeapPriorityOrder(t *testing.T) {
	const vars = 96
	const (
		insert = iota
		bump
		rescaleIncrement
		pop
	)
	var input, want []byte
	var active [vars]bool
	var activity [vars]uint32
	inc := uint32(1)
	act := func(kind, v byte) {
		input = append(input, kind, v)
		switch kind {
		case insert:
			active[v] = true
		case bump:
			activity[v] += inc
			if activity[v] > 1<<30 {
				for i := range activity {
					activity[i] >>= 16
				}
				inc = max(inc>>16, 1)
			}
		case rescaleIncrement:
			inc = 1 << 30
		case pop:
			best := -1
			for i := range active {
				if active[i] && (best < 0 || activity[i] > activity[best]) {
					best = i
				}
			}
			if best >= 0 {
				active[best] = false
			}
			want = append(want, byte(best))
		}
	}
	for v := vars - 1; v >= 0; v-- {
		act(insert, byte(v))
	}
	act(rescaleIncrement, 0)
	act(bump, 95)
	act(bump, 95)
	rng := rand.New(rand.NewSource(29017))
	for range 4096 {
		v := byte(rng.Intn(vars))
		switch rng.Intn(16) {
		case 0:
			act(rescaleIncrement, 0)
		case 1, 2, 3, 4:
			act(insert, v)
		case 5, 6, 7:
			act(pop, 0)
		default:
			act(bump, v)
		}
	}
	for range vars + 1 {
		act(pop, 0)
	}
	input = append(input, 255)
	source := lratSourceRegion(t, oakSATSource, "SAT_NONE: u32", "// sat_enqueue assigns") +
		lratSourceRegion(t, oakSATSource, "sat_heap_swap:", "// sat_mark_clause") + `
read_char: (): c.Int = c.extern("getchar")
send_char: (v: c.Int): c.Int = c.extern("putchar")
next_byte: (): u32 = u32_bits_i32(i32(read_char()))
main: (): i32 {
  l := sat_layout(u32(96), u32(0), u32(0), u32(0))
  m: [2400]u32
  assert(l.total <= len(m))
  sat_set(l, span(&m), ST_ACTIVITY_INC, u32(1))
  op: u32 = next_byte()
  while op != u32(255) {
    v: u32 = next_byte()
    op == u32(0) ? { sat_heap_insert(l, span(&m), v) } |
    op == u32(1) ? { sat_bump(span(&m), l.activity_at, l.heap_at, l.heap_pos_at, l.state_at, l.vars, v) } |
    op == u32(2) ? { sat_set(l, span(&m), ST_ACTIVITY_INC, u32(1073741824)) } | {
      chosen: u32 = sat_heap_pop(l, span(&m))
      _ = send_char(c.Int(i32_bits_u32(chosen & u32(255))))
    }
    n: u32 = sat_state(l, span(&m), ST_HEAP_LEN)
    j: u32 = 0
    while j < n {
      assert(m[l.heap_pos_at + m[l.heap_at + j]] == j + u32(1))
      j = j + u32(1)
    }
    op = next_byte()
  }
  0
}
`
	got := []byte(lratEntryRun(t, lratEntryBinary(t, source), input))
	if !bytes.Equal(got, want) {
		for i := range min(len(got), len(want)) {
			if got[i] != want[i] {
				t.Fatalf("pop %d returned %d, want %d", i, got[i], want[i])
			}
		}
		t.Fatalf("got %d pops, want %d", len(got), len(want))
	}
}
