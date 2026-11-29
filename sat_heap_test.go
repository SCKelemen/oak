package main

import "testing"

// Every permutation of six variables follows the old pairwise swaps exactly,
// including the one-based inverse map and all words outside the path.
func TestOakSATHeapSiftUp(t *testing.T) {
	source := lratSourceRegion(t, oakSATSource, "SatLayout: type", "sat_lit_true:") +
		lratSourceRegion(t, oakSATSource, "sat_heap_before:", "sat_heap_down:") + `
reference_up: (l: SatLayout, m: [*]u32, at: u32): () {
  i: u32 = at
  done: Bool = false
  while i > u32(0) && !done {
    parent: u32 = (i - u32(1)) / u32(2)
    sat_heap_before(l, m, m[l.heap_at + i], m[l.heap_at + parent]) ? {
      sat_heap_swap(l, m, i, parent)
      i = parent
    } | { done = true }
  }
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
    i = u32(0)
    while i < u32(256) { assert(actual[i] == expected[i]); i = i + u32(1) }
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
