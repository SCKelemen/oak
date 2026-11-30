package main

import "testing"

// Check all arena words after rolling back two variables, one already in the
// heap and one absent variable whose insertion sifts to the root.
func TestOakSATBacktrack(t *testing.T) {
	source := lratSourceRegion(t, oakSATSource, "SAT_NONE: u32", "sat_lit_true:") +
		lratSourceRegion(t, oakSATSource, "sat_state:", "// sat_enqueue assigns") +
		lratSourceRegion(t, oakSATSource, "sat_heap_up:", "sat_heap_down:") +
		lratSourceRegion(t, oakSATSource, "sat_heap_insert:", "sat_heap_pop:") +
		lratSourceRegion(t, oakSATSource, "sat_backtrack:", "sat_decide:") + `
main: (): i32 {
  l := sat_layout(u32(5), u32(2), u32(7), u32(0))
  m: [256]u32
  m[l.assign_at + u32(0)] = u32(2)
  m[l.assign_at + u32(1)] = u32(2)
  m[l.assign_at + u32(2)] = u32(1)
  m[l.assign_at + u32(3)] = u32(2)
  m[l.reason_at + u32(0)] = SAT_NONE
  m[l.reason_at + u32(1)] = u32(0)
  m[l.reason_at + u32(2)] = u32(1)
  m[l.reason_at + u32(3)] = SAT_NONE
  m[l.phase_at + u32(2)] = u32(1)
  m[l.activity_at + u32(2)] = u32(1)
  m[l.activity_at + u32(3)] = u32(10)
  m[l.activity_at + u32(4)] = u32(5)
  m[l.heap_at] = u32(4)
  m[l.heap_at + u32(1)] = u32(2)
  m[l.heap_pos_at + u32(4)] = u32(1)
  m[l.heap_pos_at + u32(2)] = u32(2)
  m[l.trail_at] = u32(1)
  m[l.trail_at + u32(1)] = u32(3)
  m[l.trail_at + u32(2)] = u32(4)
  m[l.trail_at + u32(3)] = u32(7)
  m[l.lim_at + u32(1)] = u32(2)
  m[l.lengths_at] = u32(2)
  m[l.store_at] = u32(0)
  m[l.store_at + u32(1)] = u32(3)
  sat_set(l, span(&m), ST_TRAIL_LEN, u32(4))
  sat_set(l, span(&m), ST_QHEAD, u32(1))
  sat_set(l, span(&m), ST_LEVEL, u32(3))
  sat_set(l, span(&m), ST_HEAP_LEN, u32(2))

  // Populate the signed lookup independently from the represented assignment.
  lit: u32 = 0
  while lit < u32(8) {
    assignment: u32 = m[l.assign_at + lit / u32(2)]
    m[l.literal_state_at + lit] = assignment == u32(1) + lit % u32(2) ? u32(1) | u32(2)
    lit = lit + u32(1)
  }

  expected: [256]u32 = m
  expected[l.assign_at + u32(2)] = u32(0)
  expected[l.assign_at + u32(3)] = u32(0)
  expected[l.literal_state_at + u32(4)] = u32(0)
  expected[l.literal_state_at + u32(5)] = u32(0)
  expected[l.literal_state_at + u32(6)] = u32(0)
  expected[l.literal_state_at + u32(7)] = u32(0)
  expected[l.reason_at + u32(2)] = SAT_NONE
  expected[l.phase_at + u32(2)] = u32(0)
  expected[l.phase_at + u32(3)] = u32(1)
  expected[l.heap_at] = u32(3)
  expected[l.heap_at + u32(2)] = u32(4)
  expected[l.heap_pos_at + u32(3)] = u32(1)
  expected[l.heap_pos_at + u32(4)] = u32(3)
  sat_set(l, span(&expected), ST_TRAIL_LEN, u32(2))
  sat_set(l, span(&expected), ST_QHEAD, u32(2))
  sat_set(l, span(&expected), ST_LEVEL, u32(1))
  sat_set(l, span(&expected), ST_HEAP_LEN, u32(3))

  sat_backtrack(l, span(&m), u32(3))
  assert(m[l.state_at + ST_TRAIL_LEN] == u32(4))
  sat_backtrack(l, span(&m), u32(1))
  i: u32 = 0
  while i < u32(256) { assert(m[i] == expected[i]); i = i + u32(1) }
  0
}
`
	lratEntryRun(t, lratEntryBinary(t, source), nil)
}
