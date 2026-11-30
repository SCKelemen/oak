package main

import "testing"

// Rescaling visits only live clauses. At the threshold there is no rescale,
// and a small rescaled increment is clamped to one.
func TestOakSATClauseActivity(t *testing.T) {
	source := lratSourceRegion(t, oakSATSource, "SAT_NONE: u32", "// sat_enqueue assigns") +
		lratSourceRegion(t, oakSATSource, "sat_bump_clause:", "// sat_analyze learns") + `
check: (inc: u32, before: u32, scaled: Bool, next_inc: u32): () {
  l := sat_layout(u32(2), u32(5), u32(0), u32(0))
  m: [256]u32
  i: u32 = 0
  while i < len(m) { m[i] = i + u32(65536); i = i + u32(1) }
  m[l.state_at + ST_CLAUSES] = u32(3)
  m[l.state_at + ST_CLAUSE_INC] = inc
  m[l.cact_at + u32(1)] = before
  want: [256]u32 = m
  want[l.cact_at + u32(1)] = before + inc
  scaled ? {
    i = u32(0)
    while i < u32(3) {
      want[l.cact_at + i] = want[l.cact_at + i] >> u32(16)
      i = i + u32(1)
    }
  }
  want[l.state_at + ST_CLAUSE_INC] = next_inc
  sat_bump_clause(span(&m), l.cact_at, l.state_at, u32(1))
  i = u32(0)
  while i < len(m) { assert(m[i] == want[i]); i = i + u32(1) }
}
main: (): i32 {
  check(u32(1), u32(1073741823), false, u32(1))
  check(u32(1), u32(1073741824), true, u32(1))
  check(u32(131072), u32(1073741824), true, u32(2))
  0
}
`
	lratEntryRun(t, lratEntryBinary(t, source), nil)
}
