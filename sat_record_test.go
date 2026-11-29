package main

import "testing"

// Compare every memory word against scalar LRAT serialization at every cut
// through the tag, id, lengths, literals and hints, with a nonempty prefix.
func TestOakSATLearnedRecordPrefixes(t *testing.T) {
	source := lratSourceRegion(t, oakSATSource, "SatLayout: type", "sat_lit_true:") +
		lratSourceRegion(t, oakSATSource, "sat_state:", "// sat_enqueue assigns") +
		lratSourceRegion(t, oakSATSource, "sat_record_word:", "// sat_record_finish") + `
reference: (l: SatLayout, m: [*]u32, n: u32, h: u32, enabled: u32): () {
  enabled == u32(1) ? {
    sat_record_word(l, m, u32(0))
    sat_record_word(l, m, u32(19))
    sat_record_word(l, m, n)
    i: u32 = 0
    while i < n { sat_record_word(l, m, m[l.learnt_at + i]); i = i + u32(1) }
    sat_record_word(l, m, h)
    i = u32(0)
    while i < h { sat_record_word(l, m, m[l.hints_at + i]); i = i + u32(1) }
    sat_set(l, m, ST_ADDED_LITS, sat_state(l, m, ST_ADDED_LITS) + n)
  } | { }
}
check: (cap: u32, n: u32, h: u32, enabled: u32): () {
  l: SatLayout = sat_layout(u32(4), u32(8), u32(12), cap)
  actual: [512]u32
  i: u32 = 0
  while i < u32(512) { actual[i] = i + u32(61); i = i + u32(1) }
  sat_set(l, span(&actual), ST_RECORD_USED, u32(2))
  sat_set(l, span(&actual), ST_RECORD_ON, enabled)
  sat_set(l, span(&actual), ST_LEARNT_LEN, n)
  sat_set(l, span(&actual), ST_HINTS_LEN, h)
  sat_set(l, span(&actual), ST_RECORD_OVERFLOW, u32(0))
  expected: [512]u32 = actual
  reference(l, span(&expected), n, h, enabled)
  sat_record_learnt(l, span(&actual), u32(19))
  i = u32(0)
  while i < u32(512) { assert(actual[i] == expected[i]); i = i + u32(1) }
}
main: (): i32 {
  cap: u32 = 2
  while cap <= u32(14) {
    n: u32 = 0
    while n <= u32(3) {
      h: u32 = 0
      while h <= u32(3) {
        check(cap, n, h, u32(1))
        check(cap, n, h, u32(0))
        h = h + u32(1)
      }
      n = n + u32(1)
    }
    cap = cap + u32(1)
  }
  0
}
`
	lratEntryRun(t, lratEntryBinary(t, source), nil)
}
