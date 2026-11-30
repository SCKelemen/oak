package main

import "testing"

func TestOakCounterexampleLeafMarks(t *testing.T) {
	source := `package main
HEADER_WORDS: u32 = 8
LEAF_WORDS: u32 = 65
TERM_WORDS: u32 = 8
KIND_PARAM: u32 = 0
KIND_QUANT: u32 = 7
problem_terms: (p: []u32): u32 = p[0]
problem_leaves: (p: []u32): u32 = p[1]
` + lratSourceRegion(t, oakDriverHelpersSource, "MENTIONED: u32", "// mentioned_marks_of") + `
main: (): i32 {
  p: [8465]u32
  p[0] = 9
  p[1] = 129
  terms: u32 = HEADER_WORDS + p[1] * LEAF_WORDS
  // Bind leaf 63 before its read, and leaf 0 after its read.
  kinds: [9]u32 = [9]u32{7, 0, 0, 0, 0, 0, 0, 0, 7}
  leaves: [9]u32 = [9]u32{63, 128, 64, 63, 0, 127, 64, 1, 0}
  i: u32 = 0
  while i < len(kinds) {
    at: u32 = terms + i * TERM_WORDS
    p[at] = kinds[i]
    p[at + (kinds[i] == KIND_PARAM ? { u32(3) } | { u32(6) })] = leaves[i]
    i = i + u32(1)
  }
  expected: [4]u32 = [4]u32{1, 64, 127, 128}
  size: u32 = 0
  while size <= len(expected) {
    out: [7]u32 = [7]u32{17, 17, 17, 17, 17, 17, 17}
    count: u32 = mentioned_marks(view(&p), span(&out)[0:size + u32(1)], u32(1))
    assert(count == size + u32(1) && out[0] == u32(17) && out[count] == u32(17))
    i = u32(0)
    while i < size {
      assert(out[i + u32(1)] == MENTIONED + expected[i])
      i = i + u32(1)
    }
    size = size + u32(1)
  }
  0
}
`
	lratEntryRun(t, solverTestBinary(t, source, ""), nil)
}
