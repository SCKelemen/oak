package main

import (
	"strings"
	"testing"

	"github.com/SCKelemen/oak/asm"
	"github.com/SCKelemen/oak/compiler"
	"github.com/SCKelemen/oak/target"
)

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

func TestOakWitnessLeafBitLookup(t *testing.T) {
	source := `package main
NONE: u32 = 0xffffffff
HEADER_WORDS: u32 = 8
LEAF_WORDS: u32 = 65
problem_leaves: (p: []u32): u32 = p[1]
` +
		lratSourceRegion(t, oakSolverSource, "leaf_width:", "// Variable maps are") +
		lratSourceRegion(t, oakDriverHelpersSource, "leaf_slot_matches:", "// Translate raw BDD") + `
main: (): i32 {
  p: [268]u32
  assert(leaf_bit_of(view(&p), u32(0)) == NONE)
  p[1] = 4
  widths: [4]u32 = [4]u32{0, 9, 64, 3}
  mode: u32 = 0
  while mode < u32(3) {
    leaf: u32 = 0
    while leaf < u32(4) {
      at: u32 = HEADER_WORDS + leaf * LEAF_WORDS
      p[at] = widths[leaf]
      bit: u32 = 0
      while bit < u32(64) {
        key: u32 = leaf * u32(64) + bit
        v: u32 = mode == u32(0) ? { key } | {
          mode == u32(1) ? { bit * u32(12) + leaf } | { (key * u32(43) + u32(7)) % u32(257) }
        }
        // Inactive slots may contain plausible IDs, including zero.
        p[at + u32(1) + bit] = bit < widths[leaf] ? { v } | { u32(0) }
        bit = bit + u32(1)
      }
      leaf = leaf + u32(1)
    }
    leaf = u32(0)
    while leaf < u32(4) {
      bit: u32 = 0
      while bit < widths[leaf] {
        v: u32 = leaf_variable(view(&p), leaf, bit)
        assert(leaf_bit_of(view(&p), v) == leaf * u32(64) + bit)
        bit = bit + u32(1)
      }
      leaf = leaf + u32(1)
    }
    mode < u32(2) ? { assert(leaf_bit_of(view(&p), u32(0)) == NONE) } | { }
    assert(leaf_bit_of(view(&p), u32(1000)) == NONE)
    mode = mode + u32(1)
  }
  p[HEADER_WORDS + LEAF_WORDS + u32(1)] = u32(0x3ffffffe)
  assert(leaf_bit_of(view(&p), u32(0x3ffffffe)) == u32(64))
  0
}
`
	lratEntryRun(t, solverTestBinary(t, source, ""), nil)
	// Both the slot check and the complete lookup must retain their native proofs.
	names := []string{"leaf_slot_matches", "leaf_bit_of"}
	t.Setenv("OAK_NATIVE_ONLY", strings.Join(names, ","))
	for _, os := range []string{target.OSDarwin, target.OSLinux} {
		t.Run(os, func(t *testing.T) {
			model, err := compiler.New().WithSource("lookup.oak", source).
				WithTarget(target.Target{OS: os, Arch: target.ArchArm64}).
				WithNativeBodies().WithNativeAsm().WithVerifyFresh().Check().Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, name := range names {
				verdict, ok := model.NativeVerdicts[name]
				if !ok || verdict.Kind != asm.VerdictProven {
					t.Fatalf("%s: expected a native proof, got %v: %s", name, verdict.Kind, verdict.Message)
				}
			}
		})
	}
}
