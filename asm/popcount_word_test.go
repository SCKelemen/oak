package asm

import (
	"math/bits"
	"math/rand"
	"reflect"
	"strings"
	"testing"
)

// popcountLaneSum is what `fmov`, `cnt vD.8b`, `addv bD`, `umov wD` compute
// of a word, lane by lane, as the executor builds it without the spelling:
// the word in the low lane, eight byte counts, their 8-bit sum, the low
// byte widened.
func popcountLaneSum(word *term) *term {
	lanes := vecFromLow(narrowLane(word, word.width)).lanesAt(8)[:8]
	counts := make([]*term, len(lanes))
	for k, lane := range lanes {
		counts[k] = binaryTerm("cnt", lane, constTerm(0, 8))
	}
	return zeroExtend(laneReduce("addv", counts), 32)
}

// The executor spells the sum of a word's eight byte counts as the word's
// `cnt` term (popcountOfWord). The two are equal for every word: decided
// here at the bit level, at both widths the sequence is emitted at, and
// cross-checked on values against math/bits.
func TestPopcountOfWordIsTheLaneSum(t *testing.T) {
	rng := rand.New(rand.NewSource(29))
	for _, width := range []int{32, 64} {
		word := paramTerm("x", width)
		lanes, spelled := popcountLaneSum(word), truncate(popcountOfWord(word), 32)
		if equalTerms(lanes, spelled) {
			t.Fatalf("width %d: the lane sum and the spelling are already one term; the test decides nothing", width)
		}
		bl := newBlaster([]string{"x"}, map[string]int{"x": width})
		left, right := bl.blast(lanes), bl.blast(spelled)
		if left == nil || right == nil || bl.exceeded() {
			t.Fatalf("width %d: the bit-level decision did not finish", width)
		}
		if !reflect.DeepEqual(left, right) {
			t.Fatalf("width %d: the lane sum and the word's count differ at the bit level", width)
		}
		values := []uint64{0, 1, mask(width), 1 << (width - 1), 0x8040201008040201, 0x00FF00FF00FF00FF}
		for range 256 {
			values = append(values, rng.Uint64())
		}
		for _, value := range values {
			env := map[string]uint64{"x": value & mask(width)}
			want := uint64(bits.OnesCount64(value & mask(width)))
			if got := lanes.eval(env); got != want {
				t.Fatalf("width %d, x=%#x: the lane sum is %d, want %d", width, value, got, want)
			}
			if got := spelled.eval(env); got != want {
				t.Fatalf("width %d, x=%#x: the spelled count is %d, want %d", width, value, got, want)
			}
		}
	}
}

// The spelling is the sequence's alone: the count of a word moved in by
// `fmov`, counted by `cnt` at 8b, and summed by `addv` is the `cnt` term at
// the last move; a vector that came from anywhere else keeps its lanes.
func TestPopcountSequenceIsSpelledAsTheWordsCount(t *testing.T) {
	for _, c := range []struct {
		name, signature, body, asm string
		want                       VerdictKind
		same                       bool
	}{
		{"u32", "f: (x: u32) -> u32", "arm64.cnt32(x)",
			"  bind w0 = x\n  clobber x0, v16\n  fmov s16, w0\n  cnt v16.8b, v16.8b\n  addv b16, v16.8b\n  umov w0, v16.b[0]\n  ret", VerdictProven, true},
		{"u64", "f: (x: u64) -> u64", "arm64.cnt64(x)",
			"  bind x0 = x\n  clobber x0, v16\n  fmov d16, x0\n  cnt v16.8b, v16.8b\n  addv b16, v16.8b\n  umov w0, v16.b[0]\n  ret", VerdictProven, true},
		// Beside a product of two unknowns the diagrams cannot decide, the
		// body is still one term on both sides.
		{"beside a product", "f: (x: u64, y: u64) -> u64", "x * y + arm64.cnt64(x ^ y)",
			"  bind x0 = x\n  bind x1 = y\n  clobber x0, x9, x10, v16\n  eor x9, x0, x1\n  mul x10, x0, x1\n  fmov d16, x9\n  cnt v16.8b, v16.8b\n  addv b16, v16.8b\n  umov w9, v16.b[0]\n  add x0, x10, x9\n  ret", VerdictProven, true},
		// A count of the wrong word is a mismatch, not a proof.
		{"the wrong word", "f: (x: u64, y: u64) -> u64", "arm64.cnt64(x)",
			"  bind x0 = x\n  bind x1 = y\n  clobber x0, v16\n  fmov d16, x1\n  cnt v16.8b, v16.8b\n  addv b16, v16.8b\n  umov w0, v16.b[0]\n  ret", VerdictMismatch, false},
		// Half the lanes: `addv` over the low four bytes of a 64-bit word
		// is not the word's count.
		{"another lane", "f: (x: u64) -> u64", "arm64.cnt64(x)",
			"  bind x0 = x\n  clobber x0, v16\n  fmov d16, x0\n  cnt v16.8b, v16.8b\n  addv b16, v16.8b\n  umov w0, v16.b[1]\n  ret", VerdictMismatch, false},
	} {
		t.Run(c.name, func(t *testing.T) {
			verdict := verifyCase(t, c.signature, c.body, c.asm)
			if verdict.Kind != c.want {
				t.Fatalf("verdict %s, want %s: %s", verdict.Kind, c.want, verdict.Message)
			}
			if c.same && !strings.Contains(verdict.Message, "the same term on both sides") {
				t.Errorf("want the same term on both sides: %s", verdict.Message)
			}
		})
	}
}
