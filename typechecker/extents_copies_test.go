package typechecker

import (
	"slices"
	"sort"
	"testing"
)

// provenAfterCheck checks source and returns the containers of the element
// accesses that end proven, sorted, with the count of refinement
// constructions that keep their guard and that lost it.
func provenAfterCheck(t *testing.T, source string) (containers []string, guarded, discharged int) {
	t.Helper()
	tc := setupTypeChecker(source)
	tc.CheckProgram(parseProgram(source))
	if errs := tc.Errors(); len(errs) != 0 {
		t.Fatalf("typecheck failed: %v\n%s", errs, source)
	}
	for _, proof := range tc.IndexProofs() {
		containers = append(containers, proof.Container)
	}
	sort.Strings(containers)
	guarded, discharged = tc.RefinementConstructions()
	return containers, guarded, discharged
}

// deferLoop is a loop body that runs once: it defers one statement and
// then reaches the exit.
func deferLoop(deferred, exit string) string {
	return "  n: u32 = 0\n  while n < u32(1) {\n    defer " + deferred + "\n    " + exit + "\n    n = n + u32(1)\n  }\n"
}

// The parser copies a statement to several places and the copies keep one
// source position: a deferred statement goes before every exit of its block
// and stays at the block's end, and the rest of a block goes into every arm
// that does not return (docs/spec/10-syntax.md sections 2e and 4b). A proof
// is recorded by position, so it stands only when every copy has one
// (docs/spec/50-borrowing.md, "One position, several copies"). In each
// program below one copy of the access to s runs under a guard and another
// does not. The proof of the guarded copy used to remove the check of both
// (review: redteam-memory-safety MS-3).
func TestProofByPositionNeedsEveryCopy(t *testing.T) {
	const guarded = "i < len(s) ? { break }"
	tests := []struct {
		name   string
		source string
	}{
		// Every statement form a defer takes.
		{"deferred store", "poke: (s: [*]u8, i: u32): () {\n" + deferLoop("s[i] = 9", guarded) + "}\n"},
		{"deferred assignment", "peek: (s: []u8, i: u32): u32 {\n  t: u32 = 0\n" + deferLoop("t = t + u32(s[i])", guarded) + "  t\n}\n"},
		{"deferred call", "SINK: u32 = 0\nnote: (b: u8): () { SINK = SINK + u32(b) }\n" +
			"peek: (s: []u8, i: u32): () {\n" + deferLoop("note(s[i])", guarded) + "}\n"},
		{"deferred discard", "peek: (s: []u8, i: u32): () {\n" + deferLoop("_ = s[i]", guarded) + "}\n"},
		{"deferred vector store", "fill: (s: [*]u8, i: u32): () {\n" +
			deferLoop("simd.store_u8x16(s, i, simd.splat_u8x16(u8(7)))", "len(s) >= u32(16) && i <= len(s) - u32(16) ? { break }") + "}\n"},
		// Every exit that takes a copy. Oak has no `continue`.
		{"return inside the loop", "poke: (s: [*]u8, i: u32): () {\n" + deferLoop("s[i] = 9", "i < len(s) ? { return }") + "}\n"},
		{"return outside a loop", `COUNT: u32 = 0
poke: (s: [*]u8, i: u32): () {
  defer s[i] = 9
  i < len(s) ? { return }
  COUNT = COUNT + u32(1)
}
`},
		{"return from a nested loop", `poke: (s: [*]u8, i: u32, c: Bool): () {
  n: u32 = 0
  while n < u32(1) {
    defer s[i] = 9
    i < len(s) ? {
      m: u32 = 0
      while m < u32(1) {
        c ? { return }
        m = m + u32(1)
      }
    }
    n = n + u32(1)
  }
}
`},
		{"defer in a nested loop", `poke: (s: [*]u8, i: u32): () {
  o: u32 = 0
  while o < u32(1) {
    n: u32 = 0
    while n < u32(1) {
      defer s[i] = 9
      i < len(s) ? { break }
      n = n + u32(1)
    }
    o = o + u32(1)
  }
}
`},
		{"defer in a bare block", `poke: (s: [*]u8, i: u32): () {
  n: u32 = 0
  while n < u32(1) {
    {
      defer s[i] = 9
      i < len(s) ? { break }
    }
    n = n + u32(1)
  }
}
`},
		// The unguarded copy is checked first and the guarded one after it.
		{"guard after the exit", "poke: (s: [*]u8, i: u32, c: Bool): () {\n" + deferLoop("s[i] = 9", "c ? { break }\n    assert(i < len(s))") + "}\n"},
		// No defer: the statement after the conditional is copied into both
		// arms that do not return, and only one of them is under the guard.
		{"rest of a block after a return", `get: (s: []u8, i: u32, c: Bool): u8 {
  i < len(s) ? { c ? { return u8(7) } | {} } | {}
  s[i]
}
`},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			proven, _, _ := provenAfterCheck(t, test.source)
			if slices.Contains(proven, "s") {
				t.Fatalf("an access with an unguarded copy was proven (%v):\n%s", proven, test.source)
			}
		})
	}
}

// When every copy is proven the check still goes: a guard around the loop
// dominates the copy before the break and the copy at the end of the body,
// and a single access under its guard is proven as before.
func TestProofByPositionStandsWhenEveryCopyIsProven(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{"both copies of a deferred store", "poke: (s: [*]u8, i: u32): () {\n  i < len(s) ? {\n" + deferLoop("s[i] = 9", "n == u32(0) ? { break }") + "  }\n}\n"},
		{"both copies after a return", `get: (s: []u8, i: u32, c: Bool, d: Bool): u8 {
  i < len(s) ? {
    c ? { d ? { return u8(7) } | {} } | {}
    s[i]
  } | u8(0)
}
`},
		{"one access", "get: (s: []u8, i: u32): u8 = i < len(s) ? s[i] | u8(0)\n"},
		{"the counted loop", `sum: (s: []u8): u32 {
  t: u32 = 0
  i: u32 = 0
  while i < len(s) {
    t = t + u32(s[i])
    i = i + u32(1)
  }
  t
}
`},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, test.source); !slices.Equal(proven, []string{"s"}) {
				t.Fatalf("proven = %v, want [s]:\n%s", proven, test.source)
			}
		})
	}
}

// A refinement construction is discharged by position too
// (typechecker/refinements.go). `Slot(i)` in a deferred call is copied
// before the break under `i < 4` and to the end of the loop body, where
// nothing bounds i: the guard stays in both. Under a guard around the loop
// both copies are discharged. `TABLE[i]` with i: Slot is one access with a
// real proof and keeps it.
func TestRefinementDischargeByPositionNeedsEveryCopy(t *testing.T) {
	const prelude = "Slot: type = u16 where value < u16(4)\nTABLE: [4]u8 = [4]u8{ 1, 2, 3, 4 }\nget: (i: Slot): u8 = TABLE[i]\n" +
		"SINK: u32 = 0\nnote: (s: Slot): () { SINK = SINK + u32(get(s)) }\n"
	unguarded := prelude + "peek: (i: u16): () {\n" + deferLoop("note(Slot(i))", "i < u16(4) ? { break }") + "}\n"
	proven, guarded, discharged := provenAfterCheck(t, unguarded)
	if guarded != 1 || discharged != 0 {
		t.Fatalf("guarded = %d, discharged = %d, want 1 and 0: the copy at the end of the body has no guard\n%s", guarded, discharged, unguarded)
	}
	if !slices.Equal(proven, []string{"TABLE"}) {
		t.Fatalf("proven = %v, want [TABLE]: an index of a refined type is in range", proven)
	}

	everyCopy := prelude + "peek: (i: u16): () {\n  i < u16(4) ? {\n" + deferLoop("note(Slot(i))", "n == u32(0) ? { break }") + "  }\n}\n"
	if _, guarded, discharged := provenAfterCheck(t, everyCopy); guarded != 0 || discharged != 1 {
		t.Fatalf("guarded = %d, discharged = %d, want 0 and 1: both copies are under i < 4\n%s", guarded, discharged, everyCopy)
	}
}
