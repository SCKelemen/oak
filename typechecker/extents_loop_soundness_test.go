package typechecker

import (
	"slices"
	"testing"
)

func TestMutatedLengthAliasInLoopStaysChecked(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{
			name: "i < n where n grows in loop",
			source: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while i < n {
    t = t + u32(v[i])
    i = i + u32(1)
    n = n + u32(1)
  }
  t
}`,
		},
		{
			name: "n > i reversed where n grows in loop",
			source: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while n > i {
    t = t + u32(v[i])
    i = i + u32(1)
    n = n + u32(1)
  }
  t
}`,
		},
		{
			name: "n >= k upper bound where n grows in loop",
			source: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  k: u32 = 0
  t: u32 = 0
  while n >= k {
    i: u32 = 0
    while i < k {
      t = t + u32(v[i])
      i = i + u32(1)
    }
    n = n + u32(1)
    k = k + u32(1)
  }
  t
}`,
		},
		{
			name: "n mutated inside array literal in loop",
			source: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while i < n {
    t = t + u32(v[i])
    q: [1]u32 = [1]u32{ i == u32(0) ? { n = n + u32(4); u32(1) } | u32(0) }
    t = t + q[0]
    i = i + u32(1)
  }
  t
}`,
		},
		{
			name: "same-length alias mutated in loop",
			source: `poke: (v: []u8, w: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while n == len(w) && i < len(w) {
    t = t + u32(v[i])
    n = len(w)
    i = i + u32(1)
  }
  t
}`,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, tc.source); slices.Contains(proven, "v") {
				t.Fatalf("v[i] was proven despite mutated length alias (%v):\n%s", proven, tc.source)
			}
		})
	}
}

func TestWhileBoolBindingDoesNotKeepStaleFacts(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{
			name: "while ok bound via length alias",
			source: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  ok: Bool = i < n
  t: u32 = 0
  while ok {
    t = t + u32(v[i])
    i = i + u32(1)
    i == u32(8) ? { ok = false }
  }
  t
}`,
		},
		{
			name: "while ok bound directly to i < len(v)",
			source: `poke: (v: []u8): u32 {
  i: u32 = 0
  ok: Bool = i < len(v)
  t: u32 = 0
  while ok {
    t = t + u32(v[i])
    i = i + u32(1)
    i == u32(8) ? { ok = false }
  }
  t
}`,
		},
		{
			name: "while ok copied to ok2",
			source: `poke: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  ok: Bool = i < n
  ok2: Bool = ok
  t: u32 = 0
  while ok2 {
    t = t + u32(v[i])
    i = i + u32(1)
    i == u32(8) ? { ok2 = false }
  }
  t
}`,
		},
		{
			name: "while ok bound via literal upper bound",
			source: `poke: (v: [4]u8, n: u32): u32 {
  t: u32 = 0
  n <= u32(4) ? {
    i: u32 = 0
    ok: Bool = i < n
    while ok {
      t = t + u32(v[i])
      i = i + u32(1)
      i == u32(8) ? { ok = false }
    }
  } | {}
  t
}`,
		},
		{
			name: "ok overwritten inside while condition before ok",
			source: `poke: (v: []u8): u32 {
  i: u32 = 6
  ok: Bool = i < len(v)
  n: u32 = 0
  t: u32 = 0
  while (n == u32(0) ? { ok = true; true } | false) && ok {
    t = t + u32(v[i])
    n = n + u32(1)
  }
  t
}`,
		},
		{
			name: "ok remembers global index mutated by call in loop",
			source: `IDX: u32 = 0
bump: (): () { IDX = u32(6) }
poke: (v: []u8): u32 {
  ok: Bool = IDX < len(v)
  n: u32 = 0
  t: u32 = 0
  while ok && n < u32(2) {
    t = t + u32(v[IDX])
    bump()
    n = n + u32(1)
  }
  t
}`,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, tc.source); slices.Contains(proven, "v") {
				t.Fatalf("v access was proven through stale Bool binding (%v):\n%s", proven, tc.source)
			}
		})
	}
}

func TestConjunctionMutationsKillFacts(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{
			name: "right conjunct mutates index bounded by left",
			source: `peek: (v: []u8): u8 {
  i: u32 = 0
  (i < len(v) && (true ? { i = u32(6); true } | false)) ? v[i] | u8(0)
}`,
		},
		{
			name: "left conjunct overwrites Bool binding used on right",
			source: `peek: (v: []u8): u8 {
  i: u32 = 6
  ok: Bool = i < len(v)
  ((true ? { ok = true; true } | false) && ok) ? v[i] | u8(0)
}`,
		},
		{
			name: "left conjunct mutates length alias used on right",
			source: `peek: (v: []u8): u8 {
  n: u32 = len(v)
  i: u32 = 6
  ((true ? { n = u32(10); true } | false) && i < n) ? v[i] | u8(0)
}`,
		},
		{
			name: "left conjunct calls program function before global Bool fact",
			source: `IDX: u32 = 0
bump: (): u32 { IDX = u32(6); u32(0) }
peek: (v: []u8): u8 {
  ok: Bool = IDX < len(v)
  (bump() == u32(0) && ok) ? v[IDX] | u8(0)
}`,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, tc.source); slices.Contains(proven, "v") {
				t.Fatalf("v[i] was proven across a mutating conjunction (%v):\n%s", proven, tc.source)
			}
		})
	}
}

func TestGlobalIndexKilledByExpressionCalls(t *testing.T) {
	const prelude = `IDX: u32 = 0
bump: (): u32 { IDX = u32(6); u32(0) }
cap: (): u32 { IDX = u32(6); u32(0) }
take: (x: u32, y: u8): u32 = x + u32(y)
`
	tests := []struct {
		name   string
		source string
	}{
		{
			name:   "call before index in non-block conditional arm",
			source: prelude + `peek: (a: [4]u8): u32 = IDX < u32(4) ? bump() + u32(a[IDX]) | u32(0)`,
		},
		{
			name:   "call named cap in non-block arm",
			source: prelude + `peek: (a: [4]u8): u32 = IDX < u32(4) ? cap() + u32(a[IDX]) | u32(0)`,
		},
		{
			name:   "call as earlier argument before indexed argument",
			source: prelude + `peek: (a: [4]u8): u32 = IDX < u32(4) ? take(bump(), a[IDX]) | u32(0)`,
		},
		{
			name:   "call in LHS of && before indexed RHS",
			source: prelude + `peek: (a: [4]u8): Bool = IDX < u32(4) ? (bump() == u32(0) && a[IDX] == u8(1)) | false`,
		},
		{
			name: "call as earlier array literal element",
			source: prelude + `peek: (a: [4]u8): u32 {
  IDX < u32(4) ? ([2]u32{ bump(), u32(a[IDX]) })[1] | u32(0)
}`,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, tc.source); slices.Contains(proven, "a") {
				t.Fatalf("a[IDX] was proven after a program call (%v):\n%s", proven, tc.source)
			}
		})
	}
}

func TestSignedMidpointOverflowStaysChecked(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{
			name: "i8 negative low wraps hi - lo to positive out-of-range midpoint",
			source: `peek: (lo: i8): u8 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  hi: i8 = i8(4)
  lo < hi ? {
    mid: i8 = lo + (hi - lo) / i8(2)
    mid >= i8(0) ? a[mid] | u8(0)
  } | u8(0)
}`,
		},
		{
			name: "i32 negative low wraps hi - lo",
			source: `peek: (lo: i32): u8 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  hi: i32 = 4
  lo < hi ? {
    mid: i32 = lo + (hi - lo) / 2
    mid >= 0 ? a[mid] | u8(0)
  } | u8(0)
}`,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, tc.source); slices.Contains(proven, "a") {
				t.Fatalf("signed midpoint access was proven despite potential overflow (%v):\n%s", proven, tc.source)
			}
		})
	}
}

func TestSoundLoopAndMidpointElisionsRemainProven(t *testing.T) {
	tests := []struct {
		name      string
		container string
		source    string
	}{
		{
			name:      "canonical immutable length alias loop",
			container: "v",
			source: `sum: (v: []u8): u32 {
  n: u32 = len(v)
  i: u32 = 0
  t: u32 = 0
  while i < n {
    t = t + u32(v[i])
    i = i + u32(1)
  }
  t
}`,
		},
		{
			name:      "Bool binding with invariant participants in loop",
			container: "v",
			source: `sum: (v: []u8, n: u32): u32 {
  ok: Bool = n <= len(v)
  i: u32 = 0
  t: u32 = 0
  while i < n && ok {
    t = t + u32(v[i])
    ok = t < u32(1000)
    i = i + u32(1)
  }
  t
}`,
		},
		{
			name:      "unsigned binary search midpoint",
			container: "keys",
			source: `search: (keys: []u64, target: u64): u32 {
  lo: u32 = 0
  hi: u32 = len(keys)
  while lo < hi {
    mid: u32 = lo + (hi - lo) / u32(2)
    keys[mid] < target ? { lo = mid + u32(1) } | { hi = mid }
  }
  lo
}`,
		},
		{
			name:      "non-negative signed midpoint",
			container: "a",
			source: `peek: (lo: i32): u8 {
  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  hi: i32 = 4
  lo >= 0 && lo < hi ? {
    mid: i32 = lo + (hi - lo) / 2
    mid >= 0 ? a[mid] | u8(0)
  } | u8(0)
}`,
		},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if proven, _, _ := provenAfterCheck(t, tc.source); !slices.Contains(proven, tc.container) {
				t.Fatalf("proven = %v, want %q:\n%s", proven, tc.container, tc.source)
			}
		})
	}
}
