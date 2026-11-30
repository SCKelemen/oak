package prove

import (
	"strings"
	"testing"
)

// A data-dependent loop in a theorem (docs/spec/125-verification.md, the
// decided row): the bit level unrolls it to 4, 16, then 64 iterations,
// each running the body under the loop's condition, and proves that the
// loop has exited by the last before the unrolled loop stands for the
// loop. The parameters are u32 words and arrays of them, past the
// exhaustive rung's domain, so these rows are the bit level's.
func TestDataDependentLoopsUnwound(t *testing.T) {
	src := `
scan: (a: [4]u32, key: u32): u32 = {
  i: u32 = 0
  while i < u32(4) && a[i] != key { i = i + u32(1) }
  i
}

search2: (xs: [2]u32, key: u32): u32 = {
  lo: u32 = 0
  hi: u32 = 2
  found: u32 = 2
  while lo < hi {
    mid: u32 = lo + ((hi - lo) >> u32(1))
    v: u32 = xs[mid]
    v == key ? {
      found = mid
      lo = hi
    } | {
      v < key ? { lo = mid + u32(1) } | { hi = mid }
    }
  }
  found
}

scan_hit: theorem (a: [4]u32, key: u32) { scan(a, key) >= u32(4) || a[scan(a, key)] == key }

search_range: theorem (a: [2]u32, key: u32) { search2(a, key) <= u32(2) }

search_hit: theorem (a: [2]u32, key: u32) {
  at: u32 = search2(a, key)
  at >= u32(2) || a[at] == key
}

halving: theorem (x: u32) {
  y: u32 = x & u32(65535)
  while y > u32(10) { y = y / u32(2) }
  y <= u32(10)
}

nested: theorem (x: u32) {
  y: u32 = x & u32(7)
  total: u32 = 0
  while y > u32(0) {
    z: u32 = y
    while z > u32(0) { z = z - u32(1); total = total + u32(1) }
    y = y - u32(1)
  }
  total <= u32(28)
}

halving_false: theorem (x: u32) {
  y: u32 = x & u32(65535)
  while y > u32(10) { y = y / u32(2) }
  y < u32(5)
}

trap_in_loop: theorem (x: u32) {
  y: u32 = x & u32(15)
  while y > u32(10) {
    z: u32 = u32(100) / (y - u32(12))
    y = y - u32(1)
  }
  true
}

countdown: theorem (x: u32) {
  y: u32 = x
  while y > u32(0) { y = y - u32(1) }
  y == u32(0)
}

search4: (xs: [4]u32, key: u32): u32 = {
  lo: u32 = 0
  hi: u32 = 4
  found: u32 = 4
  while lo < hi {
    mid: u32 = lo + ((hi - lo) >> u32(1))
    v: u32 = xs[mid]
    v == key ? {
      found = mid
      lo = hi
    } | {
      v < key ? { lo = mid + u32(1) } | { hi = mid }
    }
  }
  found
}

search4_range: theorem (a: [4]u32, key: u32) { search4(a, key) <= u32(4) }

search4_hit: theorem (a: [4]u32, key: u32) {
  at: u32 = search4(a, key)
  at >= u32(4) || a[at] == key
}

stepped: theorem (x: u32, y: u32) {
  i: u32 = 0
  while i < u32(16) { i = i + ((x * y) | u32(1)) }
  i >= u32(16)
}

main: (): i32 = 0
`
	results, err := Theorems(check(t, src), 0)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]Status{
		"scan_hit": Decided, "search_range": Decided, "search_hit": Decided, "halving": Decided, "nested": Decided,
		"halving_false": Refuted, "trap_in_loop": Refuted,
		// It exits for every x, past 64 iterations for most: the bit
		// level cannot show it, so the row is open there.
		"countdown": Open,
		// It exits within three iterations whatever its comparisons say,
		// and its result is one of its midpoints: past the node budget,
		// both the check that it has exited by four and the claim hold
		// over the control skeleton (asm/skeleton.go).
		"search4_range": Decided,
		// The exit check holds over the skeleton too, but the claim relates
		// the result to the array's values, which the skeleton forgets,
		// and the concrete diagram exceeds the budget.
		"search4_hit": Open,
		// Refuted at four iterations (an even product steps by one), the
		// loop is unrolled to sixteen, where the check needs the product's
		// diagram and exceeds the budget; it is not unrolled further.
		"stepped": Open,
	}
	if len(results) != len(want) {
		t.Fatalf("got %d results, want %d: %+v", len(results), len(want), results)
	}
	for _, r := range results {
		if r.Status != want[r.Name] {
			t.Errorf("%s: status %s (%s), want %s", r.Name, r.Status, r.Detail, want[r.Name])
			continue
		}
		switch r.Name {
		case "halving_false":
			if !strings.HasPrefix(r.Detail, "counterexample x=") {
				t.Errorf("%s: detail %q, want a counterexample", r.Name, r.Detail)
			}
		case "trap_in_loop":
			if !strings.HasPrefix(r.Detail, "the body traps at x=") {
				t.Errorf("%s: detail %q, want the trap's input", r.Name, r.Detail)
			}
		case "countdown":
			if !strings.Contains(r.Detail, "a loop may run more than 64 iterations") {
				t.Errorf("%s: detail %q, want the unwinding named", r.Name, r.Detail)
			}
		case "search4_range":
			if !strings.Contains(r.Detail, "at the bit level over the control skeleton") {
				t.Errorf("%s: detail %q, want the control skeleton's proof", r.Name, r.Detail)
			}
		case "search4_hit":
			if strings.Contains(r.Detail, "loop") || !strings.Contains(r.Detail, "exceeded its node budget") {
				t.Errorf("%s: detail %q, want the claim's budget with the loop discharged", r.Name, r.Detail)
			}
		case "stepped":
			if !strings.Contains(r.Detail, "could not show that every loop exits within 16 iterations") || !strings.Contains(r.Detail, "node budget") {
				t.Errorf("%s: detail %q, want the check's budget at 16 iterations", r.Name, r.Detail)
			}
		default:
			if !strings.Contains(r.Detail, "bit level") {
				t.Errorf("%s: detail %q, want the bit level's", r.Name, r.Detail)
			}
		}
	}
}
