package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The control skeleton in the solver written in Oak (prove/solver/driver.oak
// skeleton_in_oak, the twin of asm/skeleton.go): a binary search over four
// u32 elements exceeds the node budget at every unwinding, and its range
// claim holds by the search's control alone. The Oak lowering decides it
// over the skeleton on the default path and in the shell (--solver self),
// and the Go decider agrees on both. The law stays out of spec/oak: both
// concrete races spend the whole node budget before the skeleton runs,
// several seconds the law suite would pay on every run.
func TestOakSolverDecidesOverTheControlSkeleton(t *testing.T) {
	file := filepath.Join(t.TempDir(), "search4.oak")
	if err := os.WriteFile(file, []byte(search4Source), 0o644); err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		args  []string
		agree string
	}{
		{[]string{"prove", file}, "lowered and decided in Oak); the Go lowering and decider agree"},
		{[]string{"prove", "--solver", "self", "--cross", "go", file}, "the Go ladder agrees on 1 of 1 rows"},
	} {
		code, text := oak(t, c.args...)
		if code != 0 || !strings.Contains(text, "decided   search4_range: at the bit level over the control skeleton (") || !strings.Contains(text, c.agree) || strings.Contains(text, "disagrees") {
			t.Fatalf("oak %s: exit %d:\n%s", strings.Join(c.args, " "), code, text)
		}
	}
}

const search4Source = `search4: (xs: [4]u32, key: u32): u32 = {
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

main: (): i32 = 0
`
