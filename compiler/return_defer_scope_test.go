package compiler

import (
	"fmt"
	"strings"
	"testing"
)

// Mark decimal digits so the result distinguishes evaluations before and
// after a source return, including deferred effects.
const returnTracePrelude = `
trace: i32 = 0
mark: (digit: i32): i32 { trace = trace * 10 + digit; digit }
sum: (a: i32, b: i32, c: i32): i32 = a + b + c
`

func TestLoopReturnRunsReachedDefersInSourceOrder(t *testing.T) {
	// Enumerate four registration slots around five return points. Each
	// function runs once; the independent expected trace uses a LIFO stack.
	var source strings.Builder
	source.WriteString(returnTracePrelude)
	var main strings.Builder
	main.WriteString("main: (): i32 {\n")
	for mask := 0; mask < 16; mask++ {
		for stop := 0; stop <= 4; stop++ {
			name := fmt.Sprintf("exit_%d_%d", mask, stop)
			fmt.Fprintf(&source, "%s: (): i32 { while true {\n", name)
			var active []int
			for i := 0; i <= 4; i++ {
				if i == stop {
					source.WriteString("  true ? { return mark(7) }\n")
				}
				if i < 4 && mask&(1<<i) != 0 {
					fmt.Fprintf(&source, "  defer _ = mark(%d)\n", i+1)
					if i < stop {
						active = append(active, i+1)
					}
				}
				source.WriteString("  _ = 0\n")
			}
			source.WriteString("  break\n }\n 0\n}\n")
			want := 7
			for i := len(active) - 1; i >= 0; i-- {
				want = want*10 + active[i]
			}
			fmt.Fprintf(&main, " trace = 0\n assert(%s() == 7 && trace == %d)\n", name, want)
		}
	}
	main.WriteString(" 42\n}")
	src := source.String() + main.String()
	if got := interpretChecked(t, src); got != 42 {
		t.Fatalf("interpreter: %d", got)
	}
	if got := buildAndReturn(t, "deferred_return_corpus", src); got != 42 {
		t.Fatalf("C: %d", got)
	}
}

func TestBreakDrainsReachedBlockDefers(t *testing.T) {
	source := returnTracePrelude + `
main: (): i32 {
  while true {
    defer _ = mark(1)
    defer _ = mark(2)
    break
    defer _ = mark(9)
  }
  assert(trace == 21)
  trace = 0
  while true {
    defer _ = mark(1)
    true ? {
      defer _ = mark(2)
      break
      defer _ = mark(9)
    }
    defer _ = mark(8)
  }
  assert(trace == 21)
  42
}`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "break_cleanup", source); got != 42 {
		t.Fatalf("C returned %d", got)
	}
}
