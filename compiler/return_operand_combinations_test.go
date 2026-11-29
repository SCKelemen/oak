package compiler

import (
	"strconv"
	"strings"
	"testing"
)

// Each pair of low bits selects an operand's branch and whether that branch
// exits. The two high bits can exit from the store value and the loop guard.
// Compare all inputs with a source-order reference that stops at the first exit.
func TestReturnOperandCombinations(t *testing.T) {
	const function = `
bit: (n: u32, mask: u32): Bool = (n & mask) != u32(0)
exercise: (n: u32): i32 {
  vals := [3]i32{
    bit(n, u32(1))  ? { bit(n, u32(2))  ? { return mark(7) }; mark(1) } | mark(2),
    bit(n, u32(4))  ? { bit(n, u32(8))  ? { return mark(8) }; mark(3) } | mark(4),
    bit(n, u32(16)) ? { bit(n, u32(32)) ? { return mark(9) }; mark(5) } | mark(6)
  }
  dst := [1]i32{0}
  dst[mark(0)] = bit(n, u32(64)) ? { return mark(7) } | mark(8)
  while (bit(n, u32(128)) ? { return mark(9) } | false) { _ = mark(4) }
  vals[0] + vals[1] + vals[2] + dst[0]
}
`
	expected := func(bits int) (int, int) {
		total, trace := 0, 0
		for i := range 3 {
			choice := bits >> (2 * i) & 3
			if choice == 3 {
				value := 7 + i
				return value, 10*trace + value
			}
			value := 2*i + 2
			if choice == 1 {
				value--
			}
			trace, total = trace*10+value, total+value
		}
		trace *= 10 // the index is evaluated before the store value
		if bits&64 != 0 {
			return 7, trace*10 + 7
		}
		trace = trace*10 + 8
		if bits&128 != 0 {
			return 9, trace*10 + 9
		}
		return total + 8, trace
	}
	var values, traces []string
	for bits := range 256 {
		value, trace := expected(bits)
		values = append(values, strconv.Itoa(value))
		traces = append(traces, strconv.Itoa(trace))
	}
	source := returnTracePrelude + function + "main: (): i32 {\n" +
		"values := [256]i32{" + strings.Join(values, ",") + "}\n" +
		"traces := [256]i32{" + strings.Join(traces, ",") + "}\n" + `
  i: u32 = u32(0)
  while i < u32(256) {
    trace = 0
    assert(exercise(i) == values[i] && trace == traces[i])
    i = i + u32(1)
  }
  42
}`
	if got := interpretChecked(t, source); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got := buildAndReturn(t, "return_combinations", source); got != 42 {
		t.Fatalf("compiled program returned %d", got)
	}
	t.Run("mixed ARM64", func(t *testing.T) {
		requireArm64Host(t)
		comp := New().WithSource("return_combinations.oak", source).WithNativeBodies().WithNativeAsm()
		if _, code, abnormal := buildAndRunFrom(t, "return_combinations_mixed", comp); abnormal || code != 42 {
			t.Fatalf("mixed program returned %d, abnormal=%t", code, abnormal)
		}
	})
}
