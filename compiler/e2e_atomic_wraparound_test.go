package compiler

import (
	"fmt"
	"testing"
)

// A read-modify-write wraps at the carrier's width in every realization
// (docs/spec/65-machine-memory.md section 8, docs/spec/89-atomic.md section
// 4): an `Atomic[u8]` holding 255 holds 0 after a fetch-add of 1. The
// interpreter keeps every cell in an int64 and used to leave the sum
// unwrapped, so the same program read 256 there and 0 in compiled code.
func TestE2EAtomicFetchAddWrapsAtTheCarrierWidth(t *testing.T) {
	for _, tc := range []struct {
		carrier, start, operand, operation string
		want                               int
	}{
		{"u8", "255", "1", "fetch_add", 0},
		{"u8", "250", "10", "fetch_add", 4},
		{"u16", "65535", "2", "fetch_add", 1},
		{"i8", "127", "1", "fetch_add", 128}, // -128, read back through its bits
		{"u8", "0", "1", "fetch_sub", 255},
		{"u16", "1", "3", "fetch_sub", 254}, // 65534, low byte
	} {
		t.Run(tc.carrier+"_"+tc.operation+"_"+tc.start, func(t *testing.T) {
			read := "atomic_load_relaxed(cell)"
			switch tc.carrier {
			case "u8":
				read = "u32(" + read + ")"
			case "u16":
				read = "u32(" + read + ") & u32(255)"
			case "i8":
				read = "u32(u8_bits_i8(" + read + "))"
			}
			program := fmt.Sprintf(`
cell: Atomic[%[1]s]

main: (): i32 {
  atomic_store_relaxed(cell, %[1]s(%[2]s))
  prior: %[1]s = atomic_%[4]s_relaxed(cell, %[1]s(%[3]s))
  assert(prior == %[1]s(%[2]s))
  i32_bits_u32(%[5]s)
}
`, tc.carrier, tc.start, tc.operand, tc.operation, read)
			if got := interpretChecked(t, program); got != int64(tc.want) {
				t.Errorf("interpreter: %d, want %d", got, tc.want)
			}
			if code, abnormal := buildAndRun(t, "atomic_wrap", program); abnormal || code != tc.want {
				t.Errorf("C backend: exit (%d, abnormal=%v), want %d", code, abnormal, tc.want)
			}
		})
	}
}
