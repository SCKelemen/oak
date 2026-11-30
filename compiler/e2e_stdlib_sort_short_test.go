package compiler

import (
	"cmp"
	"encoding/binary"
	"slices"
	"testing"
)

// The two packed keys straddle the sign bit. The low byte varies across
// cases and is unique within each input, making every swapped tie visible.
const shortRecordDriver = `package main
import("sort")
import("endian")
import("host")
by_key: (a: u32, b: u32): Ordering {
  x: u32 = a >> u32(8)
  y: u32 = b >> u32(8)
  x < y ? .Less | (x == y ? .Equal | .Greater)
}
main: (): i32 {
  rows: [18]u32
  scratch: [1]u32 = [12345]
  output: [64]u8
  n: u32 = 0
  while n <= u32(16) {
    mask: u32 = 0
    while mask < (u32(1) << n) {
      rows[0] = 17
      rows[n+u32(1)] = 19
      i: u32 = 0
      while i < n {
        key: u32 = ((mask >> i) & u32(1)) == u32(0) ? u32(0x7fffff00) | u32(0x80000000)
        rows[i+u32(1)] = key | ((mask ^ i) & u32(255))
        i = i+u32(1)
      }
      result: Result[u32, sort.SortError] = sort.sort_stable_by(span(&rows)[1:n+u32(1)], span(&scratch)[0:mask & u32(1)], by_key)
      assert(result ? | .Ok(k) => k == n | _ => false)
      assert(rows[0] == u32(17) && rows[n+u32(1)] == u32(19) && scratch[0] == u32(12345))
      i = u32(0)
      while i < n {
        written: Result[u32, endian.Error] = endian.write_u32_le(span(&output), u32(4)*i, rows[i+u32(1)])
        assert(written ? | .Ok(k) => k == u32(4) | _ => false)
        i = i+u32(1)
      }
      assert(host.host_write_all(host.host_stdout(), view(&output)[0:n*u32(4)]))
      mask = mask+u32(1)
    }
    n = n+u32(1)
  }
  0
}`

func TestE2EStdlibSortStableByShortExhaustive(t *testing.T) {
	dir := writeModule(t, map[string]string{"oak.mod": "module example.com/shortsort\n", "main.oak": shortRecordDriver})
	output, code, abnormal := buildAndRunFrom(t, "shortsort", New().WithPackageDir(dir))
	if abnormal || code != 0 {
		t.Fatalf("short sort exited %d (abnormal %v)", code, abnormal)
	}
	data := []byte(output)
	var rows [16]uint32
	for n := 0; n <= len(rows); n++ {
		for mask := range 1 << n {
			batch := rows[:n]
			for i := range batch {
				key := uint32(0x7fffff + ((mask >> i) & 1))
				batch[i] = key<<8 | uint32((mask^i)&255)
			}
			slices.SortStableFunc(batch, func(a, b uint32) int { return cmp.Compare(a>>8, b>>8) })
			for i, want := range batch {
				if len(data) < 4 {
					t.Fatalf("truncated output at length %d, mask %x, index %d", n, mask, i)
				}
				if got := binary.LittleEndian.Uint32(data); got != want {
					t.Fatalf("length %d, mask %x, index %d: Oak %#08x, Go %#08x", n, mask, i, got, want)
				}
				data = data[4:]
			}
		}
	}
	if len(data) != 0 {
		t.Fatalf("unexpected trailing %d bytes", len(data))
	}
}
