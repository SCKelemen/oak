package compiler

import (
	"bytes"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// The high nibble identifies the run. The low nibble identifies the
// original record, so comparing the entire prefix checks stability.
const dedupDriver = `package main
import(std)
import("host")
import("sort")
same_key: (left: u8, right: u8): Bool = (left >> u8(4)) == (right >> u8(4))
main: (): i32 {
  rows: [9]u8
  keys: [9]u8
  output: [16]u8
  n: u32 = 0
  cases: u32 = 1
  while n <= u32(7) {
    code: u32 = 0
    while code < cases {
      rest: u32 = code
      rows[0] = 255
      rows[n+u32(1)] = 254
      i: u32 = 0
      while i < n {
        key: u8 = u8_trunc_u32(rest % u32(3))
        keys[i + u32(1)] = key
        rows[i + u32(1)] = (key << u8(4)) | u8_trunc_u32(i)
        rest = rest / u32(3)
        i = i + u32(1)
      }
      kept: u32 = sort.sort_dedup_by(span(&rows)[1:n+u32(1)], same_key)
      count: u32 = sort.sort_dedup(span(&keys)[1:n+u32(1)])
      assert(kept <= n && count <= n && rows[0] == u8(255) && rows[n+u32(1)] == u8(254))
      output[0] = u8_trunc_u32(kept)
      output[1] = u8_trunc_u32(count)
      i = 0
      while i < kept { output[u32(2)+i] = rows[i+u32(1)]; i = i+u32(1) }
      i = 0
      while i < count { output[u32(2)+kept+i] = keys[i+u32(1)]; i = i+u32(1) }
      assert(host.host_write_all(host.host_stdout(), view(&output)[0:u32(2)+kept+count]))
      code = code + u32(1)
    }
    n = n + u32(1)
    cases = cases * u32(3)
  }
  0
}`

func TestE2EStdlibSortDedupMatchesGo(t *testing.T) {
	var want []byte
	for n, cases := 0, 1; n <= 7; n, cases = n+1, 3*cases {
		for code := range cases {
			keys, values := make([]byte, n), make([]byte, n)
			rest := code
			for i := range keys {
				keys[i] = byte(rest % 3)
				values[i] = keys[i]<<4 | byte(i)
				rest /= 3
			}
			values = slices.CompactFunc(values, func(a, b byte) bool { return a>>4 == b>>4 })
			keys = slices.Compact(keys)
			want = append(want, byte(len(values)), byte(len(keys)))
			want = append(want, values...)
			want = append(want, keys...)
		}
	}
	for _, tc := range []struct{ name, old, changed string }{
		{"library", "", ""},
		{"miss_transition", "!same(items[i - u32(1)], items[i])", "same(items[i - u32(1)], items[i])"},
		{"wrong_representative", "items[kept] = items[i]\n      kept", "items[kept] = items[i - u32(1)]\n      kept"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/dedup\n", "main.oak": dedupDriver}
			if tc.old != "" {
				src := stdlib.Packages["sort"]
				start := strings.Index(src, "pub sort_dedup_by[T]")
				end := strings.Index(src, "pub sort_dedup[T]")
				if start < 0 || end <= start || strings.Count(src[start:end], tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				src = src[:start] + strings.Replace(src[start:end], tc.old, tc.changed, 1) + src[end:]
				files["subject/sort.oak"] = strings.Replace(src, "package sort", "package subject", 1)
				files["main.oak"] = strings.Replace(dedupDriver, `import("sort")`, `sort := import("example.com/dedup/subject")`, 1)
			}
			dir := writeModule(t, files)
			output, code, abnormal := buildAndRunFrom(t, "dedup", New().WithPackageDir(dir))
			if abnormal || code != 0 {
				t.Fatalf("program exited (%d, %v)", code, abnormal)
			}
			if bytes.Equal([]byte(output), want) != (tc.old == "") {
				t.Fatalf("unexpected agreement with Go on 3,280 inputs in %s", tc.name)
			}
		})
	}
}
