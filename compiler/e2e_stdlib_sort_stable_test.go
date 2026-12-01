package compiler

import (
	"bytes"
	"cmp"
	"slices"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// The low byte records the original position. Comparing both output bytes
// catches a wrong representative even when every key is correctly ordered.
const stableRecordDriver = `package main
import("sort")
import("host")
order: (a: u16, b: u16): Ordering {
  x: u16 = a >> u16(8)
  y: u16 = b >> u16(8)
  x < y ? .Less | (x == y ? .Equal | .Greater)
}
main: (): i32 {
  rows: [132]u16
  scratch: [67]u16
  output: [262]u8
  n: u32 = 0
  while n <= u32(130) {
    shape: u32 = 0
    while shape < u32(5) {
      rows[0] = 65535
      rows[n+u32(1)] = 65535
      space: u32 = sort.sort_stable_scratch_len(n)
      scratch[0] = 65534
      scratch[space+u32(1)] = 65534
      i: u32 = 0
      while i < n {
        key: u32 = shape == u32(0) ? (n-i) % u32(11) |
          (shape == u32(1) ? u32(0) | (shape == u32(2) ? i/u32(4) |
          (shape == u32(3) ? (i*i+u32(37)*i+n) % u32(31) | (i/u32(16)+i) % u32(2))))
        rows[i+u32(1)] = u16_trunc_u32((key << u32(8)) | i)
        i = i+u32(1)
      }
      r: Result[u32, sort.SortError] = sort.sort_stable_by(span(&rows)[1:n+u32(1)], span(&scratch)[1:space+u32(1)], order)
      assert(r ? | .Ok(k) => k == n | _ => false)
      assert(rows[0] == u16(65535) && rows[n+u32(1)] == u16(65535))
      assert(scratch[0] == u16(65534) && scratch[space+u32(1)] == u16(65534))
      output[0] = u8_trunc_u32(n)
      output[1] = u8_trunc_u32(space)
      i = u32(0)
      while i < n {
        word: u16 = rows[i+u32(1)]
        output[u32(2)+i*u32(2)] = u8_trunc_u16(word >> u16(8))
        output[u32(3)+i*u32(2)] = u8_trunc_u16(word)
        i = i+u32(1)
      }
      assert(host.host_write_all(host.host_stdout(), view(&output)[0:u32(2)+n*u32(2)]))
      shape = shape + u32(1)
    }
    n = n+u32(1)
  }
  0
}`

func TestE2EStdlibSortStableByMatchesGo(t *testing.T) {
	var want []byte
	for n := 0; n <= 130; n++ {
		// Enumerate every scheduled merge independently of Oak's size formula.
		workspace := 0
		for width := 16; width < n; width *= 2 {
			for mid := width; mid < n; mid += 2 * width {
				workspace = max(workspace, min(width, n-mid))
			}
		}
		for shape := range 5 {
			type record struct{ key, position byte }
			rows := make([]record, n)
			for i := range rows {
				key := [...]int{(n - i) % 11, 0, i / 4, (i*i + 37*i + n) % 31, (i/16 + i) % 2}[shape]
				rows[i] = record{byte(key), byte(i)}
			}
			slices.SortStableFunc(rows, func(a, b record) int { return cmp.Compare(a.key, b.key) })
			want = append(want, byte(n), byte(workspace))
			for _, row := range rows {
				want = append(want, row.key, row.position)
			}
		}
	}

	for _, tc := range []struct{ name, site, replacement string }{
		{name: "library"},
		{"unstable_insertion", "compare(items[j - u32(1)], held) == Ordering.Greater", "compare(items[j - u32(1)], held) != Ordering.Less"},
		{"unstable_merge", "compare(items[left - u32(1)], scratch[right - u32(1)]) == Ordering.Greater", "compare(items[left - u32(1)], scratch[right - u32(1)]) != Ordering.Less"},
		{"skip_last_scratch_copy", "while j < right {", "while j + u32(1) < right {"},
		{"skip_leftover_right", "while right > u32(0) {", "while right > u32(1) {"},
		{"skip_partial_pair", "while width < n - lo {", "while width <= (n - lo) / u32(2) {"},
		{"skip_final_pass", "while width < n {", "while width < n && width < n - width {"},
		{"overestimate_workspace", "previous < tail ? tail | previous", "n / u32(2)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/stable\n", "main.oak": stableRecordDriver}
			if tc.site != "" {
				src := stdlib.Packages["sort"]
				if strings.Count(src, tc.site) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.site)
				}
				src = strings.Replace(src, tc.site, tc.replacement, 1)
				files["subject/sort.oak"] = strings.Replace(src, "package sort", "package subject", 1)
				files["main.oak"] = strings.Replace(stableRecordDriver, `import("sort")`, `sort := import("example.com/stable/subject")`, 1)
			}
			dir := writeModule(t, files)
			output, code, abnormal := buildAndRunFrom(t, "stable", New().WithPackageDir(dir))
			if abnormal || code != 0 || len(output) != len(want) {
				t.Fatalf("incomplete driver output: exit %d (abnormal %v), got %d bytes, want %d", code, abnormal, len(output), len(want))
			}
			if bytes.Equal([]byte(output), want) != (tc.site == "") {
				t.Fatalf("unexpected agreement with the stable sort and workspace oracles on 655 inputs in %s", tc.name)
			}
		})
	}
}

func TestE2EStdlibSortStableByWorkspaceType(t *testing.T) {
	const program = `package main
import("sort")
Account: type = struct { }
Invoice: type = struct { }
Id[P]: type = struct { raw: u32 }
account_order: (a: Id[Account], b: Id[Account]): Ordering =
  a.raw < b.raw ? .Less | (a.raw == b.raw ? .Equal | .Greater)
main: (): i32 {
  rows: [32]Id[Account]
  scratch: [16]Id[WORKSPACE_TAG]
  _ = sort.sort_stable_by(span(&rows), span(&scratch), account_order)
  0
}`
	for _, tc := range []struct{ name, tag, scratch, diagnostic string }{
		{"same_tag", "Account", "span(&scratch)", ""},
		{"different_tag", "Invoice", "span(&scratch)", "Invoice"},
		{"overlap", "Account", "span(&rows)[0:16]", "OAK-B0102"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := strings.NewReplacer("WORKSPACE_TAG", tc.tag, "span(&scratch)", tc.scratch).Replace(program)
			dir := writeModule(t, map[string]string{"oak.mod": "module example.com/stable\n", "main.oak": src})
			_, err := New().WithPackageDir(dir).Check().Get()
			if tc.diagnostic == "" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), tc.diagnostic) {
				t.Fatalf("expected workspace diagnostic %q, got %v", tc.diagnostic, err)
			}
		})
	}
}
