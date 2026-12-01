package compiler

import (
	"bytes"
	"cmp"
	"context"
	"fmt"
	"math/rand/v2"
	"os/exec"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

// Every run writes all six result indices for each query. Reporting a mismatching
// answer kills a mutant. A failed build, trap or truncated output fails the test.
const recordSearchDriver = `package main
import("sort")
import("host")

compare_key: (value: u32, key: u16): Ordering =
  value < u32(key) ? .Less | (value == u32(key) ? .Equal | .Greater)

main: (): i32 {
  ids: [%d]u32 = [%d]u32{ %s }
  keys: [%d]u16 = [%d]u16{ %s }
  result: [%d]u8
  start: u32 = 0
  while start <= len(view(&ids)) {
    end: u32 = start
    while end <= len(view(&ids)) {
      window: []u32 = view(&ids)[start:end]
      j: u32 = 0
      while j < len(view(&keys)) {
        at: u32 = sort.sort_lower_bound_by(window, keys[j], compare_key)
        base: u32 = u32(6)*j
        result[base] = u8_trunc_u32(at)
        hit: Option[u32] = sort.sort_search_by(window, keys[j], compare_key)
        result[base+u32(1)] = hit ? | .Some(i) => u8_trunc_u32(i) | .None => u8(255)
        result[base+u32(2)] = u8_trunc_u32(sort.sort_upper_bound_by(window, keys[j], compare_key))
        bounds: sort.SortRange = sort.sort_equal_range_by(window, keys[j], compare_key)
        result[base+u32(3)] = u8_trunc_u32(bounds.start)
        result[base+u32(4)] = u8_trunc_u32(bounds.end)
        key: u16 = keys[j]
        first: u32 = sort.sort_first_true(len(window), fn(i: u32): Bool = window[i] >= u32(key))
        result[base+u32(5)] = u8_trunc_u32(first)
        j = j + u32(1)
      }
      !host.host_write_all(host.host_stdout(), view(&result)) ? { return i32(1) }
      end = end + u32(1)
    }
    start = start + u32(4)
  }
  0
}`

func TestE2EStdlibSortSearchByMatchesGo(t *testing.T) {
	rng := rand.New(rand.NewPCG(53, 19))
	ids := []uint32{0, 65534, 65535, 65535, 65536, 1<<32 - 1}
	for range 16 {
		ids = append(ids, 42)
	}
	for range 110 {
		ids = append(ids, 2*rng.Uint32N(32))
	}
	slices.Sort(ids)
	keys := []uint16{65534, 65535}
	for i := range 65 {
		keys = append(keys, uint16(i))
	}
	var values, queries []string
	for _, id := range ids {
		values = append(values, fmt.Sprint(id))
	}
	for _, key := range keys {
		queries = append(queries, fmt.Sprint(key))
	}
	driver := fmt.Sprintf(recordSearchDriver, len(ids), len(ids), strings.Join(values, ", "),
		len(keys), len(keys), strings.Join(queries, ", "), 6*len(keys))
	var want []byte
	for start := 0; start <= len(ids); start += 4 {
		for end := start; end <= len(ids); end++ {
			for _, key := range keys {
				at, found := slices.BinarySearchFunc(ids[start:end], key, func(id uint32, key uint16) int {
					return cmp.Compare(id, uint32(key))
				})
				hit := byte(255)
				if found {
					hit = byte(at)
				}
				upper := sort.Search(end-start, func(i int) bool { return ids[start+i] > uint32(key) })
				want = append(want, byte(at), hit, byte(upper), byte(at), byte(upper), byte(at))
			}
		}
	}

	for _, tc := range []struct{ name, old, replacement string }{
		{name: "library"},
		{"predicate_ignores_first", "predicate(mid) ?", "mid != u32(0) && predicate(mid) ?"},
		{"predicate_ignores_last", "predicate(mid) ?", "mid != n - u32(1) && predicate(mid) ?"},
		{"skip_equals", "| order == Ordering.Less", "| order != Ordering.Greater"},
		{"upper_stops_at_equal", "upper ? order != Ordering.Greater", "upper ? order == Ordering.Less"},
		{"skip_short_tail", "while end < limit && compare(items[end]", "while end < limit && end + u32(1) < limit && compare(items[end]"},
		{"omit_long_tail", "end = sort_bound_from[T, K](items, key, end, true, compare)", "end = limit"},
		{"accept_greater", "compare(items[at], key) == Ordering.Equal", "compare(items[at], key) != Ordering.Less"},
		{"miss_first", "at < len(items) && compare", "at > u32(0) && at < len(items) && compare"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			files := map[string]string{"oak.mod": "module example.com/search\n", "main.oak": driver}
			if tc.old != "" {
				body := stdlib.Packages["sort"]
				if strings.Count(body, tc.old) != 1 {
					t.Fatalf("expected one mutation site for %q", tc.old)
				}
				files["main.oak"] = strings.Replace(driver, `import("sort")`, `sort := import("example.com/search/subject")`, 1)
				body = strings.Replace(body, "package sort", "package subject", 1)
				files["subject/sort.oak"] = strings.Replace(body, tc.old, tc.replacement, 1)
			}
			bin := buildE2EBinary(t, "sort_search", New().WithPackageDir(writeModule(t, files)))
			ctx, cancel := context.WithTimeout(t.Context(), runDeadline)
			defer cancel()
			got, err := exec.CommandContext(ctx, bin).Output()
			if err != nil || len(got) != len(want) {
				t.Fatalf("received %d of %d bytes: %v", len(got), len(want), err)
			}
			if tc.old != "" {
				if bytes.Equal(got, want) {
					t.Fatal("mutation survived")
				}
				return
			}
			for i := range want {
				if got[i] != want[i] {
					t.Fatalf("query %d, result byte %d: got %d, want %d", i/6, i%6, got[i], want[i])
				}
			}
			t.Logf("matched Go on %d queries", len(want)/6)
		})
	}
}

// The domain is virtual, so even the maximum length costs only the probes.
// Count actual callback entries in both the interpreter and compiled program.
func TestE2EStdlibSortSearchByIndexProbes(t *testing.T) {
	const program = `package main
import("sort")
check: (n: u32, cut: u32): () {
  count: [1]u32
  calls: [*]u32 = span(&count)
  at: u32 = sort.sort_first_true(n, fn(i: u32): Bool {
    assert(i < n)
    calls[0] = calls[0] + u32(1)
    i >= cut
  })
  assert(at == (cut < n ? cut | n))
  assert(calls[0] <= u32(32))
  assert(n != u32(0) || calls[0] == u32(0))
}
main: (): i32 {
  check(u32(0), u32(0))
  width: u32 = 0
  while width < u32(32) {
    n: u32 = u32(1) << width
    check(n-u32(1), n)
    check(n, u32(0))
    check(n, n/u32(2))
    check(n+u32(1), n)
    width = width + u32(1)
  }
  check(u32(0xffffffff), u32(0xffffffff))
  check(u32(0xffffffff), u32(0xfffffffe))
  check(u32(0xffffffff), u32(0))
  42
}`
	dir := writeModule(t, map[string]string{"oak.mod": "module example.com/firsttrue\n", "main.oak": program})
	if got := interpretModule(t, dir); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if got, abnormal := buildPackageAndRun(t, New().WithPackageDir(dir)); abnormal || got != 42 {
		t.Fatalf("compiled search returned (%d, abnormal=%v)", got, abnormal)
	}
}

func TestE2EStdlibSortSearchByKeyTag(t *testing.T) {
	const base = `package main
import("sort")
Account: type = struct { }
Invoice: type = struct { }
Id[P]: type = struct { raw: u32 }
Entry: type = struct { id: Id[Account] }
by_id: (row: Entry, key: Id[Account]): Ordering =
  row.id.raw < key.raw ? .Less | (row.id.raw == key.raw ? .Equal | .Greater)
`
	for _, api := range []string{"sort_lower_bound_by", "sort_search_by", "sort_upper_bound_by", "sort_equal_range_by"} {
		for _, tag := range []string{"Account", "Invoice"} {
			t.Run(api+"/"+tag, func(t *testing.T) {
				src := base + fmt.Sprintf(`main: (): i32 {
  rows: [1]Entry
  key: Id[%s]
  _ = sort.%s(view(&rows), key, by_id)
  0
}`, tag, api)
				dir := writeModule(t, map[string]string{"oak.mod": "module example.com/search\n", "main.oak": src})
				_, err := New().WithPackageDir(dir).Check().Get()
				if tag == "Account" {
					if err != nil {
						t.Fatal(err)
					}
				} else if err == nil || !strings.Contains(err.Error(), "Account") || !strings.Contains(err.Error(), "Invoice") {
					t.Fatalf("expected incompatible key tags, got %v", err)
				}
			})
		}
	}
}
