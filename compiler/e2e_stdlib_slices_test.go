package compiler

import (
	"fmt"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/stdlib"
)

func slicesPackage(t *testing.T, source string) Compilation {
	t.Helper()
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/slice-test\n",
		"main.oak": "package main\nimport(\"slices\")\n" + source,
	})
	return New().WithPackageDir(root)
}

func TestStdlibPrimitiveSliceMatches(t *testing.T) {
	var program, main strings.Builder
	program.WriteString("import(\"cmp\")\n")
	program.WriteString(sliceSearchPosition)
	program.WriteString(sliceMoveOK)
	main.WriteString("main: (): i32 {\n")
	for _, typ := range strings.Fields("Bool byte rune int uint ptr uptr u8 u16 u32 u64 u128 i8 i16 i32 i64 f32 f64") {
		a, b := "1", "2"
		switch typ {
		case "Bool":
			a, b = "true", "false"
		case "f32", "f64":
			a, b = "1.0", "2.0"
		case "u128":
			a, b = "((u128(1) << u128(64)) + u128(1))", "1"
		}
		fmt.Fprintf(&program, `check_%[1]s: (): () {
  a: [4]%[1]s = [4]%[1]s{%[2]s,%[3]s,%[2]s,%[3]s}
  s: [*]%[1]s = span(&a)
  {
    r: []%[1]s = view(s)
    p: []%[1]s = r[u32(1):u32(3)]
    out: [3]%[1]s
    assert(moved(slices.copy_at(span(&out),u32(1),p),u32(2)))
    assert(out[1] == r[1] && out[2] == r[2])
    slices.fill(span(&out), r[0])
    assert(out[0] == r[0] && out[1] == r[0] && out[2] == r[0])
    assert(pos(slices.find(r,r[1])) == u32(2) && pos(slices.find_last(r,r[1])) == u32(4))
    assert(slices.contains(p,r[0]) && !slices.contains(p[0:0],r[0]))
    assert(slices.equal(p,r[1:3]) && !slices.equal(r[0:2],p))
    assert(pos(slices.first_mismatch(r,r[0:3])) == u32(4))
    assert(pos(slices.first_mismatch(p,r[1:3])) == u32(0))
    assert(!slices.equal(r,p) && !slices.equal(p,r))
    assert(!slices.has_prefix(r,p) && !slices.has_suffix(r,p))
    assert(slices.match_at(r,p,u32(1)) && !slices.match_at(r,p,u32(2)))
  }
  first_value: %[1]s = s[0]
  second_value: %[1]s = s[1]
  assert(moved(slices.move_within(s,u32(1),u32(0),u32(3)),u32(3)))
  assert(s[0] == first_value && s[1] == first_value && s[2] == second_value && s[3] == first_value)
  s[3] = %[2]s
  assert(slices.has_suffix(view(s), view(s)))
}
`, typ, a, b)
		fmt.Fprintf(&main, "  check_%s()\n", typ)
		if typ != "Bool" && typ != "ptr" && typ != "f32" && typ != "f64" {
			fmt.Fprintf(&program, `order_%[1]s: (): () {
  a: [2]%[1]s = [2]%[1]s{%[2]s,%[3]s}
  v: []%[1]s = view(&a)
  assert(slices.order(v[0:1],v[1:2]) == cmp.compare(v[0],v[1]))
}
`, typ, a, b)
			fmt.Fprintf(&main, "  order_%s()\n", typ)
		}
	}
	for _, typ := range strings.Fields("f16 bf16 f8e4m3 f8e5m2") {
		fmt.Fprintf(&program, `eq_%[1]s: (x: %[1]s, y: %[1]s): Bool = f32(x) == f32(y)
order_%[1]s: (x: %[1]s, y: %[1]s): Ordering = cmp.total_f32(f32(x), f32(y))
check_%[1]s: (): () {
  a: [3]%[1]s
  a[0] = %[1]s_round_f32(1.0)
  a[1] = %[1]s_round_f32(-0.0)
  a[2] = %[1]s_round_f32(0.0)
  {
    v: []%[1]s = view(&a)
    p: []%[1]s = v[u32(2):u32(3)]
    out: [2]%[1]s
    assert(slices.copy_prefix(span(&out),v) == u32(2))
    assert(f32(out[0]) == 1.0 && u32_bits_f32(f32(out[1])) == u32(2147483648))
    slices.fill(span(&out), v[1])
    assert(u32_bits_f32(f32(out[0])) == u32(2147483648))
    assert(pos(slices.find_by(v,p[0],eq_%[1]s)) == u32(2))
    assert(pos(slices.find_last_by(v,p[0],eq_%[1]s)) == u32(3) && slices.contains_by(v,p[0],eq_%[1]s))
    assert(slices.equal_by(v[1:2],p,eq_%[1]s))
    assert(slices.order_by(v[1:2],p,order_%[1]s) == Ordering.Less)
    assert(pos(slices.first_mismatch_by(v[1:3],p,eq_%[1]s)) == u32(2))
    assert(!slices.has_prefix_by(v,p,eq_%[1]s) && slices.has_suffix_by(v,p,eq_%[1]s))
    assert(slices.match_at_by(v,p,u32(1),eq_%[1]s) && !slices.match_at_by(v,p,u32(3),eq_%[1]s))
  }
  assert(moved(slices.move_within(span(&a),u32(1),u32(0),u32(2)),u32(2)))
  assert(f32(a[1]) == 1.0 && u32_bits_f32(f32(a[2])) == u32(2147483648))
}
`, typ)
		fmt.Fprintf(&main, "  check_%s()\n", typ)
	}
	for _, bits := range []int{32, 64} {
		nan := "2143289635" // Quiet NaN with payload 0x123.
		if bits == 64 {
			nan = "9221120237041090851"
		}
		fmt.Fprintf(&program, `ieee_%[1]d: (): () {
  storage: [3]f%[1]d
  storage[0] = -0.0
  storage[1] = 0.0
  storage[2] = f%[1]d_bits_u%[1]d(u%[1]d(%[2]s))
  {
    v: []f%[1]d = view(&storage)
    out: [3]f%[1]d
    assert(moved(slices.copy_into(span(&out),v),u32(3)))
    assert(u%[1]d_bits_f%[1]d(out[2]) == u%[1]d(%[2]s))
    assert(moved(slices.fill_at(span(&out),u32(0),u32(2),v[2]),u32(2)))
    assert(u%[1]d_bits_f%[1]d(out[0]) == u%[1]d(%[2]s) && u%[1]d_bits_f%[1]d(out[1]) == u%[1]d(%[2]s))
    assert(pos(slices.find(v,v[1])) == u32(1) && pos(slices.find_last(v,v[0])) == u32(2))
    assert(!slices.contains(v,v[2]) && pos(slices.find_last(v,v[2])) == u32(0))
    assert(!slices.equal(v,v) && slices.equal(v[0:1],v[1:2]))
    assert(pos(slices.first_mismatch(v,v)) == u32(3))
    assert(pos(slices.first_mismatch(v[0:1],v[1:2])) == u32(0))
    assert(slices.order_by(v[0:1],v[1:2],cmp.total_f%[1]d) == Ordering.Less)
    assert(slices.order_by(v,v,cmp.total_f%[1]d) == Ordering.Equal)
    assert(slices.order_by(v[2:3],v[1:2],cmp.total_f%[1]d) == Ordering.Greater)
    assert(slices.match_at(v, v[u32(0):u32(1)], u32(1)))
    assert(!slices.has_suffix(v, v[u32(2):u32(3)]) && !slices.has_prefix(v,v))
  }
  assert(moved(slices.move_within(span(&storage),u32(1),u32(2),u32(1)),u32(1)))
  assert(u%[1]d_bits_f%[1]d(storage[1]) == u%[1]d(%[2]s))
}
`, bits, nan)
		fmt.Fprintf(&main, "  ieee_%d()\n", bits)
	}
	main.WriteString("  42\n}\n")
	comp := slicesPackage(t, program.String()+main.String())
	checkOnEveryLane(t, "primitive_slices", func() Compilation { return comp }, 42, false)
}

const sliceSearchPosition = `
pos: (o: Option[u32]): u32 = o ? | .Some(i) => i + u32(1) | .None => u32(0)
`

const sliceMoveOK = `
moved: (result: Result[u32, slices.RangeError], count: u32): Bool =
  result ? | .Ok(n) => n == count | .Err(e) => false
`

// A non-symmetric predicate exercises the order of the _by arguments.
// The source spans already start inside their owners.
const sliceWindows = sliceSearchPosition + sliceMoveOK + `
Tagged[Unit]: type = struct { raw: u32 }
same_tag: (a: Tagged[u8], b: Tagged[u8]): Bool = a.raw == b.raw
same_raw: (a: Tagged[u8], b: Tagged[u16]): Bool = a.raw == b.raw
raw_order: (a: Tagged[u8], b: Tagged[u16]): Ordering =
  a.raw < b.raw ? .Less | (a.raw == b.raw ? .Equal | .Greater)
wide_order: (a: u16, b: u32): Ordering {
  assert(a != u16(65535))
  u32(a) < b ? .Less | (u32(a) == b ? .Equal | .Greater)
}
aligned: (values: [align 64]u8): u32 = len(values)
aligned_window: (s: [* align 64]u8): u32 = aligned(view(s))
lent[R]: (s: Span[u16, R]): View[u16, R] = view(s)
less: (sample: u16, limit: u16): Bool = sample < limit
same_wide: (sample: u16, wide: u32): Bool {
  assert(sample != u16(65535))
  u32(sample) == wide
}
check_equality: (): () {
  samples: [3]u16 = [512,256,65535]
  wide: [3]u32 = [512,257,65535]
  a: []u16 = view(&samples)
  b: []u32 = view(&wide)
  assert(slices.order_by(a,b,wide_order) == Ordering.Less)
  assert(slices.order_by(a,b[0:1],wide_order) == Ordering.Greater)
  assert(slices.order_by(a[2:3],b[0:0],wide_order) == Ordering.Greater)
  assert(slices.order(a[0:2],a[0:1]) == Ordering.Greater && slices.order(a[0:1],a[0:2]) == Ordering.Less)
  assert(slices.order(a[0:1],a[1:3]) == Ordering.Greater && slices.order(a,a) == Ordering.Equal)
  signed: [2]i32 = [-1,1]
  assert(slices.order(view(&signed)[0:1],view(&signed)[1:2]) == Ordering.Less)
  assert(pos(slices.first_mismatch_by(a,b,same_wide)) == u32(2))
  assert(pos(slices.first_mismatch_by(a,b[0:1],same_wide)) == u32(2))
  assert(pos(slices.first_mismatch_by(a[2:3],b[0:0],same_wide)) == u32(1))
  assert(pos(slices.first_mismatch_by(a[1:2],a[0:1],less)) == u32(0))
  assert(pos(slices.first_mismatch_by(a[0:1],a[1:2],less)) == u32(1))
  assert(pos(slices.first_mismatch(a[0:2],a[0:1])) == u32(2))
  assert(pos(slices.first_mismatch(a[0:1],a[0:2])) == u32(2))
  assert(pos(slices.first_mismatch(a[1:2],a[1:2])) == u32(0))
  assert(pos(slices.find_by(a,u32(256),same_wide)) == u32(2))
  assert(slices.contains_by(a,u32(256),same_wide))
  assert(pos(slices.find_last_by(a[0:2],u32(512),same_wide)) == u32(1))
  assert(pos(slices.find_last_by(a[2:2],u32(65535),same_wide)) == u32(0))
  assert(pos(slices.find(a,u16(256))) == u32(2) && !slices.contains(a,u16(257)))
  assert(pos(slices.find_last(a,u16(256))) == u32(2))
  reversed: [3]u16 = [65535,256,512]
  assert(pos(slices.find_last_by(view(&reversed),u32(256),same_wide)) == u32(2))
  assert(slices.equal_by(a[0:1],b[0:1],same_wide))
  assert(slices.equal_by[u16,u32](a[3:3],b[0:0],same_wide))
  assert(!slices.equal_by(a,b,same_wide))
  assert(!slices.equal_by(a[2:3],b[1:3],same_wide))
  assert(!slices.equal_by(a[2:3],b[0:0],same_wide))
}
check_windows: (x: [*]u16, y: [*]u16): () {
  {
    src: []u16 = lent(x)
    pat: []u16 = view(y)
    assert(!slices.equal(src,pat) && slices.equal(src[0:1],pat))
    assert(slices.has_prefix(src,pat) && !slices.has_suffix(src,pat))
    assert(slices.match_at(src,pat,u32(0)) && !slices.match_at(src,pat,u32(1)))
    assert(!slices.match_at(src,pat,u32(4294967295)))
    assert(slices.has_suffix_by(src,pat,less) && !slices.has_prefix_by(src,pat,less))
  }
  x[2] = u16(512)
  assert(slices.has_suffix(view(x),view(y)))
}
main: (): i32 {
  check_equality()
  tags: [2]Tagged[u8]
  tags[0].raw = u32(1)
  tags[1].raw = u32(2)
  {
    r: []Tagged[u8] = view(&tags)
    saved: [2]Tagged[u8]
    assert(moved(slices.copy_into(span(&saved),r),u32(2)))
    assert(saved[0].raw == u32(1) && saved[1].raw == u32(2))
    slices.fill(span(&saved), r[1])
    assert(saved[0].raw == u32(2) && saved[1].raw == u32(2))
    other: [1]Tagged[u16]
    other[0].raw = u32(2)
    assert(pos(slices.find_by(r,other[0],same_raw)) == u32(2))
    assert(slices.equal_by(r[1:2],view(&other),same_raw))
    assert(pos(slices.first_mismatch_by(r,view(&other),same_raw)) == u32(1))
    assert(slices.order_by(r,view(&other),raw_order) == Ordering.Less)
    assert(slices.order_by(r[1:2],view(&other),raw_order) == Ordering.Equal)
    assert(slices.has_prefix_by(r, r[0:1], same_tag))
  }
  assert(moved(slices.move_within(span(&tags),u32(1),u32(0),u32(1)),u32(1)))
  assert(tags[1].raw == u32(1))
  a: [5]u16 = [99,512,255,256,99]
  b: [3]u16 = [10,512,11]
  check_windows(span(&a)[1:4], span(&b)[1:2])
  assert(a[3] == u16(512) && a[4] == u16(99))
  a[1] = u16(42)
  assert(moved(slices.move_within(span(&a)[1:4],u32(1),u32(0),u32(2)),u32(2)))
  assert(a[0] == u16(99) && a[2] == u16(42) && a[3] == u16(255) && a[4] == u16(99))
  assert(!moved(slices.move_within(span(&a),u32(6),u32(6),u32(0)),u32(0)))
  assert(!moved(slices.move_within(span(&a),u32(0),u32(5),u32(1)),u32(1)))
  assert(!moved(slices.copy_into(span(&b)[1:2],view(&a)[0:2]),u32(1)))
  assert(b[1] == u16(512))
  assert(slices.copy_prefix(span(&b)[1:2],view(&a)[0:2]) == u32(1))
  assert(b[1] == u16(99) && b[2] == u16(11))
  assert(moved(slices.copy_at(span(&b),u32(2),view(&a)[1:2]),u32(1)))
  assert(b[0] == u16(10) && b[2] == u16(42))
  assert(moved(slices.fill_at(span(&a)[1:4],u32(1),u32(2),u16(8193)),u32(2)))
  assert(a[0] == u16(99) && a[1] == u16(42) && a[2] == u16(8193) && a[3] == u16(8193) && a[4] == u16(99))
  assert(moved(slices.fill_at(span(&a),u32(5),u32(0),u16(7)),u32(0)))
  rejected: Bool = slices.fill_at(span(&a),u32(1),u32(4294967295),u16(7)) ?
    | .Err(e) => e == slices.RangeError.OutOfBounds | .Ok(n) => false
  assert(rejected && a[1] == u16(42))
  42
}
`

func TestSliceWindowsAndMutations(t *testing.T) {
	comp := slicesPackage(t, sliceWindows)
	checkOnEveryLane(t, "slice_windows", func() Compilation { return comp }, 42, false)
	for _, m := range []struct {
		name, from, to string
		sites          int
	}{
		{"offset", "equal(subslice(src, offset, n), needle)", "equal(subslice(src, u32(0), n), needle)", 1},
		{"suffix", "match_at(src, suffix, len(src) - len(suffix))", "match_at(src, suffix, u32(0))", 1},
		{"predicate_arguments", "equal_by(subslice(src, offset, n), needle, same)", "equal_by(needle, subslice(src, offset, n), same)", 1},
		{"predicate_stride", "same(left[i], right[i])", "same(left[0], right[0])", 1},
		{"length_guard", "len(left) != n ? { return false }", "len(left) < n ? { return false }", 2},
		{"mismatch_prefix", "matched == left_len && matched == right_len", "matched == left_len || matched == right_len", 1},
		{"mismatch_index", ".Some(matched)", ".Some(matched + u32(1))", 1},
		{"order_elements", "left[i] < right[i] ? .Less | .Greater", "left[i] < right[i] ? .Greater | .Less", 1},
		{"order_prefix", "left < right ? .Less", "left > right ? .Less", 1},
		{"order_callback_stop", "while result == Ordering.Equal && i < len(left)", "while i < len(left)", 1},
		{"mismatch_by_left_length", "matching_prefix_len_by(left, right, same), len(left), len(right)", "matching_prefix_len_by(left, right, same), len(right), len(right)", 1},
		{"search_skip_matches", "src[i] != value", "src[i] == value", 1},
		{"search_reverse_position", ".Some(end - u32(1))", ".Some(end)", 2},
		{"search_predicate", "!same(src[i], key)", "same(src[i], key)", 1},
		{"move_direction", "dst < src ?", "dst > src ?", 1},
		{"copy_offset", "write: u32 = offset", "write: u32 = 0", 1},
		{"copy_rejection", "!index_range_fits(len(dst), offset, len(src))", "offset > len(dst)", 1},
		{"copy_count", "  read\n}", "  len(src)\n}", 1},
		{"fill_offset", "subslice(dst, offset, count)", "subslice(dst, u32(0), count)", 1},
		{"fill_store", "dst[i] = value", "dst[i] = dst[i]", 1},
		{"fill_empty_end", "!index_range_fits(len(dst), offset, count)", "offset == len(dst) || !index_range_fits(len(dst), offset, count)", 1},
		{"move_source_range", "!index_range_fits(len(storage), src, count)", "!index_range_fits(len(storage), dst, count)", 1},
		{"move_empty_range", "!index_range_fits(len(storage), dst, count) || !index_range_fits(len(storage), src, count)", "count != u32(0) && (!index_range_fits(len(storage), dst, count) || !index_range_fits(len(storage), src, count))", 1},
	} {
		t.Run(m.name, func(t *testing.T) {
			source := stdlib.Packages["slices"]
			if strings.Count(source, m.from) != m.sites {
				t.Fatal("unexpected number of mutation sites")
			}
			// External test packages reach the core range predicate through
			// its public bytes.range_fits spelling.
			source = strings.Replace(source, "package slices", "package slices\nimport(\"bytes\")", 1)
			source = strings.ReplaceAll(source, m.from, m.to)
			source = strings.ReplaceAll(source, "index_range_fits", "bytes.range_fits")
			root := writeModule(t, map[string]string{
				"oak.mod":           "module example.com/slice-mutant\n",
				"slices/slices.oak": source,
				"main.oak":          "package main\nimport(\"example.com/slice-mutant/slices\")\n" + sliceWindows,
			})
			if _, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); !abnormal {
				t.Fatal("window checks accepted the mutated matcher")
			}
		})
	}
}

func TestProjectedSpanRejections(t *testing.T) {
	const base = `
Tagged[Unit]: type = struct { raw: u32 }
same_tag: (a: Tagged[u8], b: Tagged[u8]): Bool = a.raw == b.raw
use_slices: (r: []i32): Bool = slices.has_prefix(r,r)
pass[R]: (s: View[i32, R]): View[i32, R] = s
take: (r: []i32, s: [*]i32): () { s[0] = r[0] }
`
	for _, c := range []struct{ name, body, want string }{
		{"parent", "r: []i32 = view(s)\ns[0] = 5\nr[0]", "OAK-B0107"},
		{"owner", "r: []i32 = view(s)\na[0] = 5\nr[0]", "borrow"},
		{"through view", "r: []i32 = view(s)\nr[0] = 5\nr[0]", "read-only"},
		{"move while borrowed", "r: []i32 = view(s)\n_ = slices.move_within(s,u32(0),u32(1),u32(1))\nr[0]", "OAK-B0107"},
		{"fill while borrowed", "r: []i32 = view(s)\nslices.fill(s,i32(7))\nr[0]", "OAK-B0107"},
		{"fill tag mismatch", "a1: [1]Tagged[u8]\na2: [1]Tagged[u16]\nslices.fill(span(&a1), a2[0])\n0", "type"},
		{"read then write", "take(view(s), s)\n0", "OAK-B0107"},
		{"write then read", "take_reversed(s, view(s))\n0", "OAK-B0107"},
		{"returned alias", "r: []i32 = pass(view(s))\ns[0] = 5\nr[0]", "OAK-B0107"},
		{"overlapping child", "r: []i32 = view(s)\nb: [*]i32 = s[0:1]\nb[0]", "OAK-B0108"},
		{"overlapping copy", "_ = slices.copy_prefix(s, view(s))\n0", "OAK-B0107"},
		{"copy tag mismatch", "b: [1]Tagged[u8]\nc: [1]Tagged[u16]\n_ = slices.copy_into(span(&b), view(&c))\n0", "type"},
		{"tag mismatch", "b: [2]Tagged[u8]\nc: [2]Tagged[u16]\nslices.match_at_by(view(&b), view(&c), u32(0), same_tag) ? 1 | 0", "type"},
		{"element mismatch", "b: [2]u32\nslices.match_at(view(s),view(&b),u32(0)) ? 1 | 0", "type"},
		{"equal mismatch", "b: [2]u32\nslices.equal(view(s),view(&b)) ? 1 | 0", "type"},
		{"equal comparator mismatch", "b: [2]Tagged[u8]\nc: [2]Tagged[u16]\nslices.equal_by(view(&b), view(&c), same_tag) ? 1 | 0", "type"},
		{"mismatch tag mismatch", "b: [1]Tagged[u8]\nc: [1]Tagged[u16]\n_ = slices.first_mismatch(view(&b),view(&c))\n0", "type"},
		{"order requires integer", "b: [1]f64\n_ = slices.order(view(&b),view(&b))\n0", "floating-point"},
		{"search key tag mismatch", "b: [2]Tagged[u8]\nc: [1]Tagged[u16]\nslices.contains_by(view(&b), c[0], same_tag) ? 1 | 0", "type"},
	} {
		t.Run(c.name, func(t *testing.T) {
			src := base + "take_reversed: (s: [*]i32, r: []i32): () { s[0] = r[0] }\nmain: (): i32 {\na: [2]i32\ns: [*]i32 = span(&a)\n" + c.body + "\n}"
			_, err := slicesPackage(t, src).Check().Get()
			if err == nil || !strings.Contains(err.Error(), c.want) {
				t.Fatalf("expected %q, got %v", c.want, err)
			}
		})
	}
}

// len(view(s)) is the program's only use of a read-only descriptor.
func TestProjectedSpanWithoutViewAnnotation(t *testing.T) {
	const src = `
size: (s: [*]u16): u32 = len(view(s))
main: (): i32 = 42
`
	if code, abnormal := buildAndRun(t, "inline_view", src); abnormal || code != 42 {
		t.Fatalf("exit = %d, abnormal = %v", code, abnormal)
	}
}

func TestWasmProjectedSliceMatch(t *testing.T) {
	comp := slicesPackage(t, `
matches: (src: [*]u32, pat: []u32, at: u32): Bool = slices.match_at(view(src), pat, at)
eq: (src: [*]u32, other: []u32): Bool = slices.equal(view(src), other)
order: (a: []u32, b: []u32): i32 = slices.order(a,b) ? | .Less => -1 | .Equal => 0 | .Greater => 1
mismatch: (a: []u32, b: []u32): u32 =
  slices.first_mismatch(a,b) ? | .Some(i) => i+u32(1) | .None => u32(0)
has: (src: [*]u32, value: u32): Bool = slices.contains(view(src), value)
first: (src: []u32, value: u32): u32 =
  slices.find(src,value) ? | .Some(i) => i+u32(1) | .None => u32(0)
last: (src: []u32, value: u32): u32 =
  slices.find_last(src,value) ? | .Some(i) => i+u32(1) | .None => u32(0)
shift: (s: [*]u32, dst: u32, src: u32, count: u32): Bool =
  slices.move_within(s,dst,src,count) ? | .Ok(n) => n == count | .Err(e) => false
copy_some: (dst: [*]u32, src: []u32): u32 = slices.copy_prefix(dst,src)
copy_all_at: (dst: [*]u32, off: u32, src: []u32): Bool =
  slices.copy_at(dst,off,src) ? | .Ok(n) => n == len(src) | .Err(e) => false
fill_at: (dst: [*]u32, off: u32, n: u32, value: u32): Bool =
  slices.fill_at(dst,off,n,value) ? | .Ok(k) => k == n | .Err(e) => false
main: (): i32 { 42 }
`)
	runStorageCompilation(t, comp.WithWasmExports("matches", "eq", "order", "mismatch", "has", "first", "last", "shift", "copy_some", "copy_all_at", "fill_at"), `
const words = new Uint32Array(e.memory.buffer, base, 4);
words.set([1, 257, 2, 257]);
if (!e.matches(base, 3, base+12, 1, 1) || e.matches(base, 3, base+12, 1, 0))
  throw Error("wrong element width or offset");
if (!e.matches(base, 3, base+16, 0, 3) || e.matches(base, 3, base, 0, -1))
  throw Error("wrong empty-pattern bounds");
if (words.join() !== "1,257,2,257") throw Error("match changed the span");
if (!e.eq(base+4, 1, base+12, 1) || e.eq(base, 2, base, 1))
  throw Error("wrong whole-view equality");
if (e.order(base, 1, base+4, 1) !== -1 || e.order(base+4, 1, base+8, 2) !== 1 ||
    e.order(base+4, 1, base+12, 1) !== 0 || e.order(base, 1, base, 2) !== -1 ||
    e.order(base+16, 0, base+16, 0) !== 0) throw Error("wrong lexicographic order");
if (e.mismatch(base+4, 2, base+12, 1) !== 2 || e.mismatch(base+12, 1, base+4, 2) !== 2 ||
    e.mismatch(base+4, 1, base+12, 1) !== 0 || e.mismatch(base, 2, base+8, 2) !== 1 ||
    e.mismatch(base, 4, base+16, 0) !== 1)
  throw Error("wrong first divergence or end of view");
if (!e.has(base+4, 3, 257) || e.has(base+4, 3, 1) || e.has(base+16, 0, 0))
  throw Error("wrong membership result");
if (e.first(base+4, 3, 257) !== 1 || e.last(base+4, 3, 257) !== 3 ||
    e.first(base+4, 3, 1) !== 0 || e.last(base+16, 0, 0) !== 0)
  throw Error("wrong first or last position");
if (!e.shift(base, 4, 1, 0, 3) || words.join() !== "1,1,257,2")
  throw Error("wrong rightward move");
if (!e.shift(base+4, 3, 0, 1, 2) || words.join() !== "1,257,2,2")
  throw Error("wrong leftward subspan move");
if (e.shift(base, 4, 0, -1, 1) || e.shift(base, 4, -1, -1, 0) ||
    !e.shift(base, 4, 4, 0, 0) || words.join() !== "1,257,2,2")
  throw Error("range checks changed data or status");
const dest = new Uint32Array(e.memory.buffer, base+16, 4);
dest.fill(17);
if (e.copy_some(base+20, 2, base, 4) !== 2 || dest.join() !== "17,1,257,17")
  throw Error("prefix copy crossed a window");
if (e.copy_all_at(base+16, 4, -1, base, 0) || e.copy_all_at(base+16, 4, 1, base, 4) ||
    dest.join() !== "17,1,257,17" || !e.copy_all_at(base+16, 4, 4, base, 0))
  throw Error("strict copy range failure");
if (!e.copy_all_at(base+16, 4, 2, base+4, 2) || dest.join() !== "17,1,257,2" ||
    words.join() !== "1,257,2,2") throw Error("wrong element offset or source mutation");
if (!e.fill_at(base+20, 2, 0, 2, 0xfedcba98) || dest.join() !== "17,4275878552,4275878552,2")
  throw Error("fill lost the word value or crossed the subspan");
if (e.fill_at(base+16, 4, 1, -1, 7) || e.fill_at(base+16, 4, -1, 0, 7) ||
    !e.fill_at(base+16, 4, 4, 0, 7) || dest.join() !== "17,4275878552,4275878552,2")
  throw Error("fill range checks changed data or status");
`)
}

func TestRV64ProjectedSpan(t *testing.T) {
	const src = `
first: (r: []u32): u32 = r[0]
named: (s: [*]u32): u32 {
  r: []u32 = view(s)
  first(r) + r[1]
}
direct: (s: [*]u32): u32 = first(view(s))
main: (): i32 {
  a: [2]u32 = [10,22]
  i32_bits_u32(named(span(&a)) + direct(span(&a)))
}
`
	_, infos := nativeRV64Lower(t, rv64Linux, src)
	for _, name := range []string{"named", "direct"} {
		if !strings.Contains(strings.Join(infos, "\n"), "asm unit "+name+": proven equal to its Oak body") {
			t.Fatalf("unverified projection %s: %v", name, infos)
		}
	}
}

// A span of floats whose elements are NaN: no element equals itself, so
// the first mismatch is at index 0, the spans are not equal and neither
// is a suffix of the other. The library's units compare with the
// machine's float compare and were right; the verifier's summary of a
// call, though, gave the callee's span parameters a contract without
// the element's floatness, so `left[i] == right[i]` in the callee was
// read as equality of the bits. No witness memory held a NaN until one
// had every element all ones (docs/spec/94-assembler.md §9, "The
// contents of a witness's spans"); then a correct unit was a mismatch
// and the native build of this program was refused.
func TestStdlibFloatSlicesOfNaNBuildNatively(t *testing.T) {
	requireArm64Host(t)
	for _, typ := range []string{"f32", "f64"} {
		source := sliceSearchPosition + fmt.Sprintf(`
seed: %[1]s = 0.0

main: (): i32 {
  zero: %[1]s = seed
  nan: %[1]s = zero / zero
  a: [40]%[1]s
  k: u32 = 0
  while k < u32(40) {
    a[k] = nan
    k = k + u32(1)
  }
  s: [*]%[1]s = span(&a)
  r: []%[1]s = view(s)
  code: i32 = 0
  nan == nan ? { code = code + i32(1) }
  pos(slices.first_mismatch(r, r)) == u32(1) ? { code = code + i32(2) }
  !slices.equal(r, r) ? { code = code + i32(4) }
  !slices.has_suffix(r, r) ? { code = code + i32(8) }
  code
}
`, typ)
		checkOnEveryLane(t, "nan_"+typ, func() Compilation { return slicesPackage(t, source) }, 14, true)
	}
}
