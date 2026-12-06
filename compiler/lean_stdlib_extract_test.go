package compiler

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"

	"github.com/SCKelemen/oak/ast"
	"github.com/SCKelemen/oak/parser"
	"github.com/SCKelemen/oak/scanner"
	"github.com/SCKelemen/oak/stdlib"
)

// leanStdlibPackages lists the standard-library packages whose Lean
// extraction is committed under spec/lean/Oak/Stdlib (docs/spec/95-extraction.md
// section 5). Each package's program is the core prelude plus the flattened
// texts of its dependencies and itself; the roots are the package's own
// declarations (plus a driver instantiating generic templates, which the
// checker materializes under mangled names), and the extraction closes over
// their callees.
// leanFloatKernelsSource is the ml-shaped float program (roadmap E4) whose
// extraction is committed as FloatKernelsExtracted.lean; the faithfulness
// test compiles the same text.
const leanFloatKernelsSource = `
// dot_f32 combines products left to right (docs/spec/20-types.md section 11.3.3).
pub dot_f32: (a: []f32, b: []f32): f32 {
  acc: f32 = 0.0
  i: u32 = 0
  while i < len(a) && i < len(b) {
    acc = acc + a[i] * b[i]
    i = i + u32(1)
  }
  acc
}
pub sum_f32: (xs: []f32): f32 {
  acc: f32 = 0.0
  i: u32 = 0
  while i < len(xs) {
    acc = acc + xs[i]
    i = i + u32(1)
  }
  acc
}
pub sum_f64: (xs: []f64): f64 {
  acc: f64 = 0.0
  i: u32 = 0
  while i < len(xs) {
    acc = acc + xs[i]
    i = i + u32(1)
  }
  acc
}
// axpy writes y[i] = a * x[i] + y[i] with two roundings, never contracted.
pub axpy_f32: (a: f32, x: []f32, y: [*]f32): () {
  i: u32 = 0
  while i < len(x) && i < len(y) {
    y[i] = a * x[i] + y[i]
    i = i + u32(1)
  }
}
pub max_abs_f32: (xs: []f32): f32 {
  best: f32 = 0.0
  i: u32 = 0
  while i < len(xs) {
    m: f32 = abs(xs[i])
    m > best ? { best = m }
    i = i + u32(1)
  }
  best
}
pub widen_mean: (xs: []f32): f64 {
  total: f64 = 0.0
  i: u32 = 0
  while i < len(xs) {
    total = total + f64(xs[i])
    i = i + u32(1)
  }
  len(xs) == u32(0) ? 0.0 | total / f64_round_u32(len(xs))
}
pub quantize_u8: (x: f32, scale: f32): u8 = u8_saturating_f32(round(x / scale))
pub bits_roundtrip: (x: f64): Bool = f64_bits_u64(u64_bits_f64(x)) == x || is_nan(x)
`

var leanStdlibPackages = []struct {
	name      string
	file      string
	namespace string
	deps      []string
	driver    string
	// source, when set, is the program itself (over the core prelude and
	// deps) instead of a library package: a committed extraction of a
	// program shape rather than of a package.
	source string
	// rootsFile selects a pure fragment; extraction still closes over its callees.
	rootsFile string
	// excludeRoots drops roots outside the extracted subset; a function with
	// a function parameter is one, and is extracted through the driver's
	// calls that bind the parameter instead.
	excludeRoots []string
	// floats selects how f32 arithmetic is rendered: "bits" for
	// Oak.FloatOps' bit-level operations (docs/spec/95-extraction.md
	// section 3), empty for Lean's Float32.
	floats string
}{
	{name: "bufio", file: "BufioExtracted.lean", namespace: "Oak.Stdlib.Bufio", deps: []string{"bytes", "stream"},
		// The buffer state transitions extract directly. Compiled tests exercise
		// the generic storage and I/O callbacks.
		excludeRoots: []string{"next_line", "poll_line", "supply", "move_reader", "read_tail", "refill",
			"poll_until", "next_until", "buffered", "poll_peek", "peek", "take", "discard", "read_full",
			"write", "flush", "pending_bytes", "stage", "acknowledge"}},
	{name: "bytes", file: "BytesExtracted.lean", namespace: "Oak.Stdlib.Bytes"},
	// cmp's integer operations are templates; the driver instantiates each
	// at every fixed-width integer the Lean carriers cover (u128 has none).
	{name: "cmp", file: "CmpExtracted.lean", namespace: "Oak.Stdlib.Cmp", driver: `
drive_compare_u8: (a: u8, b: u8): Ordering = compare[u8](a, b)
drive_min_u8: (a: u8, b: u8): u8 = min[u8](a, b)
drive_max_u8: (a: u8, b: u8): u8 = max[u8](a, b)
drive_clamp_u8: (x: u8, low: u8, high: u8): u8 = clamp[u8](x, low, high)
drive_compare_u16: (a: u16, b: u16): Ordering = compare[u16](a, b)
drive_min_u16: (a: u16, b: u16): u16 = min[u16](a, b)
drive_max_u16: (a: u16, b: u16): u16 = max[u16](a, b)
drive_clamp_u16: (x: u16, low: u16, high: u16): u16 = clamp[u16](x, low, high)
drive_compare_u32: (a: u32, b: u32): Ordering = compare[u32](a, b)
drive_min_u32: (a: u32, b: u32): u32 = min[u32](a, b)
drive_max_u32: (a: u32, b: u32): u32 = max[u32](a, b)
drive_clamp_u32: (x: u32, low: u32, high: u32): u32 = clamp[u32](x, low, high)
drive_compare_u64: (a: u64, b: u64): Ordering = compare[u64](a, b)
drive_min_u64: (a: u64, b: u64): u64 = min[u64](a, b)
drive_max_u64: (a: u64, b: u64): u64 = max[u64](a, b)
drive_clamp_u64: (x: u64, low: u64, high: u64): u64 = clamp[u64](x, low, high)
drive_compare_i8: (a: i8, b: i8): Ordering = compare[i8](a, b)
drive_min_i8: (a: i8, b: i8): i8 = min[i8](a, b)
drive_max_i8: (a: i8, b: i8): i8 = max[i8](a, b)
drive_clamp_i8: (x: i8, low: i8, high: i8): i8 = clamp[i8](x, low, high)
drive_compare_i16: (a: i16, b: i16): Ordering = compare[i16](a, b)
drive_min_i16: (a: i16, b: i16): i16 = min[i16](a, b)
drive_max_i16: (a: i16, b: i16): i16 = max[i16](a, b)
drive_clamp_i16: (x: i16, low: i16, high: i16): i16 = clamp[i16](x, low, high)
drive_compare_i32: (a: i32, b: i32): Ordering = compare[i32](a, b)
drive_min_i32: (a: i32, b: i32): i32 = min[i32](a, b)
drive_max_i32: (a: i32, b: i32): i32 = max[i32](a, b)
drive_clamp_i32: (x: i32, low: i32, high: i32): i32 = clamp[i32](x, low, high)
drive_compare_i64: (a: i64, b: i64): Ordering = compare[i64](a, b)
drive_min_i64: (a: i64, b: i64): i64 = min[i64](a, b)
drive_max_i64: (a: i64, b: i64): i64 = max[i64](a, b)
drive_clamp_i64: (x: i64, low: i64, high: i64): i64 = clamp[i64](x, low, high)
`},
	{name: "bitset", file: "BitsetExtracted.lean", namespace: "Oak.Stdlib.Bitset"},
	{name: "endian", file: "EndianExtracted.lean", namespace: "Oak.Stdlib.Endian"},
	{name: "bits", file: "BitsExtracted.lean", namespace: "Oak.Stdlib.Bits"},
	{name: "strconv", file: "StrconvExtracted.lean", namespace: "Oak.Stdlib.Strconv"},
	// atomic: the pure step functions of fetch-max and fetch-min. The twelve
	// compositions themselves are compare-exchange loops over cells, and the
	// extraction fails closed on atomics (docs/spec/89-atomic.md section 8).
	{name: "atomic", file: "AtomicExtracted.lean", namespace: "Oak.Stdlib.Atomic", rootsFile: "atomic.oak", excludeRoots: []string{
		"fetch_max_u32_relaxed", "fetch_max_u32_acq_rel", "fetch_max_u32_seq_cst",
		"fetch_min_u32_relaxed", "fetch_min_u32_acq_rel", "fetch_min_u32_seq_cst",
		"fetch_max_u64_relaxed", "fetch_max_u64_acq_rel", "fetch_max_u64_seq_cst",
		"fetch_min_u64_relaxed", "fetch_min_u64_acq_rel", "fetch_min_u64_seq_cst",
	}},
	{name: "buffer", file: "BufferExtracted.lean", namespace: "Oak.Stdlib.Buffer", driver: `
drive_peek: (cursor: [*]Cursor, storage: []u8): []u8 = peek(cursor, storage)
`},
	// The byte-stream contract (docs/spec/122-stream.md): the transfer and
	// status values, the in-memory reader and writer, the progress and copy
	// machines, and the limited and full-transfer helpers bound to named
	// operations. Sources stall or fill the request. Sinks refuse or accept
	// the whole input. Helpers take function values and extract through these
	// calls and are not roots themselves.
	{name: "stream", file: "StreamExtracted.lean", namespace: "Oak.Stdlib.Stream", driver: `
drive_stalls: (dst: [*]u8): Transfer = ready(u32(0))
drive_fills: (dst: [*]u8): Transfer {
  i: u32 = 0
  while i < len(dst) {
    dst[i] = u8(7)
    i = i + u32(1)
  }
  ready(len(dst))
}
drive_refuses: (src: []u8): Transfer = ready(u32(0))
drive_accepts: (src: []u8): Transfer = ready(len(src))
drive_write_limited_accepted: (left: [*]u64, src: []u8): Transfer = write_limited(left, drive_accepts, src)
drive_read_limited_filled: (left: [*]u64, dst: [*]u8): Transfer = read_limited(left, drive_fills, dst)
drive_read_full_stalled: (dst: [*]u8): Progress = read_full(drive_stalls, dst)
drive_read_full_filled: (dst: [*]u8): Progress = read_full(drive_fills, dst)
drive_write_all_refused: (src: []u8): Progress = write_all(drive_refuses, src)
drive_write_all_accepted: (src: []u8): Progress = write_all(drive_accepts, src)
`, excludeRoots: []string{"write_limited", "read_limited", "read_full", "write_all", "copy", "copy_run", "copy_read_window", "copy_write_window"}},
	{name: "array_list", file: "ArrayListExtracted.lean", namespace: "Oak.Stdlib.ArrayList", driver: `
drive_push_u8: (cursor: [*]Cursor, storage: [*]u8, value: u8): Result[u32, Error] = push[u8](cursor, storage, value)
drive_get_u8: (cursor: [*]Cursor, storage: []u8, index: u32): Result[u8, Error] = get[u8](cursor, storage, index)
drive_set_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32, value: u8): Result[u8, Error] = set[u8](cursor, storage, index, value)
drive_pop_u8: (cursor: [*]Cursor, storage: [*]u8): Result[u8, Error] = pop[u8](cursor, storage)
drive_insert_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32, value: u8): Result[u32, Error] = insert[u8](cursor, storage, index, value)
drive_remove_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32): Result[u8, Error] = remove[u8](cursor, storage, index)
drive_swap_remove_u8: (cursor: [*]Cursor, storage: [*]u8, index: u32): Result[u8, Error] = swap_remove[u8](cursor, storage, index)
`},
	{name: "varint", file: "VarintExtracted.lean", namespace: "Oak.Stdlib.Varint", deps: []string{"bytes"}},
	{name: "encoding", file: "EncodingExtracted.lean", namespace: "Oak.Stdlib.Encoding"},
	{name: "hash", file: "HashExtracted.lean", namespace: "Oak.Stdlib.Hash"},
	{name: "random", file: "RandomExtracted.lean", namespace: "Oak.Stdlib.Random", driver: `
drive_shuffle_u32: (state: [*]Xoshiro, items: [*]u32): () { random_shuffle[u32](state, items) }
`},
	{name: "time", file: "TimeCalendarExtracted.lean", namespace: "Oak.Stdlib.Time", rootsFile: "time_calendar.oak", excludeRoots: []string{"offset_datetime_to_instant"}},
	{name: "uuid", file: "UuidExtracted.lean", namespace: "Oak.Stdlib.Uuid", deps: []string{"random", "encoding"}},
	// The word arithmetic of the shared generator; the entry point is an
	// atomic compare-exchange loop, outside the subset.
	{name: "uuidshared", file: "UuidSharedExtracted.lean", namespace: "Oak.Stdlib.UuidShared", deps: []string{"random", "encoding", "uuid"}, rootsFile: "uuidshared.oak", excludeRoots: []string{"uuidshared_v7"}},
	// The vector kernel of uuidsimd_format: `chunk`, and the three calls the
	// loop body makes with the package's tables, restated as drivers so that
	// the tables are extracted with them. uuidsimd_format itself stores
	// through simd.store_u8x16, which is outside the extracted subset.
	{name: "uuidsimd", file: "UuidSimdExtracted.lean", namespace: "Oak.Stdlib.UuidSimd", deps: []string{"random", "encoding", "uuid"}, driver: `
drive_digits: (upper: Bool): simd.U8x16 = upper ? { simd.load_u8x16(view(&HEX_UPPER), u32(0)) } | { simd.load_u8x16(view(&HEX_LOWER), u32(0)) }
drive_chunk_a: (value: simd.U8x16, upper: Bool): simd.U8x16 = chunk(value, drive_digits(upper), simd.load_u8x16(view(&SOURCE_A), u32(0)), simd.load_u8x16(view(&HIGH_A), u32(0)), simd.load_u8x16(view(&LOW_A), u32(0)), simd.load_u8x16(view(&OUTSIDE_A), u32(0)), simd.load_u8x16(view(&HYPHEN_A), u32(0)))
drive_chunk_b: (value: simd.U8x16, upper: Bool): simd.U8x16 = chunk(value, drive_digits(upper), simd.load_u8x16(view(&SOURCE_B), u32(0)), simd.load_u8x16(view(&HIGH_B), u32(0)), simd.load_u8x16(view(&LOW_B), u32(0)), simd.load_u8x16(view(&OUTSIDE_B), u32(0)), simd.load_u8x16(view(&HYPHEN_B), u32(0)))
drive_chunk_c: (value: simd.U8x16, upper: Bool): simd.U8x16 = chunk(value, drive_digits(upper), simd.load_u8x16(view(&SOURCE_C), u32(0)), simd.load_u8x16(view(&HIGH_C), u32(0)), simd.load_u8x16(view(&LOW_C), u32(0)), simd.load_u8x16(view(&OUTSIDE_C), u32(0)), simd.load_u8x16(view(&HYPHEN_C), u32(0)))
`, excludeRoots: []string{"uuidsimd_format"}},
	// The four `_shared` functions read and write Atomic[u64] cells, which the
	// extraction fails closed on; their probe functions shared_word and
	// shared_bit are pure and extracted.
	{name: "probabilistic/filters", file: "ProbabilisticFiltersExtracted.lean", namespace: "Oak.Stdlib.ProbabilisticFilters",
		excludeRoots: []string{"bloom_add_shared", "bloom_contains_shared", "blocked_add_shared", "blocked_contains_shared"}},
	{name: "float", file: "FloatExtracted.lean", namespace: "Oak.Stdlib.Float"},
	// Tensors as records over views (docs/spec/56-kernels.md section 8):
	// the shape and stride arithmetic, transposition, and the row-major
	// reductions with their named grouping.
	{name: "tensor", file: "TensorExtracted.lean", namespace: "Oak.Stdlib.Tensor", deps: []string{"strided"}},
	// Strided views lifted from ml (ml RFC 0006 item 1): the value algebra
	// is straight-line u32/u64 arithmetic, reshape and the caller-owned
	// arena are the only loops and state.
	{name: "strided", file: "StridedExtracted.lean", namespace: "Oak.Stdlib.Strided"},
	// The canonical order's rules lifted from ml (ml RFC 0006 item 3),
	// twice: with Lean's opaque Float32 for the integer rules, and at the
	// bit level so canonical_sum is a grouping of Oak.FloatOps.add32.
	{name: "canon", file: "CanonExtracted.lean", namespace: "Oak.Stdlib.Canon", deps: []string{"reduce"}},
	{name: "canon", file: "CanonBitsExtracted.lean", namespace: "Oak.Stdlib.CanonBits", deps: []string{"reduce"}, floats: "bits"},
	{name: "math", file: "MathExtracted.lean", namespace: "Oak.Stdlib.Math"},
	// The ml shape (docs/notes/ml-feedback-2026-09.md, roadmap E4): fixed
	// reductions over f32 and f64 in the stated sequential order, an axpy
	// into a span, and the f32/f64 rows of 20-types.md section 11.3.4.
	{name: "floatkernels", file: "FloatKernelsExtracted.lean", namespace: "Oak.Stdlib.FloatKernels", source: leanFloatKernelsSource},
	{name: "unicode", file: "UnicodeExtracted.lean", namespace: "Oak.Stdlib.Unicode"},
	// utf8 is the leaf under the text packages (docs/spec/72-utf8.md): its
	// scalar operations and the Table 3-7 kernel, under the flat spellings
	// stdlib.FlatText gives them.
	{name: "utf8", file: "Utf8Extracted.lean", namespace: "Oak.Stdlib.Utf8"},
	{name: "utf8_vector", file: "Utf8VectorExtracted.lean", namespace: "Oak.Stdlib.Utf8Vector",
		source: stdlib.Flatten(stdlib.Packages["utf8"])},
	{name: "strings", file: "StringsExtracted.lean", namespace: "Oak.Stdlib.Strings", deps: []string{"bytes", "strconv", "unicode", "utf8"}},
	{name: "url", file: "UrlExtracted.lean", namespace: "Oak.Stdlib.Url"},
	{name: "path", file: "PathExtracted.lean", namespace: "Oak.Stdlib.Path", deps: []string{"bytes", "strconv", "unicode", "utf8", "strings"}},
	{name: "grapheme", file: "GraphemeExtracted.lean", namespace: "Oak.Stdlib.Grapheme", deps: []string{"bytes", "strconv", "unicode", "utf8", "strings"}},
	{name: "normalize", file: "NormalizeExtracted.lean", namespace: "Oak.Stdlib.Normalize", deps: []string{"bytes", "strconv", "unicode", "utf8", "strings"}},
	// crdt: replicated data types over causal_frontier's version vectors,
	// with a canonical encoding over varint's LEB128 (which reads bytes'
	// range check); the laws are in Oak/Stdlib/Crdt*Laws.lean.
	{name: "crdt", file: "CrdtExtracted.lean", namespace: "Oak.Stdlib.Crdt", deps: []string{"causal_frontier", "bytes", "varint"}},

	{name: "intrusive", file: "IntrusiveExtracted.lean", namespace: "Oak.Stdlib.Intrusive"},
	{name: "slices", file: "SlicesU32Extracted.lean", namespace: "Oak.Stdlib.SlicesU32", driver: `
slices_order: (a: []u32, b: []u32): Ordering = order(a, b)
slices_order_by_word: (a: []u32, b: []u32): Ordering = order_by(a, b, length_order)
slices_first_mismatch: (a: []u32, b: []u32): Option[u32] = first_mismatch(a, b)
slices_fill: (dst: [*]u32, value: u32): () { fill(dst, value) }
slices_fill_at: (dst: [*]u32, off: u32, count: u32, value: u32): Result[u32, RangeError] = fill_at(dst, off, count, value)
slices_copy_prefix: (dst: [*]u32, src: []u32): u32 = copy_prefix(dst, src)
slices_copy_at: (dst: [*]u32, off: u32, src: []u32): Result[u32, RangeError] = copy_at(dst, off, src)
slices_copy_into: (dst: [*]u32, src: []u32): Result[u32, RangeError] = copy_into(dst, src)
slices_move: (s: [*]u32, dst: u32, src: u32, count: u32): Result[u32, RangeError] = move_within(s, dst, src, count)
slices_equal: (a: []u32, b: []u32): Bool = equal(a, b)
slices_find: (s: []u32, value: u32): Option[u32] = find(s, value)
slices_find_last: (s: []u32, value: u32): Option[u32] = find_last(s, value)
slices_contains: (s: []u32, value: u32): Bool = contains(s, value)
slices_prefix: (s: []u32, p: []u32): Bool = has_prefix(s, p)
slices_suffix: (s: []u32, p: []u32): Bool = has_suffix(s, p)
slices_at: (s: []u32, p: []u32, off: u32): Bool = match_at(s, p, off)
slices_span_at: (s: [*]u32, p: []u32, off: u32): Bool = match_at(view(s), p, off)
`},
	{name: "sort", file: "SortU32Extracted.lean", namespace: "Oak.Stdlib.SortU32", excludeRoots: []string{"sort_first_true"}, driver: dequalifyDeps(stableQueueDriver, []string{"sort"}) + `
sort_u32_is_sorted: (items: []u32): Bool = sort_is_sorted[u32](items)
sort_u32_insertion: (items: [*]u32): () { sort_insertion[u32](items) }
sort_u32_heap: (items: [*]u32): () { sort_heap[u32](items) }
sort_u32_span: (items: [*]u32): () { sort_span[u32](items) }
sort_u32_search: (items: []u32, key: u32): Option[u32] = sort_search[u32](items, key)
// One Boolean per possible callback argument represents its complete outcome table.
sort_first_true_flags: (flags: []Bool): u32 =
  sort_first_true(len(flags), fn(i: u32): Bool = flags[i])
sort_u32_lower_bound: (items: []u32, key: u32): u32 = sort_lower_bound[u32](items, key)
sort_compare_key: (item: u32, key: u16): Ordering = item < u32(key) ? .Less | (item == u32(key) ? .Equal | .Greater)
sort_u32_lower_bound_by: (items: []u32, key: u16): u32 = sort_lower_bound_by(items, key, sort_compare_key)
sort_u32_upper_bound_by: (items: []u32, key: u16): u32 = sort_upper_bound_by(items, key, sort_compare_key)
sort_u32_equal_range_by: (items: []u32, key: u16): SortRange = sort_equal_range_by(items, key, sort_compare_key)
sort_u32_search_by: (items: []u32, key: u16): Option[u32] = sort_search_by(items, key, sort_compare_key)
sort_same_group: (left: u32, right: u32): Bool = (left >> u32(8)) == (right >> u32(8))
sort_record_order: (left: u32, right: u32): Ordering =
  (left >> u32(8)) < (right >> u32(8)) ? .Less | (sort_same_group(left, right) ? .Equal | .Greater)
sort_u32_records_sorted: (items: []u32): Bool = sort_is_sorted_by(items, sort_record_order)
sort_u32_stable_records: (items: [*]u32, scratch: [*]u32): Result[u32, SortError] = sort_stable_by(items, scratch, sort_record_order)
sort_u32_dedup_by_group: (items: [*]u32): u32 = sort_dedup_by(items, sort_same_group)
sort_u32_dedup: (items: [*]u32): u32 = sort_dedup[u32](items)
sort_u32_reverse: (items: [*]u32): () { sort_reverse[u32](items) }
`},
	// The testing/* hierarchy (docs/spec/110-testing.md, "The testing
	// packages"). The packages keep their import(testing) line when
	// flattened, so the extraction closes over the choice-tape draws.
	{name: "testing/iotest", file: "IOTestExtracted.lean", namespace: "Oak.Stdlib.IOTest", deps: []string{"bytes", "stream"}},
	{name: "testing/property", file: "TestingPropertyExtracted.lean", namespace: "Oak.Stdlib.TestingProperty", deps: []string{"sort"}, rootsFile: "testing/property.oak", excludeRoots: []string{"classify"}},
	// Any comparator on a fixed view and key induces a sequence of Ordering
	// values. Feed those directly to the law's pure checker through its callback.
	{name: "testing/laws/equal_range", file: "EqualRangeCheckExtracted.lean", namespace: "Oak.Stdlib.EqualRangeCheck", deps: []string{"sort", "testing/laws"}, source: `
observed_order: (item: Ordering, key: u8): Ordering = item
check_orders: (items: []Ordering, bounds: SortRange): RangeCheck = check_equal_range(items, u8(0), bounds, observed_order)
`},
	{name: "testing/laws/first_true", file: "FirstTrueCheckExtracted.lean", namespace: "Oak.Stdlib.FirstTrueCheck", deps: []string{"sort", "testing/laws"}, source: `
check_flags: (flags: []Bool, at: u32): RangeCheck =
  check_first_true(len(flags), at, fn(i: u32): Bool {
    assert(i < len(flags))
    flags[i]
  })
`},
	{name: "testing/laws/comparator", file: "ComparatorCheckExtracted.lean", namespace: "Oak.Stdlib.ComparatorCheck", deps: []string{"sort", "testing/laws"}, source: `
check_orders: (aa: Ordering, bb: Ordering, cc: Ordering, ab: Ordering, ba: Ordering,
    bc: Ordering, cb: Ordering, ca: Ordering, ac: Ordering): u64 =
  comparator_clause(aa, bb, cc, ab, ba, bc, cb, ca, ac)
`},
}

// leanStdlibProgram assembles a package's extraction program and its roots.
// leanDepRenames gives a dependency's member a prefixed spelling in one
// package's extraction program. The program is a single namespace and Oak
// has no shadowing, so a dependency's top-level name that the extracted
// package also uses for a local would be a redeclaration. The rename is
// applied to the dependency's own text only, consistently, and the package
// being extracted must not call the member.
//
// crdt: crdt_seq.oak names locals `order`, and bytes exports `order`.
//
// A generic function is held to the scope it is declared in, as a function
// that is not generic always was (docs/notes/library-language-requests-2026-11.md,
// D82), so its parameters and locals count too. bufio: the functions over
// `LineReader[N]` name a parameter `pending` and locals `begin` and `rest`,
// and stream exports all three.
var leanDepRenames = map[string]map[string][]string{
	"crdt":           {"bytes": {"order"}},
	"bufio":          {"stream": {"advance", "begin", "pending", "read_full", "rest", "write"}},
	"testing/iotest": {"stream": {"read", "write"}},
}

// leanPreludeRenames is the same for the prelude, which stands in front of
// every extraction program: a name the extracted package declares at top
// level and the prelude uses for a parameter, a local or a field would be
// a redeclaration in the one namespace. The rename is applied to the
// prelude's own text only, consistently, and the package being extracted
// must not name a member of the prelude so spelled.
//
// utf8_vector: the package exports `count`, and the prelude's generic
// collections name a parameter, locals and a field `count`.
var leanPreludeRenames = map[string][]string{
	"utf8_vector": {"count"},
}

func leanStdlibProgram(t *testing.T, name string, deps []string, driver, source_ string) (string, []string) {
	t.Helper()
	var source strings.Builder
	prelude := stdlib.Prelude
	for _, member := range leanPreludeRenames[name] {
		prelude = regexp.MustCompile(`\b`+regexp.QuoteMeta(member)+`\b`).ReplaceAllString(prelude, "prelude_"+member)
	}
	source.WriteString(prelude)
	source.WriteString("\n")
	for _, dep := range deps {
		text, ok := stdlib.FlatText(dep)
		if !ok {
			t.Fatalf("no standard library package %q", dep)
		}
		for _, member := range leanDepRenames[name][dep] {
			text = regexp.MustCompile(`\b`+regexp.QuoteMeta(member)+`\b`).ReplaceAllString(text, dep+"_"+member)
		}
		source.WriteString(text)
		source.WriteString("\n")
	}
	packageText := source_
	if packageText == "" {
		text, ok := stdlib.FlatText(name)
		if !ok {
			t.Fatalf("no standard library package %q", name)
		}
		packageText = text
	}
	packageText = dequalifyDeps(packageText, deps)
	source.WriteString(packageText)
	source.WriteString("\n")
	source.WriteString(driver)
	roots := topLevelNames(t, packageText)
	roots = append(roots, topLevelNames(t, driver)...)
	sort.Strings(roots)
	return source.String(), roots
}

// dequalifyDeps drops the qualifier of each dependency the shared flatten
// step does not know (stdlib.Flatten covers the foundation packages): a
// package that imports `strided` or `reduce` refers to their members as
// `strided.checked` and `reduce.lanes`, and in the one-namespace extraction
// program those are `checked` and `lanes`. A qualifier is dropped only
// where a member name follows it and nothing but a non-identifier
// character precedes it, so a field access (`t.reduce.x`), a longer name
// (`tree_reduce.x`) and a sentence that ends in the package's name
// ("...read strided. Next") are left alone. It applies only to the text of
// the package being extracted, never to the dependencies' own texts or to
// any other package.
func dequalifyDeps(text string, deps []string) string {
	for _, dep := range deps {
		qualifier := regexp.MustCompile(`(^|[^.\w])` + regexp.QuoteMeta(dep) + `\.([A-Za-z_])`)
		text = qualifier.ReplaceAllString(text, "$1$2")
	}
	return text
}

// TestLeanStdlibDequalifyDeps pins what dequalifyDeps rewrites and what it
// leaves alone.
func TestLeanStdlibDequalifyDeps(t *testing.T) {
	for _, c := range []struct{ in, want string }{
		{"x: strided.Strided = strided.checked(v, n)", "x: Strided = checked(v, n)"},
		{"reduce.lanes(values, zero, plus, count, run)", "lanes(values, zero, plus, count, run)"},
		{"(reduce.lane_of(i, run, count))", "(lane_of(i, run, count))"},
		{"// outputs read strided. Next sentence.", "// outputs read strided. Next sentence."},
		{"// see reduce.", "// see reduce."},
		{"t.reduce.field", "t.reduce.field"},
		{"tree_reduce.x", "tree_reduce.x"},
		{"data: View[f32, R]", "data: View[f32, R]"},
		{"tensor.Tensor2", "tensor.Tensor2"},
	} {
		if got := dequalifyDeps(c.in, []string{"strided", "reduce"}); got != c.want {
			t.Errorf("dequalifyDeps(%q) = %q, want %q", c.in, got, c.want)
		}
	}
	if got := dequalifyDeps("strided.checked(v, n)", nil); got != "strided.checked(v, n)" {
		t.Errorf("no dependencies must rewrite nothing, got %q", got)
	}
}

// topLevelNames lists the functions and types a source text declares.
func topLevelNames(t *testing.T, text string) []string {
	t.Helper()
	if strings.TrimSpace(text) == "" {
		return nil
	}
	p := parser.New(scanner.New(text))
	program := p.ParseProgram()
	if len(p.Errors()) != 0 {
		t.Fatalf("parse: %v", p.Errors())
	}
	var names []string
	for _, stmt := range program.Statements {
		switch s := stmt.(type) {
		case *ast.FunctionStatement:
			if s.Name != nil {
				names = append(names, s.Name.Value)
			}
		case *ast.ADTType:
			if s.Name != nil {
				names = append(names, s.Name.Value)
			}
		}
	}
	return names
}

// The committed extractions are regenerated from the library sources and
// compared byte for byte; OAK_LEAN_EXTRACT_UPDATE=1 rewrites them.
func TestLeanStdlibExtract(t *testing.T) {
	for _, pkg := range leanStdlibPackages {
		t.Run(strings.TrimSuffix(pkg.name+"_"+pkg.floats, "_"), func(t *testing.T) {
			source, roots := leanStdlibProgram(t, pkg.name, pkg.deps, pkg.driver, pkg.source)
			if pkg.rootsFile != "" {
				fragment, err := os.ReadFile(filepath.Join("..", "stdlib", pkg.rootsFile))
				if err != nil {
					t.Fatal(err)
				}
				roots = topLevelNames(t, string(fragment))
				sort.Strings(roots)
			}
			for _, excluded := range pkg.excludeRoots {
				kept := roots[:0]
				for _, root := range roots {
					if root != excluded {
						kept = append(kept, root)
					}
				}
				roots = kept
			}
			// Prelude, dependencies and driver are separate source files.
			comp := New().WithSource("stdlib_"+pkg.name+".oak", source).WithJoinedFiles()
			// A package's asm units ride along as the loader attaches them
			// (stdlib.AsmUnits): their body-less declarations are dispatch
			// realizations whose bodies the units provide.
			for _, p := range append([]string{pkg.name}, pkg.deps...) {
				for _, unit := range stdlib.AsmUnits[p] {
					comp = comp.WithAsmUnit(unit.Path, unit.Text)
				}
			}
			if pkg.floats != "" {
				comp = comp.WithLeanFloats(pkg.floats)
			}
			extracted, err := comp.EmitLeanRoots(pkg.namespace, roots).Get()
			if err != nil {
				t.Fatalf("extraction failed: %v", err)
			}
			if strings.Contains(extracted, "sorry") {
				t.Fatalf("extraction contains sorry")
			}
			target := filepath.Join("..", "spec", "lean", "Oak", "Stdlib", pkg.file)
			if os.Getenv("OAK_LEAN_EXTRACT_UPDATE") == "1" {
				if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(target, []byte(extracted), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			committed, err := os.ReadFile(target)
			if err != nil {
				t.Fatalf("read committed extraction: %v (run with OAK_LEAN_EXTRACT_UPDATE=1 to create it)", err)
			}
			if string(committed) != extracted {
				t.Fatalf("%s is out of date with the library sources; rerun with OAK_LEAN_EXTRACT_UPDATE=1", target)
			}
		})
	}
}

func TestLeanImportedMathNotices(t *testing.T) {
	for _, tc := range []struct {
		name, source string
		math         bool
	}{
		{"math", "package main\nimport(\"math\")\npub value: (x: f64): f64 = math.exp(x)\n", true},
		{"local", "package main\npub value: (x: f64): f64 = x\n", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := writeModule(t, map[string]string{"oak.mod": helloManifest, "main.oak": tc.source})
			out, err := New().WithPackageDir(dir).EmitLean("Oak.TestMathNotice").Get()
			if err != nil {
				t.Fatal(err)
			}
			for _, credit := range []string{"1993 by Sun Microsystems", "2005-2020 Rich Felker"} {
				if present := strings.Contains(out, credit); present != tc.math {
					t.Errorf("math attribution %q present = %t, want %t", credit, present, tc.math)
				}
			}
		})
	}
}
