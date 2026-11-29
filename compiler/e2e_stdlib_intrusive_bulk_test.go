package compiler

import (
	"os"
	"testing"
)

// Bulk operations of the intrusive package (stdlib/intrusive_bulk.oak).
// Each is checked against the fold of the single operation it stands for,
// at every size from empty to forty elements and for distinct, paired and
// all-equal keys: the bulk form and the fold must denote the same
// sequence or multiset, and the bulk result must pass the container's
// validate function.
const intrusiveBulkProgram = `package main

import("intrusive")

// same_order: both trees hold the same number of elements and the same
// keys in order; with by_index the same elements.
same_order: (a: [*]intrusive.TreeNode, b: [*]intrusive.TreeNode, h: u32, by_index: Bool): Bool {
  ok: Bool = intrusive.tree_size(a, h) == intrusive.tree_size(b, h)
  x: u32 = intrusive.tree_first(a, h)
  y: u32 = intrusive.tree_first(b, h)
  while ok && x != intrusive.NIL && y != intrusive.NIL {
    intrusive.tree_key(a, x) != intrusive.tree_key(b, y) || (by_index && x != y) ? { ok = false }
    x = intrusive.tree_next(a, h, x)
    y = intrusive.tree_next(b, h, y)
  }
  ok && x == intrusive.NIL && y == intrusive.NIL
}

key_of: (shape: u32, i: u32): u64 {
  shape == u32(0) ? u64(i) * u64(3) | (shape == u32(1) ? u64(i >> u32(1)) | u64(7))
}

bits: (m: u32): u32 {
  b: u32 = 0
  x: u32 = m
  while x != u32(0) {
    b = b + u32(1)
    x = x >> u32(1)
  }
  b
}

trees: (n: u32, shape: u32): Bool {
  bulk_data: [41]intrusive.TreeNode
  fold_data: [41]intrusive.TreeNode
  finger_data: [41]intrusive.TreeNode
  order_data: [40]u32
  key_data: [128]u64
  out_data: [128]u32
  bulk: [*]intrusive.TreeNode = span(&bulk_data)
  fold: [*]intrusive.TreeNode = span(&fold_data)
  fingered: [*]intrusive.TreeNode = span(&finger_data)
  h: u32 = 40
  intrusive.tree_init(bulk, h)
  intrusive.tree_init(fold, h)
  intrusive.tree_init(fingered, h)
  i: u32 = 0
  while i < n {
    order_data[i] = i
    intrusive.tree_node_init(bulk, i, key_of(shape, i))
    intrusive.tree_node_init(fold, i, key_of(shape, i))
    intrusive.tree_node_init(fingered, i, key_of(shape, i))
    i = i + u32(1)
  }
  // Build in O(n) against n inserts, and against inserts with the
  // previous element as the finger.
  whole: []u32 = view(&order_data)
  intrusive.rb_build_sorted(bulk, h, subslice(whole, u32(0), n))
  i = u32(0)
  while i < n {
    finger: u32 = i == u32(0) ? intrusive.NIL | i - u32(1)
    intrusive.rb_insert_equal(fold, h, i)
    intrusive.rb_insert_after(fingered, h, finger, i)
    i = i + u32(1)
  }
  ok: Bool = intrusive.rb_validate(bulk, h) && intrusive.rb_validate(fingered, h)
  ok = ok && same_order(bulk, fold, h, true) && same_order(fingered, fold, h, true)
  ok = ok && intrusive.tree_height(bulk, h) == bits(n)
  // Batched lookup against the single lookup, hits and misses.
  q: u32 = 0
  while q < u32(128) {
    key_data[q] = u64(q)
    q = q + u32(1)
  }
  intrusive.tree_find_batch(fold, h, view(&key_data), span(&out_data))
  q = u32(0)
  while q < u32(128) {
    ok = ok && out_data[q] == intrusive.tree_find(fold, h, u64(q))
    q = q + u32(1)
  }
  // A wrong finger falls back to the plain insert: erase every third
  // element and put it back with an arbitrary finger.
  i = u32(0)
  while i < n {
    intrusive.rb_erase(fold, h, i)
    intrusive.rb_erase(fingered, h, i)
    intrusive.rb_insert_equal(fold, h, i)
    intrusive.rb_insert_after(fingered, h, (i * u32(7) + u32(3)) % n == i ? intrusive.NIL | (i * u32(7) + u32(3)) % n, i)
    ok = ok && same_order(fingered, fold, h, true)
    ok = ok && intrusive.rb_validate(fingered, h)
    i = i + u32(3)
  }
  // Clear: O(1) leaves the tree empty; the unlinking form also resets
  // every hook.
  ok = ok && intrusive.tree_clear_unlink(fold, h) == n && intrusive.tree_is_empty(fold, h) && intrusive.tree_validate(fold, h)
  i = u32(0)
  while i < n {
    ok = ok && !intrusive.tree_is_linked(fold, i)
    i = i + u32(1)
  }
  intrusive.tree_clear(bulk, h)
  ok && intrusive.tree_is_empty(bulk, h) && intrusive.tree_validate(bulk, h)
}

heaps: (n: u32, shape: u32): Bool {
  bulk_slots: [41]intrusive.HeapSlot
  fold_slots: [41]intrusive.HeapSlot
  bulk_pos: [40]u32
  fold_pos: [40]u32
  item_data: [40]u32
  key_data: [40]u64
  bs: [*]intrusive.HeapSlot = span(&bulk_slots)
  fs: [*]intrusive.HeapSlot = span(&fold_slots)
  bp: [*]u32 = span(&bulk_pos)
  fp: [*]u32 = span(&fold_pos)
  intrusive.heap_init(bs)
  intrusive.heap_init(fs)
  i: u32 = 0
  while i < n {
    item_data[i] = (i + u32(5)) % n
    key_data[i] = key_of(shape, (i * u32(17) + u32(2)) % n)
    intrusive.heap_push(fs, fp, item_data[i], key_data[i])
    i = i + u32(1)
  }
  items: []u32 = view(&item_data)
  keys: []u64 = view(&key_data)
  intrusive.heap_build(bs, bp, subslice(items, u32(0), n), subslice(keys, u32(0), n))
  ok: Bool = intrusive.heap_validate(bs, bp) && intrusive.heap_size(bs) == n
  // The same multiset: popping both yields the same keys.
  i = u32(0)
  while i < n {
    a: u32 = intrusive.heap_top(bs)
    b: u32 = intrusive.heap_top(fs)
    ok = ok && intrusive.heap_key(bs, bp, a) == intrusive.heap_key(fs, fp, b)
    _ = intrusive.heap_pop(bs, bp)
    _ = intrusive.heap_pop(fs, fp)
    i = i + u32(1)
  }
  ok && intrusive.heap_is_empty(bs) && intrusive.heap_validate(bs, bp)
}

hashes: (n: u32, shape: u32): Bool {
  small_data: [8]u32
  large_data: [64]u32
  stepped_data: [64]u32
  hooks: [40]intrusive.HashNode
  other_hooks: [40]intrusive.HashNode
  other_small: [8]u32
  query: [64]u64
  small: [*]u32 = span(&small_data)
  large: [*]u32 = span(&large_data)
  stepped: [*]u32 = span(&stepped_data)
  osmall: [*]u32 = span(&other_small)
  nodes: [*]intrusive.HashNode = span(&hooks)
  others: [*]intrusive.HashNode = span(&other_hooks)
  intrusive.hash_buckets_init(small)
  intrusive.hash_buckets_init(large)
  intrusive.hash_buckets_init(stepped)
  intrusive.hash_buckets_init(osmall)
  i: u32 = 0
  while i < n {
    intrusive.hash_node_init(nodes, i, intrusive.hash_mix(key_of(shape, i)))
    intrusive.hash_node_init(others, i, intrusive.hash_mix(key_of(shape, i)))
    intrusive.hash_insert(small, nodes, i)
    intrusive.hash_insert(osmall, others, i)
    i = i + u32(1)
  }
  q: u32 = 0
  while q < u32(64) {
    query[q] = intrusive.hash_mix(u64(q))
    q = q + u32(1)
  }
  ok: Bool = true
  // Rehash at once against rehash one bucket at a time: the same chains.
  intrusive.hash_rehash_all(small, large, nodes)
  cursor: u32 = 0
  while cursor < u32(8) {
    cursor = intrusive.hash_rehash_step(osmall, stepped, others, cursor, u32(1))
  }
  ok = ok && intrusive.hash_count(small, nodes) == u32(0) && intrusive.hash_count(large, nodes) == n
  ok = ok && intrusive.hash_validate(large, nodes) && intrusive.hash_validate(small, nodes)
  q = u32(0)
  while q < u32(64) {
    ok = ok && large[q] == stepped[q]
    q = q + u32(1)
  }
  i = u32(0)
  while i < n {
    ok = ok && nodes[i].next == others[i].next && nodes[i].prev == others[i].prev
    i = i + u32(1)
  }
  ok
}

lists: (n: u32): Bool {
  bulk_data: [42]intrusive.Link
  fold_data: [42]intrusive.Link
  bulk: [*]intrusive.Link = span(&bulk_data)
  fold: [*]intrusive.Link = span(&fold_data)
  intrusive.links_init(bulk)
  intrusive.links_init(fold)
  i: u32 = 0
  while i < n {
    intrusive.list_push_back(bulk, u32(40), i)
    intrusive.list_push_back(fold, u32(40), i)
    i = i + u32(1)
  }
  ok: Bool = true
  // Erase the middle third as one range against one at a time.
  n >= u32(3) ? {
    first: u32 = n / u32(3)
    last: u32 = (n * u32(2)) / u32(3)
    intrusive.list_erase_range(bulk, first, last)
    i = first
    while i <= last {
      intrusive.list_erase(fold, i)
      i = i + u32(1)
    }
    ok = intrusive.list_validate(bulk, u32(40)) && intrusive.list_size(bulk, u32(40)) == intrusive.list_size(fold, u32(40))
    x: u32 = intrusive.list_next(bulk, u32(40))
    y: u32 = intrusive.list_next(fold, u32(40))
    while x != u32(40) && y != u32(40) {
      ok = ok && x == y
      x = intrusive.list_next(bulk, x)
      y = intrusive.list_next(fold, y)
    }
    ok = ok && x == u32(40) && y == u32(40)
    // The erased run is still chained first..last.
    ok = ok && (first == last || intrusive.list_next(bulk, first) == first + u32(1))
  }
  remaining: u32 = intrusive.list_size(bulk, u32(40))
  ok = ok && intrusive.list_clear_unlink(bulk, u32(40)) == remaining && intrusive.list_is_empty(bulk, u32(40))
  intrusive.list_clear(fold, u32(40))
  ok && intrusive.list_is_empty(fold, u32(40)) && intrusive.list_validate(fold, u32(40))
}

main: (): i32 {
  bad: i32 = 0
  n: u32 = 0
  while n <= u32(40) {
    shape: u32 = 0
    while shape < u32(3) {
      !trees(n, shape) ? { bad = 2 }
      !heaps(n, shape) ? { bad = 4 }
      !hashes(n, shape) ? { bad = 5 }
      shape = shape + u32(1)
    }
    !lists(n) ? { bad = 6 }
    n = n + u32(1)
  }
  bad == 0 ? 42 | bad
}
`

func TestE2EStdlibIntrusiveBulkEqualsFold(t *testing.T) {
	skipInShort(t)
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/intrusive-bulk\noak 0.1.0\n",
		"main.oak": intrusiveBulkProgram,
	})
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
		t.Fatalf("bulk operations disagree with the fold of single operations (%d, abnormal=%v)", code, abnormal)
	}
}

// The worked examples of "building on intrusive" (stdlib/README.md): an
// LRU cache and a wait queue with timeouts, compiled and interpreted.
func TestE2EStdlibIntrusiveExamples(t *testing.T) {
	for _, name := range []string{"lru", "wait_queue"} {
		t.Run(name, func(t *testing.T) {
			source, err := os.ReadFile("../examples/intrusive_" + name + "/main.oak")
			if err != nil {
				t.Fatal(err)
			}
			root := writeModule(t, map[string]string{
				"oak.mod":  "module example.com/intrusive-example\noak 0.1.0\n",
				"main.oak": string(source),
			})
			if got := intrusiveInterpret(t, "intrusive-example-"+name, string(source)); got != 42 {
				t.Fatalf("interpreter returned %d", got)
			}
			if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
				t.Fatalf("example exited (%d, abnormal=%v)", code, abnormal)
			}
		})
	}
}

// The hook records' layout is part of the package's contract
// (stdlib/README.md, "Layout"): sizes, alignments and offsets are pinned
// at compile time, with the C compiler as the authority.
func TestE2EStdlibIntrusiveLayout(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod": "module example.com/intrusive-layout\noak 0.1.0\n",
		"main.oak": `package main

import("intrusive")

static_assert(size_of[intrusive.Link]() == u32(8))
static_assert(align_of[intrusive.Link]() == u32(4))
static_assert(offset_of[intrusive.Link](prev) == u32(4))
static_assert(size_of[intrusive.TreeNode]() == u32(32))
static_assert(offset_of[intrusive.TreeNode](count) == u32(24))
static_assert(offset_of[intrusive.TreeNode](weight) == u32(28))
static_assert(align_of[intrusive.TreeNode]() == u32(8))
static_assert(offset_of[intrusive.TreeNode](parent) == u32(8))
static_assert(offset_of[intrusive.TreeNode](left) == u32(12))
static_assert(offset_of[intrusive.TreeNode](right) == u32(16))
static_assert(offset_of[intrusive.TreeNode](meta) == u32(20))
static_assert(size_of[intrusive.HashNode]() == u32(16))
static_assert(offset_of[intrusive.HashNode](next) == u32(8))
static_assert(offset_of[intrusive.HashNode](prev) == u32(12))
static_assert(size_of[intrusive.HeapSlot]() == u32(16))
static_assert(offset_of[intrusive.HeapSlot](node) == u32(8))

main: (): i32 {
  42
}
`,
	})
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
		t.Fatalf("layout assertions failed (%d, abnormal=%v)", code, abnormal)
	}
}
