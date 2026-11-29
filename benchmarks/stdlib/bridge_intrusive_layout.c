/* intrusive_layout: layout and bulk-operation comparisons for the intrusive
   package. Backend "oak" is always the package's simple form; the other
   backends of a row are the variant under test (hooks embedded in the
   element record, an implicit array layout, a bulk operation, a C
   reference) and must return the same checksum. The generated C is kept in
   this translation unit; its main is renamed away. */
#define main oak_bench_unused_main
#include "oak_intrusive_layout.c"
#undef main
#include "runner.h"

#define FNV_SEED UINT64_C(14695981039346656037)
static inline uint64_t fnv(uint64_t acc, uint64_t v) { return (acc ^ v) * UINT64_C(1099511628211); }

static inline uint64_t mix64(uint64_t x) {
  uint64_t a = (x ^ (x >> 30)) * UINT64_C(13787848793156543929);
  uint64_t b = (a ^ (a >> 27)) * UINT64_C(10723151780598845931);
  return b ^ (b >> 31);
}

/* Everything a setup allocates is released by one teardown. */
static void *owned[48];
static int owned_count;
static void *own(size_t bytes) {
  void *memory = bench_alloc(bytes);
  if (owned_count == 48) { fprintf(stderr, "too many allocations in one setup\n"); exit(1); }
  owned[owned_count++] = memory;
  return memory;
}
static void release(void) {
  for (int i = 0; i < owned_count; ++i) free(owned[i]);
  owned_count = 0;
}

static void set_counts(const char *name, uint64_t items) {
  for (int i = 0; i < bench_workload_count; ++i) {
    if (strcmp(bench_workloads[i].name, name) == 0) {
      bench_workloads[i].items = items;
      bench_workloads[i].bytes = items * 8;
    }
  }
}

static int compare_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return x < y ? -1 : x > y;
}

static void fill_queries(uint64_t *dst, size_t count, const uint64_t *keys, size_t n, uint64_t seed) {
  uint64_t state = seed;
  for (size_t i = 0; i < count; ++i) {
    uint64_t r = bench_next(&state), v = bench_next(&state);
    dst[i] = (r & 1) ? keys[(r >> 1) % n] : v;
  }
}

/* Size classes: hooks that fit L1 (1k elements, a thousand rounds), fit L2
   (100k, ten rounds), exceed L2 (1M, one round). */
static size_t class_n(double scale, int size_class) {
  return size_class == 0 ? 1000 : size_class == 1 ? bench_scaled(scale, 100000) : bench_scaled(scale, 1000000);
}
static size_t class_rounds(double scale, int size_class) {
  return size_class == 0 ? bench_scaled(scale, 1000) : size_class == 1 ? 10 : 1;
}

/* ---- list: parallel hook array against embedded hooks ----------------------- */

static size_t list_n, list_words;
static oak_intrusive__Link *list_links;
static uint64_t *list_payload;
static void *list_records;
static uint32_t *list_order, *list_touch;

/* words: payload size in u64 words (2, 8, 32). The embedded record is one
   Link (8 bytes) followed by the payload. */
static void list_setup(const char *name, double scale, size_t words, int prebuilt) {
  list_n = bench_scaled(scale, 1000000);
  list_words = words;
  size_t record = 8 + 8 * words;
  list_links = own((list_n + 1) * sizeof *list_links);
  list_payload = own(list_n * words * sizeof *list_payload);
  list_records = own((list_n + 1) * record);
  list_order = own(list_n * sizeof *list_order);
  list_touch = own(list_n * sizeof *list_touch);
  bench_fill_perm(list_order, list_n, 61);
  bench_fill_perm(list_touch, list_n, 62);
  memset(list_payload, 0, list_n * words * sizeof *list_payload);
  memset(list_records, 0, (list_n + 1) * record);
  for (size_t i = 0; i < list_n; ++i) {
    uint64_t value = mix64(i + 1);
    list_payload[i * words] = value;
    memcpy((char *)list_records + i * record + 8, &value, sizeof value);
  }
  if (prebuilt) {
    oak_view_u32 order = { list_order, (u32)list_n };
    oak_span_oak_intrusive_Link links = { list_links, (u32)(list_n + 1) };
    oak_bench_soa_build(links, order);
    if (words == 2) oak_bench_aos16_build((oak_span_oak_Rec16){ list_records, (u32)(list_n + 1) }, order);
    if (words == 8) oak_bench_aos64_build((oak_span_oak_Rec64){ list_records, (u32)(list_n + 1) }, order);
    if (words == 32) oak_bench_aos256_build((oak_span_oak_Rec256){ list_records, (u32)(list_n + 1) }, order);
  }
  set_counts(name, list_n);
}

#define LIST_WORKLOADS(P, WORDS) \
  static void traverse_p##P##_setup(double scale) { list_setup("intrusive_layout/list_traverse_p" #P, scale, WORDS, 1); } \
  static void traverse_read_p##P##_setup(double scale) { list_setup("intrusive_layout/list_traverse_read_p" #P, scale, WORDS, 1); } \
  static void churn_p##P##_setup(double scale) { list_setup("intrusive_layout/list_churn_p" #P, scale, WORDS, 0); } \
  static uint64_t traverse_p##P##_run(int backend) { \
    if (backend == 0) return oak_bench_soa_traverse((oak_span_oak_intrusive_Link){ list_links, (u32)(list_n + 1) }); \
    return oak_bench_aos##P##_traverse((oak_span_oak_Rec##P){ list_records, (u32)(list_n + 1) }); \
  } \
  static uint64_t traverse_read_p##P##_run(int backend) { \
    if (backend == 0) return oak_bench_soa_traverse_read((oak_span_oak_intrusive_Link){ list_links, (u32)(list_n + 1) }, \
      (oak_view_u64){ list_payload, (u32)(list_n * WORDS) }, WORDS); \
    return oak_bench_aos##P##_traverse_read((oak_span_oak_Rec##P){ list_records, (u32)(list_n + 1) }); \
  } \
  static uint64_t churn_p##P##_run(int backend) { \
    oak_view_u32 order = { list_order, (u32)list_n }, touch = { list_touch, (u32)list_n }; \
    if (backend == 0) return oak_bench_soa_churn((oak_span_oak_intrusive_Link){ list_links, (u32)(list_n + 1) }, order, touch); \
    return oak_bench_aos##P##_churn((oak_span_oak_Rec##P){ list_records, (u32)(list_n + 1) }, order, touch); \
  }

LIST_WORKLOADS(16, 2)
LIST_WORKLOADS(64, 8)
LIST_WORKLOADS(256, 32)

/* ---- tree: hook array beside the payload against embedded hooks --------------
   The embedded form is a C reference: a record of the 32-byte hook followed
   by the payload, index-linked exactly as the Oak hook array is, read by
   the same descent with no bounds checks. "c_soa" runs that same C descent
   over the Oak hook array and the separate payload array, so c_soa against
   c_embedded isolates the layout and oak against c_soa the Oak code. */

typedef struct { uint64_t key; uint32_t parent, left, right, meta, count, weight; } inode;

static size_t tree_n, tree_rounds, tree_words;
static oak_intrusive__TreeNode *tree_nodes;
static uint64_t *tree_keys, *tree_queries, *tree_payload, *tree_sorted, *tree_eytz;
static char *tree_records;
static uint32_t *tree_order, *tree_out;

#define INODE(base, stride, i) ((const inode *)((base) + (size_t)(i) * (stride)))

static inline __attribute__((always_inline)) uint64_t ctree_find_payload(const char *base, size_t stride, const uint64_t *payload, size_t words) {
  uint32_t h = (uint32_t)tree_n;
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < tree_rounds; ++r) {
    for (size_t k = 0; k < tree_n; ++k) {
      uint64_t key = tree_queries[k];
      uint32_t x = INODE(base, stride, h)->left;
      while (x != h && INODE(base, stride, x)->key != key) x = key < INODE(base, stride, x)->key ? INODE(base, stride, x)->left : INODE(base, stride, x)->right;
      uint64_t value = 1;
      if (x != h) {
        if (payload) value = payload[(size_t)x * words];
        else memcpy(&value, base + (size_t)x * stride + sizeof(inode), sizeof value);
      }
      acc = fnv(acc, value);
    }
  }
  return acc;
}

static inline __attribute__((always_inline)) uint64_t ctree_scan_payload(const char *base, size_t stride, const uint64_t *payload, size_t words) {
  uint32_t h = (uint32_t)tree_n;
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < tree_rounds; ++r) {
    uint32_t x = INODE(base, stride, h)->right;
    while (x != h) {
      uint64_t value;
      if (payload) value = payload[(size_t)x * words];
      else memcpy(&value, base + (size_t)x * stride + sizeof(inode), sizeof value);
      acc = fnv(acc, value);
      uint32_t next = INODE(base, stride, x)->right;
      if (next != h) {
        while (INODE(base, stride, next)->left != h) next = INODE(base, stride, next)->left;
      } else {
        uint32_t c = x;
        next = INODE(base, stride, c)->parent;
        while (next != h && INODE(base, stride, next)->right == c) { c = next; next = INODE(base, stride, c)->parent; }
      }
      x = next;
    }
  }
  return acc;
}

/* Builds the red-black tree over random keys with the package, and when
   words is nonzero the payload array and the embedded copy. */
static void tree_setup(const char *name, double scale, int size_class, size_t words) {
  tree_n = class_n(scale, size_class);
  tree_rounds = class_rounds(scale, size_class);
  tree_words = words;
  tree_keys = own(tree_n * sizeof *tree_keys);
  tree_queries = own(tree_n * sizeof *tree_queries);
  tree_nodes = own((tree_n + 1) * sizeof *tree_nodes);
  tree_out = own(tree_n * sizeof *tree_out);
  bench_fill_u64(tree_keys, tree_n, 31);
  fill_queries(tree_queries, tree_n, tree_keys, tree_n, 33);
  oak_bench_tree_build((oak_span_oak_intrusive_TreeNode){ tree_nodes, (u32)(tree_n + 1) }, (oak_view_u64){ tree_keys, (u32)tree_n });
  if (words) {
    size_t stride = sizeof(inode) + 8 * words;
    tree_payload = own(tree_n * words * sizeof *tree_payload);
    tree_records = own((tree_n + 1) * stride);
    memset(tree_payload, 0, tree_n * words * sizeof *tree_payload);
    memset(tree_records, 0, (tree_n + 1) * stride);
    for (size_t i = 0; i <= tree_n; ++i) {
      memcpy(tree_records + i * stride, &tree_nodes[i], sizeof(inode));
      if (i < tree_n) {
        uint64_t value = mix64(i + 1);
        tree_payload[i * words] = value;
        memcpy(tree_records + i * stride + sizeof(inode), &value, sizeof value);
      }
    }
  }
  set_counts(name, tree_n * tree_rounds);
}

#define TREE_PAYLOAD_WORKLOADS(P, WORDS) \
  static uint64_t tree_find_p##P##_run(int backend) { \
    if (backend == 0) return oak_bench_tree_find_payload((oak_span_oak_intrusive_TreeNode){ tree_nodes, (u32)(tree_n + 1) }, \
      (oak_view_u64){ tree_payload, (u32)(tree_n * WORDS) }, WORDS, (oak_view_u64){ tree_queries, (u32)tree_n }, (u32)tree_rounds); \
    if (backend == 1) return ctree_find_payload((const char *)tree_nodes, sizeof(inode), tree_payload, WORDS); \
    return ctree_find_payload(tree_records, sizeof(inode) + 8 * WORDS, NULL, 0); \
  } \
  static uint64_t tree_scan_p##P##_run(int backend) { \
    if (backend == 0) return oak_bench_tree_scan_payload((oak_span_oak_intrusive_TreeNode){ tree_nodes, (u32)(tree_n + 1) }, \
      (oak_view_u64){ tree_payload, (u32)(tree_n * WORDS) }, WORDS, (u32)tree_rounds); \
    if (backend == 1) return ctree_scan_payload((const char *)tree_nodes, sizeof(inode), tree_payload, WORDS); \
    return ctree_scan_payload(tree_records, sizeof(inode) + 8 * WORDS, NULL, 0); \
  } \
  static void tree_find_1k_p##P##_setup(double scale) { tree_setup("intrusive_layout/tree_find_1k_p" #P, scale, 0, WORDS); } \
  static void tree_find_1m_p##P##_setup(double scale) { tree_setup("intrusive_layout/tree_find_1m_p" #P, scale, 2, WORDS); } \
  static void tree_scan_1m_p##P##_setup(double scale) { tree_setup("intrusive_layout/tree_scan_1m_p" #P, scale, 2, WORDS); }

TREE_PAYLOAD_WORKLOADS(16, 2)
TREE_PAYLOAD_WORKLOADS(64, 8)
TREE_PAYLOAD_WORKLOADS(256, 32)

/* ---- implicit layouts against tree_find --------------------------------------- */

static void eytzinger_fill(size_t slot, size_t *next) {
  if (slot > tree_n) return;
  eytzinger_fill(2 * slot, next);
  tree_eytz[slot] = tree_sorted[(*next)++];
  eytzinger_fill(2 * slot + 1, next);
}

static void search_setup(const char *name, double scale, int size_class) {
  tree_setup(name, scale, size_class, 0);
  tree_sorted = own(tree_n * sizeof *tree_sorted);
  tree_eytz = own((tree_n + 1) * sizeof *tree_eytz);
  memcpy(tree_sorted, tree_keys, tree_n * sizeof *tree_sorted);
  qsort(tree_sorted, tree_n, sizeof *tree_sorted, compare_u64);
  size_t next = 0;
  tree_eytz[0] = 0;
  eytzinger_fill(1, &next);
}

static void search_1k_setup(double scale) { search_setup("intrusive_layout/search_1k", scale, 0); }
static void search_100k_setup(double scale) { search_setup("intrusive_layout/search_100k", scale, 1); }
static void search_1m_setup(double scale) { search_setup("intrusive_layout/search_1m", scale, 2); }

static uint64_t search_run(int backend) {
  oak_view_u64 queries = { tree_queries, (u32)tree_n };
  if (backend == 0) return oak_bench_find_tree((oak_span_oak_intrusive_TreeNode){ tree_nodes, (u32)(tree_n + 1) }, queries, (u32)tree_rounds);
  if (backend == 1) return oak_bench_find_sorted_span((oak_view_u64){ tree_sorted, (u32)tree_n }, queries, (u32)tree_rounds);
  return oak_bench_find_eytzinger((oak_view_u64){ tree_eytz, (u32)(tree_n + 1) }, queries, (u32)tree_rounds);
}

/* ---- batched lookups ------------------------------------------------------------ */

static void find_batch_1k_setup(double scale) { tree_setup("intrusive_layout/tree_find_batch_1k", scale, 0, 0); }
static void find_batch_100k_setup(double scale) { tree_setup("intrusive_layout/tree_find_batch_100k", scale, 1, 0); }
static void find_batch_1m_setup(double scale) { tree_setup("intrusive_layout/tree_find_batch_1m", scale, 2, 0); }

static uint64_t find_batch_run(int backend) {
  return oak_bench_tree_find_out((oak_span_oak_intrusive_TreeNode){ tree_nodes, (u32)(tree_n + 1) }, (oak_view_u64){ tree_queries, (u32)tree_n },
    (oak_span_u32){ tree_out, (u32)tree_n }, backend == 1 ? oak_Bool_True : oak_Bool_False, (u32)tree_rounds);
}

static size_t hash_n, hash_buckets, hash_open;
static uint64_t *hash_hashes, *hash_queries;
static uint32_t *hash_heads, *hash_grown, *hash_out;
static oak_intrusive__HashNode *hash_nodes;
static oak_hash_utable__HashSetSlot *hash_slots;

/* open: also build the open-addressed table (twice as many slots as keys). */
static void hash_setup(const char *name, size_t n, int open, int grown) {
  hash_n = n;
  hash_buckets = 1;
  while (hash_buckets < hash_n) hash_buckets <<= 1;
  hash_hashes = own(hash_n * sizeof *hash_hashes);
  hash_queries = own(hash_n * sizeof *hash_queries);
  hash_heads = own(hash_buckets * sizeof *hash_heads);
  hash_nodes = own(hash_n * sizeof *hash_nodes);
  hash_out = own(hash_n * sizeof *hash_out);
  bench_fill_u64(hash_hashes, hash_n, 41);
  for (size_t i = 0; i < hash_n; ++i) hash_hashes[i] = mix64(hash_hashes[i]);
  fill_queries(hash_queries, hash_n, hash_hashes, hash_n, 43);
  oak_bench_hash_build((oak_span_u32){ hash_heads, (u32)hash_buckets }, (oak_span_oak_intrusive_HashNode){ hash_nodes, (u32)hash_n },
    (oak_view_u64){ hash_hashes, (u32)hash_n });
  if (open) {
    hash_open = 2 * hash_n;
    hash_slots = own(hash_open * sizeof *hash_slots);
    memset(hash_slots, 0, hash_open * sizeof *hash_slots);
    oak_bench_open_build((oak_span_oak_hash_utable_HashSetSlot){ hash_slots, (u32)hash_open }, (oak_view_u64){ hash_hashes, (u32)hash_n });
  }
  if (grown) hash_grown = own(2 * hash_buckets * sizeof *hash_grown);
  set_counts(name, hash_n);
}

static void hash_find_open_100k_setup(double scale) { hash_setup("intrusive_layout/hash_find_open_100k", bench_scaled(scale, 100000), 1, 0); }
static void hash_find_open_4m_setup(double scale) { hash_setup("intrusive_layout/hash_find_open_4m", bench_scaled(scale, 4000000), 1, 0); }

/* The chained set against open addressing over the same keys. */
static uint64_t hash_find_open_run(int backend) {
  oak_view_u64 queries = { hash_queries, (u32)hash_n };
  if (backend == 1) return oak_bench_open_find((oak_view_oak_hash_utable_HashSetSlot){ hash_slots, (u32)hash_open }, queries);
  return oak_bench_hash_find_out((oak_span_u32){ hash_heads, (u32)hash_buckets }, (oak_span_oak_intrusive_HashNode){ hash_nodes, (u32)hash_n },
    queries, (oak_span_u32){ hash_out, (u32)hash_n });
}

static void hash_rehash_setup(double scale) {
  hash_setup("intrusive_layout/hash_rehash_all", bench_scaled(scale, 1000000), 0, 1);
  set_counts("intrusive_layout/hash_rehash_all", 2 * hash_n);
}

static uint64_t hash_rehash_run(int backend) {
  (void)backend;
  return oak_bench_hash_rehash((oak_span_u32){ hash_heads, (u32)hash_buckets }, (oak_span_u32){ hash_grown, (u32)(2 * hash_buckets) },
    (oak_span_oak_intrusive_HashNode){ hash_nodes, (u32)hash_n });
}

/* ---- bulk construction ---------------------------------------------------------- */

static void fill_setup(const char *name, double scale, int size_class) {
  tree_n = class_n(scale, size_class);
  tree_rounds = class_rounds(scale, size_class);
  tree_keys = own(tree_n * sizeof *tree_keys);
  tree_order = own(tree_n * sizeof *tree_order);
  tree_nodes = own((tree_n + 1) * sizeof *tree_nodes);
  bench_fill_u64(tree_keys, tree_n, 31);
  qsort(tree_keys, tree_n, sizeof *tree_keys, compare_u64);
  for (size_t i = 0; i < tree_n; ++i) tree_order[i] = (uint32_t)i;
  set_counts(name, tree_n * tree_rounds);
}

static uint64_t fill_run(int backend) {
  return oak_bench_tree_sorted_fill((oak_span_oak_intrusive_TreeNode){ tree_nodes, (u32)(tree_n + 1) }, (oak_view_u64){ tree_keys, (u32)tree_n },
    (oak_view_u32){ tree_order, (u32)tree_n }, (u32)backend, (u32)tree_rounds);
}

#define FILL_WORKLOAD(id, name, size_class) \
  static void id##_setup(double scale) { fill_setup(name, scale, size_class); } \
  static uint64_t id##_run(int backend) { return fill_run(backend); }

FILL_WORKLOAD(rb_fill_1k, "intrusive_layout/rb_sorted_fill_1k", 0)
FILL_WORKLOAD(rb_fill_1m, "intrusive_layout/rb_sorted_fill_1m", 2)

static size_t heap_n;
static uint64_t *heap_keys, *heap_plain;
static uint32_t *heap_items, *heap_pos;
static oak_intrusive__HeapSlot *heap_slots;

static void heap_setup(const char *name, double scale) {
  heap_n = bench_scaled(scale, 1000000);
  heap_keys = own(heap_n * sizeof *heap_keys);
  heap_plain = own((heap_n + 4) * sizeof *heap_plain);
  heap_items = own(heap_n * sizeof *heap_items);
  heap_pos = own(heap_n * sizeof *heap_pos);
  heap_slots = own((heap_n + 4) * sizeof *heap_slots);
  bench_fill_u64(heap_keys, heap_n, 51);
  for (size_t i = 0; i < heap_n; ++i) heap_items[i] = (uint32_t)i;
  memset(heap_pos, 0, heap_n * sizeof *heap_pos);
  set_counts(name, heap_n);
}

static void heap_fill_setup(double scale) { heap_setup("intrusive_layout/heap_fill", scale); }
static void heap_layouts_setup(double scale) { heap_setup("intrusive_layout/heap_push_pop", scale); }

static uint64_t heap_fill_run(int backend) {
  return oak_bench_heap_fill((oak_span_oak_intrusive_HeapSlot){ heap_slots, (u32)(heap_n + 1) }, (oak_span_u32){ heap_pos, (u32)heap_n },
    (oak_view_u32){ heap_items, (u32)heap_n }, (oak_view_u64){ heap_keys, (u32)heap_n }, backend == 1 ? oak_Bool_True : oak_Bool_False);
}

/* The addressable heap of the package, pushed and drained through its
   public operations. */
static uint64_t heap_oak_push_pop(void) {
  oak_span_oak_intrusive_HeapSlot slots = { heap_slots, (u32)(heap_n + 1) };
  oak_span_u32 pos = { heap_pos, (u32)heap_n };
  oak_intrusive__heap_uinit(slots);
  for (size_t i = 0; i < heap_n; ++i) oak_intrusive__heap_upush(slots, pos, (u32)i, heap_keys[i]);
  uint64_t acc = FNV_SEED;
  while (heap_slots[0].node != 0) {
    acc = fnv(acc, heap_slots[1].key);
    (void)oak_intrusive__heap_upop(slots, pos);
  }
  return acc;
}

/* An addressable 4-ary heap in the package's representation (slot 0 is the
   header; the children of slot k are 4k-2 .. 4k+1, its parent (k+2)/4),
   position back-references included. */
static uint64_t heap_c_quad(void) {
  typedef struct { uint64_t key; uint32_t node; } slot;
  slot *s = (slot *)heap_slots;
  uint32_t *pos = heap_pos, n = 0;
  for (size_t i = 0; i < heap_n; ++i) {
    uint64_t key = heap_keys[i];
    uint32_t hole = ++n, parent = (hole + 2) >> 2;
    while (hole > 1 && key < s[parent].key) {
      s[hole] = s[parent]; pos[s[hole].node] = hole;
      hole = parent; parent = (hole + 2) >> 2;
    }
    s[hole].key = key; s[hole].node = (uint32_t)i; pos[i] = hole;
  }
  uint64_t acc = FNV_SEED;
  while (n != 0) {
    acc = fnv(acc, s[1].key);
    pos[s[1].node] = 0;
    slot last = s[n--];
    if (n == 0) break;
    uint32_t hole = 1;
    for (;;) {
      uint32_t first = 4 * hole - 2;
      if (first > n) break;
      uint32_t best = first, end = first + 3 < n ? first + 3 : n;
      for (uint32_t c = first + 1; c <= end; ++c) if (s[c].key < s[best].key) best = c;
      if (!(s[best].key < last.key)) break;
      s[hole] = s[best]; pos[s[hole].node] = hole;
      hole = best;
    }
    s[hole] = last; pos[last.node] = hole;
  }
  return acc;
}

/* A plain binary heap of keys: no element identity, no back-references. */
static uint64_t heap_c_plain(void) {
  uint64_t *h = heap_plain;
  size_t n = 0;
  for (size_t i = 0; i < heap_n; ++i) {
    uint64_t key = heap_keys[i];
    size_t hole = ++n;
    while (hole > 1 && key < h[hole >> 1]) { h[hole] = h[hole >> 1]; hole >>= 1; }
    h[hole] = key;
  }
  uint64_t acc = FNV_SEED;
  while (n != 0) {
    acc = fnv(acc, h[1]);
    uint64_t last = h[n--];
    size_t hole = 1;
    while (2 * hole <= n) {
      size_t child = 2 * hole;
      if (child < n && h[child + 1] < h[child]) child++;
      if (!(h[child] < last)) break;
      h[hole] = h[child];
      hole = child;
    }
    h[hole] = last;
  }
  return acc;
}

static uint64_t heap_layouts_run(int backend) {
  return backend == 0 ? heap_oak_push_pop() : backend == 1 ? heap_c_quad() : heap_c_plain();
}

/* ---- clear ---------------------------------------------------------------------- */

static void clear_setup(double scale) {
  list_n = bench_scaled(scale, 1000000);
  list_links = own((list_n + 1) * sizeof *list_links);
  set_counts("intrusive_layout/list_clear", list_n);
}

static uint64_t clear_run(int backend) {
  return oak_bench_list_clear((oak_span_oak_intrusive_Link){ list_links, (u32)(list_n + 1) }, backend == 1 ? oak_Bool_True : oak_Bool_False);
}

/* ---- timers --------------------------------------------------------------------- */

#define TIMER_COUNT 131072
static size_t timer_ticks;
static uint32_t *timer_ids, *timer_deltas, *timer_pos;
static uint64_t *timer_deadlines;
static oak_intrusive__Link *timer_links;
static oak_intrusive__HeapSlot *timer_slots;

static void timer_setup(double scale) {
  timer_ticks = bench_scaled(scale, 250000);
  size_t events = timer_ticks * 12;
  timer_ids = own(events * sizeof *timer_ids);
  timer_deltas = own(events * sizeof *timer_deltas);
  timer_pos = own(TIMER_COUNT * sizeof *timer_pos);
  timer_deadlines = own(TIMER_COUNT * sizeof *timer_deadlines);
  timer_links = own((TIMER_COUNT + 258) * sizeof *timer_links);
  timer_slots = own((TIMER_COUNT + 1) * sizeof *timer_slots);
  uint64_t state = 71;
  for (size_t k = 0; k < events; ++k) {
    uint64_t r = bench_next(&state);
    timer_ids[k] = (uint32_t)(r % TIMER_COUNT);
    timer_deltas[k] = (uint32_t)((r >> 32) % 20000);
  }
  set_counts("intrusive_layout/timer_churn", events);
}

static uint64_t timer_run(int backend) {
  oak_view_u32 ids = { timer_ids, (u32)(timer_ticks * 12) }, deltas = { timer_deltas, (u32)(timer_ticks * 12) };
  if (backend == 0) return oak_bench_timer_wheel((oak_span_oak_intrusive_Link){ timer_links, TIMER_COUNT + 258 },
    (oak_span_u64){ timer_deadlines, TIMER_COUNT }, ids, deltas, (u32)timer_ticks);
  return oak_bench_timer_heap((oak_span_oak_intrusive_HeapSlot){ timer_slots, TIMER_COUNT + 1 }, (oak_span_u32){ timer_pos, TIMER_COUNT },
    ids, deltas, (u32)timer_ticks);
}

#define LIST_ROWS(P) \
  { "intrusive_layout/list_traverse_p" #P, { "oak", "oak_embedded" }, 2, traverse_p##P##_setup, traverse_p##P##_run, release, 0, 0 }, \
  { "intrusive_layout/list_traverse_read_p" #P, { "oak", "oak_embedded" }, 2, traverse_read_p##P##_setup, traverse_read_p##P##_run, release, 0, 0 }, \
  { "intrusive_layout/list_churn_p" #P, { "oak", "oak_embedded" }, 2, churn_p##P##_setup, churn_p##P##_run, release, 0, 0 }
#define TREE_ROWS(P) \
  { "intrusive_layout/tree_find_1k_p" #P, { "oak", "c_soa", "c_embedded" }, 3, tree_find_1k_p##P##_setup, tree_find_p##P##_run, release, 0, 0 }, \
  { "intrusive_layout/tree_find_1m_p" #P, { "oak", "c_soa", "c_embedded" }, 3, tree_find_1m_p##P##_setup, tree_find_p##P##_run, release, 0, 0 }, \
  { "intrusive_layout/tree_scan_1m_p" #P, { "oak", "c_soa", "c_embedded" }, 3, tree_scan_1m_p##P##_setup, tree_scan_p##P##_run, release, 0, 0 }
#define FILL_ROW(id, name) { name, { "oak", "oak_build_sorted", "oak_insert_after" }, 3, id##_setup, id##_run, release, 0, 0 }

BenchWorkload bench_workloads[] = {
  LIST_ROWS(16), LIST_ROWS(64), LIST_ROWS(256),
  TREE_ROWS(16), TREE_ROWS(64), TREE_ROWS(256),
  { "intrusive_layout/search_1k", { "oak", "oak_sorted_span", "oak_eytzinger" }, 3, search_1k_setup, search_run, release, 0, 0 },
  { "intrusive_layout/search_100k", { "oak", "oak_sorted_span", "oak_eytzinger" }, 3, search_100k_setup, search_run, release, 0, 0 },
  { "intrusive_layout/search_1m", { "oak", "oak_sorted_span", "oak_eytzinger" }, 3, search_1m_setup, search_run, release, 0, 0 },
  { "intrusive_layout/tree_find_batch_1k", { "oak", "oak_batch" }, 2, find_batch_1k_setup, find_batch_run, release, 0, 0 },
  { "intrusive_layout/tree_find_batch_100k", { "oak", "oak_batch" }, 2, find_batch_100k_setup, find_batch_run, release, 0, 0 },
  { "intrusive_layout/tree_find_batch_1m", { "oak", "oak_batch" }, 2, find_batch_1m_setup, find_batch_run, release, 0, 0 },
  { "intrusive_layout/hash_find_open_100k", { "oak", "oak_open_addressing" }, 2, hash_find_open_100k_setup, hash_find_open_run, release, 0, 0 },
  { "intrusive_layout/hash_find_open_4m", { "oak", "oak_open_addressing" }, 2, hash_find_open_4m_setup, hash_find_open_run, release, 0, 0 },
  { "intrusive_layout/hash_rehash_all", { "oak" }, 1, hash_rehash_setup, hash_rehash_run, release, 0, 0 },
  FILL_ROW(rb_fill_1k, "intrusive_layout/rb_sorted_fill_1k"),
  FILL_ROW(rb_fill_1m, "intrusive_layout/rb_sorted_fill_1m"),
  { "intrusive_layout/heap_fill", { "oak", "oak_heap_build" }, 2, heap_fill_setup, heap_fill_run, release, 0, 0 },
  { "intrusive_layout/heap_push_pop", { "oak", "c_heap_4ary", "c_plain_heap" }, 3, heap_layouts_setup, heap_layouts_run, release, 0, 0 },
  { "intrusive_layout/list_clear", { "oak", "oak_clear_unlink" }, 2, clear_setup, clear_run, release, 0, 0 },
  { "intrusive_layout/timer_churn", { "oak", "oak_heap" }, 2, timer_setup, timer_run, release, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
