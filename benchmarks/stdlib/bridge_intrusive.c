/* intrusive: Oak's index-linked intrusive containers against pointer-linked
   C references written here (a list_head-style list, a red-black tree that
   is the same CLRS algorithm with a header node, an hlist-style chained
   hash set, an addressable binary heap) and against the legacy prelude's
   dlist_* and min_heap_* ("oak_legacy"). The generated C is kept in this
   translation unit; its main is renamed away. */
#define main oak_bench_unused_main
#include "oak_intrusive.c"
#undef main
#include "runner.h"

#define FNV_SEED UINT64_C(14695981039346656037)
static inline uint64_t fnv(uint64_t acc, uint64_t v) { return (acc ^ v) * UINT64_C(1099511628211); }

/* Half the queries are present keys, half are fresh draws. Twin of
   fillQueries in goref/intrusive.go. */
static void fill_queries(uint64_t *dst, size_t count, const uint64_t *keys, size_t n, uint64_t seed) {
  uint64_t state = seed;
  for (size_t i = 0; i < count; ++i) {
    uint64_t r = bench_next(&state), v = bench_next(&state);
    dst[i] = (r & 1) ? keys[(r >> 1) % n] : v;
  }
}

static int compare_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return x < y ? -1 : x > y;
}

static void set_counts(const char *name, uint64_t items) {
  for (int i = 0; i < bench_workload_count; ++i) {
    if (strcmp(bench_workloads[i].name, name) == 0) {
      bench_workloads[i].items = items;
      bench_workloads[i].bytes = items * 8;
    }
  }
}

/* ---- lists ------------------------------------------------------------- */

typedef struct clink { struct clink *next, *prev; } clink;

static inline void clist_init(clink *s) { s->next = s; s->prev = s; }
static inline void clist_add_tail(clink *s, clink *i) {
  clink *before = s->prev;
  i->next = s; i->prev = before; before->next = i; s->prev = i;
}
static inline void clist_add(clink *s, clink *i) {
  clink *after = s->next;
  i->next = after; i->prev = s; after->prev = i; s->next = i;
}
static inline void clist_del(clink *i) { i->prev->next = i->next; i->next->prev = i->prev; }
static inline void clist_del_init(clink *i) { clist_del(i); i->next = i; i->prev = i; }
static inline void clist_splice_tail(clink *pos, clink *src) {
  clink *first = src->next;
  if (first != src) {
    clink *last = src->prev, *before = pos->prev;
    before->next = first; first->prev = before; last->next = pos; pos->prev = last;
    clist_init(src);
  }
}

static size_t list_n, list_rounds, list_lists, list_pairs;
static oak_intrusive__Link *list_links;
static oak_LegacyNode *list_legacy;
static clink *list_c;
static uint32_t *list_order, *list_pair;
static uint64_t *list_keys;

static void list_free(void) {
  free(list_links); free(list_legacy); free(list_c); free(list_order); free(list_pair); free(list_keys);
  list_links = NULL; list_legacy = NULL; list_c = NULL; list_order = NULL; list_pair = NULL; list_keys = NULL;
}

static void list_alloc(size_t n, size_t sentinels) {
  list_n = n;
  list_links = bench_alloc((n + sentinels) * sizeof *list_links);
  list_legacy = bench_alloc(n * sizeof *list_legacy);
  list_c = bench_alloc((n + sentinels) * sizeof *list_c);
}

static void push_pop_setup(double scale) {
  list_alloc(bench_scaled(scale, 100000), 1);
  list_rounds = 10;
  set_counts("intrusive/list_push_pop", list_n * list_rounds);
}

static uint64_t push_pop_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_Link links = { list_links, (u32)(list_n + 1) };
    return oak_bench_list_push_pop(links, (u32)list_rounds);
  }
  if (backend == 2) {
    oak_IntrusiveCursor cursor;
    memset(&cursor, 0, sizeof cursor);
    memset(list_legacy, 0, list_n * sizeof *list_legacy);
    oak_span_oak_IntrusiveCursor cursors = { &cursor, 1 };
    oak_span_oak_LegacyNode nodes = { list_legacy, (u32)list_n };
    return oak_bench_legacy_push_pop(cursors, nodes, (u32)list_rounds);
  }
  clink *s = list_c + list_n;
  clist_init(s);
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < list_rounds; ++r) {
    for (size_t i = 0; i < list_n; ++i) clist_add_tail(s, list_c + i);
    while (s->next != s) {
      clink *x = s->next;
      clist_del_init(x);
      acc = fnv(acc, (uint64_t)(x - list_c));
    }
  }
  return acc;
}

static void erase_setup(double scale) {
  list_alloc(bench_scaled(scale, 1000000), 1);
  list_order = bench_alloc(list_n * sizeof *list_order);
  bench_fill_perm(list_order, list_n, 21);
  set_counts("intrusive/list_erase", list_n);
}

static uint64_t erase_run(int backend) {
  oak_view_u32 order = { list_order, (u32)list_n };
  if (backend == 0) {
    oak_span_oak_intrusive_Link links = { list_links, (u32)(list_n + 1) };
    return oak_bench_list_erase(links, order);
  }
  if (backend == 2) {
    /* The legacy hooks must start zeroed; the clear is inside the timed
       region (12 bytes per element against two random accesses each). */
    oak_IntrusiveCursor cursor;
    memset(&cursor, 0, sizeof cursor);
    memset(list_legacy, 0, list_n * sizeof *list_legacy);
    oak_span_oak_IntrusiveCursor cursors = { &cursor, 1 };
    oak_span_oak_LegacyNode nodes = { list_legacy, (u32)list_n };
    return oak_bench_legacy_erase(cursors, nodes, order);
  }
  clink *s = list_c + list_n;
  clist_init(s);
  for (size_t i = 0; i < list_n; ++i) clist_add_tail(s, list_c + i);
  for (size_t k = 0; k < list_n; ++k) {
    clink *j = list_c + list_order[k];
    clist_del(j);
    clist_add(s, j);
  }
  uint64_t acc = FNV_SEED;
  for (clink *x = s->next; x != s; x = x->next) acc = fnv(acc, (uint64_t)(x - list_c));
  return acc;
}

static void splice_setup(double scale) {
  list_lists = 256;
  list_alloc(bench_scaled(scale, 65536), list_lists);
  list_pairs = bench_scaled(scale, 1000000);
  list_pair = bench_alloc(2 * list_pairs * sizeof *list_pair);
  uint64_t state = 22;
  for (size_t k = 0; k < list_pairs; ++k) {
    uint64_t r = bench_next(&state);
    uint32_t a = (uint32_t)(r % list_lists);
    list_pair[2 * k] = a;
    list_pair[2 * k + 1] = (uint32_t)((a + 1 + (r >> 32) % (list_lists - 1)) % list_lists);
  }
  set_counts("intrusive/list_splice", list_pairs);
}

static uint64_t splice_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_Link links = { list_links, (u32)(list_n + list_lists) };
    oak_view_u32 pairs = { list_pair, (u32)(2 * list_pairs) };
    return oak_bench_list_splice(links, (u32)list_lists, pairs);
  }
  clink *heads = list_c + list_n;
  for (size_t s = 0; s < list_lists; ++s) clist_init(heads + s);
  for (size_t i = 0; i < list_n; ++i) clist_add_tail(heads + i % list_lists, list_c + i);
  for (size_t k = 0; k < list_pairs; ++k) clist_splice_tail(heads + list_pair[2 * k], heads + list_pair[2 * k + 1]);
  uint64_t acc = FNV_SEED;
  for (size_t s = 0; s < list_lists; ++s) {
    for (clink *x = heads[s].next; x != heads + s; x = x->next) acc = fnv(acc, (uint64_t)(x - list_c));
    acc = fnv(acc, (uint64_t)list_n);
  }
  return acc;
}

static void sort_setup(double scale) {
  list_alloc(bench_scaled(scale, 1000000), 1);
  list_keys = bench_alloc(list_n * sizeof *list_keys);
  bench_fill_u64(list_keys, list_n, 23);
  set_counts("intrusive/list_sort", list_n);
}

static uint64_t sort_run(int backend) {
  (void)backend;
  oak_span_oak_intrusive_Link links = { list_links, (u32)(list_n + 1) };
  oak_view_u64 keys = { list_keys, (u32)list_n };
  return oak_bench_list_sort(links, keys);
}

/* ---- red-black tree reference ----------------------------------------------
   The bottom-up CLRS algorithm of stdlib/intrusive_tree.oak with pointers
   for indices (a header node whose left is the root and whose right is the
   cached minimum, and which stands for every missing child), in the node
   layout of Linux's rb_node: the color lives in the low bit of the parent
   pointer, so a node is 24 bytes of links plus the 8-byte key, 32 bytes
   against the Oak hook's 24. It is not a port of lib/rbtree.c. */

typedef struct crb { uintptr_t pc; struct crb *left, *right; uint64_t key; } crb;

#define CRB_PARENT(x) ((crb *)((x)->pc & ~(uintptr_t)1))
#define CRB_RED(x) ((x)->pc & 1)
static inline void crb_set_parent(crb *x, crb *p) { x->pc = (uintptr_t)p | (x->pc & 1); }
static inline void crb_set_color(crb *x, uintptr_t red) { x->pc = (x->pc & ~(uintptr_t)1) | red; }

static void crb_init(crb *h) { h->key = 0; h->pc = (uintptr_t)h; h->left = h; h->right = h; }

static inline void crb_rotate_left(crb *x) {
  crb *y = x->right, *inner = y->left, *p = CRB_PARENT(x);
  x->right = inner; crb_set_parent(inner, x); crb_set_parent(y, p);
  if (p->left == x) p->left = y; else p->right = y;
  y->left = x; crb_set_parent(x, y);
}
static inline void crb_rotate_right(crb *x) {
  crb *y = x->left, *inner = y->right, *p = CRB_PARENT(x);
  x->left = inner; crb_set_parent(inner, x); crb_set_parent(y, p);
  if (p->left == x) p->left = y; else p->right = y;
  y->right = x; crb_set_parent(x, y);
}

static void crb_insert(crb *h, crb *i) {
  uint64_t key = i->key;
  crb *p = h, *x = h->left;
  int go_left = 1, leftmost = 1;
  while (x != h) {
    p = x;
    go_left = key < x->key;
    if (go_left) x = x->left; else { x = x->right; leftmost = 0; }
  }
  i->pc = (uintptr_t)p | 1; i->left = h; i->right = h;
  if (go_left) p->left = i; else p->right = i;
  if (leftmost) h->right = i;
  h->key++;
  x = i;
  for (;;) {
    p = CRB_PARENT(x);
    if (!CRB_RED(p)) break;
    crb *g = CRB_PARENT(p), *gl = g->left;
    if (p == gl) {
      crb *u = g->right;
      if (CRB_RED(u)) { crb_set_color(p, 0); crb_set_color(u, 0); crb_set_color(g, 1); x = g; }
      else {
        if (x == p->right) { crb_rotate_left(p); p = x; }
        crb_set_color(p, 0); crb_set_color(g, 1); crb_rotate_right(g);
        break;
      }
    } else {
      if (CRB_RED(gl)) { crb_set_color(p, 0); crb_set_color(gl, 0); crb_set_color(g, 1); x = g; }
      else {
        if (x == p->left) { crb_rotate_right(p); p = x; }
        crb_set_color(p, 0); crb_set_color(g, 1); crb_rotate_left(g);
        break;
      }
    }
  }
  crb_set_color(h->left, 0);
}

static inline crb *crb_after(crb *h, crb *i) {
  crb *x = i->right;
  if (x != h) { while (x->left != h) x = x->left; return x; }
  crb *c = i, *p = CRB_PARENT(c);
  while (p != h && p->right == c) { c = p; p = CRB_PARENT(c); }
  return p;
}

static void crb_erase(crb *h, crb *z) {
  if (h->right == z) h->right = crb_after(h, z);
  crb *zl = z->left, *zr = z->right, *zp = CRB_PARENT(z);
  crb *child = zr, *parent = zp;
  uintptr_t meta = CRB_RED(z);
  if (zl == h || zr == h) {
    child = zl == h ? zr : zl;
    if (zp->left == z) zp->left = child; else zp->right = child;
    crb_set_parent(child, zp);
  } else {
    crb *y = zr;
    while (y->left != h) y = y->left;
    meta = CRB_RED(y);
    child = y->right;
    crb *yp = CRB_PARENT(y);
    if (yp == z) parent = y;
    else {
      parent = yp;
      yp->left = child; crb_set_parent(child, yp);
      y->right = zr; crb_set_parent(zr, y);
    }
    if (zp->left == z) zp->left = y; else zp->right = y;
    crb_set_parent(y, zp); y->left = zl; crb_set_parent(zl, y); crb_set_color(y, CRB_RED(z));
  }
  h->key--;
  z->pc = (uintptr_t)z;
  if (meta != 0) return;
  crb *x = child, *xp = parent;
  while (x != h->left && !CRB_RED(x)) {
    if (x == xp->left) {
      crb *w = xp->right;
      if (CRB_RED(w)) { crb_set_color(w, 0); crb_set_color(xp, 1); crb_rotate_left(xp); w = xp->right; }
      if (!CRB_RED(w->left) && !CRB_RED(w->right)) { crb_set_color(w, 1); x = xp; xp = CRB_PARENT(x); }
      else {
        if (!CRB_RED(w->right)) { crb_set_color(w->left, 0); crb_set_color(w, 1); crb_rotate_right(w); w = xp->right; }
        crb_set_color(w, CRB_RED(xp)); crb_set_color(xp, 0); crb_set_color(w->right, 0); crb_rotate_left(xp);
        break;
      }
    } else {
      crb *w = xp->left;
      if (CRB_RED(w)) { crb_set_color(w, 0); crb_set_color(xp, 1); crb_rotate_right(xp); w = xp->left; }
      if (!CRB_RED(w->left) && !CRB_RED(w->right)) { crb_set_color(w, 1); x = xp; xp = CRB_PARENT(x); }
      else {
        if (!CRB_RED(w->left)) { crb_set_color(w->right, 0); crb_set_color(w, 1); crb_rotate_left(w); w = xp->left; }
        crb_set_color(w, CRB_RED(xp)); crb_set_color(xp, 0); crb_set_color(w->left, 0); crb_rotate_right(xp);
        break;
      }
    }
  }
  crb_set_color(x, 0);
}

static inline crb *crb_find(crb *h, uint64_t key) {
  crb *x = h->left;
  while (x != h && x->key != key) x = key < x->key ? x->left : x->right;
  return x;
}

/* ---- trees ------------------------------------------------------------- */

static size_t tree_n, tree_rounds;
static uint64_t *tree_keys, *tree_queries;
static uint32_t *tree_order;
static oak_intrusive__TreeNode *tree_nodes;
static crb *tree_c;

static void tree_free(void) {
  free(tree_keys); free(tree_queries); free(tree_order); free(tree_nodes); free(tree_c);
  tree_keys = NULL; tree_queries = NULL; tree_order = NULL; tree_nodes = NULL; tree_c = NULL;
}

static void tree_c_build(void) {
  crb *h = tree_c + tree_n;
  crb_init(h);
  for (size_t i = 0; i < tree_n; ++i) { tree_c[i].key = tree_keys[i]; crb_insert(h, tree_c + i); }
}

/* large 0: one thousand elements (hooks fit L1), a thousand rounds; 2: one
   hundred thousand (fit L2), ten rounds; 1: one million (exceed L2), one
   round. sorted: the keys arrive in ascending order. built: the
   workload reads a tree built here, outside the timed region. */
static void tree_setup(const char *name, double scale, int large, int sorted, int built) {
  tree_n = large == 1 ? bench_scaled(scale, 1000000) : large == 2 ? bench_scaled(scale, 100000) : 1000;
  tree_rounds = large == 1 ? 1 : large == 2 ? 10 : bench_scaled(scale, 1000);
  tree_keys = bench_alloc(tree_n * sizeof *tree_keys);
  tree_queries = bench_alloc(tree_n * sizeof *tree_queries);
  tree_order = bench_alloc(tree_n * sizeof *tree_order);
  tree_nodes = bench_alloc((tree_n + 1) * sizeof *tree_nodes);
  tree_c = bench_alloc((tree_n + 1) * sizeof *tree_c);
  bench_fill_u64(tree_keys, tree_n, 31);
  bench_fill_perm(tree_order, tree_n, 32);
  fill_queries(tree_queries, tree_n, tree_keys, tree_n, 33);
  if (sorted) qsort(tree_keys, tree_n, sizeof *tree_keys, compare_u64);
  if (built) {
    oak_span_oak_intrusive_TreeNode nodes = { tree_nodes, (u32)(tree_n + 1) };
    oak_view_u64 keys = { tree_keys, (u32)tree_n };
    (void)oak_bench_tree_insert(nodes, keys, 1);
    tree_c_build();
  }
  set_counts(name, tree_n * tree_rounds);
}

static uint64_t tree_insert_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_TreeNode nodes = { tree_nodes, (u32)(tree_n + 1) };
    oak_view_u64 keys = { tree_keys, (u32)tree_n };
    return oak_bench_tree_insert(nodes, keys, (u32)tree_rounds);
  }
  crb *h = tree_c + tree_n;
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < tree_rounds; ++r) {
    tree_c_build();
    crb *last = h->left;
    while (last->right != h) last = last->right;
    acc = fnv(acc, h->key);
    acc = fnv(acc, h->right->key);
    acc = fnv(acc, last->key);
  }
  return acc;
}

static uint64_t tree_find_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_TreeNode nodes = { tree_nodes, (u32)(tree_n + 1) };
    oak_view_u64 queries = { tree_queries, (u32)tree_n };
    return oak_bench_tree_find(nodes, queries, (u32)tree_rounds);
  }
  crb *h = tree_c + tree_n;
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < tree_rounds; ++r) {
    for (size_t k = 0; k < tree_n; ++k) {
      crb *x = crb_find(h, tree_queries[k]);
      acc = fnv(acc, x == h ? 1 : x->key);
    }
  }
  return acc;
}

static uint64_t tree_scan_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_TreeNode nodes = { tree_nodes, (u32)(tree_n + 1) };
    return oak_bench_tree_scan(nodes, (u32)tree_rounds);
  }
  crb *h = tree_c + tree_n;
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < tree_rounds; ++r) {
    for (crb *x = h->right; x != h; x = crb_after(h, x)) acc = fnv(acc, x->key);
  }
  return acc;
}

static uint64_t tree_insert_erase_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_TreeNode nodes = { tree_nodes, (u32)(tree_n + 1) };
    oak_view_u64 keys = { tree_keys, (u32)tree_n };
    oak_view_u32 order = { tree_order, (u32)tree_n };
    return oak_bench_tree_insert_erase(nodes, keys, order, (u32)tree_rounds);
  }
  crb *h = tree_c + tree_n;
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < tree_rounds; ++r) {
    tree_c_build();
    for (size_t k = 0; k < tree_n; ++k) {
      if ((k & 1023) == 0) acc = fnv(acc, h->right->key);
      crb_erase(h, tree_c + tree_order[k]);
    }
    acc = fnv(acc, h->key);
  }
  return acc;
}

/* One setup and one run function per tree workload. */
#define TREE_WORKLOAD(id, name, large, sorted, built, op) \
  static void id##_setup(double scale) { tree_setup(name, scale, large, sorted, built); } \
  static uint64_t id##_run(int backend) { return tree_##op##_run(backend); }

TREE_WORKLOAD(rb_insert_1k, "intrusive/rb_insert_1k", 0, 0, 0, insert)
TREE_WORKLOAD(rb_find_1k, "intrusive/rb_find_1k", 0, 0, 1, find)
TREE_WORKLOAD(rb_scan_1k, "intrusive/rb_scan_1k", 0, 0, 1, scan)
TREE_WORKLOAD(rb_insert_erase_1k, "intrusive/rb_insert_erase_1k", 0, 0, 0, insert_erase)
TREE_WORKLOAD(rb_sorted_insert_1k, "intrusive/rb_sorted_insert_1k", 0, 1, 0, insert)
TREE_WORKLOAD(rb_sorted_find_1k, "intrusive/rb_sorted_find_1k", 0, 1, 1, find)
TREE_WORKLOAD(rb_insert_1m, "intrusive/rb_insert_1m", 1, 0, 0, insert)
TREE_WORKLOAD(rb_find_1m, "intrusive/rb_find_1m", 1, 0, 1, find)
TREE_WORKLOAD(rb_scan_1m, "intrusive/rb_scan_1m", 1, 0, 1, scan)
TREE_WORKLOAD(rb_insert_erase_1m, "intrusive/rb_insert_erase_1m", 1, 0, 0, insert_erase)
TREE_WORKLOAD(rb_sorted_insert_1m, "intrusive/rb_sorted_insert_1m", 1, 1, 0, insert)
TREE_WORKLOAD(rb_sorted_find_1m, "intrusive/rb_sorted_find_1m", 1, 1, 1, find)

TREE_WORKLOAD(rb_insert_100k, "intrusive/rb_insert_100k", 2, 0, 0, insert)
TREE_WORKLOAD(rb_find_100k, "intrusive/rb_find_100k", 2, 0, 1, find)
TREE_WORKLOAD(rb_insert_erase_100k, "intrusive/rb_insert_erase_100k", 2, 0, 0, insert_erase)

/* ---- hash set ------------------------------------------------------------ */

typedef struct chash { uint64_t hash; struct chash *next, **pprev; } chash;

static inline uint64_t hash_mix(uint64_t x) {
  uint64_t a = (x ^ (x >> 30)) * UINT64_C(13787848793156543929);
  uint64_t b = (a ^ (a >> 27)) * UINT64_C(10723151780598845931);
  return b ^ (b >> 31);
}

static size_t hash_n, hash_buckets;
static uint64_t *hash_keys, *hash_queries;
static uint32_t *hash_order, *hash_heads;
static oak_intrusive__HashNode *hash_nodes;
static chash *hash_c, **hash_c_heads;

static inline chash *chash_find(uint64_t hash) {
  chash *x = hash_c_heads[hash & (hash_buckets - 1)];
  while (x && x->hash != hash) x = x->next;
  return x;
}

static uint64_t chash_build(void) {
  uint64_t inserted = 0;
  memset(hash_c_heads, 0, hash_buckets * sizeof *hash_c_heads);
  for (size_t i = 0; i < hash_n; ++i) {
    chash *node = hash_c + i;
    node->hash = hash_mix(hash_keys[i]);
    if (chash_find(node->hash)) continue;
    chash **slot = &hash_c_heads[node->hash & (hash_buckets - 1)];
    node->next = *slot; node->pprev = slot;
    if (*slot) (*slot)->pprev = &node->next;
    *slot = node;
    inserted++;
  }
  return inserted;
}

static size_t hash_rounds;

static void hash_setup_sized(const char *name, size_t n, size_t rounds, int built) {
  hash_n = n;
  hash_rounds = rounds;
  hash_buckets = 1;
  while (hash_buckets < hash_n) hash_buckets <<= 1;
  hash_keys = bench_alloc(hash_n * sizeof *hash_keys);
  hash_queries = bench_alloc(hash_n * sizeof *hash_queries);
  hash_order = bench_alloc(hash_n * sizeof *hash_order);
  hash_heads = bench_alloc(hash_buckets * sizeof *hash_heads);
  hash_nodes = bench_alloc(hash_n * sizeof *hash_nodes);
  hash_c = bench_alloc(hash_n * sizeof *hash_c);
  hash_c_heads = bench_alloc(hash_buckets * sizeof *hash_c_heads);
  bench_fill_u64(hash_keys, hash_n, 41);
  bench_fill_perm(hash_order, hash_n, 42);
  fill_queries(hash_queries, hash_n, hash_keys, hash_n, 43);
  if (built) {
    oak_span_u32 buckets = { hash_heads, (u32)hash_buckets };
    oak_span_oak_intrusive_HashNode nodes = { hash_nodes, (u32)hash_n };
    oak_view_u64 keys = { hash_keys, (u32)hash_n };
    (void)oak_bench_hash_insert(buckets, nodes, keys);
    (void)chash_build();
  }
  set_counts(name, hash_n * hash_rounds);
}

static void hash_setup_named(const char *name, double scale, int built) {
  hash_setup_sized(name, bench_scaled(scale, 1000000), 1, built);
}

static void hash_free(void) {
  free(hash_keys); free(hash_queries); free(hash_order); free(hash_heads); free(hash_nodes); free(hash_c); free(hash_c_heads);
  hash_keys = NULL; hash_queries = NULL; hash_order = NULL; hash_heads = NULL; hash_nodes = NULL; hash_c = NULL; hash_c_heads = NULL;
}

static void hash_insert_setup(double scale) { hash_setup_named("intrusive/hash_insert", scale, 0); }
static void hash_find_setup(double scale) { hash_setup_named("intrusive/hash_find", scale, 1); }
static void hash_find_1k_setup(double scale) { hash_setup_sized("intrusive/hash_find_1k", 1000, bench_scaled(scale, 1000), 1); }
static void hash_find_100k_setup(double scale) { hash_setup_sized("intrusive/hash_find_100k", bench_scaled(scale, 100000), 10, 1); }
static void hash_insert_erase_setup(double scale) { hash_setup_named("intrusive/hash_insert_erase", scale, 0); }

static uint64_t hash_insert_run(int backend) {
  if (backend == 0) {
    oak_span_u32 buckets = { hash_heads, (u32)hash_buckets };
    oak_span_oak_intrusive_HashNode nodes = { hash_nodes, (u32)hash_n };
    oak_view_u64 keys = { hash_keys, (u32)hash_n };
    return oak_bench_hash_insert(buckets, nodes, keys);
  }
  return fnv(FNV_SEED, chash_build());
}

static uint64_t hash_find_run(int backend) {
  uint64_t acc = FNV_SEED;
  for (size_t r = 0; r < hash_rounds; ++r) {
    if (backend == 0) {
      oak_span_u32 buckets = { hash_heads, (u32)hash_buckets };
      oak_span_oak_intrusive_HashNode nodes = { hash_nodes, (u32)hash_n };
      oak_view_u64 queries = { hash_queries, (u32)hash_n };
      acc = fnv(acc, oak_bench_hash_find(buckets, nodes, queries));
    } else {
      uint64_t pass = FNV_SEED;
      for (size_t k = 0; k < hash_n; ++k) pass = fnv(pass, chash_find(hash_mix(hash_queries[k])) ? hash_queries[k] : 1);
      acc = fnv(acc, pass);
    }
  }
  return acc;
}

static uint64_t hash_insert_erase_run(int backend) {
  if (backend == 0) {
    oak_span_u32 buckets = { hash_heads, (u32)hash_buckets };
    oak_span_oak_intrusive_HashNode nodes = { hash_nodes, (u32)hash_n };
    oak_view_u64 keys = { hash_keys, (u32)hash_n };
    oak_view_u32 order = { hash_order, (u32)hash_n };
    return oak_bench_hash_insert_erase(buckets, nodes, keys, order);
  }
  uint64_t acc = fnv(FNV_SEED, chash_build());
  for (size_t k = 0; k < hash_n; ++k) {
    chash *j = hash_c + hash_order[k];
    if ((k & 1023) == 0) acc = fnv(acc, chash_find(hash_mix(hash_keys[hash_order[k]])) == j ? 1 : 0);
    *j->pprev = j->next;
    if (j->next) j->next->pprev = j->pprev;
  }
  return acc;
}

/* ---- heap ---------------------------------------------------------------- */

typedef struct { uint64_t key; uint32_t node; } cslot;

static size_t heap_n;
static uint64_t *heap_keys;
static uint32_t *heap_targets, *heap_pos, *heap_c_pos;
static oak_intrusive__HeapSlot *heap_slots;
static oak_LegacyJob *heap_legacy;
static cslot *heap_c;
static uint32_t heap_c_size;

static inline void cheap_sift_up(uint32_t hole, uint64_t key, uint32_t node) {
  uint32_t parent = hole >> 1;
  while (parent != 0 && key < heap_c[parent].key) {
    heap_c[hole] = heap_c[parent];
    heap_c_pos[heap_c[hole].node] = hole;
    hole = parent;
    parent = hole >> 1;
  }
  heap_c[hole].key = key; heap_c[hole].node = node;
  heap_c_pos[node] = hole;
}

static inline void cheap_sift_down(uint32_t hole, uint64_t key, uint32_t node) {
  uint32_t n = heap_c_size, half = n >> 1;
  while (hole <= half) {
    uint32_t child = hole << 1;
    if (child < n && heap_c[child + 1].key < heap_c[child].key) child++;
    if (!(heap_c[child].key < key)) break;
    heap_c[hole] = heap_c[child];
    heap_c_pos[heap_c[hole].node] = hole;
    hole = child;
  }
  heap_c[hole].key = key; heap_c[hole].node = node;
  heap_c_pos[node] = hole;
}

static uint64_t cheap_drain(void) {
  uint64_t acc = FNV_SEED;
  while (heap_c_size != 0) {
    acc = fnv(acc, heap_c[1].key);
    cslot last = heap_c[heap_c_size];
    heap_c_pos[heap_c[1].node] = 0;
    heap_c_size--;
    if (heap_c_size != 0) cheap_sift_down(1, last.key, last.node);
  }
  return acc;
}

static void heap_setup_named(const char *name, double scale) {
  heap_n = bench_scaled(scale, 1000000);
  heap_keys = bench_alloc(heap_n * sizeof *heap_keys);
  heap_targets = bench_alloc(heap_n * sizeof *heap_targets);
  heap_pos = bench_alloc(heap_n * sizeof *heap_pos);
  heap_c_pos = bench_alloc(heap_n * sizeof *heap_c_pos);
  heap_slots = bench_alloc((heap_n + 1) * sizeof *heap_slots);
  heap_legacy = bench_alloc(heap_n * sizeof *heap_legacy);
  heap_c = bench_alloc((heap_n + 1) * sizeof *heap_c);
  bench_fill_u64(heap_keys, heap_n, 51);
  uint64_t state = 52;
  for (size_t k = 0; k < heap_n; ++k) heap_targets[k] = (uint32_t)(bench_next(&state) % heap_n);
  memset(heap_pos, 0, heap_n * sizeof *heap_pos);
  memset(heap_c_pos, 0, heap_n * sizeof *heap_c_pos);
  set_counts(name, heap_n);
}

static void heap_free(void) {
  free(heap_keys); free(heap_targets); free(heap_pos); free(heap_c_pos); free(heap_slots); free(heap_legacy); free(heap_c);
  heap_keys = NULL; heap_targets = NULL; heap_pos = NULL; heap_c_pos = NULL; heap_slots = NULL; heap_legacy = NULL; heap_c = NULL;
}

static void heap_push_pop_setup(double scale) { heap_setup_named("intrusive/heap_push_pop", scale); }
static void heap_decrease_setup(double scale) { heap_setup_named("intrusive/heap_decrease", scale); }

static uint64_t heap_push_pop_run(int backend) {
  oak_view_u64 keys = { heap_keys, (u32)heap_n };
  if (backend == 0) {
    oak_span_oak_intrusive_HeapSlot slots = { heap_slots, (u32)(heap_n + 1) };
    oak_span_u32 pos = { heap_pos, (u32)heap_n };
    return oak_bench_heap_push_pop(slots, pos, keys);
  }
  if (backend == 2) {
    oak_MinHeapCursor cursor;
    memset(&cursor, 0, sizeof cursor);
    oak_span_oak_MinHeapCursor cursors = { &cursor, 1 };
    oak_span_oak_LegacyJob storage = { heap_legacy, (u32)heap_n };
    return oak_bench_legacy_heap_push_pop(cursors, storage, keys);
  }
  heap_c_size = 0;
  for (size_t i = 0; i < heap_n; ++i) cheap_sift_up(++heap_c_size, heap_keys[i], (uint32_t)i);
  return cheap_drain();
}

static uint64_t heap_decrease_run(int backend) {
  if (backend == 0) {
    oak_span_oak_intrusive_HeapSlot slots = { heap_slots, (u32)(heap_n + 1) };
    oak_span_u32 pos = { heap_pos, (u32)heap_n };
    oak_view_u64 keys = { heap_keys, (u32)heap_n };
    oak_view_u32 targets = { heap_targets, (u32)heap_n };
    return oak_bench_heap_decrease(slots, pos, keys, targets);
  }
  heap_c_size = 0;
  for (size_t i = 0; i < heap_n; ++i) cheap_sift_up(++heap_c_size, heap_keys[i], (uint32_t)i);
  for (size_t k = 0; k < heap_n; ++k) {
    uint32_t t = heap_targets[k], p = heap_c_pos[t];
    uint64_t key = heap_c[p].key;
    cheap_sift_up(p, key - (key >> 2), t);
  }
  return cheap_drain();
}

#define TREE_ROW_C(id, name) { name, { "oak", "c_rbtree" }, 2, id##_setup, id##_run, tree_free, 0, 0 }

BenchWorkload bench_workloads[] = {
  { "intrusive/list_push_pop", { "oak", "c_list_head", "oak_legacy" }, 3, push_pop_setup, push_pop_run, list_free, 0, 0 },
  { "intrusive/list_erase", { "oak", "c_list_head", "oak_legacy" }, 3, erase_setup, erase_run, list_free, 0, 0 },
  { "intrusive/list_splice", { "oak", "c_list_head" }, 2, splice_setup, splice_run, list_free, 0, 0 },
  { "intrusive/list_sort", { "oak" }, 1, sort_setup, sort_run, list_free, 0, 0 },
  TREE_ROW_C(rb_insert_1k, "intrusive/rb_insert_1k"),
  TREE_ROW_C(rb_find_1k, "intrusive/rb_find_1k"),
  TREE_ROW_C(rb_scan_1k, "intrusive/rb_scan_1k"),
  TREE_ROW_C(rb_insert_erase_1k, "intrusive/rb_insert_erase_1k"),
  TREE_ROW_C(rb_sorted_insert_1k, "intrusive/rb_sorted_insert_1k"),
  TREE_ROW_C(rb_sorted_find_1k, "intrusive/rb_sorted_find_1k"),
  TREE_ROW_C(rb_insert_1m, "intrusive/rb_insert_1m"),
  TREE_ROW_C(rb_find_1m, "intrusive/rb_find_1m"),
  TREE_ROW_C(rb_scan_1m, "intrusive/rb_scan_1m"),
  TREE_ROW_C(rb_insert_erase_1m, "intrusive/rb_insert_erase_1m"),
  TREE_ROW_C(rb_sorted_insert_1m, "intrusive/rb_sorted_insert_1m"),
  TREE_ROW_C(rb_sorted_find_1m, "intrusive/rb_sorted_find_1m"),
  TREE_ROW_C(rb_insert_100k, "intrusive/rb_insert_100k"),
  TREE_ROW_C(rb_find_100k, "intrusive/rb_find_100k"),
  TREE_ROW_C(rb_insert_erase_100k, "intrusive/rb_insert_erase_100k"),
  { "intrusive/hash_insert", { "oak", "c_hlist" }, 2, hash_insert_setup, hash_insert_run, hash_free, 0, 0 },
  { "intrusive/hash_find_1k", { "oak", "c_hlist" }, 2, hash_find_1k_setup, hash_find_run, hash_free, 0, 0 },
  { "intrusive/hash_find_100k", { "oak", "c_hlist" }, 2, hash_find_100k_setup, hash_find_run, hash_free, 0, 0 },
  { "intrusive/hash_find", { "oak", "c_hlist" }, 2, hash_find_setup, hash_find_run, hash_free, 0, 0 },
  { "intrusive/hash_insert_erase", { "oak", "c_hlist" }, 2, hash_insert_erase_setup, hash_insert_erase_run, hash_free, 0, 0 },
  { "intrusive/heap_push_pop", { "oak", "c_heap", "oak_legacy" }, 3, heap_push_pop_setup, heap_push_pop_run, heap_free, 0, 0 },
  { "intrusive/heap_decrease", { "oak", "c_heap" }, 2, heap_decrease_setup, heap_decrease_run, heap_free, 0, 0 },
};
const int bench_workload_count = sizeof bench_workloads / sizeof bench_workloads[0];
