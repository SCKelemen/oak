/* crdt: counter joins, register merges, dot-store (observed-remove set,
   multi-value register) mutation, full-state merge and delta application,
   causal delta anti-entropy (a log shipped in messages, applied, logged
   again and acknowledged), and the sequence: typing, editing at random
   positions, merge with index rebuild.
   Every corpus is generated here from SplitMix64 (bench_next); the Go twin
   in goref/crdt.go builds the same words. */
#define main oak_bench_unused_main
#include "oak_crdt.c"
#undef main
#include "runner.h"

typedef oak_crdt__Dotted Dotted;
typedef oak_crdt__SyncSlot SyncSlot;

enum { CRDT_SOURCES = 16, CRDT_ACTORS = 8 };

static uint64_t crdt_dot(uint64_t actor, uint64_t seq) { return actor << 48 | seq; }

static uint64_t crdt_fnv_dotted(uint64_t acc, const Dotted *entries, size_t count) {
  for (size_t i = 0; i < count; ++i) {
    acc = (acc ^ entries[i].key) * UINT64_C(1099511628211);
    acc = (acc ^ entries[i].dot) * UINT64_C(1099511628211);
  }
  return acc;
}

static uint64_t crdt_fnv_words(uint64_t acc, const uint64_t *words, size_t count) {
  for (size_t i = 0; i < count; ++i) acc = (acc ^ words[i]) * UINT64_C(1099511628211);
  return acc;
}

#define CRDT_FNV_SEED UINT64_C(14695981039346656037)

/* ---- counters ------------------------------------------------------------ */

static const size_t counter_actors[3] = { 8, 64, 1024 };
static uint64_t *counter_srcs[6], *counter_dst[6];
static size_t counter_words[6], counter_reps[6];

/* Workload w in 0..2 is the G-Counter at counter_actors[w]; 3..5 the
   PN-Counter (twice the words). Each run joins 2^24 words at scale 1. */
static void counter_setup_one(int w, double scale) {
  size_t words = counter_actors[w % 3] * (w < 3 ? 1 : 2);
  counter_words[w] = words;
  counter_reps[w] = bench_scaled(scale, (size_t)1 << 24) / words;
  if (counter_reps[w] == 0) counter_reps[w] = 1;
  counter_srcs[w] = bench_alloc(CRDT_SOURCES * words * sizeof(uint64_t));
  counter_dst[w] = bench_alloc(words * sizeof(uint64_t));
  uint64_t state = 100 + (uint64_t)w;
  for (size_t i = 0; i < CRDT_SOURCES * words; ++i) counter_srcs[w][i] = bench_next(&state);
}

static uint64_t counter_run(int w) {
  size_t words = counter_words[w];
  memset(counter_dst[w], 0, words * sizeof(uint64_t));
  oak_span_u64 dst = { counter_dst[w], (u32)words };
  oak_view_u64 srcs = { counter_srcs[w], (u32)(CRDT_SOURCES * words) };
  u32 done = w < 3 ? oak_bench_gcounter_merge(dst, srcs, (u32)counter_reps[w])
                   : oak_bench_pncounter_merge(dst, srcs, (u32)counter_reps[w]);
  return crdt_fnv_words(CRDT_FNV_SEED ^ done, counter_dst[w], words);
}

/* ---- LWW register ---------------------------------------------------------- */

static size_t lww_count;
static uint64_t *lww_ts, *lww_actor, *lww_value;

static void lww_setup(double scale) {
  lww_count = bench_scaled(scale, 1000000);
  lww_ts = bench_alloc(lww_count * sizeof(uint64_t));
  lww_actor = bench_alloc(lww_count * sizeof(uint64_t));
  lww_value = bench_alloc(lww_count * sizeof(uint64_t));
  uint64_t state = 200;
  for (size_t i = 0; i < lww_count; ++i) {
    /* Timestamps collide often, so the actor and value tie-breaks run. */
    lww_ts[i] = bench_next(&state) % 4096;
    lww_actor[i] = bench_next(&state) % 64;
    lww_value[i] = bench_next(&state);
  }
}

static uint64_t lww_run(void) {
  uint64_t out[3] = { 0, 0, 0 };
  oak_view_u64 ts = { lww_ts, (u32)lww_count }, actor = { lww_actor, (u32)lww_count }, value = { lww_value, (u32)lww_count };
  oak_span_u64 dst = { out, 3 };
  u32 n = oak_bench_lww_merge(ts, actor, value, dst);
  return crdt_fnv_words(CRDT_FNV_SEED ^ n, out, 3);
}

/* ---- dot stores ------------------------------------------------------------ */

/* A set of `n` elements with strictly increasing keys (gaps 1..16), each
   under the next dot of one of the shared actors 2..7. */
static void crdt_fill_base(Dotted *entries, uint64_t *vv, size_t n, uint64_t seed) {
  uint64_t state = seed, key = 0;
  memset(vv, 0, CRDT_ACTORS * sizeof(uint64_t));
  for (size_t i = 0; i < n; ++i) {
    uint64_t r = bench_next(&state);
    key += 1 + r % 16;
    uint64_t actor = 2 + (r >> 8) % 6;
    entries[i].key = key;
    entries[i].dot = crdt_dot(actor, ++vv[actor]);
  }
}

/* Mutation words for bench_awset_ops: bit 0 picks add, the rest is the
   element: half the time one the base holds, otherwise a random key in the
   base's range. */
static void crdt_fill_ops(uint64_t *ops, size_t m, const Dotted *base, size_t n, uint64_t seed) {
  uint64_t state = seed, top = base[n - 1].key;
  for (size_t i = 0; i < m; ++i) {
    uint64_t r = bench_next(&state);
    uint64_t key = (r & 2) ? base[(r >> 8) % n].key : (r >> 8) % (top + 1);
    ops[i] = key << 1 | (r & 1);
  }
}

typedef struct {
  size_t n, ops_m, delta_m, merge_reps, sync_reps;
  Dotted *base, *work, *a, *b, *dst, *replica, *lives, *dead;
  size_t a_n, b_n, replica_n, capacity;
  uint64_t base_vv[CRDT_ACTORS], work_vv[CRDT_ACTORS], a_vv[CRDT_ACTORS], b_vv[CRDT_ACTORS], dst_vv[CRDT_ACTORS], replica_vv[CRDT_ACTORS];
  uint64_t *ops, *delta_ops, *cloud;
  uint8_t *has;
  uint32_t *offsets;
  /* Anti-entropy: the sender's state and log after the delta workload's
     mutations, the receiver's store and log, and what one run shipped. */
  Dotted *ship_a, *ship_b, *ship_scratch;
  SyncSlot *ship_slots, *ship_peer;
  size_t ship_a_n, ship_slot_n, ship_log_cap, ship_count;
  uint64_t ship_a_vv[CRDT_ACTORS], ship_b_vv[CRDT_ACTORS], ship_scratch_vv[CRDT_ACTORS];
  uint64_t ship_next, ship_bytes, ship_messages;
} CrdtSet;

static CrdtSet sets[2];
static uint64_t set_ship_run(CrdtSet *s);

static void set_setup_one(CrdtSet *s, size_t n, size_t ops_m, size_t delta_m, size_t merge_reps, size_t sync_reps) {
  s->n = n; s->ops_m = ops_m; s->delta_m = delta_m; s->merge_reps = merge_reps; s->sync_reps = sync_reps;
  s->capacity = 2 * n + ops_m + delta_m;
  s->base = bench_alloc(n * sizeof(Dotted));
  s->work = bench_alloc(s->capacity * sizeof(Dotted));
  s->a = bench_alloc(n * sizeof(Dotted));
  s->b = bench_alloc(n * sizeof(Dotted));
  s->dst = bench_alloc(s->capacity * sizeof(Dotted));
  s->replica = bench_alloc(s->capacity * sizeof(Dotted));
  s->ops = bench_alloc(ops_m * sizeof(uint64_t));
  s->delta_ops = bench_alloc(delta_m * sizeof(uint64_t));
  s->lives = bench_alloc(delta_m * sizeof(Dotted));
  s->dead = bench_alloc((delta_m * CRDT_ACTORS + 1) * sizeof(Dotted));
  s->has = bench_alloc(delta_m);
  s->offsets = bench_alloc((delta_m + 1) * sizeof(uint32_t));
  s->cloud = bench_alloc((delta_m * CRDT_ACTORS + 1) * sizeof(uint64_t));
  crdt_fill_base(s->base, s->base_vv, n, 300 + n);
  crdt_fill_ops(s->ops, ops_m, s->base, n, 400 + n);
  crdt_fill_ops(s->delta_ops, delta_m, s->base, n, 500 + n);
  /* Divergent replicas A and B of the base: per element, 1 in 20 is a new
     add by A (actor 0) that B has not seen, 1 in 20 a new add by B (actor
     1), 1 in 20 removed by B, 1 in 20 removed by A, the rest held by both. */
  uint64_t state = 600 + n;
  memcpy(s->a_vv, s->base_vv, sizeof s->a_vv);
  memcpy(s->b_vv, s->base_vv, sizeof s->b_vv);
  s->a_n = s->b_n = 0;
  for (size_t i = 0; i < n; ++i) {
    uint64_t r = bench_next(&state) % 20;
    Dotted e = s->base[i];
    if (r == 0) { e.dot = crdt_dot(0, ++s->a_vv[0]); s->a[s->a_n++] = e; }
    else if (r == 1) { e.dot = crdt_dot(1, ++s->b_vv[1]); s->b[s->b_n++] = e; }
    else if (r == 2) { s->a[s->a_n++] = e; }
    else if (r == 3) { s->b[s->b_n++] = e; }
    else { s->a[s->a_n++] = e; s->b[s->b_n++] = e; }
  }
  /* The delta workload: a replica of the base performs delta_m mutations as
     actor 0, recording one delta each. */
  memcpy(s->replica, s->base, n * sizeof(Dotted));
  memcpy(s->replica_vv, s->base_vv, sizeof s->replica_vv);
  oak_span_oak_crdt_Dotted entries = { s->replica, (u32)s->capacity }, lives = { s->lives, (u32)delta_m }, dead = { s->dead, (u32)(delta_m * CRDT_ACTORS + 1) };
  oak_span_u64 vv = { s->replica_vv, CRDT_ACTORS };
  oak_view_u64 ops = { s->delta_ops, (u32)delta_m };
  oak_span_u8 has = { s->has, (u32)delta_m };
  oak_span_u32 offsets = { s->offsets, (u32)(delta_m + 1) };
  s->replica_n = oak_bench_awset_deltas(entries, (u32)n, vv, 0, ops, lives, has, dead, offsets);
  if (s->replica_n == UINT32_MAX) { fprintf(stderr, "crdt: recording deltas failed\n"); exit(1); }
  /* The anti-entropy workload: the same mutations by a replica that logs
     each delta (sync_record). One slot per entry a delta names: its new
     entry and at most one replaced entry per actor. */
  s->ship_log_cap = delta_m * (CRDT_ACTORS + 1) + 1;
  s->ship_a = bench_alloc(s->capacity * sizeof(Dotted));
  s->ship_b = bench_alloc(s->capacity * sizeof(Dotted));
  s->ship_scratch = bench_alloc(sizeof(Dotted));
  s->ship_slots = bench_alloc(s->ship_log_cap * sizeof(SyncSlot));
  s->ship_peer = bench_alloc(s->ship_log_cap * sizeof(SyncSlot));
  memcpy(s->ship_a, s->base, n * sizeof(Dotted));
  memcpy(s->ship_a_vv, s->base_vv, sizeof s->ship_a_vv);
  uint64_t log_state[3] = { 0, 0, 0 };
  oak_span_oak_crdt_Dotted ship_a = { s->ship_a, (u32)s->capacity };
  oak_span_u64 ship_vv = { s->ship_a_vv, CRDT_ACTORS }, ship_state = { log_state, 3 };
  oak_span_oak_crdt_SyncSlot ship_slots = { s->ship_slots, (u32)s->ship_log_cap };
  s->ship_a_n = oak_bench_sync_record(ship_a, (u32)n, ship_vv, 0, ops, ship_slots, ship_state);
  if (s->ship_a_n == UINT32_MAX || log_state[1] != 0) { fprintf(stderr, "crdt: recording the log failed\n"); exit(1); }
  s->ship_next = log_state[0];
  s->ship_slot_n = (size_t)log_state[2];
  /* One run, to learn the message bytes and to check that the receiver
     ends in the sender's state. */
  if (set_ship_run(s) == 0 || s->ship_count != s->ship_a_n
      || memcmp(s->ship_b, s->ship_a, s->ship_a_n * sizeof(Dotted)) != 0
      || memcmp(s->ship_b_vv, s->ship_a_vv, sizeof s->ship_a_vv) != 0) {
    fprintf(stderr, "crdt: the shipped replica differs from the sender\n"); exit(1);
  }
  if (getenv("OAK_BENCH_CRDT_STATS"))
    fprintf(stderr, "crdt/sync_ship n=%zu: %llu changes, %zu log slots (%zu bytes), %llu message bytes in %llu messages\n",
            n, (unsigned long long)s->ship_next, s->ship_slot_n, s->ship_slot_n * sizeof(SyncSlot),
            (unsigned long long)s->ship_bytes, (unsigned long long)s->ship_messages);
}

static void set_teardown_one(CrdtSet *s) {
  free(s->base); free(s->work); free(s->a); free(s->b); free(s->dst); free(s->replica);
  free(s->ops); free(s->delta_ops); free(s->lives); free(s->dead); free(s->has); free(s->offsets); free(s->cloud);
  free(s->ship_a); free(s->ship_b); free(s->ship_scratch); free(s->ship_slots); free(s->ship_peer);
  memset(s, 0, sizeof *s);
}

static uint64_t set_checksum(const Dotted *entries, size_t count, const uint64_t *vv) {
  return crdt_fnv_words(crdt_fnv_dotted(CRDT_FNV_SEED ^ count, entries, count), vv, CRDT_ACTORS);
}

/* Mutation: ops_m adds and removes on a copy of the base. */
static uint64_t set_ops_run(CrdtSet *s) {
  memcpy(s->work, s->base, s->n * sizeof(Dotted));
  memcpy(s->work_vv, s->base_vv, sizeof s->work_vv);
  oak_span_oak_crdt_Dotted entries = { s->work, (u32)s->capacity };
  oak_span_u64 vv = { s->work_vv, CRDT_ACTORS };
  oak_view_u64 ops = { s->ops, (u32)s->ops_m };
  u32 count = oak_bench_awset_ops(entries, (u32)s->n, vv, 0, ops);
  return set_checksum(s->work, count, s->work_vv);
}

/* Full-state merge of the divergent replicas A and B. */
static uint64_t set_merge_run(CrdtSet *s) {
  oak_span_oak_crdt_Dotted dst = { s->dst, (u32)s->capacity };
  oak_span_u64 dst_vv = { s->dst_vv, CRDT_ACTORS };
  oak_view_oak_crdt_Dotted a = { s->a, (u32)s->a_n }, b = { s->b, (u32)s->b_n };
  oak_view_u64 a_vv = { s->a_vv, CRDT_ACTORS }, b_vv = { s->b_vv, CRDT_ACTORS };
  u32 count = oak_bench_dots_merge(dst, dst_vv, a, a_vv, b, b_vv, (u32)s->merge_reps);
  return set_checksum(s->dst, count, s->dst_vv);
}

/* Delta replication: the recorded deltas applied to a copy of the base. */
static uint64_t set_delta_run(CrdtSet *s) {
  memcpy(s->work, s->base, s->n * sizeof(Dotted));
  memcpy(s->work_vv, s->base_vv, sizeof s->work_vv);
  oak_span_oak_crdt_Dotted entries = { s->work, (u32)s->capacity };
  oak_span_u64 vv = { s->work_vv, CRDT_ACTORS }, cloud = { s->cloud, (u32)(s->delta_m * CRDT_ACTORS + 1) };
  oak_view_oak_crdt_Dotted lives = { s->lives, (u32)s->delta_m }, dead = { s->dead, s->offsets[s->delta_m] };
  oak_view_u8 has = { s->has, (u32)s->delta_m };
  oak_view_u32 offsets = { s->offsets, (u32)(s->delta_m + 1) };
  u32 count = oak_bench_apply_deltas(entries, (u32)s->n, vv, cloud, lives, has, dead, offsets);
  return set_checksum(s->work, count, s->work_vv);
}

/* Full-state replication of the same history: the mutated replica merged
   with the base. Its checksum equals the delta run's: both end in the
   mutated replica's state. */
static uint64_t set_sync_run(CrdtSet *s) {
  oak_span_oak_crdt_Dotted dst = { s->dst, (u32)s->capacity };
  oak_span_u64 dst_vv = { s->dst_vv, CRDT_ACTORS };
  oak_view_oak_crdt_Dotted a = { s->base, (u32)s->n }, b = { s->replica, (u32)s->replica_n };
  oak_view_u64 a_vv = { s->base_vv, CRDT_ACTORS }, b_vv = { s->replica_vv, CRDT_ACTORS };
  u32 count = oak_bench_dots_merge(dst, dst_vv, a, a_vv, b, b_vv, (u32)s->sync_reps);
  return set_checksum(s->dst, count, s->dst_vv);
}

/* Causal delta anti-entropy: the sender's log shipped to a copy of the base
   in messages of at most 1400 bytes; the receiver applies every delta,
   logs it for its own neighbors and acknowledges. The checksum covers the
   receiver's state, the bytes and messages sent and the receiver's log
   size, so it agrees with the Go twin only if every message does. */
static uint64_t set_ship_run(CrdtSet *s) {
  memcpy(s->ship_b, s->base, s->n * sizeof(Dotted));
  memcpy(s->ship_b_vv, s->base_vv, sizeof s->ship_b_vv);
  uint64_t stats[4] = { 0, 0, 0, 0 };
  oak_view_oak_crdt_Dotted a = { s->ship_a, (u32)s->ship_a_n };
  oak_view_u64 a_vv = { s->ship_a_vv, CRDT_ACTORS };
  oak_view_oak_crdt_SyncSlot a_slots = { s->ship_slots, (u32)s->ship_slot_n };
  oak_span_oak_crdt_Dotted b = { s->ship_b, (u32)s->capacity }, scratch = { s->ship_scratch, 1 };
  oak_span_u64 b_vv = { s->ship_b_vv, CRDT_ACTORS }, scratch_vv = { s->ship_scratch_vv, CRDT_ACTORS }, out = { stats, 4 };
  oak_span_oak_crdt_SyncSlot b_slots = { s->ship_peer, (u32)s->ship_log_cap };
  u32 count = oak_bench_sync_ship(a, a_vv, a_slots, s->ship_next, b, (u32)s->n, b_vv, b_slots, scratch, scratch_vv, out);
  if (count == UINT32_MAX) return 0;
  s->ship_count = count;
  s->ship_bytes = stats[0];
  s->ship_messages = stats[1];
  return crdt_fnv_words(set_checksum(s->ship_b, count, s->ship_b_vv), stats, 4);
}

/* ---- multi-value register -------------------------------------------------- */

enum { MV_ACTORS = 64, MV_SIBLINGS = 8 };
static Dotted mv_a[MV_SIBLINGS], mv_b[MV_SIBLINGS], mv_dst[2 * MV_SIBLINGS];
static uint64_t mv_a_vv[MV_ACTORS], mv_b_vv[MV_ACTORS], mv_dst_vv[MV_ACTORS];
static size_t mv_reps;

/* A holds one sibling from each of actors 0..7, B from 8..15; B has seen
   the writes of actors 0..3, so the join keeps A's last four and B's eight. */
static void mv_setup(double scale) {
  uint64_t state = 700;
  mv_reps = bench_scaled(scale, 1000000);
  memset(mv_a_vv, 0, sizeof mv_a_vv);
  memset(mv_b_vv, 0, sizeof mv_b_vv);
  for (uint64_t i = 0; i < MV_SIBLINGS; ++i) {
    mv_a[i].key = 2000 * i + 1000 + bench_next(&state) % 1000;
    mv_a[i].dot = crdt_dot(i, 5);
    mv_a_vv[i] = 5;
    mv_b[i].key = 2000 * i + bench_next(&state) % 1000;
    mv_b[i].dot = crdt_dot(8 + i, 5);
    mv_b_vv[8 + i] = 5;
    if (i < 4) mv_b_vv[i] = 5;
  }
}

static uint64_t mv_run(void) {
  oak_span_oak_crdt_Dotted dst = { mv_dst, 2 * MV_SIBLINGS };
  oak_span_u64 dst_vv = { mv_dst_vv, MV_ACTORS };
  oak_view_oak_crdt_Dotted a = { mv_a, MV_SIBLINGS }, b = { mv_b, MV_SIBLINGS };
  oak_view_u64 a_vv = { mv_a_vv, MV_ACTORS }, b_vv = { mv_b_vv, MV_ACTORS };
  u32 count = oak_bench_dots_merge(dst, dst_vv, a, a_vv, b, b_vv, (u32)mv_reps);
  return crdt_fnv_words(crdt_fnv_dotted(CRDT_FNV_SEED ^ count, mv_dst, count), mv_dst_vv, MV_ACTORS);
}

/* ---- G-Set ----------------------------------------------------------------- */

static size_t gset_n, gset_reps;
static uint64_t *gset_a, *gset_b, *gset_dst;

static void gset_setup(double scale) {
  gset_n = bench_scaled(scale, 100000);
  gset_reps = 20;
  gset_a = bench_alloc(gset_n * sizeof(uint64_t));
  gset_b = bench_alloc(gset_n * sizeof(uint64_t));
  gset_dst = bench_alloc(2 * gset_n * sizeof(uint64_t));
  uint64_t state = 800, x = 0, y = 0;
  for (size_t i = 0; i < gset_n; ++i) {
    x += 1 + bench_next(&state) % 4;
    y += 1 + bench_next(&state) % 4;
    gset_a[i] = x;
    gset_b[i] = y;
  }
}

static uint64_t gset_run(void) {
  oak_span_u64 dst = { gset_dst, (u32)(2 * gset_n) };
  oak_view_u64 a = { gset_a, (u32)gset_n }, b = { gset_b, (u32)gset_n };
  u32 count = oak_bench_gset_merge(dst, a, b, (u32)gset_reps);
  if (count == UINT32_MAX) return 0;
  return crdt_fnv_words(CRDT_FNV_SEED ^ count, gset_dst, count);
}

/* ---- sequence -------------------------------------------------------------- */

typedef oak_crdt__SeqNode SeqNode;

/* One document size. The base is `n` elements typed at the end in runs of
   64 that alternate between actors 0 and 2, so its nodes lie on both sides
   of actor 1's in the id-sorted array. `ops` are edit words for
   bench_seq_edit: one in four a delete, the rest inserts, at uniformly
   random visible positions. A and B are the base after `diverge_m` such
   edits by actor 1 and by actor 3. */
typedef struct {
  size_t n, type_reps, edit_m, edit_reps, diverge_m, merge_reps, capacity, index_words;
  SeqNode *base, *work, *a, *b, *dst;
  uint32_t *base_index, *work_index, *a_index, *b_index, *dst_index, *scratch;
  uint64_t base_vv[CRDT_ACTORS], work_vv[CRDT_ACTORS], a_vv[CRDT_ACTORS], b_vv[CRDT_ACTORS], dst_vv[CRDT_ACTORS];
  uint64_t *ops, *a_ops, *b_ops, *out;
  size_t a_n, b_n;
} CrdtSeq;

static CrdtSeq seqs[2];

static void seq_fill_ops(uint64_t *ops, size_t m, uint64_t seed) {
  uint64_t state = seed;
  for (size_t i = 0; i < m; ++i) {
    uint64_t r = bench_next(&state);
    ops[i] = (r >> 2 << 1) | ((r & 3) == 0);
  }
}

static void seq_require(u32 count) {
  if (count == UINT32_MAX) { fprintf(stderr, "crdt: building a sequence corpus failed\n"); exit(1); }
}

static void seq_setup_one(CrdtSeq *s, size_t n, size_t type_reps, size_t edit_m, size_t edit_reps, size_t merge_reps) {
  s->n = n; s->type_reps = type_reps; s->edit_m = edit_m; s->edit_reps = edit_reps; s->merge_reps = merge_reps;
  s->diverge_m = n / 25;
  s->capacity = n + edit_m + 2 * s->diverge_m;
  s->index_words = 4 * s->capacity + 2;
  size_t node_bytes = s->capacity * sizeof(SeqNode), index_bytes = s->index_words * sizeof(uint32_t);
  s->base = bench_alloc(node_bytes); s->work = bench_alloc(node_bytes); s->a = bench_alloc(node_bytes);
  s->b = bench_alloc(node_bytes); s->dst = bench_alloc(node_bytes);
  s->base_index = bench_alloc(index_bytes); s->work_index = bench_alloc(index_bytes); s->a_index = bench_alloc(index_bytes);
  s->b_index = bench_alloc(index_bytes); s->dst_index = bench_alloc(index_bytes);
  s->scratch = bench_alloc((6 * s->capacity + 2) * sizeof(uint32_t));
  s->ops = bench_alloc(edit_m * sizeof(uint64_t));
  s->a_ops = bench_alloc(s->diverge_m * sizeof(uint64_t));
  s->b_ops = bench_alloc(s->diverge_m * sizeof(uint64_t));
  s->out = bench_alloc(s->capacity * sizeof(uint64_t));
  seq_fill_ops(s->ops, edit_m, 900 + n);
  seq_fill_ops(s->a_ops, s->diverge_m, 1000 + n);
  seq_fill_ops(s->b_ops, s->diverge_m, 1100 + n);
  memset(s->base_vv, 0, sizeof s->base_vv);
  memset(s->base_index, 0, index_bytes);
  memset(s->dst_index, 0, index_bytes);
  oak_span_oak_crdt_SeqNode base = { s->base, (u32)s->capacity };
  oak_span_u64 base_vv = { s->base_vv, CRDT_ACTORS };
  oak_span_u32 base_index = { s->base_index, (u32)s->index_words };
  u32 count = 0;
  for (size_t at = 0; at < n; at += 64) {
    size_t run = n - at < 64 ? n - at : 64;
    count = oak_bench_seq_type(base, count, base_vv, base_index, (at / 64) % 2 ? 2 : 0, (u32)at, (u32)run, 1000 + at);
    seq_require(count);
  }
  memcpy(s->a, s->base, n * sizeof(SeqNode));
  memcpy(s->a_vv, s->base_vv, sizeof s->a_vv);
  memcpy(s->a_index, s->base_index, index_bytes);
  memcpy(s->b, s->base, n * sizeof(SeqNode));
  memcpy(s->b_vv, s->base_vv, sizeof s->b_vv);
  memcpy(s->b_index, s->base_index, index_bytes);
  oak_span_oak_crdt_SeqNode a = { s->a, (u32)s->capacity }, b = { s->b, (u32)s->capacity };
  oak_span_u64 a_vv = { s->a_vv, CRDT_ACTORS }, b_vv = { s->b_vv, CRDT_ACTORS };
  oak_span_u32 a_index = { s->a_index, (u32)s->index_words }, b_index = { s->b_index, (u32)s->index_words };
  oak_view_u64 a_ops = { s->a_ops, (u32)s->diverge_m }, b_ops = { s->b_ops, (u32)s->diverge_m };
  s->a_n = oak_bench_seq_edit(a, (u32)n, a_vv, a_index, 1, (u32)n, a_ops);
  seq_require((u32)s->a_n);
  s->b_n = oak_bench_seq_edit(b, (u32)n, b_vv, b_index, 3, (u32)n, b_ops);
  seq_require((u32)s->b_n);
}

static void seq_teardown_one(CrdtSeq *s) {
  free(s->base); free(s->work); free(s->a); free(s->b); free(s->dst);
  free(s->base_index); free(s->work_index); free(s->a_index); free(s->b_index); free(s->dst_index); free(s->scratch);
  free(s->ops); free(s->a_ops); free(s->b_ops); free(s->out);
  memset(s, 0, sizeof *s);
}

/* The checksum of a document: its nodes, its vector, its order (the index
   slots, which the index stores backward from word 1 + capacity), and the
   visible values as seq_read returns them. */
static uint64_t seq_checksum(CrdtSeq *s, const SeqNode *nodes, u32 count, const uint64_t *vv, const uint32_t *index) {
  if (count == UINT32_MAX) return 0;
  uint64_t acc = CRDT_FNV_SEED ^ count;
  for (u32 i = 0; i < count; ++i) {
    acc = (acc ^ nodes[i].id) * UINT64_C(1099511628211);
    acc = (acc ^ nodes[i].parent) * UINT64_C(1099511628211);
    acc = (acc ^ nodes[i].right) * UINT64_C(1099511628211);
    acc = (acc ^ nodes[i].value) * UINT64_C(1099511628211);
    acc = (acc ^ nodes[i].flags) * UINT64_C(1099511628211);
  }
  acc = crdt_fnv_words(acc, vv, CRDT_ACTORS);
  for (u32 i = 0; i < count; ++i) acc = (acc ^ index[1 + s->capacity - i]) * UINT64_C(1099511628211);
  oak_view_oak_crdt_SeqNode view = { nodes, count };
  oak_view_u32 index_view = { index, (u32)s->index_words };
  oak_span_u64 out = { s->out, (u32)s->capacity };
  u32 shown = oak_bench_seq_read(view, index_view, out);
  if (shown == UINT32_MAX) return 0;
  return crdt_fnv_words(acc ^ shown, s->out, shown);
}

/* Typing: n elements at the end of an empty document by actor 0. An index
   whose two header words are zero is the empty index. */
static uint64_t seq_type_run(CrdtSeq *s) {
  oak_span_oak_crdt_SeqNode nodes = { s->work, (u32)s->capacity };
  oak_span_u64 vv = { s->work_vv, CRDT_ACTORS };
  oak_span_u32 index = { s->work_index, (u32)s->index_words };
  u32 count = 0;
  for (size_t r = 0; r < s->type_reps; ++r) {
    memset(s->work_vv, 0, sizeof s->work_vv);
    s->work_index[0] = s->work_index[1] = 0;
    count = oak_bench_seq_type(nodes, 0, vv, index, 0, 0, (u32)s->n, 1);
  }
  return seq_checksum(s, s->work, count, s->work_vv, s->work_index);
}

/* Editing: edit_m inserts and deletes by actor 1 on a copy of the base. */
static uint64_t seq_edit_run(CrdtSeq *s) {
  oak_span_oak_crdt_SeqNode nodes = { s->work, (u32)s->capacity };
  oak_span_u64 vv = { s->work_vv, CRDT_ACTORS };
  oak_span_u32 index = { s->work_index, (u32)s->index_words };
  oak_view_u64 ops = { s->ops, (u32)s->edit_m };
  u32 count = 0;
  for (size_t r = 0; r < s->edit_reps; ++r) {
    memcpy(s->work, s->base, s->n * sizeof(SeqNode));
    memcpy(s->work_vv, s->base_vv, sizeof s->work_vv);
    memcpy(s->work_index, s->base_index, s->index_words * sizeof(uint32_t));
    count = oak_bench_seq_edit(nodes, (u32)s->n, vv, index, 1, (u32)s->n, ops);
  }
  return seq_checksum(s, s->work, count, s->work_vv, s->work_index);
}

/* Merge of the divergent replicas A and B, and the rebuild of the index of
   the result. */
static uint64_t seq_merge_run(CrdtSeq *s) {
  oak_span_oak_crdt_SeqNode dst = { s->dst, (u32)s->capacity };
  oak_span_u64 dst_vv = { s->dst_vv, CRDT_ACTORS };
  oak_view_oak_crdt_SeqNode a = { s->a, (u32)s->a_n }, b = { s->b, (u32)s->b_n };
  oak_view_u64 a_vv = { s->a_vv, CRDT_ACTORS }, b_vv = { s->b_vv, CRDT_ACTORS };
  oak_span_u32 index = { s->dst_index, (u32)s->index_words }, scratch = { s->scratch, (u32)(6 * s->capacity + 2) };
  u32 count = 0;
  for (size_t r = 0; r < s->merge_reps; ++r) {
    count = oak_bench_seq_merge(dst, dst_vv, a, a_vv, b, b_vv);
    if (count == UINT32_MAX) return 0;
    oak_view_oak_crdt_SeqNode merged = { s->dst, count };
    if (oak_bench_seq_index(merged, index, scratch) == UINT32_MAX) return 0;
  }
  return seq_checksum(s, s->dst, count, s->dst_vv, s->dst_index);
}

/* ---- canonical encoding ---------------------------------------------------- */

/* Four states: the G-Set A, the 100k observed-remove set's base, the 100k
   typed document, and the 1k document after its random edits (most of its
   nodes inserted at random positions, a quarter of the edits deletes).
   Each is encoded once in setup; the encode runs repeat that and fold the
   bytes, the decode runs decode those bytes and fold the state. */
enum { C_GSET, C_ORSET, C_SEQ_TYPED, C_SEQ_EDITED, C_COUNT };
typedef struct { uint8_t *bytes, *work; size_t cap, len, elements, reps; } CrdtWire;
static CrdtWire wires[C_COUNT];
static SeqNode *codec_edited, *codec_nodes;
static Dotted *codec_entries;
static uint64_t *codec_items, codec_edited_vv[CRDT_ACTORS], codec_vv[CRDT_ACTORS];
static size_t codec_edited_n;

static u32 codec_encode(int k, uint8_t *bytes, u32 reps) {
  oak_span_u8 dst = { bytes, (u32)wires[k].cap };
  if (k == C_GSET) {
    oak_view_u64 items = { gset_a, (u32)gset_n };
    return oak_bench_gset_encode(dst, items, reps);
  }
  if (k == C_ORSET) {
    oak_view_oak_crdt_Dotted entries = { sets[1].base, (u32)sets[1].n };
    oak_view_u64 vv = { sets[1].base_vv, CRDT_ACTORS };
    return oak_bench_dots_encode(dst, entries, vv, reps);
  }
  oak_view_oak_crdt_SeqNode nodes = { k == C_SEQ_TYPED ? seqs[1].base : codec_edited, (u32)(k == C_SEQ_TYPED ? seqs[1].n : codec_edited_n) };
  oak_view_u64 vv = { k == C_SEQ_TYPED ? seqs[1].base_vv : codec_edited_vv, CRDT_ACTORS };
  return oak_bench_seq_encode(dst, nodes, vv, reps);
}

/* Runs after the sets and the sequences are built. */
static void codec_setup(void) {
  CrdtSeq *s = &seqs[0];
  oak_span_oak_crdt_SeqNode nodes = { s->work, (u32)s->capacity };
  oak_span_u64 vv = { s->work_vv, CRDT_ACTORS };
  oak_span_u32 index = { s->work_index, (u32)s->index_words };
  oak_view_u64 ops = { s->ops, (u32)s->edit_m };
  memcpy(s->work, s->base, s->n * sizeof(SeqNode));
  memcpy(s->work_vv, s->base_vv, sizeof s->work_vv);
  memcpy(s->work_index, s->base_index, s->index_words * sizeof(uint32_t));
  u32 count = oak_bench_seq_edit(nodes, (u32)s->n, vv, index, 1, (u32)s->n, ops);
  seq_require(count);
  codec_edited_n = count;
  codec_edited = bench_alloc(s->capacity * sizeof(SeqNode));
  memcpy(codec_edited, s->work, count * sizeof(SeqNode));
  memcpy(codec_edited_vv, s->work_vv, sizeof codec_edited_vv);
  size_t elements[C_COUNT] = { gset_n, sets[1].n, seqs[1].n, codec_edited_n };
  size_t reps[C_COUNT] = { 20, 20, 20, 500 };
  size_t most = 0;
  for (int k = 0; k < C_COUNT; ++k) {
    CrdtWire *w = &wires[k];
    w->elements = elements[k];
    w->reps = reps[k];
    w->cap = 40 * elements[k] + 128;
    w->bytes = bench_alloc(w->cap);
    w->work = bench_alloc(w->cap);
    u32 n = codec_encode(k, w->bytes, 1);
    if (n == UINT32_MAX) { fprintf(stderr, "crdt: encoding a corpus failed\n"); exit(1); }
    w->len = n;
    if (elements[k] > most) most = elements[k];
  }
  codec_items = bench_alloc(most * sizeof(uint64_t));
  codec_entries = bench_alloc(most * sizeof(Dotted));
  codec_nodes = bench_alloc(most * sizeof(SeqNode));
}

static void codec_teardown(void) {
  for (int k = 0; k < C_COUNT; ++k) { free(wires[k].bytes); free(wires[k].work); }
  memset(wires, 0, sizeof wires);
  free(codec_edited); free(codec_nodes); free(codec_entries); free(codec_items);
  codec_edited = codec_nodes = NULL; codec_entries = NULL; codec_items = NULL;
}

static uint64_t codec_encode_run(int k) {
  CrdtWire *w = &wires[k];
  u32 n = codec_encode(k, w->work, (u32)w->reps);
  if (n == UINT32_MAX) return 0;
  uint64_t acc = CRDT_FNV_SEED ^ n;
  for (u32 i = 0; i < n; ++i) acc = (acc ^ w->work[i]) * UINT64_C(1099511628211);
  return acc;
}

static uint64_t codec_decode_run(int k) {
  CrdtWire *w = &wires[k];
  oak_view_u8 src = { w->bytes, (u32)w->len };
  oak_span_u64 vv = { codec_vv, CRDT_ACTORS };
  if (k == C_GSET) {
    oak_span_u64 items = { codec_items, (u32)w->elements };
    u32 n = oak_bench_gset_decode(items, src, (u32)w->reps);
    if (n == UINT32_MAX) return 0;
    return crdt_fnv_words(CRDT_FNV_SEED ^ n, codec_items, n);
  }
  if (k == C_ORSET) {
    oak_span_oak_crdt_Dotted entries = { codec_entries, (u32)w->elements };
    u32 n = oak_bench_dots_decode(entries, vv, src, (u32)w->reps);
    if (n == UINT32_MAX) return 0;
    return set_checksum(codec_entries, n, codec_vv);
  }
  oak_span_oak_crdt_SeqNode nodes = { codec_nodes, (u32)w->elements };
  u32 n = oak_bench_seq_decode(nodes, vv, src, (u32)w->reps);
  if (n == UINT32_MAX) return 0;
  uint64_t acc = CRDT_FNV_SEED ^ n;
  for (u32 i = 0; i < n; ++i) {
    acc = (acc ^ codec_nodes[i].id) * UINT64_C(1099511628211);
    acc = (acc ^ codec_nodes[i].parent) * UINT64_C(1099511628211);
    acc = (acc ^ codec_nodes[i].right) * UINT64_C(1099511628211);
    acc = (acc ^ codec_nodes[i].value) * UINT64_C(1099511628211);
    acc = (acc ^ codec_nodes[i].flags) * UINT64_C(1099511628211);
  }
  return crdt_fnv_words(acc, codec_vv, CRDT_ACTORS);
}

/* ---- the table ------------------------------------------------------------- */

enum {
  W_G8, W_G64, W_G1024, W_PN8, W_PN64, W_PN1024, W_LWW, W_MV,
  W_OPS_1K, W_OPS_100K, W_MERGE_1K, W_MERGE_100K, W_DELTA_1K, W_DELTA_100K, W_SYNC_1K, W_SYNC_100K,
  W_SHIP_1K, W_SHIP_100K, W_GSET,
  W_SEQ_TYPE_1K, W_SEQ_TYPE_100K, W_SEQ_RANDOM_1K, W_SEQ_RANDOM_100K, W_SEQ_MERGE_1K, W_SEQ_MERGE_100K,
  W_ENCODE, W_DECODE = W_ENCODE + C_COUNT, W_COUNT = W_DECODE + C_COUNT
};

/* The runner calls each workload's setup before running it and its teardown
   after; every setup builds the whole package corpus and every teardown
   frees it. */
static void crdt_setup(double scale) {
  for (int w = 0; w < 6; ++w) counter_setup_one(w, scale);
  lww_setup(scale);
  mv_setup(scale);
  gset_setup(scale);
  set_setup_one(&sets[0], bench_scaled(scale, 1000), bench_scaled(scale, 100000), bench_scaled(scale, 1000), 2000, 2000);
  set_setup_one(&sets[1], bench_scaled(scale, 100000), bench_scaled(scale, 2000), bench_scaled(scale, 1000), 20, 20);
  for (int w = 0; w < 6; ++w) {
    bench_workloads[w].items = counter_reps[w] * counter_words[w];
    bench_workloads[w].bytes = bench_workloads[w].items * 8;
  }
  bench_workloads[W_LWW].items = lww_count;
  bench_workloads[W_LWW].bytes = lww_count * 24;
  bench_workloads[W_MV].items = mv_reps;
  bench_workloads[W_MV].bytes = mv_reps * 2 * MV_SIBLINGS * 16;
  for (int k = 0; k < 2; ++k) {
    CrdtSet *s = &sets[k];
    bench_workloads[W_OPS_1K + k].items = s->ops_m;
    bench_workloads[W_OPS_1K + k].bytes = s->ops_m * 16;
    bench_workloads[W_MERGE_1K + k].items = s->merge_reps * (s->a_n + s->b_n);
    bench_workloads[W_MERGE_1K + k].bytes = bench_workloads[W_MERGE_1K + k].items * 16;
    bench_workloads[W_DELTA_1K + k].items = s->delta_m;
    bench_workloads[W_DELTA_1K + k].bytes = s->delta_m * 16;
    bench_workloads[W_SYNC_1K + k].items = s->sync_reps;
    bench_workloads[W_SYNC_1K + k].bytes = s->sync_reps * (s->n + s->replica_n) * 16;
    /* Items are changes shipped, bytes are message bytes. */
    bench_workloads[W_SHIP_1K + k].items = s->ship_next;
    bench_workloads[W_SHIP_1K + k].bytes = s->ship_bytes;
  }
  bench_workloads[W_GSET].items = gset_reps * 2 * gset_n;
  bench_workloads[W_GSET].bytes = bench_workloads[W_GSET].items * 8;
  seq_setup_one(&seqs[0], bench_scaled(scale, 1000), 1000, bench_scaled(scale, 2000), 50, 2000);
  seq_setup_one(&seqs[1], bench_scaled(scale, 100000), 10, bench_scaled(scale, 2000), 1, 20);
  for (int k = 0; k < 2; ++k) {
    CrdtSeq *s = &seqs[k];
    bench_workloads[W_SEQ_TYPE_1K + k].items = s->type_reps * s->n;
    bench_workloads[W_SEQ_RANDOM_1K + k].items = s->edit_reps * s->edit_m;
    bench_workloads[W_SEQ_MERGE_1K + k].items = s->merge_reps * (s->a_n + s->b_n);
    bench_workloads[W_SEQ_TYPE_1K + k].bytes = bench_workloads[W_SEQ_TYPE_1K + k].items * sizeof(SeqNode);
    bench_workloads[W_SEQ_RANDOM_1K + k].bytes = bench_workloads[W_SEQ_RANDOM_1K + k].items * sizeof(SeqNode);
    bench_workloads[W_SEQ_MERGE_1K + k].bytes = bench_workloads[W_SEQ_MERGE_1K + k].items * sizeof(SeqNode);
  }
  codec_setup();
  /* Items are elements, bytes are encoded bytes: bytes / items is the
     encoded size of one element. */
  for (int k = 0; k < C_COUNT; ++k) {
    bench_workloads[W_ENCODE + k].items = bench_workloads[W_DECODE + k].items = wires[k].reps * wires[k].elements;
    bench_workloads[W_ENCODE + k].bytes = bench_workloads[W_DECODE + k].bytes = wires[k].reps * wires[k].len;
  }
}

static void crdt_teardown(void) {
  for (int w = 0; w < 6; ++w) {
    free(counter_srcs[w]); free(counter_dst[w]);
    counter_srcs[w] = counter_dst[w] = NULL;
  }
  free(lww_ts); free(lww_actor); free(lww_value);
  lww_ts = lww_actor = lww_value = NULL;
  free(gset_a); free(gset_b); free(gset_dst);
  gset_a = gset_b = gset_dst = NULL;
  set_teardown_one(&sets[0]);
  set_teardown_one(&sets[1]);
  seq_teardown_one(&seqs[0]);
  seq_teardown_one(&seqs[1]);
  codec_teardown();
}

static uint64_t run_g8(int b) { (void)b; return counter_run(0); }
static uint64_t run_g64(int b) { (void)b; return counter_run(1); }
static uint64_t run_g1024(int b) { (void)b; return counter_run(2); }
static uint64_t run_pn8(int b) { (void)b; return counter_run(3); }
static uint64_t run_pn64(int b) { (void)b; return counter_run(4); }
static uint64_t run_pn1024(int b) { (void)b; return counter_run(5); }
static uint64_t run_lww(int b) { (void)b; return lww_run(); }
static uint64_t run_mv(int b) { (void)b; return mv_run(); }
static uint64_t run_ops_1k(int b) { (void)b; return set_ops_run(&sets[0]); }
static uint64_t run_ops_100k(int b) { (void)b; return set_ops_run(&sets[1]); }
static uint64_t run_merge_1k(int b) { (void)b; return set_merge_run(&sets[0]); }
static uint64_t run_merge_100k(int b) { (void)b; return set_merge_run(&sets[1]); }
static uint64_t run_delta_1k(int b) { (void)b; return set_delta_run(&sets[0]); }
static uint64_t run_delta_100k(int b) { (void)b; return set_delta_run(&sets[1]); }
static uint64_t run_sync_1k(int b) { (void)b; return set_sync_run(&sets[0]); }
static uint64_t run_sync_100k(int b) { (void)b; return set_sync_run(&sets[1]); }
static uint64_t run_ship_1k(int b) { (void)b; return set_ship_run(&sets[0]); }
static uint64_t run_ship_100k(int b) { (void)b; return set_ship_run(&sets[1]); }
static uint64_t run_gset(int b) { (void)b; return gset_run(); }
static uint64_t run_seq_type_1k(int b) { (void)b; return seq_type_run(&seqs[0]); }
static uint64_t run_seq_type_100k(int b) { (void)b; return seq_type_run(&seqs[1]); }
static uint64_t run_seq_random_1k(int b) { (void)b; return seq_edit_run(&seqs[0]); }
static uint64_t run_seq_random_100k(int b) { (void)b; return seq_edit_run(&seqs[1]); }
static uint64_t run_seq_merge_1k(int b) { (void)b; return seq_merge_run(&seqs[0]); }
static uint64_t run_seq_merge_100k(int b) { (void)b; return seq_merge_run(&seqs[1]); }
static uint64_t run_encode_gset(int b) { (void)b; return codec_encode_run(C_GSET); }
static uint64_t run_encode_orset(int b) { (void)b; return codec_encode_run(C_ORSET); }
static uint64_t run_encode_seq_typed(int b) { (void)b; return codec_encode_run(C_SEQ_TYPED); }
static uint64_t run_encode_seq_edited(int b) { (void)b; return codec_encode_run(C_SEQ_EDITED); }
static uint64_t run_decode_gset(int b) { (void)b; return codec_decode_run(C_GSET); }
static uint64_t run_decode_orset(int b) { (void)b; return codec_decode_run(C_ORSET); }
static uint64_t run_decode_seq_typed(int b) { (void)b; return codec_decode_run(C_SEQ_TYPED); }
static uint64_t run_decode_seq_edited(int b) { (void)b; return codec_decode_run(C_SEQ_EDITED); }

BenchWorkload bench_workloads[] = {
  { "crdt/gcounter_merge_8", { "oak" }, 1, crdt_setup, run_g8, crdt_teardown, 0, 0 },
  { "crdt/gcounter_merge_64", { "oak" }, 1, crdt_setup, run_g64, crdt_teardown, 0, 0 },
  { "crdt/gcounter_merge_1024", { "oak" }, 1, crdt_setup, run_g1024, crdt_teardown, 0, 0 },
  { "crdt/pncounter_merge_8", { "oak" }, 1, crdt_setup, run_pn8, crdt_teardown, 0, 0 },
  { "crdt/pncounter_merge_64", { "oak" }, 1, crdt_setup, run_pn64, crdt_teardown, 0, 0 },
  { "crdt/pncounter_merge_1024", { "oak" }, 1, crdt_setup, run_pn1024, crdt_teardown, 0, 0 },
  { "crdt/lww_merge", { "oak" }, 1, crdt_setup, run_lww, crdt_teardown, 0, 0 },
  { "crdt/mvreg_merge", { "oak" }, 1, crdt_setup, run_mv, crdt_teardown, 0, 0 },
  { "crdt/orset_ops_1k", { "oak" }, 1, crdt_setup, run_ops_1k, crdt_teardown, 0, 0 },
  { "crdt/orset_ops_100k", { "oak" }, 1, crdt_setup, run_ops_100k, crdt_teardown, 0, 0 },
  { "crdt/orset_merge_1k", { "oak" }, 1, crdt_setup, run_merge_1k, crdt_teardown, 0, 0 },
  { "crdt/orset_merge_100k", { "oak" }, 1, crdt_setup, run_merge_100k, crdt_teardown, 0, 0 },
  { "crdt/orset_delta_1k", { "oak" }, 1, crdt_setup, run_delta_1k, crdt_teardown, 0, 0 },
  { "crdt/orset_delta_100k", { "oak" }, 1, crdt_setup, run_delta_100k, crdt_teardown, 0, 0 },
  { "crdt/orset_sync_full_1k", { "oak" }, 1, crdt_setup, run_sync_1k, crdt_teardown, 0, 0 },
  { "crdt/orset_sync_full_100k", { "oak" }, 1, crdt_setup, run_sync_100k, crdt_teardown, 0, 0 },
  { "crdt/sync_ship_1k", { "oak" }, 1, crdt_setup, run_ship_1k, crdt_teardown, 0, 0 },
  { "crdt/sync_ship_100k", { "oak" }, 1, crdt_setup, run_ship_100k, crdt_teardown, 0, 0 },
  { "crdt/gset_merge_100k", { "oak" }, 1, crdt_setup, run_gset, crdt_teardown, 0, 0 },
  { "crdt/seq_type_1k", { "oak" }, 1, crdt_setup, run_seq_type_1k, crdt_teardown, 0, 0 },
  { "crdt/seq_type_100k", { "oak" }, 1, crdt_setup, run_seq_type_100k, crdt_teardown, 0, 0 },
  { "crdt/seq_random_1k", { "oak" }, 1, crdt_setup, run_seq_random_1k, crdt_teardown, 0, 0 },
  { "crdt/seq_random_100k", { "oak" }, 1, crdt_setup, run_seq_random_100k, crdt_teardown, 0, 0 },
  { "crdt/seq_merge_1k", { "oak" }, 1, crdt_setup, run_seq_merge_1k, crdt_teardown, 0, 0 },
  { "crdt/seq_merge_100k", { "oak" }, 1, crdt_setup, run_seq_merge_100k, crdt_teardown, 0, 0 },
  { "crdt/encode_gset_100k", { "oak" }, 1, crdt_setup, run_encode_gset, crdt_teardown, 0, 0 },
  { "crdt/encode_orset_100k", { "oak" }, 1, crdt_setup, run_encode_orset, crdt_teardown, 0, 0 },
  { "crdt/encode_seq_typed_100k", { "oak" }, 1, crdt_setup, run_encode_seq_typed, crdt_teardown, 0, 0 },
  { "crdt/encode_seq_edited_1k", { "oak" }, 1, crdt_setup, run_encode_seq_edited, crdt_teardown, 0, 0 },
  { "crdt/decode_gset_100k", { "oak" }, 1, crdt_setup, run_decode_gset, crdt_teardown, 0, 0 },
  { "crdt/decode_orset_100k", { "oak" }, 1, crdt_setup, run_decode_orset, crdt_teardown, 0, 0 },
  { "crdt/decode_seq_typed_100k", { "oak" }, 1, crdt_setup, run_decode_seq_typed, crdt_teardown, 0, 0 },
  { "crdt/decode_seq_edited_1k", { "oak" }, 1, crdt_setup, run_decode_seq_edited, crdt_teardown, 0, 0 },
};
const int bench_workload_count = W_COUNT;
