package compiler

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"
)

// The concurrent Bloom filters of stdlib/probabilistic/filters_concurrent.oak.
//
// Sequentially, the shared functions are the plain ones: on one thread,
// bloom_add_shared and blocked_add_shared leave in the atomic words exactly
// the words bloom_add and blocked_add leave in plain storage, and the
// shared queries answer what the plain queries answer
// (TestE2EStdlibProbabilisticFiltersSharedSequential, compiled and
// interpreted).
//
// Between threads, the C harness below holds the atomic words in static
// storage, hands them to exported Oak worker loops as spans, and runs the
// loops on pthreads, as the sync package's tests do (Oak has no way to
// start a thread).

const pfSharedSequentialProgram = `
import("probabilistic/filters")

key: (stream: u64, i: u32): u64 = filters.mix64(stream + u64(i) * u64(0x9E3779B97F4A7C15))

main: (): i32 {
  cfg: filters.Bloom = filters.Bloom { words: u32(24), probes: u32(7), seed: u64(41) }
  plain: [26]u64
  cells: [26]Atomic[u64]
  bcfg: filters.Blocked = filters.Blocked { blocks: u32(3), seed: u64(43) }
  bplain: [24]u64
  bcells: [24]Atomic[u64]
  i: u32 = u32(0)
  while i < u32(300) {
    k: u64 = key(u64(1), i % u32(120))
    probe: u64 = key(u64(2), i)
    // The answers agree before the insert, and the inserts agree.
    assert(filters.is_true(filters.bloom_contains_shared(span(&cells), cfg, probe)) == filters.is_true(filters.bloom_contains(view(&plain), cfg, probe)))
    assert(filters.is_true(filters.blocked_contains_shared(span(&bcells), bcfg, probe)) == filters.is_true(filters.blocked_contains(view(&bplain), bcfg, probe)))
    assert(filters.is_true(filters.bloom_add(span(&plain), cfg, k)))
    assert(filters.is_true(filters.bloom_add_shared(span(&cells), cfg, k)))
    assert(filters.is_true(filters.blocked_add(span(&bplain), bcfg, k)))
    assert(filters.is_true(filters.blocked_add_shared(span(&bcells), bcfg, k)))
    assert(filters.is_true(filters.bloom_contains_shared(span(&cells), cfg, k)))
    assert(filters.is_true(filters.blocked_contains_shared(span(&bcells), bcfg, k)))
    i = i + u32(1)
  }
  // Word for word the same filter; spare words untouched.
  i = u32(0)
  while i < u32(26) {
    assert(atomic_load_relaxed(cells[i]) == plain[i])
    i = i + u32(1)
  }
  assert(plain[24] == u64(0) && plain[25] == u64(0))
  i = u32(0)
  while i < u32(24) {
    assert(atomic_load_relaxed(bcells[i]) == bplain[i])
    i = i + u32(1)
  }
  // Failure paths write nothing.
  none: filters.Bloom = filters.Bloom { words: u32(0), probes: u32(7), seed: u64(41) }
  many: filters.Bloom = filters.Bloom { words: u32(24), probes: u32(33), seed: u64(41) }
  big: filters.Bloom = filters.Bloom { words: u32(27), probes: u32(7), seed: u64(41) }
  bnone: filters.Blocked = filters.Blocked { blocks: u32(0), seed: u64(43) }
  bbig: filters.Blocked = filters.Blocked { blocks: u32(4), seed: u64(43) }
  assert(filters.failure(filters.bloom_add_shared(span(&cells), none, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_add_shared(span(&cells), many, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_add_shared(span(&cells), big, u64(9))) == u32(2))
  assert(filters.failure(filters.bloom_contains_shared(span(&cells), none, u64(9))) == u32(1))
  assert(filters.failure(filters.bloom_contains_shared(span(&cells), big, u64(9))) == u32(2))
  assert(filters.failure(filters.blocked_add_shared(span(&bcells), bnone, u64(9))) == u32(1))
  assert(filters.failure(filters.blocked_add_shared(span(&bcells), bbig, u64(9))) == u32(2))
  assert(filters.failure(filters.blocked_contains_shared(span(&bcells), bnone, u64(9))) == u32(1))
  assert(filters.failure(filters.blocked_contains_shared(span(&bcells), bbig, u64(9))) == u32(2))
  i = u32(0)
  while i < u32(26) {
    assert(atomic_load_relaxed(cells[i]) == plain[i])
    i = i + u32(1)
  }
  i = u32(0)
  while i < u32(24) {
    assert(atomic_load_relaxed(bcells[i]) == bplain[i])
    i = i + u32(1)
  }
  // The probe functions are the probes of bloom_add.
  g: u64 = filters.mix64(u64(77) ^ cfg.seed)
  assert(filters.shared_word(cfg, g) == filters.reduce32(u32_trunc_u64(g >> u64(32)), u32(24)) && filters.shared_bit(g) == u64(1) << (g & u64(63)))
  42
}
`

func TestE2EStdlibProbabilisticFiltersSharedSequential(t *testing.T) {
	runHashProgram(t, "pf_shared_sequential", pfSharedSequentialProgram)
}

const pfSharedThreadedProgram = `package main

import("probabilistic/filters")

SEED: u64 = 0x5eed

key: (stream: u64, i: u32): u64 = filters.mix64(stream + u64(i) * u64(0x9E3779B97F4A7C15))

// Thread id inserts its own n keys and, after each insert returns, queries
// that key: a miss there is a false negative. Returns the misses.
pub bloom_worker: (cells: [*]Atomic[u64], words: u32, probes: u32, id: u32, n: u32): u32 {
  cfg: filters.Bloom = filters.Bloom { words: words, probes: probes, seed: SEED }
  missed: u32 = u32(0)
  i: u32 = u32(0)
  while i < n {
    k: u64 = key(u64(id), i)
    !filters.is_true(filters.bloom_add_shared(cells, cfg, k)) ? { missed = missed + u32(1) }
    !filters.is_true(filters.bloom_contains_shared(cells, cfg, k)) ? { missed = missed + u32(1) }
    i = i + u32(1)
  }
  missed
}

// After every thread has joined: the keys of threads 0..threads-1 that are
// not present.
pub bloom_missing: (cells: [*]Atomic[u64], words: u32, probes: u32, threads: u32, n: u32): u32 {
  cfg: filters.Bloom = filters.Bloom { words: words, probes: probes, seed: SEED }
  missed: u32 = u32(0)
  id: u32 = u32(0)
  while id < threads {
    i: u32 = u32(0)
    while i < n {
      !filters.is_true(filters.bloom_contains_shared(cells, cfg, key(u64(id), i))) ? { missed = missed + u32(1) }
      i = i + u32(1)
    }
    id = id + u32(1)
  }
  missed
}

// The planted bug: the same probes, but each bit is set by a separate
// atomic load and atomic store instead of one fetch-or, so two threads
// setting different bits of one word can lose one of them.
pub bloom_racy_worker: (cells: [*]Atomic[u64], words: u32, probes: u32, id: u32, n: u32): u32 {
  cfg: filters.Bloom = filters.Bloom { words: words, probes: probes, seed: SEED }
  i: u32 = u32(0)
  while i < n {
    g: u64 = filters.mix64(key(u64(id), i) ^ cfg.seed)
    d: u64 = filters.probe_stride(g)
    p: u32 = u32(0)
    while p < probes {
      word: u32 = filters.shared_word(cfg, g)
      seen: u64 = atomic_load_relaxed(cells[word])
      atomic_store_relaxed(cells[word], seen | filters.shared_bit(g))
      p = p + u32(1)
      g = g + d
      d = d + u64(p)
    }
    i = i + u32(1)
  }
  u32(0)
}

pub blocked_worker: (cells: [*]Atomic[u64], blocks: u32, id: u32, n: u32): u32 {
  cfg: filters.Blocked = filters.Blocked { blocks: blocks, seed: SEED }
  missed: u32 = u32(0)
  i: u32 = u32(0)
  while i < n {
    k: u64 = key(u64(id), i)
    !filters.is_true(filters.blocked_add_shared(cells, cfg, k)) ? { missed = missed + u32(1) }
    !filters.is_true(filters.blocked_contains_shared(cells, cfg, k)) ? { missed = missed + u32(1) }
    i = i + u32(1)
  }
  missed
}

pub blocked_missing: (cells: [*]Atomic[u64], blocks: u32, threads: u32, n: u32): u32 {
  cfg: filters.Blocked = filters.Blocked { blocks: blocks, seed: SEED }
  missed: u32 = u32(0)
  id: u32 = u32(0)
  while id < threads {
    i: u32 = u32(0)
    while i < n {
      !filters.is_true(filters.blocked_contains_shared(cells, cfg, key(u64(id), i))) ? { missed = missed + u32(1) }
      i = i + u32(1)
    }
    id = id + u32(1)
  }
  missed
}

// A reader running against the writers: it may or may not see a key, but
// every call succeeds. Returns the calls that failed.
pub bloom_reader: (cells: [*]Atomic[u64], words: u32, probes: u32, threads: u32, n: u32): u32 {
  cfg: filters.Bloom = filters.Bloom { words: words, probes: probes, seed: SEED }
  failed: u32 = u32(0)
  i: u32 = u32(0)
  while i < n {
    filters.failure(filters.bloom_contains_shared(cells, cfg, key(u64(i % threads), i))) != u32(0) ? { failed = failed + u32(1) }
    i = i + u32(1)
  }
  failed
}

pub wipe: (cells: [*]Atomic[u64]): () {
  i: u32 = u32(0)
  while i < len(cells) {
    atomic_store_relaxed(cells[i], u64(0))
    i = i + u32(1)
  }
}

// The same keys through the plain filter on one thread, and the number of
// words in which the shared filter differs from it.
pub bloom_differs: (cells: [*]Atomic[u64], plain: [*]u64, words: u32, probes: u32, threads: u32, n: u32): u32 {
  cfg: filters.Bloom = filters.Bloom { words: words, probes: probes, seed: SEED }
  id: u32 = u32(0)
  while id < threads {
    i: u32 = u32(0)
    while i < n {
      assert(filters.is_true(filters.bloom_add(plain, cfg, key(u64(id), i))))
      i = i + u32(1)
    }
    id = id + u32(1)
  }
  differ: u32 = u32(0)
  w: u32 = u32(0)
  while w < words {
    atomic_load_relaxed(cells[w]) != plain[w] ? { differ = differ + u32(1) }
    w = w + u32(1)
  }
  differ
}

main: (): i32 = 0
`

// The harness. THREADS threads insert disjoint key sets into one small
// filter (so words are shared constantly), each checking its own key right
// after inserting it, with one reader running alongside; after the join
// every key must be present and the filter must equal, word for word, the
// plain filter of the same keys. That is ROUNDS rounds for the classic and
// the blocked filter. Then the planted bug runs RACY_ROUNDS rounds, and the
// harness prints in how many of them a key went missing.
const pfSharedHarness = `
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#ifndef THREADS
#define THREADS 8
#endif
#ifndef KEYS
#define KEYS 4000u
#endif
#ifndef ROUNDS
#define ROUNDS 40u
#endif
#ifndef RACY_ROUNDS
#define RACY_ROUNDS 40u
#endif
#define WORDS 1024u
#define PROBES 7u
#define BLOCKS 128u
static _Atomic(u64) cells[WORDS];
static u64 plain[WORDS];
static int mode;
typedef struct { u32 id; u32 result; } arg_t;
static arg_t args[THREADS + 1];
static pthread_t threads[THREADS + 1];
static void *run(void *p) {
  arg_t *a = p;
  oak_span_Atomic_u64 s = { cells, WORDS };
  if (a->id == THREADS) a->result = oak_bloom_reader(s, WORDS, PROBES, THREADS, KEYS * 4);
  else if (mode == 0) a->result = oak_bloom_worker(s, WORDS, PROBES, a->id, KEYS);
  else if (mode == 1) a->result = oak_blocked_worker(s, BLOCKS, a->id, KEYS);
  else a->result = oak_bloom_racy_worker(s, WORDS, PROBES, a->id, KEYS);
  return 0;
}
static u32 round_of(int m) {
  oak_span_Atomic_u64 s = { cells, WORDS };
  mode = m;
  oak_wipe(s);
  u32 bad = 0;
  int count = m == 0 ? THREADS + 1 : THREADS;
  for (int i = 0; i < count; i++) { args[i].id = (u32)i; args[i].result = 0; if (pthread_create(&threads[i], 0, run, &args[i]) != 0) return 1000000; }
  for (int i = 0; i < count; i++) { pthread_join(threads[i], 0); bad += args[i].result; }
  if (m == 1) return bad + oak_blocked_missing(s, BLOCKS, THREADS, KEYS);
  bad += oak_bloom_missing(s, WORDS, PROBES, THREADS, KEYS);
  if (m == 0) {
    memset(plain, 0, sizeof plain);
    bad += oak_bloom_differs(s, (oak_span_u64){ plain, WORDS }, WORDS, PROBES, THREADS, KEYS);
  }
  return bad;
}
int main(void) {
  u32 bad = 0;
  for (u32 r = 0; r < ROUNDS; r++) { bad += round_of(0); bad += round_of(1); }
  u32 caught = 0;
  for (u32 r = 0; r < RACY_ROUNDS; r++) caught += round_of(2) != 0;
  printf("shared rounds=%u bad=%u racy_rounds=%u racy_caught=%u\n", ROUNDS, bad, RACY_ROUNDS, caught);
  return bad == 0 ? 0 : 1;
}
`

func runPfSharedHarness(t *testing.T, name string, ccFlags ...string) (string, int) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	module := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": pfSharedThreadedProgram,
	})
	code, err := New().WithPackageDir(module).EmitC().Get()
	if err != nil {
		t.Fatal(err)
	}
	// The harness supplies main.
	code = strings.Replace(code, "int main(void) {", "int oak_unused_main(void) {", 1)
	dir := t.TempDir()
	cPath := filepath.Join(dir, name+".c")
	binPath := filepath.Join(dir, name)
	if err := os.WriteFile(cPath, []byte(code+pfSharedHarness), 0o644); err != nil {
		t.Fatal(err)
	}
	args := append([]string{"-std=c11", "-O2", "-pthread", "-Wno-parentheses-equality"}, ccFlags...)
	args = append(args, "-o", binPath, cPath)
	if out, err := exec.Command(cc, args...).CombinedOutput(); err != nil {
		if len(ccFlags) > 0 {
			t.Skipf("cc does not accept %v: %s", ccFlags, out)
		}
		t.Fatalf("cc: %v\n%s", err, out)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 600*time.Second)
	defer cancel()
	out, err := exec.CommandContext(ctx, binPath).CombinedOutput()
	if ctx.Err() == context.DeadlineExceeded {
		t.Fatalf("%s did not finish:\n%s", name, out)
	}
	if err != nil {
		if exitErr, ok := err.(*exec.ExitError); ok {
			return string(out), exitErr.ExitCode()
		}
		t.Fatal(err)
	}
	return string(out), 0
}

var pfSharedLine = regexp.MustCompile(`shared rounds=(\d+) bad=(\d+) racy_rounds=(\d+) racy_caught=(\d+)`)

// Eight threads, forty rounds per filter: no key is ever missing, neither
// right after its own insert nor after the join, and the result is the
// plain filter of the same keys. The planted bug (a load and a store in
// place of the fetch-or) must lose a key in at least one of its rounds;
// the catch rate is logged.
func TestE2EStdlibProbabilisticFiltersSharedThreaded(t *testing.T) {
	out, code := runPfSharedHarness(t, "pf_shared_threads")
	m := pfSharedLine.FindStringSubmatch(out)
	if code != 0 || m == nil {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	rounds, _ := strconv.Atoi(m[3])
	caught, _ := strconv.Atoi(m[4])
	t.Logf("correct filter: %s rounds each, 0 keys missing; planted non-atomic or caught in %d of %d rounds", m[1], caught, rounds)
	if caught == 0 {
		t.Fatalf("the stress test did not catch the planted non-atomic or in %d rounds:\n%s", rounds, out)
	}
}

// The same under ThreadSanitizer at a smaller count: the shared functions
// touch the words only through atomic operations, so there is nothing to
// report. The planted bug also uses atomic loads and stores (its defect is
// a lost update, not a data race), so it is not run here. Skips where cc
// lacks the sanitizer.
func TestE2EStdlibProbabilisticFiltersSharedThreadSanitizer(t *testing.T) {
	out, code := runPfSharedHarness(t, "pf_shared_tsan", "-fsanitize=thread", "-g", "-O1", "-DKEYS=1500u", "-DROUNDS=6u", "-DRACY_ROUNDS=0u")
	if code != 0 || !strings.Contains(out, "bad=0") || strings.Contains(out, "WARNING: ThreadSanitizer") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}
