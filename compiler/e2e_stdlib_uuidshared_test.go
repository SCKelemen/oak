package compiler

import (
	"context"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"
)

// The shared version 7 generator of stdlib/uuidshared.oak.
//
// On one thread it is a function of the word in its cell, the clock reading
// and the random word, and a Go model written from the package comment
// predicts every byte and every refusal
// (TestE2EStdlibUuidSharedMatchesModel, compiled and interpreted).
//
// Between threads, the C harness below holds the generator cell and a clock
// cell in static storage, hands them to exported Oak worker loops as spans,
// and runs the loops on pthreads while it holds the clock still and steps it
// backward (Oak has no way to start a thread).

// uuidSharedModel is the generator as the package comment states it: a
// later clock reading restarts the counter, anything else counts, and a
// full counter borrows the next millisecond.
type uuidSharedModel struct{ millis, counter uint64 }

func (g *uuidSharedModel) next(now, random uint64) ([]byte, int) {
	const maxMillis = 1<<48 - 1
	if now > maxMillis {
		return nil, refErrTimestamp
	}
	millis, counter := g.millis, g.counter
	switch {
	case now > millis:
		millis, counter = now, 0
	case counter < 65535:
		counter++
	case millis == maxMillis:
		return nil, refErrCounter
	default:
		millis, counter = millis+1, 0
	}
	g.millis, g.counter = millis, counter
	// unix_ts_ms 48 | ver 4 | counter high 12 | var 2 | counter low 4 | random 58
	value := new(big.Int)
	field := func(width uint, v uint64) {
		value.Lsh(value, width)
		value.Or(value, new(big.Int).SetUint64(v&(1<<width-1)))
	}
	field(48, millis)
	field(4, 7)
	field(12, counter>>4)
	field(2, 2)
	field(4, counter)
	field(58, random)
	return value.FillBytes(make([]byte, 16)), 0
}

func TestE2EStdlibUuidSharedMatchesModel(t *testing.T) {
	const maxMillis = uint64(1<<48 - 1)
	type step struct {
		// preset, when set, stores a word in the cell before the call.
		preset      bool
		word        uint64
		now, random uint64
	}
	x := refSeed(7007)
	now := uint64(1700000000000)
	var steps []step
	for i := 0; i < 240; i++ {
		pick := x.next()
		switch pick & 7 {
		case 0, 1:
			now += pick >> 8 & 3
		case 2:
			now -= pick >> 8 & 7
		}
		s := step{now: now, random: x.next()}
		// One step in sixteen the counter is nearly full, so the carry into
		// the timestamp is exercised; the model's state follows the preset.
		if pick>>16&15 == 0 {
			s.preset, s.word = true, now<<16|(65535-(pick>>24&1))
		}
		steps = append(steps, s)
	}
	steps = append(steps,
		// A clock past 48 bits, then the end of the format: one value left,
		// then none, whatever the (in-range) clock says.
		step{now: maxMillis + 1, random: 1},
		step{preset: true, word: ^uint64(0) - 1, now: 5, random: 2},
		step{now: 5, random: 3},
		step{now: maxMillis, random: 4},
		// A carry one millisecond before the end still fits.
		step{preset: true, word: (maxMillis-1)<<16 | 65535, now: 0, random: 5},
	)
	model := &uuidSharedModel{}
	var presets, words, nows, randoms, codes, want []string
	for _, s := range steps {
		if s.preset {
			model.millis, model.counter = s.word>>16, s.word&65535
		}
		out, code := model.next(s.now, s.random)
		if code != 0 {
			out = make([]byte, 16)
		}
		presets = append(presets, map[bool]string{false: "0", true: "1"}[s.preset])
		words = append(words, strconv.FormatUint(s.word, 10))
		nows = append(nows, strconv.FormatUint(s.now, 10))
		randoms = append(randoms, strconv.FormatUint(s.random, 10))
		codes = append(codes, strconv.Itoa(code))
		for _, b := range out {
			want = append(want, strconv.Itoa(int(b)))
		}
	}
	n := len(steps)
	src := fmt.Sprintf(`
import("uuid")
import("uuidshared")

PRESETS: [%d]u8 = [%d]u8{ %s }
WORDS: [%d]u64 = [%d]u64{ %s }
NOWS: [%d]u64 = [%d]u64{ %s }
RANDOMS: [%d]u64 = [%d]u64{ %s }
CODES: [%d]u32 = [%d]u32{ %s }
WANT: [%d]u8 = [%d]u8{ %s }

version_of: (v: []u8): u32 = uuid.uuid_version(v) ? | .Some(k) => k | .None => u32(99)
variant_of: (v: []u8): u32 = uuid.uuid_variant(v) ? | .Some(k) => k | .None => u32(99)
millis_of: (v: []u8): u64 = uuid.uuid_v7_millis(v) ? | .Some(k) => k | .None => u64(0)

main: (): i32 {
  cells: [2]Atomic[u64]
  out: [16]u8
  prev: [16]u8
  short: [15]u8
  text: [36]u8
  back: [16]u8
  made: u32 = u32(0)
  i: u32 = u32(0)
  while i < u32(%d) {
    PRESETS[i] == u8(1) ? {
      atomic_store_relaxed(cells[1], WORDS[i])
      made = u32(0)
    }
    before: u64 = atomic_load_relaxed(cells[1])
    r: Result[u32, uuid.UuidError] = uuidshared.uuidshared_v7(span(&cells), u32(1), NOWS[i], RANDOMS[i], span(&out))
    assert(uuid.uuid_failure(r) == CODES[i])
    after: u64 = atomic_load_relaxed(cells[1])
    CODES[i] == u32(0) ? {
      j: u32 = u32(0)
      while j < u32(16) {
        assert(out[j] == WANT[i * u32(16) + j])
        j = j + u32(1)
      }
      // A valid version 7 value, read by the existing functions, that
      // carries the word's timestamp and is greater than the one before.
      assert(uuid.uuid_written(r) == u32(16) && version_of(view(&out)) == u32(7) && variant_of(view(&out)) == u32(1))
      assert(millis_of(view(&out)) == uuidshared.uuidshared_millis(after) && millis_of(view(&out)) >= NOWS[i])
      assert(after > before && after == uuidshared.uuidshared_next(before, NOWS[i]))
      assert(made == u32(0) || uuid.uuid_compare(view(&prev), view(&out)) == i32(0) - i32(1))
      assert(uuid.uuid_written(uuid.uuid_format(span(&text), view(&out), false)) == u32(36))
      assert(uuid.uuid_written(uuid.uuid_parse(span(&back), view(&text))) == u32(16) && uuid.uuid_equal(view(&back), view(&out)))
      j = u32(0)
      while j < u32(16) {
        prev[j] = out[j]
        j = j + u32(1)
      }
      made = made + u32(1)
    } | {
      // A refusal leaves the generator and the destination as they were.
      assert(after == before)
      j: u32 = u32(0)
      while j < u32(16) {
        assert(made == u32(0) || out[j] == prev[j])
        j = j + u32(1)
      }
    }
    i = i + u32(1)
  }
  // The other cell was never touched, and a short destination is refused
  // before the generator moves.
  assert(atomic_load_relaxed(cells[0]) == u64(0))
  word: u64 = atomic_load_relaxed(cells[1])
  assert(uuid.uuid_failure(uuidshared.uuidshared_v7(span(&cells), u32(1), u64(7), u64(7), span(&short))) == u32(3))
  assert(atomic_load_relaxed(cells[1]) == word && short[0] == u8(0) && short[14] == u8(0))
  // The packing round-trips.
  assert(uuidshared.uuidshared_millis(uuidshared.uuidshared_pack(u64(1700000000000), u64(513))) == u64(1700000000000))
  assert(uuidshared.uuidshared_counter(uuidshared.uuidshared_pack(u64(1700000000000), u64(513))) == u64(513))
  42
}
`, n, n, strings.Join(presets, ", "), n, n, strings.Join(words, ", "), n, n, strings.Join(nows, ", "),
		n, n, strings.Join(randoms, ", "), n, n, strings.Join(codes, ", "), n*16, n*16, strings.Join(want, ", "), n)
	runHashProgram(t, "uuidshared_model", src)
}

const uuidSharedThreadedProgram = `package main

import("uuid")
import("uuidshared")

// One thread: n values from the shared generator at whatever the clock cell
// reads, written to out back to back. The random word is zero, so two
// values can only differ through the generator. Returns the refusals.
pub shared_worker: (cells: [*]Atomic[u64], clock: [*]Atomic[u64], n: u32, out: [*]u8): u32 {
  refused: u32 = u32(0)
  i: u32 = u32(0)
  while i < n {
    piece: [*]u8 = out[i * u32(16):i * u32(16) + u32(16)]
    !uuid.uuid_ok(uuidshared.uuidshared_v7(cells, u32(0), atomic_load_relaxed(clock[0]), u64(0), piece)) ? { refused = refused + u32(1) }
    i = i + u32(1)
  }
  refused
}

// The planted bug: the same successor, published with a plain store
// instead of a compare-exchange, so two threads that read the same word
// both install its successor and return the same value.
pub racy_worker: (cells: [*]Atomic[u64], clock: [*]Atomic[u64], n: u32, out: [*]u8): u32 {
  refused: u32 = u32(0)
  i: u32 = u32(0)
  while i < n {
    piece: [*]u8 = out[i * u32(16):i * u32(16) + u32(16)]
    seen: u64 = atomic_load_relaxed(cells[0])
    next: u64 = uuidshared.uuidshared_next(seen, atomic_load_relaxed(clock[0]))
    atomic_store_relaxed(cells[0], next)
    !uuid.uuid_ok(uuidshared.uuidshared_value(next, u64(0), piece)) ? { refused = refused + u32(1) }
    i = i + u32(1)
  }
  refused
}

pub wipe: (cells: [*]Atomic[u64]): () {
  atomic_store_relaxed(cells[0], u64(0))
}

main: (): i32 = 0
`

// The harness. THREADS threads draw VALUES values each from one generator
// while the main thread drives the clock cell: it holds it still, advances
// it, and steps it backward. After the join, a round is bad if any call was
// refused, any thread's sequence is not strictly increasing, any value is
// not a version 7 UUID with the RFC variant, or any two of the THREADS *
// VALUES values are equal. That is ROUNDS rounds of the generator, then
// RACY_ROUNDS rounds of the planted bug, counting the rounds it is caught.
const uuidSharedHarness = `
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef THREADS
#define THREADS 8
#endif
#ifndef VALUES
#define VALUES 20000u
#endif
#ifndef ROUNDS
#define ROUNDS 20u
#endif
#ifndef RACY_ROUNDS
#define RACY_ROUNDS 20u
#endif
static _Alignas(128) _Atomic(u64) cell[1];
static _Alignas(128) _Atomic(u64) clock_cell[1];
static _Atomic(int) running;
static int racy;
static u8 *values;
typedef struct { u32 id; u32 result; } arg_t;
static arg_t args[THREADS];
static pthread_t threads[THREADS];
static void *run(void *p) {
  arg_t *a = p;
  oak_span_Atomic_u64 g = { cell, 1 };
  oak_span_Atomic_u64 c = { clock_cell, 1 };
  oak_span_u8 out = { values + (size_t)a->id * VALUES * 16, VALUES * 16 };
  a->result = racy ? oak_racy_worker(g, c, VALUES, out) : oak_shared_worker(g, c, VALUES, out);
  running--;
  return 0;
}
static int order(const void *x, const void *y) { return memcmp(x, y, 16); }
static u32 round_of(int bug) {
  oak_span_Atomic_u64 g = { cell, 1 };
  racy = bug;
  oak_wipe(g);
  clock_cell[0] = 1700000000000ull;
  running = THREADS;
  u32 bad = 0;
  for (int i = 0; i < THREADS; i++) { args[i].id = (u32)i; args[i].result = 0; if (pthread_create(&threads[i], 0, run, &args[i]) != 0) return 1000000; }
  /* The clock: mostly still, sometimes forward, sometimes back. */
  u64 tick = 0;
  while (running > 0) {
    tick++;
    if (tick % 4096 == 0) clock_cell[0] += 1;
    else if (tick % 4096 == 2048) clock_cell[0] -= 3;
  }
  for (int i = 0; i < THREADS; i++) { pthread_join(threads[i], 0); bad += args[i].result; }
  for (int i = 0; i < THREADS; i++) {
    const u8 *mine = values + (size_t)i * VALUES * 16;
    for (u32 k = 0; k < VALUES; k++) {
      const u8 *v = mine + (size_t)k * 16;
      if ((v[6] >> 4) != 7 || (v[8] >> 6) != 2) bad++;
      if (k > 0 && memcmp(v - 16, v, 16) >= 0) bad++;
    }
  }
  qsort(values, (size_t)THREADS * VALUES, 16, order);
  for (size_t k = 1; k < (size_t)THREADS * VALUES; k++) if (memcmp(values + (k - 1) * 16, values + k * 16, 16) == 0) bad++;
  return bad;
}
int main(void) {
  values = malloc((size_t)THREADS * VALUES * 16);
  if (!values) return 2;
  u32 bad = 0;
  for (u32 r = 0; r < ROUNDS; r++) bad += round_of(0);
  u32 caught = 0;
  for (u32 r = 0; r < RACY_ROUNDS; r++) caught += round_of(1) != 0;
  printf("shared rounds=%u threads=%d values=%u bad=%u racy_rounds=%u racy_caught=%u\n", ROUNDS, THREADS, VALUES, bad, RACY_ROUNDS, caught);
  free(values);
  return bad == 0 ? 0 : 1;
}
`

func runUuidSharedHarness(t *testing.T, name string, ccFlags ...string) (string, int) {
	t.Helper()
	cc, err := exec.LookPath("cc")
	if err != nil {
		t.Skip("no C compiler on PATH")
	}
	module := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/" + name + "\noak 0.1.0\n",
		"main.oak": uuidSharedThreadedProgram,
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
	if err := os.WriteFile(cPath, []byte(code+uuidSharedHarness), 0o644); err != nil {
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

var uuidSharedLine = regexp.MustCompile(`shared rounds=(\d+) threads=(\d+) values=(\d+) bad=(\d+) racy_rounds=(\d+) racy_caught=(\d+)`)

// Eight threads, twenty rounds: every value distinct, every thread's
// sequence strictly increasing, no refusal, across a clock that stalls and
// steps backward. The planted bug (a store in place of the
// compare-exchange) must produce a duplicate or a non-increasing sequence
// in at least one of its rounds; the catch rate is logged.
func TestE2EStdlibUuidSharedThreaded(t *testing.T) {
	out, code := runUuidSharedHarness(t, "uuidshared_threads")
	m := uuidSharedLine.FindStringSubmatch(out)
	if code != 0 || m == nil {
		t.Fatalf("exit %d:\n%s", code, out)
	}
	rounds, _ := strconv.Atoi(m[5])
	caught, _ := strconv.Atoi(m[6])
	t.Logf("shared generator: %s rounds of %s threads x %s values, all distinct and increasing per thread; planted store-for-compare-exchange caught in %d of %d rounds", m[1], m[2], m[3], caught, rounds)
	if caught == 0 {
		t.Fatalf("the stress test did not catch the planted bug in %d rounds:\n%s", rounds, out)
	}
}

// The same under ThreadSanitizer at a smaller count: the generator touches
// its cell only through atomic operations and each thread writes its own
// part of the output, so there is nothing to report. The planted bug also
// uses atomic operations (its defect is a lost update, not a data race), so
// it is not run here. Skips where cc lacks the sanitizer.
func TestE2EStdlibUuidSharedThreadSanitizer(t *testing.T) {
	out, code := runUuidSharedHarness(t, "uuidshared_tsan", "-fsanitize=thread", "-g", "-O1", "-DVALUES=4000u", "-DROUNDS=4u", "-DRACY_ROUNDS=0u")
	if code != 0 || !strings.Contains(out, "bad=0") || strings.Contains(out, "WARNING: ThreadSanitizer") {
		t.Fatalf("exit %d:\n%s", code, out)
	}
}
