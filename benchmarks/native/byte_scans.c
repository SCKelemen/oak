// Compare the ordinary bytes.equal and bytes.find symbols in two Oak ARM64
// objects linked as dylibs. Both see the same resident, unaligned byte views.
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { const uint8_t *base; uint32_t len; } View;
typedef enum { OakFalse, OakTrue } OakBool;
typedef struct { uint32_t tag, value; } OptionU32;
typedef struct {
    OakBool (*equal)(View, View);
    OptionU32 (*find)(View, uint8_t);
} Scans;

static Scans load(const char *path) {
    void *lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!lib) { fprintf(stderr, "%s\n", dlerror()); exit(1); }
    Scans s = {dlsym(lib, "oak_bytes__equal"), dlsym(lib, "oak_bytes__find")};
    if (!s.equal || !s.find) { fprintf(stderr, "missing native byte scan in %s\n", path); exit(1); }
    return s;
}

// Some(i) contributes i+1 and None contributes zero, including on empty views.
static uint64_t index_value(OptionU32 result) {
    if (result.tag == 0) return (uint64_t)result.value + 1;
    if (result.tag == 1) return 0;
    fprintf(stderr, "invalid Option tag %u\n", result.tag);
    exit(1);
}

static double now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) { perror("clock_gettime"); exit(1); }
    return (double)t.tv_sec * 1e9 + t.tv_nsec;
}

static double measure(Scans s, int find, View a, const View *views, int count,
                      int calls, uint64_t expected) {
    uint64_t sum = 0;
    int mask = count - 1; // count is one view or a power-of-two corpus
    double start = now_ns();
    if (find) {
        for (int i = 0; i < calls; i++) sum += index_value(s.find(views[i & mask], 255));
    } else {
        for (int i = 0; i < calls; i++) sum += s.equal(a, views[i & mask]);
    }
    double elapsed = now_ns() - start;
    if (sum != expected * (calls / count)) { fprintf(stderr, "checksum mismatch\n"); exit(1); }
    return elapsed / calls;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: byte_scans BASELINE_DYLIB CANDIDATE_DYLIB\n"); return 1; }
    Scans lanes[] = {load(argv[1]), load(argv[2])};
    if (lanes[0].equal == lanes[1].equal || lanes[0].find == lanes[1].find) return 1;
    enum { corpus = 64 };
    uint8_t left[4096 + 1], right[corpus][4096 + 8];
    const uint32_t sizes[] = {64, 4096};
    puts("operation,bytes,position,pair,before_ns_per_call,after_ns_per_call");
    for (size_t size = 0; size < sizeof sizes / sizeof *sizes; size++) {
        uint32_t n = sizes[size];
        int calls = n == 64 ? 262144 : 32768;
        View a = {left + 1, n}, views[corpus];
        for (uint32_t i = 0; i < n; i++) left[i + 1] = (i * 37u) % 255u;
        const uint32_t positions[] = {0, n / 2, n - 1, n};
        const char *labels[] = {"first", "middle", "last", "none", "mixed"};
        for (size_t pos = 0; pos < sizeof labels / sizeof *labels; pos++) {
            int mixed = pos == sizeof positions / sizeof *positions;
            int count = mixed ? corpus : 1;
            uint32_t rng = 20261128;
            uint64_t expected[2] = {0, 0};
            for (int k = 0; k < count; k++) {
                rng = rng * 1664525u + 1013904223u;
                uint32_t at = n;
                if (!mixed) at = positions[pos];
                else if (k % 4 != 0) at = (rng >> 8) % n;
                uint8_t *data = right[k] + 3;
                views[k] = (View){data, n};
                memcpy(data, a.base, n);
                if (at < n) {
                    data[at] = 255;
                    data[n - 1] = 255; // earlier hits must win
                }
                const uint8_t *hit = memchr(data, 255, n);
                uint64_t idx = hit ? (uint64_t)(hit - data) + 1 : 0;
                OakBool eq = memcmp(a.base, data, n) == 0;
                for (int lane = 0; lane < 2; lane++) {
                    if (index_value(lanes[lane].find(views[k], 255)) != idx ||
                        lanes[lane].equal(a, views[k]) != eq) {
                        fprintf(stderr, "incorrect result for view %d\n", k); return 1;
                    }
                }
                expected[0] += eq;
                expected[1] += idx;
            }
            for (int op = 0; op < 2; op++) {
                for (int lane = 0; lane < 2; lane++)
                    measure(lanes[lane], op, a, views, count, calls / 8, expected[op]);
                for (int round = 0; round < 8; round++) {
                    double times[2];
                    for (int j = 0; j < 2; j++) {
                        int lane = (round + j) % 2;
                        times[lane] = measure(lanes[lane], op, a, views, count, calls, expected[op]);
                    }
                    printf("%s,%u,%s,%d,%.4f,%.4f\n", op ? "find" : "equal", n, labels[pos],
                           round + 1, times[0], times[1]);
                }
            }
        }
    }
}
