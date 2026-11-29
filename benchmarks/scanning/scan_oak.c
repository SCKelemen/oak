// Time the projected HTTP scanner against the gen_input.c corpus.
#define main oak_program_main
#include "literals.c"
#undef main
#include "timing.h"
#include <string.h>

static int benchmark(oak_view_u8 text, u32 chunk, u32 expected, const char *label) {
    double best = 1e30;
    for (int r = 0; r < 5; r++) {
        oak_LiteralsCarry carry = oak_http_carry();
        u32 count = 0;
        double start = now_ns();
        if (chunk == 0) {
            count = oak_http_count(text);
        } else {
            oak_span_oak_LiteralsCarry state = {&carry, 1};
            for (u32 offset = 0; offset < text.len;) {
                u32 length = text.len - offset;
                if (length > chunk) length = chunk;
                count += oak_http_feed(state, (oak_view_u8){text.base + offset, length});
                offset += length;
            }
        }
        double elapsed = now_ns() - start;
        if (count != expected) {
            fprintf(stderr, "%s: expected %u matches, got %u\n", label, expected, count);
            return 1;
        }
        if (elapsed < best) best = elapsed;
    }
    REPORT(label, best, text.len);
    printf("   matches %u\n", expected);
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--stream") != 0)) {
        fprintf(stderr, "usage: %s [--stream]\n", argv[0]);
        return 2;
    }
    uint64_t size;
    uint8_t *buf = read_input(&size);
    if (size != 64u * 1024 * 1024) {
        fprintf(stderr, "expected the 64 MiB gen_input.c corpus\n");
        free(buf);
        return 2;
    }

    int status = benchmark((oak_view_u8){buf, (u32)size}, 0, 16451, "Oak Http: literals (declaration)");
    if (argc == 2 && status == 0) {
        const u32 chunks[] = {16, 64, 1024};
        for (size_t i = 0; i < sizeof(chunks) / sizeof(chunks[0]); i++) {
            char label[40];
            snprintf(label, sizeof(label), "Oak http_feed (%u-byte chunks)", chunks[i]);
            status = benchmark((oak_view_u8){buf, 256u * 1024}, chunks[i], 64, label);
            if (status != 0) break;
        }
    }
    free(buf);
    return status;
}
