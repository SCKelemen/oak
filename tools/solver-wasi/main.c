#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

extern int32_t oak_stream_main(void);
extern int32_t oak_cnf_text_main(void);
extern int32_t oak_sat_main(void);
extern int32_t oak_lrat_main(void);
extern void oak_write_flush(void);

// The solver prints through the host boundary's write hook
// (docs/spec/90-backend.md section 2a), and the shared driver does not look
// at what a write returns. The hook is weak, so this definition replaces the
// generated one and keeps the result the driver drops: when standard output
// stops taking bytes, the command exits 1. The hook writes to the descriptor
// and not through the C stream, so ferror(stdout) cannot report it.
static int output_failed;

int64_t oak_host_write(int64_t fd, const uint8_t *buf, size_t len) {
    ssize_t n;
    do {
        n = write((int)fd, buf, len);
    } while (n < 0 && errno == EINTR);
    if (n <= 0 && fd == 1) {
        output_failed = 1;
    }
    return (int64_t)n;
}

// The shared driver receives a 64-bit byte count. WASI read returns a signed
// 32-bit ssize_t. Its error (-1) must stay outside every admitted chunk size.
uint64_t oak_solver_read(int fd, void *buf, size_t n) {
    return (uint64_t)read(fd, buf, n);
}

int64_t oak_solver_pread(int fd, void *buf, size_t n, int64_t offset) {
    return (int64_t)pread(fd, buf, n, offset);
}

int main(int argc, char **argv) {
    int status;
    if (argc == 2 && strcmp(argv[1], "sat") == 0) {
        status = oak_sat_main();
    } else if (argc == 2 && strcmp(argv[1], "lrat") == 0) {
        status = oak_lrat_main();
    } else if (argc == 2 && strcmp(argv[1], "bdd") == 0) {
        status = oak_stream_main();
    } else if (argc == 2 && strcmp(argv[1], "cnf") == 0) {
        status = oak_cnf_text_main();
    } else {
        fputs("usage: solver.wasm sat|lrat|bdd|cnf\n", stderr);
        return 2;
    }
    oak_write_flush();
    if (output_failed) {
        return 1;
    }
    return status;
}
