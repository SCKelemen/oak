#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

extern int32_t oak_sat_main(void);
extern int32_t oak_lrat_main(void);
extern void oak_write_flush(void);

// The shared driver receives a 64-bit byte count. WASI read returns a signed
// 32-bit ssize_t. Its error (-1) must stay outside every admitted chunk size.
uint64_t oak_solver_read(int fd, void *buf, size_t n) {
    return (uint64_t)read(fd, buf, n);
}

int main(int argc, char **argv) {
    int status;
    if (argc == 2 && strcmp(argv[1], "sat") == 0) {
        status = oak_sat_main();
    } else if (argc == 2 && strcmp(argv[1], "lrat") == 0) {
        status = oak_lrat_main();
    } else {
        fputs("usage: solver.wasm sat|lrat\n", stderr);
        return 2;
    }
    oak_write_flush();
    if (fflush(stdout) == EOF || ferror(stdout)) {
        return 1;
    }
    return status;
}
