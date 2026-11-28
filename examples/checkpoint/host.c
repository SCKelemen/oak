#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#if !defined(__wasi__)
#include <signal.h>
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#if defined(__APPLE__) || defined(__wasi__)
#include <sys/random.h>
#endif
#include <unistd.h>

/* Oak owns the record format and validates a whole record before emitting bytes. */
extern int32_t oak_checkpoint_put(void);
extern int32_t oak_checkpoint_get(void);
static const char current[] = "checkpoint.v1";

#ifdef CHECKPOINT_TESTING
#include "test_hooks.h"
#else
#define checkpoint_fault(phase) 0
#define checkpoint_write(fd, data, size, done) write(fd, data, size)
#endif

/* Negative results pass an exit status back to the Oak caller. Read one more
   byte to distinguish a full record from an overlong one. */
static int read_bounded(FILE *stream, void *dst, size_t cap, int oversized) {
    size_t size = fread(dst, 1, cap, stream);
    int next = fgetc(stream);
    if (ferror(stream)) return -1;
    return next == EOF ? (int)size : -oversized;
}

#ifdef CHECKPOINT_REACTOR
/* This buffer belongs to one Wasm instance. Each synchronous operation calls
   the same Oak entry point as the command, including validation and sync. */
static unsigned char exchange[4096];
static size_t exchange_size;

unsigned char *checkpoint_buffer(void) { return exchange; }
uint32_t checkpoint_capacity(void) { return sizeof exchange; }

int checkpoint_read_input(void *dst, size_t cap) {
    if (exchange_size > cap) return -2;
    memcpy(dst, exchange, exchange_size);
    return (int)exchange_size;
}

int checkpoint_write_output(const void *src, size_t n) {
    if (n > sizeof exchange) return 1;
    memcpy(exchange, src, n);
    exchange_size = n;
    return 0;
}

int checkpoint_put_bytes(uint32_t size) {
    if (size > sizeof exchange) return 2;
    exchange_size = size;
    return oak_checkpoint_put();
}

/* A nonnegative result is the validated payload length, including zero.
   Negative results carry the same error statuses as the command. */
int checkpoint_get_bytes(void) {
    int status = oak_checkpoint_get();
    return status ? -status : (int)exchange_size;
}
#else
int checkpoint_read_input(void *dst, size_t cap) {
    return read_bounded(stdin, dst, cap, 2);
}

int checkpoint_write_output(const void *src, size_t n) {
    return fwrite(src, 1, n, stdout) == n && fflush(stdout) == 0 ? 0 : 1;
}
#endif

int checkpoint_read_record(void *dst, size_t cap) {
    struct stat st;
    if (lstat(current, &st) != 0) return errno == ENOENT ? -3 : -1;
    if (!S_ISREG(st.st_mode)) return -1;
    int fd = open(current, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return errno == ENOENT ? -3 : -1;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        close(fd);
        return -1;
    }
    FILE *file = fdopen(fd, "rb");
    if (!file) {
        close(fd);
        return -1;
    }
    int size = read_bounded(file, dst, cap, 4);
    if (fclose(file) != 0) return -1;
    return size;
}

static int sync_fd(int fd, int data_file) {
    int rc;
    do {
#ifdef __APPLE__
        rc = data_file ? fcntl(fd, F_FULLFSYNC) : fsync(fd);
#else
        (void)data_file;
        rc = fsync(fd);
#endif
    } while (rc < 0 && errno == EINTR);
    return rc;
}

/* WASI Preview 1 and both native hosts provide getentropy and exclusive
   creation. A collision never lets one writer open another writer's file. */
static int create_staging(char *path) {
    static const char digits[] = "0123456789abcdef";
    for (int attempt = 0; attempt < 8; ++attempt) {
        unsigned char nonce[8];
        if (getentropy(nonce, sizeof nonce) != 0) return -1;
        char *p = path + sizeof(".checkpoint-") - 1;
        for (size_t i = 0; i < sizeof nonce; ++i) {
            *p++ = digits[nonce[i] >> 4];
            *p++ = digits[nonce[i] & 15];
        }
        int fd = open(path, O_CREAT | O_EXCL | O_WRONLY, 0600);
        if (fd >= 0 || errno != EEXIST) return fd;
    }
    return -1;
}

int checkpoint_publish(const void *src, size_t n) {
    /* Every writer owns its staging file. Rename switches readers from a
       complete previous inode to a complete new one. */
    char staging[] = ".checkpoint-0000000000000000";
    int dir = open(".", O_RDONLY | O_DIRECTORY);
    if (dir < 0) return 1;
    int fd = create_staging(staging);
    if (fd < 0) {
        close(dir);
        return 1;
    }
    size_t done = 0;
    while (done < n) {
        ssize_t written = checkpoint_write(fd, (const char *)src + done, n - done, done);
        if (written < 0 && errno == EINTR) continue;
        if (written <= 0) break;
        done += (size_t)written;
    }
    int prepared = done == n && !checkpoint_fault("file-sync") && sync_fd(fd, 1) == 0;
    if (close(fd) != 0) prepared = 0;
    int status = 1;
    if (prepared && !checkpoint_fault("rename") && rename(staging, current) == 0) {
        /* Readers can already see the new record. A failed directory sync
           has a different status so the caller can reconcile the outcome. */
        if (checkpoint_fault("directory-sync")) {
            status = 5;
        } else if (sync_fd(dir, 0) == 0) {
            status = 0;
        } else {
            status = 5;
#ifdef __wasi__
            /* Some Preview 1 engines admit fd_sync only on regular files.
               The optional embedding completes this final operation itself. */
            if ((errno == EBADF || errno == ENOTSUP || errno == ENOSYS) &&
                getenv("CHECKPOINT_HOST_DIRSYNC") != NULL) status = 6;
#endif
        }
    } else {
        unlink(staging);
    }
    close(dir);
    return status;
}

#ifndef CHECKPOINT_REACTOR
int main(int argc, char **argv) {
#ifndef __wasi__
    signal(SIGPIPE, SIG_IGN);
#endif
    int status;
    if (argc == 2 && strcmp(argv[1], "put") == 0) status = oak_checkpoint_put();
    else if (argc == 2 && strcmp(argv[1], "get") == 0) status = oak_checkpoint_get();
    else {
        fputs("usage: checkpoint put|get\n", stderr);
        return 2;
    }
    static const char *const messages[] = {
        "", "I/O failed", "payload exceeds 4096 bytes", "checkpoint is missing",
        "invalid checkpoint record", "checkpoint published, directory sync failed"
    };
    if (status && status != 6) fprintf(stderr, "checkpoint: %s\n", messages[status]);
    return status;
}
#endif
