/* Included only in the fault-injection build. The test process kills a writer
   after it announces that it has reached the requested system call. */
static int checkpoint_fault(const char *phase) {
    const char *stop = getenv("CHECKPOINT_STOP_AT");
    if (stop && strcmp(stop, phase) == 0) {
        fprintf(stderr, "paused before %s\n", phase);
        fflush(stderr);
        for (;;) sleep(1);
    }
    const char *fail = getenv("CHECKPOINT_FAIL_AT");
    return fail && strcmp(fail, phase) == 0;
}

static ssize_t checkpoint_write(int fd, const char *data, size_t size, size_t done) {
    if (done && checkpoint_fault("partial-write")) {
        errno = ENOSPC;
        return -1;
    }
    /* Force another iteration after writing part of the record header. */
    return write(fd, data, done == 0 && size > 7 ? 7 : size);
}
