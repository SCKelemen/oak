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
