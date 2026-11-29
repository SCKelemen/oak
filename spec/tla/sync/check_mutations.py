#!/usr/bin/env python3
"""Mutation test of the sync TLA+ modules: a model that cannot refute a
seeded lost-wakeup bug proves nothing.

Each entry applies one defect to a copy of a module, runs TLC on it with
one of the committed configurations, and requires TLC to report the named
invariant or property violated. Run through `sh check.sh mutations` (which
supplies the Java runtime and the pinned TLC jar) or directly:

    JAVA=/path/to/java TLC_JAR=/path/to/tla2tools.jar python3 check_mutations.py

Memory orderings are not in these models (their steps are atomic and
totally ordered), so "release with the wrong ordering" is not a mutation
here; that defect is caught by ThreadSanitizer on the compiled code
(compiler/e2e_stdlib_sync_test.go, TestE2EStdlibSyncThreadSanitizer).
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
JAVA = os.environ.get("JAVA", "java")
TLC_JAR = os.environ.get("TLC_JAR", str(HERE / "../../../experiments/verification-poc/tools/tla2tools.jar"))

# (name, module, config, text to replace, replacement, what TLC must report violated)
# IndInv, where named, fails on its no-lost-wakeup conjunct: that conjunct
# also covers a thread about to sleep, so TLC reaches its violation one step
# before NoLostWakeup's.
MUTATIONS = [
    ("mutex: unlock drops the wake", "SyncMutex", "SyncMutex.N3",
     '''    /\\ word' = 0
    /\\ pc' = [pc EXCEPT ![t] = "waking"]''',
     '''    /\\ word' = 0
    /\\ pc' = [pc EXCEPT ![t] = "idle"]''', "IndInv"),
    ("mutex: slow path stores locked, not contended", "SyncMutex", "SyncMutex.N3",
     '''    /\\ word # 0
    /\\ word' = 2''',
     '''    /\\ word # 0
    /\\ word' = 1''', "IndInv"),
    ("mutex: woken waiter takes the lock as uncontended", "SyncMutex", "SyncMutex.N3",
     '''    /\\ pc[t] = "prepared"
    /\\ word = 0
    /\\ word' = 2''',
     '''    /\\ pc[t] = "prepared"
    /\\ word = 0
    /\\ word' = 1''', "NoLostWakeup"),
    ("mutex: commit ignores the ticket", "SyncMutex", "SyncMutex.N3",
     '''    /\\ pc[t] = "marked"
    /\\ fresh[t]
''',
     '''    /\\ pc[t] = "marked"
''', "NoLostWakeup"),
    ("mutex: fast path ignores the word", "SyncMutex", "SyncMutex.N2",
     '''    /\\ pc[t] = "trying"
    /\\ word = 0
    /\\ word' = 1''',
     '''    /\\ pc[t] = "trying"
    /\\ word' = 1''', "MutualExclusion"),
    ("semaphore: release wakes only as many as it returned (the bug TLC found)", "SyncSemaphore", "SyncSemaphore.N4",
     '''    IF \\E u \\in Threads : reg[u] THEN All ELSE 0''',
     '''    IF \\E u \\in Threads : reg[u] /\\ Want(u) > 1 THEN All
    ELSE IF \\E u \\in Threads : reg[u] THEN Want(t)
    ELSE 0''', "NoLostWakeup"),
    ("semaphore: release never wakes", "SyncSemaphore", "SyncSemaphore.N3",
     '''    IF \\E u \\in Threads : reg[u] THEN All ELSE 0''',
     '''    0''', "NoLostWakeup"),
    ("semaphore: waiter does not register", "SyncSemaphore", "SyncSemaphore.N3",
     '''    /\\ reg' = [reg EXCEPT ![t] = TRUE]''',
     '''    /\\ reg' = reg''', "SleepersRegistered"),
    ("semaphore: take without checking the permits", "SyncSemaphore", "SyncSemaphore.N2",
     '''    /\\ pc[t] = "trying"
    /\\ permits >= Want(t)
    /\\ permits' = permits - Want(t)''',
     '''    /\\ pc[t] = "trying"
    /\\ permits' = permits - Want(t)''', "TypeOK"),
    ("rwmutex: last reader out does not wake the writer", "SyncRwMutex", "SyncRwMutex.N3W1",
     '''    /\\ pc' = [pc EXCEPT ![t] = IF count = 1 /\\ ww THEN "r_uwake" ELSE "idle"]''',
     '''    /\\ pc' = [pc EXCEPT ![t] = "idle"]''', "NoLostWriterWakeup"),
    ("rwmutex: phantom undoes its count without the wake", "SyncRwMutex", "SyncRwMutex.N3W1",
     '''    /\\ pc' = [pc EXCEPT ![t] = IF count = 1 /\\ ww THEN "r_pwake" ELSE "r_spin"]''',
     '''    /\\ pc' = [pc EXCEPT ![t] = "r_spin"]''', "NoLostWriterWakeup"),
    ("rwmutex: writer's unlock forgets the readers", "SyncRwMutex", "SyncRwMutex.N3W1",
     '''IF ww THEN "w_uwake" ELSE IF rw THEN "w_urwake" ELSE "idle"]''',
     '''IF ww THEN "w_uwake" ELSE "idle"]''', "NoLostReaderWakeup"),
    ("rwmutex: writer that parked takes the lock without the flag", "SyncRwMutex", "SyncRwMutex.N3W2",
     '''    /\\ writer' = 1
    /\\ ww' = TRUE''',
     '''    /\\ writer' = 1
    /\\ ww' = FALSE''', "NoLostWriterWakeup"),
    ("rwmutex: reader ignores a waiting writer", "SyncRwMutex", "SyncRwMutex.N3W1",
     '''Blocked == writer = 1 \\/ ww''',
     '''Blocked == writer = 1''', "WriterPreference"),
    ("rwmutex: writer ignores the readers", "SyncRwMutex", "SyncRwMutex.N2W1",
     '''Free == writer = 0 /\\ count = 0''',
     '''Free == writer = 0''', "WriterExcludesAll"),
    ("once: complete never wakes", "SyncOnce", "SyncOnce.N3",
     '''    /\\ pc' = [pc EXCEPT ![t] = IF word = 2 THEN "waking" ELSE "returned"]''',
     '''    /\\ pc' = [pc EXCEPT ![t] = "returned"]''', "NoLostWakeup"),
    ("once: two callers win", "SyncOnce", "SyncOnce.N2",
     '''    /\\ pc[t] = "calling"
    /\\ word = 0
    /\\ word' = 1''',
     '''    /\\ pc[t] = "calling"
    /\\ word \\in {0, 1}
    /\\ word' = 1''', "TypeOK"),
    ("waitgroup: the last done never wakes", "SyncWaitGroup", "SyncWaitGroup.N3",
     '''    /\\ pc' = [pc EXCEPT ![t] = IF count = 1 /\\ waited THEN "waking" ELSE "finished"]''',
     '''    /\\ pc' = [pc EXCEPT ![t] = "finished"]''', "NoLostWakeup"),
    ("waitgroup: wait returns one task early", "SyncWaitGroup", "SyncWaitGroup.N3",
     '''    /\\ pc[t] \\in {"waiting", "prepared"}
    /\\ count = 0''',
     '''    /\\ pc[t] \\in {"waiting", "prepared"}
    /\\ count <= 1''', "ReturnsAfterAll"),
    ("event: set never wakes", "SyncEvent", "SyncEvent.N3",
     '''    /\\ pc' = [pc EXCEPT ![t] = IF word = 2 THEN "waking" ELSE "done"]''',
     '''    /\\ pc' = [pc EXCEPT ![t] = "done"]''', "NoLostWakeup"),
    ("event: waiter does not mark the word", "SyncEvent", "SyncEvent.N3",
     '''    /\\ word # 1
    /\\ word' = 2''',
     '''    /\\ word # 1
    /\\ word' = word''', "NoLostWakeup"),
]


def run(name, module, config, old, new, expect):
    source = (HERE / f"{module}.tla").read_text()
    if source.count(old) != 1:
        print(f"mutation [{name}]: STALE (pattern occurs {source.count(old)} times)")
        return False
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / f"{module}.tla").write_text(source.replace(old, new))
        shutil.copy(HERE / f"{config}.cfg", Path(tmp) / f"{config}.cfg")
        out = subprocess.run(
            [JAVA, "-XX:+UseParallelGC", "-cp", TLC_JAR, "tlc2.TLC", "-workers", "4", "-deadlock", "-noGenerateSpecTE",
             "-config", f"{config}.cfg", f"{module}.tla"],
            cwd=tmp, capture_output=True, text=True)
    text = out.stdout + out.stderr
    caught = f"{expect} is violated" in text or f"property {expect} was violated" in text
    print(f"mutation [{name}] ({config}): {'caught, ' + expect + ' violated' if caught else 'NOT caught'}", flush=True)
    if not caught:
        print("\n".join(text.splitlines()[-15:]))
    return caught


def main():
    results = [run(*m) for m in MUTATIONS]
    print(f"{sum(results)} of {len(results)} mutations caught")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
