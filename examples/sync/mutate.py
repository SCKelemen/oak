#!/usr/bin/env python3
"""Do the sync simulations notice a broken lock?

Each entry below is one seeded defect in stdlib/sync.oak: a release that
does not wake, a waiter that does not mark the state word, a dropped flag,
a missing registration. For each, this script applies the defect, rebuilds
the oak command with it, runs `oak test examples/sync`, reports which
targets fail, and restores the source. A defect no target notices is
reported SURVIVED and the script exits 1.

Run from the repository root, by hand (it rewrites stdlib/sync.oak while it
runs, so nothing else may build from the tree meanwhile; not part of CI):

    python3 examples/sync/mutate.py            # every defect
    python3 examples/sync/mutate.py NAME ...   # some of them
"""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCE = ROOT / "stdlib" / "sync.oak"

MUTATIONS = {
    "mutex-unlock-never-wakes": ("  prior == MUTEX_CONTENDED\n", "  prior == u32(77)\n"),
    "mutex-waiter-does-not-mark": (
        "    prior: u32 = atomic_exchange_acq_rel(m[0].state, MUTEX_CONTENDED)\n",
        "    prior: u32 = atomic_compare_exchange_acq_rel_acquire(m[0].state, MUTEX_UNLOCKED, MUTEX_CONTENDED)\n"),
    "mutex-woken-takes-as-locked": (
        "    prior: u32 = atomic_exchange_acq_rel(m[0].state, MUTEX_CONTENDED)\n    prior == MUTEX_UNLOCKED ? { code = u32(0) } | {",
        "    prior: u32 = atomic_exchange_acq_rel(m[0].state, MUTEX_CONTENDED)\n    prior == MUTEX_UNLOCKED ? { atomic_store_release(m[0].state, MUTEX_LOCKED)\n code = u32(0) } | {"),
    "sem-release-never-wakes": ("  (prior >> u64(32)) != u64(0)\n}", "  (prior >> u64(32)) == u64(77)\n}"),
    "sem-waiter-does-not-register": (
        "        atomic_compare_exchange_relaxed_relaxed(s[0].state, cur, cur + SEM_WAITER) == cur ? {",
        "        atomic_compare_exchange_relaxed_relaxed(s[0].state, cur, cur) == cur ? {"),
    "rw-last-reader-never-wakes": (
        "  (prior >> u32(3)) == u32(1) && (prior & RW_WRITER_WAITING) != u32(0)\n",
        "  (prior >> u32(3)) == u32(1) && (prior & RW_WRITER_WAITING) == u32(99)\n"),
    "rw-write-unlock-forgets-readers": (
        "  cur & (RW_WRITER_WAITING | RW_READER_WAITING)\n", "  cur & RW_WRITER_WAITING\n"),
    "rw-write-unlock-forgets-writer": (
        "  cur & (RW_WRITER_WAITING | RW_READER_WAITING)\n", "  cur & RW_READER_WAITING\n"),
    "rw-parked-writer-drops-flag": (
        "cur | RW_WRITER | RW_WRITER_WAITING) == cur", "(cur | RW_WRITER) & (u32(4294967295) - RW_WRITER_WAITING)) == cur"),
    "rw-phantom-undo-without-wake": (
        "      w[0].wake_count = u32(1)\n      code = u32(4)\n", "      w[0].wake_count = u32(1)\n      code = u32(1)\n"),
    "rw-reader-ignores-writer": (
        "  (prior & (RW_WRITER | RW_WRITER_WAITING)) == u32(0)\n}", "  (prior & RW_WRITER_WAITING) == u32(0)\n}"),
    "rw-writer-ignores-readers": (
        "    (cur & RW_WRITER) == u32(0) && (cur >> u32(3)) == u32(0) ? {\n      atomic_compare_exchange_acquire_relaxed(m[0].state, cur, cur | RW_WRITER) == cur",
        "    (cur & RW_WRITER) == u32(0) ? {\n      atomic_compare_exchange_acquire_relaxed(m[0].state, cur, cur | RW_WRITER) == cur"),
    "once-complete-never-wakes": ("  prior == ONCE_RUNNING_WAITED\n", "  prior == u32(77)\n"),
    "once-two-winners": (
        "  prior == ONCE_NEW ? .Run | (prior == ONCE_DONE ? .Ready | .Busy)",
        "  prior == ONCE_NEW || prior == ONCE_RUNNING ? .Run | (prior == ONCE_DONE ? .Ready | .Busy)"),
    "wg-done-never-wakes": ("      wake = last && (cur & WG_WAITED) != u32(0)\n", "      wake = false\n"),
    "wg-wait-ignores-count": (
        "    (cur >> u32(1)) == u32(0) ? { code = u32(0) } | {\n      (cur & WG_WAITED)",
        "    (cur >> u32(1)) <= u32(1) ? { code = u32(0) } | {\n      (cur & WG_WAITED)"),
    "event-set-never-wakes": (
        "  atomic_exchange_acq_rel(e[0].state, EVENT_SET) == EVENT_WAITED\n",
        "  atomic_exchange_acq_rel(e[0].state, EVENT_SET) == u32(77)\n"),
}


def run(name, binary):
    """Returns True when some target fails under the defect."""
    good = SOURCE.read_text()
    old, new = MUTATIONS[name]
    if good.count(old) != 1:
        print(f"{name}: STALE (its pattern occurs {good.count(old)} times in sync.oak)", flush=True)
        return False
    try:
        SOURCE.write_text(good.replace(old, new))
        build = subprocess.run(["go", "build", "-o", binary, "."], cwd=ROOT, capture_output=True, text=True)
        if build.returncode != 0:
            print(f"{name}: the oak command did not build: {build.stderr[:300]}", flush=True)
            return False
        out = subprocess.run([binary, "test", "--runs", "300", "--max-bytes", "2048", "--timeout", "120s", str(HERE)],
                             capture_output=True, text=True)
        lines = (out.stdout + out.stderr).splitlines()
        failed = []
        for i, line in enumerate(lines):
            if line.startswith("FAIL") or line.startswith("ERROR"):
                target = line.split("/")[-1].split(" ")[0]
                why = lines[i + 1].strip() if i + 1 < len(lines) else ""
                failed.append(f"{target} [{why[:40]}]")
        print(f"{name}: {'KILLED by ' + '; '.join(failed) if failed else 'SURVIVED'}", flush=True)
        return bool(failed)
    finally:
        SOURCE.write_text(good)
        # The runner saves each failure's replay under testdata/; these
        # failures are the intended ones.
        subprocess.run(["rm", "-rf", str(HERE / "testdata")])


def main():
    names = sys.argv[1:] or list(MUTATIONS)
    with tempfile.TemporaryDirectory() as tmp:
        killed = [run(name, str(Path(tmp) / "oak")) for name in names]
    print(f"{sum(killed)} of {len(killed)} defects noticed")
    return 0 if all(killed) else 1


if __name__ == "__main__":
    sys.exit(main())
