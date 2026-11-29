#!/usr/bin/env python3
"""Time Oak's sync primitives (stdlib/sync.oak through syncnative) between
threads, against pthread and os_unfair_lock in the same driver and Go's
sync package on the same shapes (benchmarks/sync/README.md). Run from the
repository root:

    python3 benchmarks/sync/run.py --output benchmarks/sync/sync-<date>-<machine>.json
"""
import argparse
import hashlib
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SHIM = ROOT / "stdlib" / "native" / "oak_sync_host.c"


def capture(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def revision(path):
    return {
        "sha": capture(["git", "rev-parse", "HEAD"], path),
        "tracked_changes": bool(capture(["git", "status", "--porcelain", "--untracked-files=no"], path)),
    }


def cpu_model():
    if platform.system() == "Darwin":
        return capture(["sysctl", "-n", "machdep.cpu.brand_string"])
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def lines(text):
    return [json.loads(raw) for raw in text.splitlines() if raw.strip()]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--ops", type=int, default=2000000)
    parser.add_argument("--work", default="0,100", help="comma-separated xorshift rounds outside the lock")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--cflags", default="-O2")
    parser.add_argument("--skip-go", action="store_true")
    parser.add_argument("--inspect", help="keep the generated C in this directory")
    args = parser.parse_args()
    flags = args.cflags.split()
    works = [int(w) for w in args.work.split(",")]
    metadata = {
        "schema": "oak-sync-benchmark-v1",
        "mode": "wall time per operation: threads released together, each doing ops/threads operations; every run's result checked",
        "ops": args.ops, "samples": args.samples, "work_rounds": works, "permits": 2, "write_every": 64,
        "machine": platform.machine(), "platform": platform.platform(),
        "cpu": cpu_model(), "logical_cpu_count": os.cpu_count(),
        "oak": revision(ROOT),
        "cc": capture([args.cc, "--version"]).splitlines()[0],
        "go": capture(["go", "version"]), "flags": flags,
        "core_affinity": "not controlled",
    }
    samples = {}
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(args.inspect) if args.inspect else Path(tmp)
        scratch.mkdir(parents=True, exist_ok=True)
        generated = scratch / "sync.c"
        subprocess.check_call(["go", "run", ".", "build", "-o", str(generated), str(HERE / "oak")], cwd=ROOT)
        (scratch / "bench_all.c").write_text(generated.read_text() + (HERE / "bench.c").read_text())
        metadata["generated_c_sha256"] = hashlib.sha256(generated.read_bytes()).hexdigest()
        goref = scratch / "goref"
        if not args.skip_go:
            subprocess.check_call(["go", "build", "-o", str(goref), "."], cwd=HERE / "goref")
        for work in works:
            binary = scratch / f"sync_bench_{work}"
            subprocess.check_call([args.cc, "-std=c11", *flags, "-pthread", "-Wno-parentheses-equality",
                                   f"-DOPS={args.ops}u", f"-DWORK={work}u", "-o", str(binary),
                                   str(scratch / "bench_all.c"), str(SHIM)])
            # Interleave the implementations' samples so drift in the
            # machine's load lands on all of them.
            for _ in range(args.samples):
                records = lines(capture([str(binary)]))
                if not args.skip_go:
                    records += lines(capture([str(goref), "-ops", str(args.ops), "-work", str(work)]))
                for record in records:
                    key = (record["bench"], record["impl"], record["threads"], work)
                    samples.setdefault(key, []).append(record["ns_per_op"])
    results = []
    for (bench, impl, threads, work), ns in sorted(samples.items()):
        results.append({"bench": bench, "impl": impl, "threads": threads, "work": work,
                        "ns_per_op_median": statistics.median(ns), "ns_per_op_min": min(ns), "ns_per_op_max": max(ns)})
    Path(args.output).write_text(json.dumps({"metadata": metadata, "results": results}, indent=2) + "\n")
    for work in works:
        print(f"work = {work} rounds outside the lock (median ns per operation, min in parentheses)")
        benches = sorted({r["bench"] for r in results})
        for bench in benches:
            impls = sorted({r["impl"] for r in results if r["bench"] == bench})
            for impl in impls:
                cells = []
                for threads in (1, 2, 4, 8, 12, 16, 32):
                    row = [r for r in results if (r["bench"], r["impl"], r["threads"], r["work"]) == (bench, impl, threads, work)]
                    cells.append(f"{row[0]['ns_per_op_median']:8.1f} ({row[0]['ns_per_op_min']:7.1f})" if row else " " * 18)
                print(f"  {bench:10s} {impl:22s} " + "  ".join(cells))
    return 0


if __name__ == "__main__":
    sys.exit(main())
