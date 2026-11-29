#!/usr/bin/env python3
"""Time the testing library's machinery: generator draws, the simulated
network, the scheduler, the linearizability checker
(benchmarks/testing/README.md). Run from the repository root:

    python3 benchmarks/testing/run.py --output benchmarks/testing/testing-<date>-<machine>.json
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


def capture(args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--inspect", help="keep the generated C in this directory")
    args = parser.parse_args()
    metadata = {
        "schema": "oak-testing-benchmark-v1",
        "mode": "wall time of each workload after one warm-up call, single thread, medians",
        "samples": args.samples,
        "machine": platform.machine(), "platform": platform.platform(),
        "cpu": cpu_model(), "logical_cpu_count": os.cpu_count(),
        "oak_sha": capture(["git", "rev-parse", "HEAD"], ROOT),
        "tracked_changes": bool(capture(["git", "status", "--porcelain", "--untracked-files=no"], ROOT)),
        "cc": capture([args.cc, "--version"]).splitlines()[0],
        "core_affinity": "not controlled",
    }
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(args.inspect) if args.inspect else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        generated = work / "testing.c"
        subprocess.check_call(["go", "run", ".", "build", "-o", str(generated), str(HERE / "oak")], cwd=ROOT, stdout=subprocess.DEVNULL)
        (work / "all.c").write_text(generated.read_text() + (HERE / "bench.c").read_text())
        metadata["generated_c_sha256"] = hashlib.sha256(generated.read_bytes()).hexdigest()
        # -O2 is the benchmark convention of this tree; -O1 -g is what
        # `oak test` compiles a test package with (testrunner/native.go).
        for label, flags in (("O2", ["-O2"]), ("O1", ["-O1", "-g"])):
            binary = work / ("bench_" + label)
            subprocess.check_call([args.cc, "-std=c11", *flags, "-Wno-parentheses-equality", "-o", str(binary), str(work / "all.c")])
            samples = {}
            for _ in range(args.samples):
                for raw in capture([str(binary)]).splitlines():
                    record = json.loads(raw)
                    samples.setdefault(record["workload"], []).append(record)
            for name, records in samples.items():
                ns = [r["ns_per_unit"] for r in records]
                entry = results.setdefault(name, {"unit": records[0]["unit"]})
                entry[label + "_ns_per_unit"] = statistics.median(ns)
                entry[label + "_ns_per_unit_min"] = min(ns)
                entry[label + "_ns_per_unit_max"] = max(ns)
                entry[label + "_units_per_second"] = 1e9 / statistics.median(ns)
    Path(args.output).write_text(json.dumps({"metadata": metadata, "results": results}, indent=2) + "\n")
    for name, r in results.items():
        print(f"| `{name}` | {r['unit']} | {r['O2_ns_per_unit']:.2f} | {r['O2_units_per_second'] / 1e6:.2f} | {r['O1_ns_per_unit']:.2f} | {r['O1_units_per_second'] / 1e6:.2f} |")
    return 0


if __name__ == "__main__":
    sys.exit(main())
