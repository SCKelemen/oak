#!/usr/bin/env python3
"""Time the bits workloads of benchmarks/stdlib with the Oak side lowered three
ways: through the C backend, through the native lane, and through the native
lane with instruction realizations turned off (OAK_NATIVE_REALIZE=0, every
body lowered as written). The bridge's C builtins and Go's math/bits are the
references. The runner refuses nothing here; the checksums of the three Oak
builds are compared with each other and with Go's before a row is printed.

    python3 benchmarks/native/run_bits.py --output results/bits.json

The machine this runs on is usually shared: the table gives the median, the
minimum, and the interquartile range of each cell, and a difference inside
the ranges is not a result."""
import argparse
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
STDLIB = HERE.parent / "stdlib"


def run(args, cwd=None, env=None, quiet=True):
    return subprocess.run(args, cwd=cwd, env=env, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.DEVNULL if quiet else None).stdout


def lines(text):
    preflight, samples = {}, []
    for raw in text.splitlines():
        raw = raw.strip()
        if not raw.startswith("{"):
            continue
        record = json.loads(raw)
        if record["event"] == "preflight":
            preflight[record["workload"]] = record["checksum"]
        elif record["event"] == "sample":
            samples.append(record)
    return preflight, samples


def instruction_counts(dump):
    """Instructions per lowered function in an OAK_NATIVE_DUMP stream."""
    counts, name = {}, None
    for line in dump.splitlines():
        if line.endswith(" = {") and " " not in line[:-4]:
            name = line[:-4]
            counts[name] = 0
        elif line == "}":
            name = None
        elif name is not None:
            text = line.strip()
            if text and not text.endswith(":") and text.split()[0] not in ("bind", "clobber", "frame"):
                counts[name] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--output", type=Path, help="save the samples and the summary as JSON")
    parser.add_argument("--root", type=Path, default=HERE.parent.parent, help="the Oak checkout to build the compiler from")
    parser.add_argument("--scale", type=float, default=1.0)
    parser.add_argument("--samples", type=int, default=31)
    parser.add_argument("--rounds", type=int, default=3, help="times each binary is run; samples accumulate")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--skip-go", action="store_true")
    args = parser.parse_args()
    root = args.root.resolve()
    package = root / "benchmarks" / "stdlib" / "oak" / "bits"
    samples, checksums, counts = {}, {}, {}
    with tempfile.TemporaryDirectory(prefix="oak-bits-native-") as tmp:
        build = Path(tmp)
        run(["go", "build", "-o", str(build / "oak"), "."], cwd=root)
        run(["go", "build", "-o", str(build / "emit"), "./benchmarks/native/emit"], cwd=root)
        binaries = {}
        # The C backend: the emitted C alone, compiled with the bridge.
        (build / "c").mkdir()
        run([str(build / "oak"), "build", "-o", str(build / "c" / "oak_bits.c"), str(package)], cwd=root)
        run([args.cc, "-std=c99", "-O2", "-w", "-I" + str(build / "c"), "-I" + str(STDLIB),
             str(STDLIB / "runner.c"), str(STDLIB / "bridge_bits.c"), "-o", str(build / "c" / "bench")])
        binaries["oak-c"] = build / "c" / "bench"
        # The native lane, with and without instruction realizations: the
        # companion object holds the Oak bodies, the C the rest.
        for variant, realize in (("oak-native", "1"), ("oak-native-as-written", "0")):
            out = build / variant
            out.mkdir()
            env = dict(os.environ, OAK_NATIVE_REALIZE=realize, OAK_NATIVE_DUMP="1", OAK_VERIFY_CACHE="0")
            emitted = subprocess.run([str(build / "emit"), str(package), str(out / "oak_bits")], cwd=root, env=env,
                                     check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
            counts[variant] = instruction_counts(emitted)
            weak = [line for line in emitted.splitlines() if "asm unit b" in line and "proven equal to its Oak body" not in line]
            if weak:
                raise SystemExit("a bits or benchmark body is not proven:\n" + "\n".join(weak))
            run([args.cc, "-std=c99", "-O2", "-w", "-I" + str(out), "-I" + str(STDLIB),
                 str(STDLIB / "runner.c"), str(STDLIB / "bridge_bits.c"), str(out / "oak_bits.o"), "-o", str(out / "bench")])
            binaries[variant] = out / "bench"
        for _ in range(args.rounds):
            for variant, binary in binaries.items():
                preflight, runs = lines(run([str(binary), str(args.scale), str(args.samples), "bits/"]))
                checksums[variant] = preflight
                for sample in runs:
                    backend = variant if sample["backend"] == "oak" else sample["backend"]
                    samples.setdefault(sample["workload"], {}).setdefault(backend, []).append(sample["ns"] / sample["items"])
        if not args.skip_go:
            run(["go", "build", "-o", str(build / "goref"), "./benchmarks/stdlib/goref"], cwd=root)
            for _ in range(args.rounds):
                preflight, runs = lines(run([str(build / "goref"), str(args.scale), str(args.samples), "bits/"], cwd=root))
                checksums["go"] = preflight
                for sample in runs:
                    samples.setdefault(sample["workload"], {}).setdefault("go", []).append(sample["ns"] / sample["items"])
    reference = checksums["oak-c"]
    for variant, sums in checksums.items():
        if sums != reference:
            raise SystemExit("checksum mismatch between oak-c and %s: %s against %s" % (variant, reference, sums))
    order = ["oak-native-as-written", "oak-native", "oak-c", "c_builtin", "go"]
    summary = {}
    print("ns per item: median (minimum; interquartile range), %d samples per Oak cell" % (args.samples * args.rounds))
    print("| Workload | " + " | ".join(order) + " |")
    print("| --- | " + " | ".join("---:" for _ in order) + " |")
    for workload in sorted(samples):
        cells = []
        for backend in order:
            values = sorted(samples[workload].get(backend, []))
            if not values:
                cells.append("—")
                continue
            quartiles = statistics.quantiles(values, n=4) if len(values) >= 4 else [values[0], values[len(values) // 2], values[-1]]
            entry = {"median": statistics.median(values), "min": values[0], "p25": quartiles[0], "p75": quartiles[2], "runs": len(values)}
            summary.setdefault(workload, {})[backend] = entry
            cells.append("%.2f (%.2f; %.2f–%.2f)" % (entry["median"], entry["min"], entry["p25"], entry["p75"]))
        print("| %s | %s |" % (workload, " | ".join(cells)))
    print()
    print("| Function | instructions as written | instructions realized |")
    print("| --- | ---: | ---: |")
    for name in sorted(counts["oak-native"]):
        if name.startswith("bench_bits_") or name.startswith("bits__"):
            print("| %s | %s | %d |" % (name, counts["oak-native-as-written"].get(name, "—"), counts["oak-native"][name]))
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps({
            "schema": "oak-bits-native-benchmark-v1",
            "machine": platform.machine(), "platform": platform.platform(), "logical_cpu_count": os.cpu_count(),
            "load_average": os.getloadavg(), "scale": args.scale, "samples": args.samples, "rounds": args.rounds,
            "oak": run(["git", "rev-parse", "HEAD"], cwd=root).strip() if (root / ".git").exists() else None,
            "cc": run([args.cc, "--version"]).splitlines()[0], "go": run(["go", "version"]).strip(),
            "checksums": checksums, "summary": summary, "instructions": counts, "samples_ns_per_item": samples,
        }, indent=2) + "\n")
        print("Saved", args.output)


if __name__ == "__main__":
    sys.exit(main())
