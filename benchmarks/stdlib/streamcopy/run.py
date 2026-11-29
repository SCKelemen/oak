#!/usr/bin/env python3
"""Measure a cached regular file copied to /dev/null through a 32 KiB buffer."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for block in iter(lambda: src.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def version(command):
    return subprocess.check_output(command, text=True, cwd=ROOT).splitlines()[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--mib", type=int, default=64)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.samples < 1 or args.mib < 1:
        parser.error("samples and MiB must be positive")
    cc = os.environ.get("CC", "cc")
    names = ["oak", "c", "go"]
    samples = {name: [] for name in names}
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        oak = directory / "compiler"
        for command in (
            ["go", "build", "-o", oak, "."],
            [oak, "build", "--opt", "2", "-o", directory / "oak", "examples/io/streamcopy"],
            [cc, "-std=c99", "-O2", "-o", directory / "c", HERE / "copy.c"],
            ["go", "build", "-o", directory / "go", HERE / "go/main.go"],
        ):
            subprocess.run(command, cwd=ROOT, check=True)
        data = directory / "input"
        with data.open("wb") as f:
            block = random.Random(42).randbytes(1 << 20)
            for _ in range(args.mib):
                f.write(block)
        expected = digest(data)
        check = directory / "checked"
        for name in names:
            with data.open("rb") as src, check.open("wb") as dst:
                subprocess.run([directory / name], stdin=src, stdout=dst, check=True, timeout=60)
            if digest(check) != expected:
                raise RuntimeError(f"{name} output differs from input")
        # Rotate launch order, including one untimed warmup per executable.
        for trial in range(-1, args.samples):
            offset = trial % len(names)
            for name in names[offset:] + names[:offset]:
                with data.open("rb") as src, open(os.devnull, "wb") as dst:
                    begin = time.perf_counter_ns()
                    subprocess.run([directory / name], stdin=src, stdout=dst, check=True)
                    elapsed = time.perf_counter_ns() - begin
                if trial >= 0:
                    samples[name].append(elapsed)
    result = {
        "workload": "cached regular file to /dev/null, 32768-byte userspace buffer, including process startup",
        "revision": version(["git", "rev-parse", "HEAD"]),
        "platform": platform.platform(), "machine": platform.machine(),
        "cc": version([cc, "--version"]), "go": version(["go", "version"]),
        "bytes": args.mib << 20, "sha256": expected, "samples_ns": samples,
        "median_ms": {k: statistics.median(v) / 1e6 for k, v in samples.items()},
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(result["median_ms"])


if __name__ == "__main__":
    main()
