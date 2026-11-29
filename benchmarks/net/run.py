"""Benchmark public network operations. Each binary checks its own results."""

from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns


def benchmark(binary, label, operations):
    subprocess.run([binary], check=True)
    samples = []
    for _ in range(5):
        start = perf_counter_ns()
        subprocess.run([binary], check=True)
        samples.append((perf_counter_ns() - start) / operations)
    print(f"{label}, ns/op (includes process startup per {operations:,} operations)")
    print("  ".join(f"{sample:.2f}" for sample in samples))
    print(f"median {median(samples):.2f} ns/op")


package = Path(__file__).resolve().parent
with TemporaryDirectory(prefix="oak-address-bench-") as work:
    binary = Path(work) / "bench"
    subprocess.run([sys.argv[1], "build", "-o", binary, package], check=True)
    benchmark(binary, "Oak IPv6 endpoint join", 1_000_000)
    subprocess.run([sys.argv[1], "build", "-o", binary, package / "cidr"], check=True)
    benchmark(binary, "Oak mixed-family CIDR membership", 16_000_000)
    subprocess.run(["go", "build", "-o", binary, "."], cwd=package / "cidr/go", check=True)
    benchmark(binary, "Go mixed-family CIDR membership", 16_000_000)
    subprocess.run([sys.argv[1], "build", "-o", binary, package / "udp"], check=True)
    benchmark(binary, "Oak typed UDP loopback send and receive", 20_000)
    subprocess.run(["go", "build", "-o", binary, "."], cwd=package / "udp/go", check=True)
    benchmark(binary, "Go UDP loopback send and receive", 20_000)
