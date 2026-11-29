"""Time a batch of one million endpoint joins through Oak's public API."""

from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

package = Path(__file__).resolve().parent
with TemporaryDirectory(prefix="oak-address-bench-") as work:
    binary = Path(work) / "bench"
    subprocess.run([sys.argv[1], "build", "-o", binary, package], check=True)
    subprocess.run([binary], check=True)
    samples = []
    for _ in range(5):
        start = perf_counter_ns()
        subprocess.run([binary], check=True)
        samples.append((perf_counter_ns() - start) / 1_000_000)
    print("Oak IPv6 endpoint join, ns/op (includes process startup per million)")
    print("  ".join(f"{sample:.2f}" for sample in samples))
    print(f"median {median(samples):.2f} ns/op")
