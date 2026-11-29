"""Benchmark public network operations. Each binary checks its own results."""

import argparse
import os
from pathlib import Path
import shlex
from statistics import median
import subprocess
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


def compare_udp(binaries, workloads):
    commands = {(name, label): [binary, *args] for name, binary in binaries.items()
                for label, args in workloads.items()}
    timings = {key: [] for key in commands}
    keys = list(commands)
    for sample in range(6):
        offset = sample % len(keys)
        order = keys[offset:] + keys[:offset]
        if sample % 2:
            order.reverse()
        for key in order:
            start = perf_counter_ns()
            subprocess.run(commands[key], check=True)
            if sample:  # one warm-up process for each client
                timings[key].append((perf_counter_ns() - start) / 20_000 / 1000)
    for (name, label), samples in timings.items():
        values = "  ".join(f"{n:.2f}" for n in samples)
        print(f"{name} {label}, median {median(samples):.2f} us/exchange ({values})")


def bench_udp(oak, package, directory):
    clients = {name: directory / name for name in ["Oak", "Go"]}
    subprocess.run([oak, "build", "-o", clients["Oak"], package / "udp"], check=True)
    subprocess.run(["go", "build", "-o", clients["Go"], "."], cwd=package / "udp/go", check=True)
    if os.name == "posix":
        clients["C"] = directory / "c-udp"
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-O2", package / "udp/client.c",
                        "-o", clients["C"]], check=True)
    compare_udp(clients, {"UDP loopback": [], "UDP loopback (16-packet bursts)": ["--burst"]})
    with subprocess.Popen([clients["Go"], "--echo"], stdout=subprocess.PIPE, text=True) as peer:
        try:
            address = peer.stdout.readline().strip()
            if not address:
                raise RuntimeError("UDP echo peer did not publish its address")
            compare_udp(clients, {"UDP echo": [address], "connected UDP echo": ["--connected", address]})
        finally:
            peer.terminate()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oak", help="Oak compiler binary")
    parser.add_argument("--udp-only", action="store_true")
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="oak-address-bench-") as work:
        directory = Path(work)
        if not args.udp_only:
            binary = directory / "bench"
            subprocess.run([args.oak, "build", "-o", binary, package], check=True)
            benchmark(binary, "Oak IPv6 endpoint join", 1_000_000)
            subprocess.run([args.oak, "build", "-o", binary, package / "cidr"], check=True)
            benchmark(binary, "Oak mixed-family CIDR membership", 16_000_000)
            subprocess.run(["go", "build", "-o", binary, "."], cwd=package / "cidr/go", check=True)
            benchmark(binary, "Go mixed-family CIDR membership", 16_000_000)
        bench_udp(args.oak, package, directory)


if __name__ == "__main__":
    main()
