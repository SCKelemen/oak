"""Benchmark public network operations. Each binary checks its own results."""

import argparse
import os
from pathlib import Path
import shlex
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

if sys.platform.startswith("linux"):
    import resource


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


def compare_udp(binaries, workloads, extra=None):
    commands = {(name, label): [binary, *args] for name, binary in binaries.items()
                for label, args in workloads.items()}
    commands.update(extra or {})
    timings = {key: [] for key in commands}
    cpu_times = {key: [] for key in commands}
    switches = {key: [] for key in commands}
    linux = sys.platform.startswith("linux")
    keys = list(commands)
    for sample in range(6):
        offset = sample % len(keys)
        order = keys[offset:] + keys[:offset]
        if sample % 2:
            order.reverse()
        for key in order:
            if linux:
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = perf_counter_ns()
            subprocess.run(commands[key], check=True)
            elapsed = perf_counter_ns() - start
            if sample:  # one warm-up process for each client
                timings[key].append(elapsed / 20_000 / 1000)
                if linux:
                    # Only the client exited in this interval. The echo peer
                    # stays alive until all of its clients have finished.
                    after = resource.getrusage(resource.RUSAGE_CHILDREN)
                    cpu = (after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)
                    cpu_times[key].append(cpu * 1_000_000 / 20_000)
                    switches[key].append((after.ru_nvcsw - before.ru_nvcsw) / 20_000)
    for (name, label), samples in timings.items():
        values = "  ".join(f"{n:.2f}" for n in samples)
        print(f"{name} {label}, median {median(samples):.2f} us/exchange ({values})")
        if linux:
            key = (name, label)
            print(f"  client CPU {median(cpu_times[key]):.2f} us/exchange, "
                  f"voluntary context switches {median(switches[key]):.3f}/exchange (medians)")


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
            batches = {(name, "connected UDP batch API (16 packets)"): [binary, "--batch", address]
                       for name, binary in clients.items() if name != "C" or sys.platform.startswith("linux")}
            compare_udp(clients, {"UDP echo": [address], "connected UDP echo": ["--connected", address],
                                  "connected UDP echo (16-packet bursts)": ["--connected-burst", address]}, batches)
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
