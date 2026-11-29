"""Benchmark persistent HTTP/1.1 clients, with the peer timing each warm trial."""
import argparse
import os
from pathlib import Path
import random
import shlex
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def build(directory, names):
    def compile(*args):
        subprocess.run(args, cwd=ROOT, check=True)

    compile("go", "build", "-o", directory / "peer", HERE / "peer/main.go")
    binaries = {name: directory / name for name in names}
    if "oak" in names:
        compile(ROOT / "build/oak", "build", "-o", binaries["oak"], HERE / "oak")
    if "go" in names:
        compile("go", "build", "-o", binaries["go"], HERE / "goref/main.go")
    if "c" in names:
        flags = shlex.split(subprocess.check_output(["curl-config", "--cflags", "--libs"], text=True))
        compile(os.environ.get("CC", "cc"), "-O3", HERE / "client.c", "-o", binaries["c"], *flags)
    if "zig" in names:
        if sys.platform == "darwin":
            obj = directory / "zig-client.o"
            compile("zig", "build-obj", HERE / "client.zig", "-O", "ReleaseFast", "-lc",
                    "-fcompiler-rt", "-femit-bin=" + str(obj))
            compile(os.environ.get("CC", "cc"), obj, "-o", binaries["zig"])
        else:
            compile("zig", "build-exe", HERE / "client.zig", "-O", "ReleaseFast", "-lc",
                    "-femit-bin=" + str(binaries["zig"]))
    if "rust" in names:
        compile("cargo", "build", "--locked", "--release", "--manifest-path", HERE / "rust/Cargo.toml",
                "--target-dir", directory / "cargo")
        binaries["rust"] = directory / "cargo/release/oak-http-ureq-bench"
    return binaries


def trial(peer, binary, method, size, warmup, runs):
    env = {k: v for k, v in os.environ.items() if not k.lower().endswith("_proxy")}
    with subprocess.Popen([peer, method, str(size), str(warmup), str(runs)], stdout=subprocess.PIPE,
                          text=True, env=env) as server:
        try:
            url = server.stdout.readline().strip()
            subprocess.run([binary, url, method, str(size), str(warmup + runs + 1)],
                           env=env, check=True, timeout=90)
            return int(server.stdout.readline()) / runs / 1000
        finally:
            server.terminate()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clients", nargs="+", choices=("oak", "go", "c", "rust", "zig"),
                        default=["oak", "go", "c", "rust", "zig"])
    parser.add_argument("--runs", type=int, default=2000)
    parser.add_argument("--samples", type=int, default=7)
    args = parser.parse_args()
    if min(args.runs, args.samples) < 1:
        parser.error("runs and samples must be positive")
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        binaries = build(directory, args.clients)
        measure(directory / "peer", binaries, args.runs, args.samples)


def measure(peer, binaries, request_count, samples):
    print("method bytes client median_us/request trials_us/request", flush=True)
    rng = random.Random(42)
    for size in (256, 65536, 1 << 20):
        runs = min(request_count, (128 << 20) // size)
        warmup = min(100, (8 << 20) // size)
        for method in ("GET", "POST"):
            times = {name: [] for name in binaries}
            for _ in range(samples):
                order = list(binaries)
                rng.shuffle(order)
                for name in order:
                    times[name].append(trial(peer, binaries[name], method, size, warmup, runs))
            for name, values in times.items():
                print(method, size, name, f"{statistics.median(values):.2f}",
                      " ".join(f"{v:.2f}" for v in values), flush=True)


if __name__ == "__main__":
    main()
