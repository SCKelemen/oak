"""Compare two direct Wasm builds of the standard library's bench_utf16 entry point."""

import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import platform
from statistics import median
from time import process_time_ns

import wasmtime


PATTERNS = {
    "ascii": "A",
    "mixed": "hello λ世🙂!",
    "short_ascii_runs": "aaλ",
    "supplementary": "🙂🚀🧭🌍",
}
PAIRS = 17
CALLS = 15


def prepare(store, module, source, expected):
    exports = wasmtime.Instance(store, module, []).exports(store)
    memory = exports["memory"]
    convert = exports["bench_utf16"]
    dst = (exports["__heap_base"].value(store) + 7) & ~3
    src = dst + len(expected) + 1
    pages = (src + len(source) + 65535) // 65536
    if pages > memory.size(store):
        memory.grow(store, pages - memory.size(store))
    memory.write(store, b"\xa5" * (len(expected) + 2), dst - 1)
    memory.write(store, source, src)
    args = (store, dst, len(expected) // 2, src, len(source))

    def check():
        count = convert(*args)
        output = memory.read(store, dst - 1, dst + len(expected) + 1)
        if count != len(expected) // 2 or output != b"\xa5" + expected + b"\xa5":
            raise ValueError("bench_utf16 returned an incorrect length or output")

    def sample():
        start = process_time_ns()
        for _ in range(CALLS):
            convert(*args)
        return process_time_ns() - start

    return check, sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    paths = (args.before, args.after)
    binaries = [path.read_bytes() for path in paths]
    engine = wasmtime.Engine()
    config = wasmtime.Config()
    config.consume_fuel = True
    fuel_engine = wasmtime.Engine(config)
    timed = [wasmtime.Module(engine, binary) for binary in binaries]
    metered = [wasmtime.Module(fuel_engine, binary) for binary in binaries]
    results = {}
    for name, pattern in PATTERNS.items():
        text = pattern * ((128 << 10) // len(pattern.encode()))
        source, expected = text.encode(), text.encode("utf-16-le")
        fuel = []
        samplers = []
        for module, fuel_module in zip(timed, metered):
            store = wasmtime.Store(fuel_engine)
            store.set_fuel(1_000_000_000)
            check, _ = prepare(store, fuel_module, source, expected)
            start = store.get_fuel()
            check()
            fuel.append(start - store.get_fuel())

            check, sample = prepare(wasmtime.Store(engine), module, source, expected)
            check()
            sample()
            samplers.append(sample)
        pairs = []
        for pair in range(PAIRS):
            if pair % 2 == 0:
                before, after = samplers[0](), samplers[1]()
            else:
                after, before = samplers[1](), samplers[0]()
            pairs.append([before, after])
        results[name] = {
            "input_bytes": len(source),
            "fuel_before_after": fuel,
            "cpu_batch_ns_before_after": pairs,
            "median_cpu_reduction_percent": median(100 * (1 - new / old) for old, new in pairs),
        }
    report = {
        "wasmtime": version("wasmtime"),
        "platform": platform.platform(),
        "calls_per_batch": CALLS,
        "modules": [
            {"file": str(path), "size": len(binary), "sha256": hashlib.sha256(binary).hexdigest()}
            for path, binary in zip(paths, binaries)
        ],
        "workloads": results,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
