"""Measure compiled Oak subtype decisions and first witnesses on four-node formulas."""

import argparse
import hashlib
import json
from pathlib import Path
import random
import resource
import statistics
import subprocess
import sys
import tempfile
import time

from lattice_pairs import build


def formula(randomizer):
    ops, args, truth = [], [], []
    atoms = (0xaa, 0xcc, 0xf0)
    for i in range(4):
        op = randomizer.choice((0, 1, 2, 2, 2) if i == 0 else (0, 1, 2, 2, 3, 3, 4, 4))
        if op < 3:
            arg = randomizer.randrange(4)
            table = (0, 255, atoms[min(arg, 2)])[op]
        else:
            left, right = randomizer.randrange(i), randomizer.randrange(i)
            arg = left | (right << 2)
            table = truth[left] | truth[right] if op == 3 else truth[left] & truth[right]
        ops.append(op)
        args.append(arg)
        truth.append(table)
    return bytes(ops + args), truth[-1]


def corpus(seed):
    randomizer = random.Random(seed)
    data, expected = bytearray(), bytearray()
    for _ in range(131072):
        left, left_truth = formula(randomizer)
        right, right_truth = formula(randomizer)
        data.extend(left + right)
        # Each truth-table bit is one valuation of the three atoms.
        failures = left_truth & ~right_truth
        expected.append((failures & -failures).bit_length() - 1 if failures else 8)
    return data, bytes(expected)


def measure(binary, data, expected):
    with data.open("rb") as stream:
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.monotonic_ns()
        process = subprocess.run([binary], stdin=stream, capture_output=True, check=True)
        elapsed = (time.monotonic_ns() - start) // 1000
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if process.stdout != expected or process.stderr:
        raise ValueError(f"{binary} disagrees with the truth-table oracle")
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return [round(cpu * 1_000_000), elapsed]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--oak", default="oak")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--pairs", type=int, default=32)
    parser.add_argument("--seed", type=int, default=19125)
    args = parser.parse_args()
    if args.pairs < 2 or args.pairs % 2:
        parser.error("--pairs must be a positive even count")
    inputs, expected = corpus(args.seed)
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        data = directory / "inputs.bin"
        data.write_bytes(inputs)
        driver = Path(__file__).with_name("LatticeFormulaPairs.oak").read_text()
        binaries = [build(args.oak, source, directory, name, args.native, driver=driver, stdout=sys.stderr)
                    for name, source in [("before", args.baseline), ("after", args.candidate)]]
        for binary in binaries:
            measure(binary, data, expected)
        order = [0, 1] * (args.pairs // 2)
        random.Random(args.seed + 1).shuffle(order)
        rows = []
        for first in order:
            pair = {i: measure(binaries[i], data, expected) for i in (first, 1 - first)}
            rows.append([first, pair[0], pair[1]])
    print(json.dumps({
        "formula_pairs": len(expected), "seed": args.seed,
        "inputs_sha256": hashlib.sha256(inputs).hexdigest(),
        "expected_sha256": hashlib.sha256(expected).hexdigest(),
        "decision_counts_by_countermodel_then_accepted": [expected.count(i) for i in range(9)],
        "sample_format": ["first_binary", "before [cpu_us, elapsed_us]", "after [cpu_us, elapsed_us]"],
        "median_paired_cpu_percent": statistics.median(100 * (b[0] / a[0] - 1) for _, a, b in rows),
        "samples": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
