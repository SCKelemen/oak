"""Replay a seeded Boolean BDD corpus against two or more Oak solver executables.

Run with paths to the binaries. The JSON report on stdout contains the node
budget, cancellation mode, status counts and SHA-256 of each worker's output.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import operator
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile


SEED = 631487
CASE_COUNT = 512
BUDGETS = (2, 7, 17, 128, 4096)
AND, OR, XOR = range(3)
BINARY = (operator.and_, operator.or_, operator.xor)


@dataclass
class Formula:
    axes: list[int]
    terms: list[tuple[int, ...]]
    roots: list[int]
    failures: int  # Bit v is set if assignment v refutes the claim or triggers a trap.

    def words(self, budget):
        # Each leaf declares one live bit followed by 63 unused bit slots.
        leaves = []
        for axis in self.axes:
            leaves.extend([1, axis] + [0] * 63)
        header = [len(self.terms), len(self.axes), len(self.roots), budget, 0, 0, 0, 0]
        return header + leaves + [word for term in self.terms for word in term] + self.roots


def make_formula(rng, index):
    count = rng.randrange(2, 8)
    axes = rng.sample(range(count), count)
    assignments = range(1 << count)
    universe = (1 << len(assignments)) - 1
    terms, tables = [], []

    def add(kind, op, a, b, c, value, table):
        terms.append((kind, op, 1, a, b, c, value, 0))
        tables.append(table)
        return len(terms) - 1

    def binary(op, a, b):
        return add(2, op, a, b, 0, 0, BINARY[op](tables[a], tables[b]))

    for leaf, axis in enumerate(axes):
        add(0, 0, leaf, 0, 0, 0, sum(1 << v for v in assignments if v & (1 << axis)))
    add(1, 0, 0, 0, 0, 0, 0)
    one = add(1, 0, 0, 0, 0, 1, universe)
    for _ in range(rng.randrange(16, 87)):
        a, b, c = (rng.randrange(len(terms)) for _ in range(3))
        op = rng.randrange(6)
        if op < 3:
            root = binary(op, a, b)
        elif op == 3:  # If c then a else b.
            root = add(4, 0, a, b, c, 0, (tables[c] & tables[a]) | ((universe ^ tables[c]) & tables[b]))
        else:
            leaf = rng.randrange(count)
            mask = 1 << axes[leaf]
            existential = op - 4
            table = 0
            for v in assignments:
                low = (tables[a] >> (v & ~mask)) & 1
                high = (tables[a] >> (v | mask)) & 1
                table |= (low | high if existential else low & high) << v
            root = add(7, existential, a, leaf, 0, leaf, table)
    if index % 4 == 0:
        root = binary(OR, root, binary(XOR, root, one))
    elif index % 4 == 1:
        root = binary(XOR, root, root)
    traps = [rng.randrange(len(terms)) for _ in range(index % 3)] if index % 4 >= 2 else []
    failures = universe ^ tables[root]
    for trap in traps:
        failures |= tables[trap]
    return Formula(axes, terms, [*traps, root], failures)


def encode(cases, budget):
    rows = [0, 0]  # No exhaustive cases or source files.
    for case in cases:
        problem = case.words(budget)
        rows.extend((1, len(problem), *problem, 0))  # One variant, empty theorem name.
    words = [len(cases), max(len(case.terms) for case in cases), budget, len(rows), *rows]
    return struct.pack(f"<{len(words)}I", *words)


def check(output, cases, budget, masked):
    expected = {i for i in range(len(cases)) if not masked or i % 5 != 0}
    seen, counts = set(), Counter()
    for line in output.splitlines():
        try:
            index, status, nodes, lowered, nset, *witness = map(int, line.split())
        except ValueError as exc:
            raise ValueError(f"invalid solver row {line!r}") from exc
        if index not in expected or index in seen:
            raise ValueError(f"unexpected or repeated row {index}")
        seen.add(index)
        case = cases[index]
        if lowered != 0 or nodes < 0 or nodes > budget or len(witness) != nset:
            raise ValueError(f"row {index} has invalid metadata: {line!r}")
        if status != 1 and witness:
            raise ValueError(f"row {index} reports a witness without a refutation")
        if status == 0:
            if case.failures:
                raise ValueError(f"row {index} was proved despite a refuting assignment")
        elif status == 1:
            if len(set(witness)) != nset or any(not 0 <= v < len(case.axes) for v in witness):
                raise ValueError(f"row {index} contains invalid witness variables {witness}")
            assignment = sum(1 << v for v in witness)
            if not (case.failures >> assignment) & 1:
                raise ValueError(f"row {index} witness {witness} fails to refute the claim or trigger a trap")
        elif status != 2 or budget == BUDGETS[-1]:
            raise ValueError(f"row {index} returned unexpected status {status}")
        counts[status] += 1
    if missing := expected - seen:
        raise ValueError(f"missing {len(missing)} rows, starting at {min(missing)}")
    return counts


def run(binary, data, bitmap):
    env = {"LC_ALL": "C", "OAK_SOLVER_VARIANT": "0"}
    command = [str(binary)]
    if bitmap is not None:
        env["OAK_SOLVER_CANCEL_FD"] = "3"
        # Install fd 3 in the child regardless of the caller's open descriptors.
        command = ["/bin/sh", "-c", 'exec "$1" 3<"$2"', "bdd-worker", str(binary), str(bitmap)]
    return subprocess.run(command, env=env, input=data, stdout=subprocess.PIPE, check=True).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidates", type=Path, nargs="+")
    args = parser.parse_args()
    binaries = [path.resolve() for path in [args.baseline, *args.candidates]]
    for binary in binaries:
        if not binary.is_file() or not os.access(binary, os.X_OK):
            parser.error(f"not an executable file: {binary}")
    rng = random.Random(SEED)
    cases = [make_formula(rng, i) for i in range(CASE_COUNT)]
    report = []
    with tempfile.TemporaryDirectory() as tmp:
        bitmap = Path(tmp) / "cancel"
        bitmap.write_bytes(bytes(i % 5 == 0 for i in range(CASE_COUNT)))
        for budget in BUDGETS:
            data = encode(cases, budget)
            for masked in (False, True):
                baseline = None
                for binary in binaries:
                    try:
                        output = run(binary, data, bitmap if masked else None)
                        counts = check(output, cases, budget, masked)
                    except (OSError, subprocess.CalledProcessError, ValueError) as exc:
                        parser.exit(1, f"{binary} (budget {budget}, masked {masked}): {exc}\n")
                    if baseline is None:
                        baseline = output
                    elif output != baseline:
                        parser.exit(1, f"{binary} differs from {binaries[0]} (budget {budget}, masked {masked})\n")
                report.append((budget, masked, counts, hashlib.sha256(baseline).hexdigest()))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
