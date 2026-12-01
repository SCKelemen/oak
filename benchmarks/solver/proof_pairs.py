"""Time source-to-verdict requests for selected laws and optionally their complete module."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
import resource
import statistics
import subprocess
import tempfile
import time


def select_law(source, law):
    lines = []
    matches = 0
    for line in source.splitlines(keepends=True):
        decl = re.match(r"^(\w+)\s*:\s*theorem\b", line)
        if decl:
            if not re.search(r"\{.*\}\s*(?://.*)?$", line):
                raise ValueError(f"{decl[1]} spans multiple lines")
            if decl[1] != law:
                continue
            matches += 1
        lines.append(line)
    if matches != 1:
        raise ValueError(f"expected one declaration of {law}, found {matches}")
    return "".join(lines).encode()


def reference(oak, source, names, env):
    command = [oak, "prove", "--solver", "self", "--cross", "go", source]
    output = subprocess.check_output(command, env=env)
    rows = output.splitlines(keepends=True)
    verdict = [row for row in rows if row.startswith(b"decided ")]
    count = len(names)
    summary = f"oak prove: {count} decided\n".encode()
    agreement = f"oak prove: the Go ladder agrees on {count} of {count} rows\n".encode()
    expected = [[b"decided", name.encode()] for name in names]
    actual = [row.split(b":", 1)[0].split() for row in verdict]
    if not count or actual != expected or summary not in rows or agreement not in rows:
        raise ValueError(f"unconfirmed verdicts for {source.name}: {output!r}")
    return b"".join(verdict) + summary


def run(binary, request, env):
    source, expected = request
    settings = dict(env, OAK_SOLVER_MODE="prove", OAK_PROVE_FILE=str(source), OAK_PROVE_CASES="65536")
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    actual = subprocess.check_output([binary], env=settings)
    wall = (time.monotonic_ns() - start) // 1000
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if actual != expected:
        raise ValueError(f"{binary} disagreed with the reference for {source.name}: {actual!r}")
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    return [round(cpu * 1_000_000), wall]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--oak", default="oak", help="Oak compiler used for the Go cross-check")
    parser.add_argument("--source", type=Path,
                        default=Path(__file__).resolve().parents[2] / "spec/oak/lattice.oak")
    parser.add_argument("--law", action="append", dest="laws",
                        help="single-line theorem to time, repeat for more than one")
    parser.add_argument("--full-source", action="store_true",
                        help="also time one request containing all laws from the source file")
    parser.add_argument("--pairs", type=int, default=24)
    parser.add_argument("--seed", type=int, default=381743)
    args = parser.parse_args()
    if args.pairs < 2 or args.pairs % 2:
        parser.error("--pairs must be a positive even count")
    laws = args.laws or ["is_subtype_complete", "is_subtype_sound"]
    if len(set(laws)) != len(laws) or any(not re.fullmatch(r"[A-Za-z_]\w*", law) for law in laws):
        parser.error("supply each theorem name once as an Oak identifier")
    binaries = [args.baseline.resolve(), args.candidate.resolve()]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("OAK_SOLVER_", "OAK_PROVE_"))}
    rng = random.Random(args.seed)
    orders = {}
    requests = {}
    result = {}
    source_bytes = args.source.read_bytes()
    module = source_bytes.decode()
    workloads = {law: (select_law(module, law), [law]) for law in laws}
    if args.full_source:
        names = re.findall(r"^(\w+)\s*:\s*theorem\b", module, re.MULTILINE)
        workloads["full-source"] = (source_bytes, names)
        laws.append("full-source")
    with tempfile.TemporaryDirectory() as tmp:
        for law, (selected, names) in workloads.items():
            path = Path(tmp) / (law + ".oak")
            path.write_bytes(selected)
            requests[law] = (path, reference(args.oak, path, names, env))
            orders[law] = [0, 1] * (args.pairs // 2)
            rng.shuffle(orders[law])
            result[law] = {"source_sha256": hashlib.sha256(selected).hexdigest(),
                           "verdict": requests[law][1].decode().splitlines(), "samples": []}
            for binary in binaries:
                run(binary, requests[law], env)
        for i in range(args.pairs):
            rng.shuffle(laws)
            for law in laws:
                first = orders[law][i]
                pair = {j: run(binaries[j], requests[law], env) for j in (first, 1 - first)}
                result[law]["samples"].append([first, *pair[0], *pair[1]])
    for entry in result.values():
        for col, metric in [(1, "cpu"), (2, "wall")]:
            changes = [100 * (row[col + 2] / row[col] - 1) for row in entry["samples"]]
            entry[f"median_paired_{metric}_percent"] = round(statistics.median(changes), 2)
    report = {
        "seed": args.seed,
        "binary_sha256": [hashlib.sha256(binary.read_bytes()).hexdigest() for binary in binaries],
        "columns": ["candidate_first", "baseline_cpu_us", "baseline_wall_us",
                    "candidate_cpu_us", "candidate_wall_us"],
        "laws": result,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
