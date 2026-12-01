"""Time compiled Oak subtype decisions and first countermodels on all three-atom DNFs."""

import argparse
import random
import resource
import statistics
import subprocess
import tempfile
from pathlib import Path


DRIVER = """lattice_write: (fd: c.Int, p: c.Ptr, size: c.Size): c.Int64 = c.extern("write")
main: (): i32 {
  row: [256]u8
  left: u32 = 0
  while left < u32(256) {
    right: u32 = 0
    while right < u32(256) {
      d1: u8 = u8_trunc_u32(left)
      d2: u8 = u8_trunc_u32(right)
      accepted: u8 = dnf_decide(d1, d2) ? { u8(8) } | { u8(0) }
      model: u8 = dnf_countermodel(d1, d2)
      model >= u8(8) ? { return i32(2) }
      row[right] = accepted | model
      right = right + u32(1)
    }
    bytes: []u8 = view(&row)
    lattice_write(c.Int(1), c.span_of(bytes)) != c.Int64(256) ? { return i32(1) }
    left = left + u32(1)
  }
  i32(0)
}"""


def expected_rows():
    # The least valuation that satisfies only the left DNF is the first
    # failing clause: any satisfied left clause is a subset of that valuation.
    truth = [[any(dnf & (1 << clause) and clause & value == clause
                  for clause in range(8)) for value in range(8)] for dnf in range(256)]
    return bytes(next((v for v in range(8) if left[v] and not right[v]), 8)
                 for left in truth for right in truth)


def build(oak, source, directory, name, native, *, driver=DRIVER, stdout=None):
    package = directory / name
    package.mkdir()
    body = source.read_text()
    entry = "main: (): i32 = 0"
    if body.count(entry) != 1:
        raise ValueError(f"expected the lattice law file's main in {source}")
    (package / "main.oak").write_text(body.replace(entry, driver))
    (package / "oak.mod").write_text("module oak.latticetest\noak 0.1.0\n")
    binary = directory / (name + "-program")
    command = [oak, "build", *(["--native"] if native else []), "-o", binary, package]
    subprocess.run(command, check=True, stdout=stdout)
    return binary


def run(binary, expected):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    result = subprocess.run([binary], check=True, capture_output=True)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if result.stdout != expected:
        raise ValueError(f"{binary} disagrees with the valuation oracle")
    return (after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--oak", default="oak")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--pairs", type=int, default=32)
    parser.add_argument("--seed", type=int, default=201911)
    args = parser.parse_args()
    if args.pairs < 2 or args.pairs % 2:
        parser.error("--pairs must be a positive even count")
    expected = expected_rows()
    with tempfile.TemporaryDirectory() as work:
        binaries = [build(args.oak, source, Path(work), name, args.native)
                    for name, source in [("baseline", args.baseline), ("candidate", args.candidate)]]
        for binary in binaries:
            run(binary, expected)
        orders = [0, 1] * (args.pairs // 2)
        random.Random(args.seed).shuffle(orders)
        changes = []
        for first in orders:
            cpu = {i: run(binaries[i], expected) for i in (first, 1 - first)}
            changes.append(100 * (cpu[1] / cpu[0] - 1))
        print(f"{args.pairs} pairs, median paired CPU change {statistics.median(changes):+.2f}%")


if __name__ == "__main__":
    main()
