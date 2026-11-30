"""Check phase-zero binary folds, cofactor values, and ordered checked-span reads."""

import argparse
import re
from pathlib import Path
import subprocess
import tempfile
import textwrap

from bdd_apply_return_check import declarations


# Independent reference for the two Shannon cofactors at the lower variable.
REFERENCE = """  v: u32 = vy < vx ? { vy } | { vx }
  xl: u32 = vx == v ? { mem[l.low_at + nx] ^ px } | { cx }
  xh: u32 = vx == v ? { mem[l.high_at + nx] ^ px } | { cx }
  yl: u32 = vy == v ? { mem[l.low_at + ny] ^ py } | { cy }
  yh: u32 = vy == v ? { mem[l.high_at + ny] ^ py } | { cy }"""


def part(body, start, end):
    if body.count(start) != 1 or body.count(end) != 1:
        raise ValueError(f"expected a unique region from {start!r} to {end!r}")
    return textwrap.dedent(body[body.index(start):body.index(end)]).strip()


# This test-only observer records at most two variable words and four child
# words in its seven-word local log. The Lean theorem checks the complete
# sequence against an unbounded List, including both pairs on the tie path.
OBSERVER = """observe: (mem: []u32, trace: [*]u32, address: u32): u32 {
  n: u32 = trace[0]
  trace[n + u32(1)] = address
  trace[0] = n + u32(1)
  mem[address]
}"""


def instrument(body):
    # The checked source is identical up to the arena reads. Reject other
    # uses of mem (including nested subscripts and exposing the span).
    body = re.sub(r"//[^\n]*", "", body)
    loads = re.compile(r"\bmem\s*\[\s*(l\.\w+\s*\+\s*(?:nx|ny))\s*\]")
    residue = loads.sub("", body)
    if re.search(r"\bmem\b", residue):
        raise ValueError("unhandled arena access in cofactor projection")
    return loads.sub(lambda m: f"observe(mem, trace, {m[1]})", body)


def project(source, baseline):
    decls = declarations(source)
    apply = decls["bdd_apply"]
    fold = part(apply, "        t: u32 =", "        t != NONE")
    prefix = part(apply, "            nx: u32 =", "            v: u32 =")
    selection = part(apply, "            v: u32 =", "            mem[f + u32(1)] = cx")
    if baseline:
        old = declarations(baseline)["bdd_apply"]
        if part(old, "        t: u32 =", "        t != NONE") != "t: u32 = terminal_case(op, x, y)":
            raise ValueError("unexpected baseline fold")
        if (part(old, "            nx: u32 =", "            v: u32 =") != prefix
                or part(old, "            v: u32 =", "            mem[f + u32(1)] = cx") != textwrap.dedent(REFERENCE)):
            raise ValueError("unexpected baseline cofactor selection")
    funcs = [decls[name] for name in ("Layout", "OP_AND", "OP_OR", "BDD_FALSE", "BDD_TRUE", "NONE", "terminal_case")]
    funcs.append("fold: (op: u32, x: u32, y: u32): u32 {\n" + fold + "\n  t\n}")
    funcs.append("Edges: type = struct { v: u32, xl: u32, xh: u32, yl: u32, yh: u32 }")
    funcs.append(OBSERVER)
    for name, body in [("prior", REFERENCE), ("current", selection)]:
        region = prefix + "\n" + body
        result = "\n  Edges { v: v, xl: xl, xh: xh, yl: yl, yh: yh }\n}"
        funcs.append(name + ": (l: Layout, mem: [*]u32, cx: u32, cy: u32): Edges {\n" + region + result)
        funcs.append(name + "_reads: (l: Layout, mem: []u32, trace: [*]u32, cx: u32, cy: u32): Edges {\n"
                     + instrument(region) + result)
    return "\n\n".join([*funcs, "main: (): i32 = 0"]) + "\n"



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bdd", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--oak", default="oak")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        source = path / "phase.oak"
        lean = path / "PhaseZero.lean"
        source.write_text(project(args.bdd.read_text(), args.baseline.read_text() if args.baseline else None))
        subprocess.run([args.oak, "build", "--lean", lean, "--lean-namespace", "PhaseZero",
                        "-o", path / "phase.c", source], check=True)
        proof = Path(__file__).with_name("BddApplyCofactors.lean").read_text()
        lean.write_text("import Lean\n" + lean.read_text() + "\n" + proof)
        cwd = Path(__file__).resolve().parents[2] / "spec/lean"
        subprocess.run(["lean", lean], cwd=cwd, check=True)


if __name__ == "__main__":
    main()
