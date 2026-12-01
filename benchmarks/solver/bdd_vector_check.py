"""Compare production BDD scheduling with scalar workers at every tested pause."""

import argparse
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

from bdd_apply_batch_check import check_transition_accesses
from bdd_apply_return_check import CHECK, declarations
from bdd_scheduled_binary_check import PREAD
from bdd_tick_dispatch import once


HERE = Path(__file__).resolve().parent


def control_source(solver, package):
    for source in solver.iterdir():
        if source.suffix in (".oak", ".oakasm") and source.name != "main.oak":
            shutil.copyfile(source, package / source.name)
    (package / "oak.mod").write_text("module oak.solver.control\noak 0.1.0\n")
    # Count the actual OS reads while keeping the offset, byte address, latch,
    # enabled guard and tick adjacency from the production polling path.
    driver = package / "driver.oak"
    poll = once(PREAD, "    got: c.Int64", "    polls = polls + u32(1)\n    got: c.Int64")
    driver.write_text(once(driver.read_text(), PREAD, poll))
    main = (solver / "hosted/main.oak").read_text()
    main = once(main, "\nmain: (): i32", "\nordinary_main: (): i32")
    setup = """
polls: u32 = 0
setup: (enabled: Bool, latched: Bool, ticks: u32, signal: Bool): () {
  stream_cancel_enabled = enabled
  stream_cancelled = latched
  stream_cancel_ticks = ticks
  stream_cancel_index = signal ? {u32(1)} | {u32(0)}
  polls = u32(0)
}"""
    fixtures = [HERE / name for name in ("BddScalarITE.oak", "BddITEControl.oak", "BddPointwiseControl.oak")]
    (package / "main.oak").write_text("\n\n".join([
        main, setup, declarations(CHECK)["make_functions"], *(p.read_text() for p in fixtures),
        "main: (): i32 = check_ite() == i32(0) ? {check_pointwise()} | {i32(1)}\n",
    ]))


def check_packet_proof(solver, work, oak, lean):
    # The scalar fallback is outside this proof. Extract the actual fast path
    # and its helpers, then make the fallback opaque and failing before the
    # kernel checks the completed branch. The runtime control uses real apply.
    bdd = declarations((solver / "bdd.oak").read_text())
    # The amortized ticks can move past only transitions that leave the
    # deferred scheduler cells alone. Use the same transitive gate as binary apply.
    start = """  while sp > u32(0) && work_tick(l.state_at, mem) {
    extra: u32 = apply_batch_extra(l.state_at, mem)
    left: u32 = extra + u32(1)
    while left > u32(0) && sp > u32(0) {
      left = left - u32(1)"""
    end = "    apply_charge_extra(l.state_at, mem, extra - left)"
    _, batch = bdd["diagram_ite"].split(start)
    inner, _ = batch.split(end)
    check_transition_accesses(bdd, inner)
    driver = declarations((solver / "driver.oak").read_text())
    names = """
Layout Bits STATE_CURSOR STATE_RECORDED STATE_MODE STATE_SP STATE_SCHEDULED STATE_PAUSED
STATE_EXCEEDED STATE_RESULT STATE_FUEL FRAME_WORDS OP_XOR OP_AND OP_OR BDD_TRUE BDD_FALSE NONE
REPLAY_WORDS paused exceeded push_frame terminal_case apply_batch_extra apply_charge_extra pointwise
""".split()
    fallback = "apply: (l: Layout, mem: [*]u32, op: u32, x0: u32, y0: u32): u32 = u32(0)"
    config = """set_mode: (enabled: Bool, latched: Bool, ticks: u32): () {
  stream_cancel_enabled = enabled
  stream_cancelled = latched
  stream_cancel_ticks = ticks
}"""
    source = work / "packet.oak"
    source.write_text("\n\n".join([
        "package main", *(bdd[n] for n in names),
        *(driver[n] for n in ("stream_cancel_enabled", "stream_cancelled", "stream_cancel_ticks")),
        fallback, config, "main: (): i32 = 0\n",
    ]))
    extracted = work / "packet.lean"
    subprocess.run([oak, "build", "--lean", extracted, "--lean-namespace", "Packet",
                    "-o", work / "packet.c", source], check=True)
    code = extracted.read_text()
    stub = re.search(r"^def apply (.+?) := do\n  pure \(\(0 : UInt32\), mem\)$", code, re.MULTILINE)
    if not stub:
        raise ValueError("unexpected residual scalar signature in packet extraction")
    code = once(code, stub[0], "opaque apply " + stub[1] + " := none")
    extracted.write_text(code + "\n" + (HERE / "BddPointwise.lean").read_text())
    result = subprocess.run([lean, extracted], cwd=HERE.parents[1] / "spec/lean", capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    for name in ("scan", "scan_only_folds", "transcript", "completed"):
        match = re.search(rf"'Packet\.Equivalence\.{name}' depends on axioms: \[([^\]]+)\]", result.stdout)
        if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(result.stdout)
    print(result.stdout, end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--oak", default="oak")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        check_packet_proof(args.solver, work, args.oak, args.lean)
        package = work / "control"
        package.mkdir()
        control_source(args.solver, package)
        binary = work / "solver-control"
        subprocess.run([args.oak, "build", "-o", binary, package], check=True)
        bitmap = work / "cancel.bitmap"
        bitmap.write_bytes(b"\x00\x01")
        pid = os.posix_spawn(str(binary), [str(binary)], os.environ, file_actions=[
            (os.POSIX_SPAWN_OPEN, 3, str(bitmap), os.O_RDONLY, 0),
        ])
        if os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]):
            raise RuntimeError("lane, live arena, or cancellation trace differs from scalar execution")
        print("4096 ITE truth tables × 27 schedules, three long operations, and 2207 pointwise cases passed.")


if __name__ == "__main__":
    main()
