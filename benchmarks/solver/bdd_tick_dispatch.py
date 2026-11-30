"""Prove the BDD scheduler fast path equivalent to always taking the cancellable path."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from bdd_tick_projection import declaration


def body(source, name):
    return declaration(source, rf"^{name}: [^\n]*\{{\n.*?^\}}")


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return source.replace(old, new)


def abstract_poll(step):
    step = once(step, "mem: [*]u32)", "mem: [*]u32, reported: Bool)")
    return once(step, "cancel_tick()", "reported")


def poll_projection(driver):
    # Expose the counter and whether execution reached the external poll.
    tick = body(driver, "cancel_tick")
    tick = once(tick, "cancel_tick: (): Bool {", """cancel_projection: (enabled: Bool, stopped: Bool, ticks: u32, polled: Bool): PollTrace {
  stream_cancel_ticks: u32 = ticks
  stream_cancelled: Bool = stopped
  called: Bool = false""")
    tick = once(tick, "stream_cancel_enabled", "enabled")
    tick = once(tick, "ignored: Bool = cancel_poll()", "called = true\n      stream_cancelled = polled")
    return once(tick, "\n  stream_cancelled\n}", "\n  PollTrace { stopped: stream_cancelled, ticks: stream_cancel_ticks, called: called }\n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path, help="directory containing bdd.oak and driver.oak")
    parser.add_argument("--baseline", type=Path, help="also check the poll and write order against the original bdd.oak")
    parser.add_argument("--oak", default="oak")
    args = parser.parse_args()
    after = (args.solver / "bdd.oak").read_text()
    shared = body(after, "charge_quantum")
    slow = body(after, "work_tick_polled")
    # Keep the external poll in precisely its old position relative to arena writes.
    charge_body = shared.split("\n", 1)[1].removesuffix("  available\n}")
    expanded = once(slow, "  available: Bool = charge_quantum(state_at, mem)\n", charge_body)
    prior = once(expanded, "work_tick_polled:", "work_tick:")
    before = args.baseline.read_text() if args.baseline else None
    if before and body(before, "work_tick") != prior:
        raise ValueError("the polled worker must preserve the baseline poll and write order")
    old = abstract_poll(once(prior, "work_tick:", "prior_tick:"))
    active = abstract_poll(slow)
    dispatch = declaration(after, r"^work_tick: [^\n]*=\n  [^\n]+")
    dispatch = once(dispatch, "mem: [*]u32)", "mem: [*]u32, stream_cancel_enabled: Bool, stream_cancelled: Bool, reported: Bool)")
    dispatch = once(dispatch, "work_tick_polled(state_at, mem)", "work_tick_polled(state_at, mem, reported)")
    constants = []
    for name in ["STATE_SCHEDULED", "STATE_FUEL", "STATE_PAUSED"]:
        pattern = rf"^{name}: u32 = [0-9]+$"
        value = declaration(after, pattern)
        if before and value != declaration(before, pattern):
            raise ValueError(f"{name} moved")
        constants.append(value)
    poll = poll_projection((args.solver / "driver.oak").read_text())
    oak = "\n\n".join([*constants, "PollTrace: type = struct { stopped: Bool, ticks: u32, called: Bool }",
                       poll, old, shared, active, dispatch, "main: (): i32 = 0"])
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "dispatch.oak"
        extracted = directory / "Dispatch.lean"
        source.write_text(oak + "\n")
        subprocess.run([args.oak, "build", "--lean", extracted, "--lean-namespace", "Dispatch",
                        "-o", directory / "dispatch.c", source], check=True)
        with extracted.open("a") as lean:
            lean.write(PROOF)
        lean_root = Path(__file__).resolve().parents[2] / "spec" / "lean"
        result = subprocess.run(["lean", extracted], cwd=lean_root, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        for theorem in ("disabled_poll", "tick_dispatch"):
            if f"'{theorem}' does not depend on any axioms" not in result.stdout:
                raise RuntimeError(result.stdout + result.stderr)
        print(result.stdout.rstrip())


PROOF = """
open Dispatch

theorem disabled_poll (stopped polled : Bool) (ticks : UInt32) (fuel : Nat) :
    cancel_projection false stopped ticks polled fuel = some ⟨stopped, ticks, false⟩ := by
  rfl

theorem tick_dispatch (at_ : UInt32) (mem : Array UInt32) (enabled stopped reported : Bool)
    (fuel : Nat) (inactive : enabled = false → reported = stopped) :
    prior_tick at_ mem reported fuel = work_tick at_ mem enabled stopped reported fuel := by
  cases enabled <;> cases stopped <;> cases reported
  all_goals first | exact False.elim (Bool.noConfusion (inactive rfl)) | skip
  all_goals
    unfold prior_tick work_tick
    dsimp only [work_tick_polled, charge_quantum]
    generalize (mem.getD (at_ + STATE_SCHEDULED).toNat 0 != (0 : UInt32)) = sched
    generalize decide (mem.getD (at_ + STATE_FUEL).toNat 0 > (0 : UInt32)) = hasFuel
    cases sched <;> cases hasFuel <;> rfl

#print axioms disabled_poll
#print axioms tick_dispatch
"""

if __name__ == "__main__":
    main()
