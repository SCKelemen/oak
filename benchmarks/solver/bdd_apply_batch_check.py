"""Check batch accounting against the production BDD scheduling and cancellation steps."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from bdd_apply_return_check import declarations
from bdd_scheduled_binary_check import PREAD
from bdd_tick_dispatch import once


def projection(directory):
    bdd = declarations((directory / "bdd.oak").read_text())
    driver = declarations((directory / "driver.oak").read_text())
    # Represent the three distinct scheduler cells as independent globals.
    # BDD nodes, frames and caches occupy disjoint regions in the solver layout.
    fields = {"STATE_SCHEDULED": "scheduled", "STATE_FUEL": "available_fuel", "STATE_PAUSED": "paused_flag"}
    offsets = [int(bdd[field].split(" = ")[1]) for field in (*fields, "STATE_COUNT", "STATE_EXCEEDED")]
    if len(set(offsets)) != len(offsets) or not all(0 <= off < 16 for off in offsets):
        raise ValueError("expected distinct cells inside the 16-word scheduler state")
    parts = ["package main", *(name + ": u32 = 0" for name in fields.values())]
    parts.extend(driver[n] for n in ("stream_cancel_enabled", "stream_cancelled", "stream_cancel_ticks"))
    parts.extend(["signal: Bool = false", "polls: u32 = 0",
                  once(driver["cancel_poll"], PREAD, "    polls = polls + u32(1)\n    stream_cancelled = signal"),
                  driver["cancel_tick"]])
    for name in ("charge_quantum", "work_tick_polled", "work_tick", "apply_batch_extra", "apply_charge_extra"):
        body = bdd[name]
        for field, cell in fields.items():
            body = body.replace("mem[state_at + " + field + "]", cell)
        body = body.replace("state_at: u32, mem: [*]u32", "").replace("state_at, mem", "").replace("(, ", "(")
        if re.search(r"\b(mem|state_at)\b", body):
            raise ValueError(f"{name} accesses another arena cell")
        parts.append(body)
    # Force extraction to thread arbitrary config values into the real helpers.
    parts.append("""setup: (s: u32, enabled: Bool, bit: Bool): () {
  scheduled = s
  stream_cancel_enabled = enabled
  signal = bit
}""")
    parts.append("main: (): i32 = 0")
    return "\n\n".join(parts) + "\n"


def scalar_high_child(source):
    """Recover the independent parent updates and the original scalar child push."""
    grouped = """            sp >= l.stack_cap ? {
              mem[f + u32(7)] = result
              mem[f + u32(3)] = u32(2)
              mem[l.state_at + STATE_EXCEEDED] = u32(1)
            } | {
              start_high_child(mem, f, op, result)"""
    scalar = """            mem[f + u32(7)] = result
            mem[f + u32(3)] = u32(2)
            sp >= l.stack_cap ? {
              mem[l.state_at + STATE_EXCEEDED] = u32(1)
            } | {
              push_frame(l, mem, sp, op, mem[f + u32(5)], mem[f + u32(6)])"""
    return once(source, grouped, scalar)


def scalar_worker(bdd):
    """Recover scalar scheduling and the individual high-child frame stores."""
    source = bdd["bdd_apply"]
    begin = """    extra: u32 = apply_batch_extra(l.state_at, mem)
    left: u32 = extra + u32(1)
    while left > u32(0) && sp > u32(0) {
      left = left - u32(1)
"""
    end = """    }
    // work_tick charged the first transition. An early return can leave
    // part of the window unused.
    apply_charge_extra(l.state_at, mem, extra - left)"""
    head, tail = source.split(begin)
    inner, tail = tail.split(end)
    if not head.endswith("  while sp > u32(0) && work_tick(l.state_at, mem) {\n"):
        raise ValueError("the first transition must pass the scalar tick")
    check_transition_accesses(bdd, inner)
    return head + "\n".join(line[2:] for line in scalar_high_child(inner).splitlines()) + tail


def check_transition_accesses(bdd, inner):
    # Check transitive calls from the inner body for scheduler/global accesses.
    # Arena separation itself follows from the node/cache/frame layout.
    pending = [inner]
    seen = set()
    while pending:
        body = re.sub(r"//[^\n]*", "", pending.pop())
        if re.search(r"\b(STATE_SCHEDULED|STATE_FUEL|STATE_PAUSED|stream_cancel\w*|work_tick\w*|cancel_\w*)\b", body):
            raise ValueError("a transition observes the deferred scheduler state")
        # Count and exhaustion are the two state cells used by frame processing.
        # Reject numeric offsets and computed state addresses as well as aliases.
        accesses = re.sub(r"mem\[l\.state_at \+ STATE_(COUNT|EXCEEDED)\]", "", body)
        if re.search(r"\bstate_at\b", accesses):
            raise ValueError("unexamined scheduler arena access inside a transition")
        for name in re.findall(r"\b(\w+)\(", body):
            if name in ("u32", "subslice"):
                continue
            if name not in bdd:
                raise ValueError(f"unexamined transition call: {name}")
            if name not in seen:
                pending.append(bdd[name])
                seen.add(name)


def runtime_check(path, solver, scalar, oak, native):
    from bdd_scheduled_binary_check import CONTROL, worker
    from bdd_apply_return_check import CHECK

    model = worker(solver, external=True)
    scalar = once(scalar, "bdd_apply:", "scalar_apply:")
    control = Path(__file__).with_name("BddApplyBatchControl.oak").read_text()
    source = path / "runtime.oak"
    source.write_text("\n\n".join((model, scalar, declarations(CHECK)["make_functions"],
                                   declarations(CONTROL)["same_arena"], control)))
    bitmap = path / "bitmap"
    bitmap.write_bytes(bytes((0, 1)))
    for mode in (["hosted", "native"] if native else ["hosted"]):
        binary = path / mode
        command = [oak, "build"]
        env = dict(os.environ)
        if mode == "native":
            command.append("--native")
            env["OAK_NATIVE_ONLY"] = "bdd_apply,mk"
        result = subprocess.run([*command, "-o", binary, source], env=env, text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        if mode == "native":
            for name in ("bdd_apply", "mk"):
                if not re.search(rf"asm unit {name}: (?:not verified|proven equal)", result.stderr + result.stdout):
                    raise RuntimeError(f"missing native emission receipt for {name}")
        pid = os.posix_spawn(str(binary), [str(binary)], env, file_actions=[
            (os.POSIX_SPAWN_OPEN, 3, str(bitmap), os.O_RDONLY, 0)
        ])
        _, status = os.waitpid(pid, 0)
        if os.waitstatus_to_exitcode(status):
            raise RuntimeError(f"{mode}: arena, poll trace or truth-table mismatch")
        print(f"{mode}: 768 operation/truth-table pairs × 27 schedules, the full-stack high descent, and three "
              "long operations agree at every boundary.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path)
    parser.add_argument("--baseline", type=Path, help="also check the reconstructed scalar worker against this bdd.oak")
    parser.add_argument("--oak", default="oak")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--native", action="store_true", help="also run Oak ARM64 bdd_apply and mk")
    args = parser.parse_args()
    bdd = declarations((args.solver / "bdd.oak").read_text())
    scalar = scalar_worker(bdd)
    if args.baseline and scalar != declarations(args.baseline.read_text())["bdd_apply"]:
        raise ValueError("the inner transition or frame boundary differs from the baseline")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        source = path / "scheduler.oak"
        source.write_text(projection(args.solver))
        extracted = path / "scheduler.lean"
        subprocess.run([args.oak, "build", "--lean", extracted, "--lean-namespace", "Batch",
                        "-o", path / "scheduler.c", source], check=True)
        with extracted.open("a") as out:
            out.write(Path(__file__).with_name("BddApplyBatch.lean").read_text())
        result = subprocess.run([args.lean, extracted], cwd=Path(__file__).resolve().parents[2] / "spec/lean",
                                capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        for name in ("successful_tick", "batch_prefix", "loop_accounting"):
            match = re.search(rf"'Batch\.Equivalence\.{name}' depends on axioms: \[([^\]]+)\]", result.stdout)
            if not match or set(re.split(r",\s*", match[1])) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError(result.stdout)
        print(result.stdout.strip())
        runtime_check(path, args.solver, scalar, args.oak, args.native)


if __name__ == "__main__":
    main()
