"""Check the real fresh-terminal dispatch against the full iterative BDD worker."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from bdd_apply_return_check import CHECK, SHARED, declarations
from bdd_tick_dispatch import once


PREAD = """    cancel_byte: [1]u8
    dst: [*]u8 = span(&cancel_byte)
    got: c.Int64 = c_pread(c.Int(3), c.span_mut_of(dst), c.Int64(i64(stream_cancel_index)))
    stream_cancelled = got == c.Int64(1) && dst[u32(0)] != u8(0)"""

SETUP = """
setup: (enabled: Bool, latched: Bool, ticks: u32, signal: Bool): () {
  stream_cancel_enabled = enabled
  stream_cancelled = latched
  stream_cancel_ticks = ticks
  reported = signal
  polls = u32(0)
}"""


def worker(directory, external=False):
    bdd = declarations((directory / "bdd.oak").read_text())
    cnf = declarations((directory / "cnf.oak").read_text())
    driver = declarations((directory / "driver.oak").read_text())
    # The fresh-terminal shortcut is used by the binary arm of the real scheduler.
    once(bdd["scheduled_op"], "scheduled_binary(l, mem, kind, a, b)", "")
    # Preserve the FD poll guard and the real tick cadence. The operating system
    # supplies an arbitrary result (one byte read and nonzero) at each reached poll.
    poll = once(driver["cancel_poll"], PREAD, "    polls = polls + u32(1)\n    stream_cancelled = reported")
    parts = ["package main", cnf["CNF_INITIAL_SLOTS"]]
    parts.extend(bdd[n] for n in SHARED + ["cache_slot", "charge_quantum", "work_tick_polled", "apply_batch_extra", "apply_charge_extra",
                                        "start_high_child", "scheduled_binary", "bdd_apply"])
    parts.extend(driver[n] for n in ["stream_cancel_enabled", "stream_cancelled", "stream_cancel_ticks", "cancel_tick"])
    setup = SETUP
    if external:
        parts.extend([driver["c_pread"], driver["stream_cancel_index"]])
        # Count actual read attempts without changing the guard, FD, offset,
        # byte storage, call, or latch condition exercised by the executable.
        poll = once(driver["cancel_poll"], "    got: c.Int64", "    polls = polls + u32(1)\n    got: c.Int64")
        setup = once(setup, "  reported = signal", "  stream_cancel_index = signal ? {u32(1)} | {u32(0)}")
    return "\n\n".join([*parts, "reported: Bool = false", "polls: u32 = 0", poll, setup])


def factor_iteration(lean):
    """Name dormant branches to keep kernel conversion bounded. The emitted
    equality checks the complete unchanged production iteration by rfl."""
    _, separator, tail = lean.partition("def bdd_apply.loop2 ")
    if not separator:
        raise ValueError("the extracted worker has no batch loop")
    loop = tail.split("\ndef bdd_apply.loop1 ", 1)[0]
    signature, body = loop.split("  | fuel + 1 => ", 1)
    args, result = signature.split(" : Nat → ", 1)
    result = result.splitlines()[0]
    definitions = []
    alternatives = [
        ("nonterminal", r"\(do\s+let cx : UInt32"),
        ("resumed", r"\(do\s+let \(mem, result, sp\) ← \(if \(phase == \(1 : UInt32\)\)"),
    ]
    for name, prefix in alternatives:
        locations = list(re.finditer(prefix, body))
        if len(locations) != 1:
            raise ValueError(f"expected one {name} alternative in the checked iteration")
        start = locations[0].start()
        depth = 0
        for end in range(start, len(body)):
            depth += (body[end] == "(") - (body[end] == ")")
            if depth == 0:
                break
        else:
            raise ValueError(f"unclosed {name} alternative")
        params = "(l : Layout) (mem : Array UInt32) (op x y phase result sp f : UInt32) (fuel : Nat)"
        definitions.append(f"private def {name} {params} : Option (Array UInt32 × UInt32 × UInt32) := "
                           + body[start + 1:end])
        body = body[:start] + f"({name} l mem op x y phase result sp f fuel)" + body[end + 1:]
    values = "l mem op result sp left"
    definitions.append(f"private def iteration {args} (fuel : Nat) : {result} := {body.rstrip()}")
    definitions.append(f"theorem actual_iteration {args} (fuel : Nat) :\n"
                       f"  bdd_apply.loop2 {values} (fuel+1) = iteration {values} fuel := rfl")
    return "namespace Terminal\n" + "\n\n".join(definitions) + "\nend Terminal\n"


CONTROL = """
same_arena: (a: []u32, b: []u32): Bool {
  ok: Bool = len(a) == len(b)
  i: u32 = 0
  while i < len(a) && ok {
    ok = a[i] == b[i]
    i = i + u32(1)
  }
  ok
}

one: (l: Layout, op: u32, u: u32, v: u32, mode: u32): Bool {
  old: [4096]u32
  new: [4096]u32
  solver_init(l, span(&old))
  solver_init(l, span(&new))
  fs: [16]u32 = make_functions(l, span(&old))
  gs: [16]u32 = make_functions(l, span(&new))
  old[l.state_at + STATE_SCHEDULED] = u32(1)
  new[l.state_at + STATE_SCHEDULED] = u32(1)
  old[l.state_at + STATE_RESULT] = u32(79)
  new[l.state_at + STATE_RESULT] = u32(79)
  mode == u32(5) ? {
    old[l.state_at + STATE_EXCEEDED] = u32(1)
    new[l.state_at + STATE_EXCEEDED] = u32(1)
  }
  // With a pending frame these are the real operands, even when the new
  // request itself folds immediately.
  mode == u32(6) ? {
    push_frame(l, span(&old), u32(0), op, fs[u], fs[v])
    push_frame(l, span(&new), u32(0), op, gs[u], gs[v])
    old[l.state_at + STATE_SP] = u32(1)
    new[l.state_at + STATE_SP] = u32(1)
  }
  expected: u32 = op == OP_AND ? { u & v } | { op == OP_OR ? { u | v } | { u ^ v } }
  ok: Bool = true
  done: Bool = false
  i: u32 = 0
  while !done && ok && i < u32(50) {
    fuel: u32 = mode == u32(0) ? { i % u32(3) } | {mode == u32(1) ? {u32(2048)} | {u32(1)}}
    enabled: Bool = mode >= u32(2)
    latched: Bool = mode == u32(3) && i == u32(0)
    signal: Bool = mode == u32(4)
    ticks: u32 = mode == u32(4) ? {u32(4095)} | {u32(4094)}
    old[l.state_at + STATE_FUEL] = fuel
    new[l.state_at + STATE_FUEL] = fuel
    old[l.state_at + STATE_PAUSED] = u32(0)
    new[l.state_at + STATE_PAUSED] = u32(0)
    x: u32 = mode == u32(6) ? {BDD_TRUE} | {fs[u]}
    y: u32 = mode == u32(6) ? {BDD_TRUE} | {fs[v]}
    setup(enabled, latched, ticks, signal)
    a: u32 = bdd_apply(l, span(&old), op, x, y)
    after: Bool = stream_cancelled
    after_ticks: u32 = stream_cancel_ticks
    after_polls: u32 = polls
    setup(enabled, latched, ticks, signal)
    b: u32 = scheduled_binary(l, span(&new), op, x, y)
    ok = a == b && after == stream_cancelled && after_ticks == stream_cancel_ticks &&
      after_polls == polls && same_arena(view(&old), view(&new))
    (i == u32(0) && mode == u32(3)) ? { ok = ok && stream_cancelled && polls == u32(0) }
    (i == u32(0) && mode == u32(4)) ? { ok = ok && stream_cancelled && polls == u32(1) }
    done = old[l.state_at + STATE_SP] == u32(0)
    (done && !stream_cancelled && mode != u32(5)) ? { ok = ok && a == fs[expected] }
    i = i + u32(1)
  }
  ok && done
}

main: (): i32 {
  l: Layout = layout_for(u32(16), u32(0))
  ok: Bool = true
  i: u32 = 0
  while ok && i < u32(768) {
    mode: u32 = 0
    while ok && mode < u32(7) {
      ok = one(l, i >> u32(8), (i >> u32(4)) & u32(15), i & u32(15), mode)
      mode = mode + u32(1)
    }
    i = i + u32(1)
  }
  ok ? { 0 } | { 1 }
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solver", type=Path, help="directory containing the production Oak solver")
    parser.add_argument("--oak", default="oak")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--native", action="store_true", help="also run Oak ARM64 bdd_apply and mk")
    args = parser.parse_args()
    base = worker(args.solver)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        model = path / "worker.oak"
        source = path / "runtime.oak"
        model.write_text(base + "\nmain: (): i32 = 0\n")
        source.write_text("\n\n".join([worker(args.solver, external=True), declarations(CHECK)["make_functions"], CONTROL]))
        bitmap = path / "bitmap"
        bitmap.write_bytes(bytes((0, 1)))
        out = path / "worker.lean"
        subprocess.run([args.oak, "build", "--lean", out, "--lean-namespace", "Terminal",
                        "-o", path / "worker.c", model], check=True)
        proof = Path(__file__).with_name("BddScheduledTerminal.lean").read_text()
        extracted = out.read_text()
        out.write_text(extracted + "\n" + factor_iteration(extracted) + "\n" + proof)
        lean_root = Path(__file__).resolve().parents[2] / "spec/lean"
        result = subprocess.run([args.lean, out], cwd=lean_root, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        for theorem in ("fallback", "scheduled_eq"):
            pattern = rf"'Terminal\.Equivalence\.{theorem}' depends on axioms: \[([^\]]+)\]"
            match = re.search(pattern, result.stdout)
            trusted = {"propext", "Classical.choice", "Quot.sound"}
            if not match or set(re.split(r",\s*", match[1].strip())) - trusted:
                raise RuntimeError(f"unrecognized axiom audit for {theorem}\n{result.stdout}")
        print(result.stdout.strip())
        for native in ([False, True] if args.native else [False]):
            command = [args.oak, "build"]
            env = dict(os.environ)
            if native:
                command.append("--native")
                env["OAK_NATIVE_ONLY"] = "bdd_apply,mk"
            binary = path / ("native" if native else "hosted")
            subprocess.run([*command, "-o", binary, source], env=env, check=True)
            # Install the real cancellation bitmap on the solver ABI's descriptor 3.
            pid = os.posix_spawn(str(binary), [str(binary)], env, file_actions=[
                (os.POSIX_SPAWN_OPEN, 3, str(bitmap), os.O_RDONLY, 0)
            ])
            _, status = os.waitpid(pid, 0)
            if os.waitstatus_to_exitcode(status):
                raise RuntimeError(f"{binary.name}: terminal differential exited with status {status}")
            print(f"{binary.name}: 768 operation/truth-table pairs × 7 schedules agree at every boundary.")


if __name__ == "__main__":
    main()
