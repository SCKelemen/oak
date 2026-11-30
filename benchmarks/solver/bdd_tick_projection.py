"""Check the scheduling step's arena transformation before and after scalarization."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def declaration(source, pattern):
    matches = re.findall(pattern, source, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(f"expected a single Oak declaration matching {pattern}")
    return matches[0]


def step(source):
    return declaration(source, r"^work_tick: [^\n]*\{\n.*?^\}")


def parameterize(body, name):
    # Compare both memory transformers for the same arbitrary external poll.
    if body.count("cancel_tick()") != 1:
        raise ValueError("the scheduling step must poll once")
    return (body.replace("work_tick:", name + ":", 1)
            .replace("mem: [*]u32)", "mem: [*]u32, polled: Bool)", 1)
            .replace("cancel_tick()", "polled"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--oak", default="oak")
    args = parser.parse_args()
    before, after = args.before.read_text(), args.after.read_text()
    old, new = step(before), step(after)
    caller = "work_tick(l, mem)"
    if before.count(caller) != 3:
        raise ValueError("the baseline must have the three BDD loop callers")
    expected = before.replace(old, old.replace("l: Layout", "state_at: u32")
                                      .replace("l.state_at", "state_at"))
    if expected.replace(caller, "work_tick(l.state_at, mem)") != after:
        raise ValueError("the input files differ beyond the state-offset projection")

    decls = [declaration(after, r"^Layout: type = struct \{\n.*?^\}")]
    for name in ["STATE_SCHEDULED", "STATE_FUEL", "STATE_PAUSED"]:
        decls.append(declaration(after, rf"^{name}: u32 = [0-9]+$"))
    decls.extend([parameterize(old, "tick_before"), parameterize(new, "tick_after"),
                  "main: (): i32 = 0"])
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = directory / "tick.oak"
        extracted = directory / "Tick.lean"
        source.write_text("\n\n".join(decls) + "\n")
        subprocess.run([args.oak, "build", "--lean", extracted, "--lean-namespace",
                        "Tick", "-o", directory / "tick.c", source], check=True)
        with extracted.open("a") as lean:
            lean.write("""
theorem tick_state_projection (l : Tick.Layout) (mem : Array UInt32)
    (polled : Bool) (fuel : Nat) :
    Tick.tick_before l mem polled fuel = Tick.tick_after l.state_at mem polled fuel := rfl
#print axioms tick_state_projection
""")
        lean_root = Path(__file__).resolve().parents[2] / "spec" / "lean"
        result = subprocess.run(["lean", extracted], cwd=lean_root, text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        if "'tick_state_projection' does not depend on any axioms" not in result.stdout:
            raise RuntimeError(result.stdout + result.stderr)
        print(result.stdout.rstrip())


if __name__ == "__main__":
    main()
