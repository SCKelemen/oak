"""Check dispatch safety and liveness, then confirm two broken handoffs fail."""
from pathlib import Path
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parents[1] / "formal"
JAR = FORMAL.parents[2] / "experiments/verification-poc/tools/tla2tools.jar"


def check(model, violation=None):
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        (directory / "Dispatch.tla").write_text(model)
        (directory / "Dispatch.cfg").write_bytes((FORMAL / "Dispatch.cfg").read_bytes())
        result = subprocess.run(
            ["java", "-Xms32m", "-Xmx512m", "-XX:+UseSerialGC", "-cp", str(JAR),
             "tlc2.TLC", "-workers", "1", "Dispatch"],
            cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
    if violation is None:
        print(result.stdout)
        result.check_returncode()
    elif result.returncode == 0 or f"Invariant {violation} is violated" not in result.stdout:
        raise SystemExit(result.stdout + f"\nExpected a counterexample for {violation}")
    else:
        print(f"TLC found the expected {violation} counterexample")


if __name__ == "__main__":
    model = (FORMAL / "Dispatch.tla").read_text()
    check(model)
    for before, after, invariant in [
        (r'Refuse(i) == /\ caller[i] = "ready"', r'Refuse(i) == /\ caller[i] \in {"ready","waiting"}', "BorrowLifetime"),
        (r'IF owner \in Terminal THEN "closing" ELSE "open"', '"open"', "TerminalOnce"),
    ]:
        if model.count(before) != 1:
            raise SystemExit(f"Mutation site changed: {before}")
        check(model.replace(before, after), invariant)
