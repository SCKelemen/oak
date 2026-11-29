"""Check network dispatch, UDP deadline and regex handle models, including negative controls."""
from pathlib import Path
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parents[1] / "formal"
JAR = FORMAL.parents[2] / "experiments/verification-poc/tools/tla2tools.jar"


def check(module, model, violation=None):
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        (directory / f"{module}.tla").write_text(model)
        (directory / f"{module}.cfg").write_bytes((FORMAL / f"{module}.cfg").read_bytes())
        result = subprocess.run(
            ["java", "-Xms32m", "-Xmx512m", "-XX:+UseSerialGC", "-cp", str(JAR),
             "tlc2.TLC", "-workers", "1", module],
            cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
    if violation is None:
        print(result.stdout)
        result.check_returncode()
    elif result.returncode == 0 or f"Invariant {violation} is violated" not in result.stdout:
        raise SystemExit(result.stdout + f"\nExpected a counterexample for {violation}")
    else:
        print(f"TLC found the expected {violation} counterexample")


def check_model(module, mutations):
    model = (FORMAL / f"{module}.tla").read_text()
    check(module, model)
    for before, after, invariant in mutations:
        if model.count(before) != 1:
            raise SystemExit(f"Mutation site changed: {before}")
        check(module, model.replace(before, after), invariant)


if __name__ == "__main__":
    check_model("Dispatch", [
        (r'Refuse(i) == /\ caller[i] = "ready"', r'Refuse(i) == /\ caller[i] \in {"ready","waiting"}', "BorrowLifetime"),
        (r'IF owner \in Terminal THEN "closing" ELSE "open"', '"open"', "TerminalOnce"),
    ])
    check_model("RegexHandles", [
        ("[table EXCEPT ![New] = New]", "[table EXCEPT ![Old] = New]", "RegistryIdentity"),
        ("![r] = retained[r]", "![r] = table[requested[r]]", "LookupOutcome"),
    ])
    check_model("UDPDeadlines", [
        ("owner[Dir(i)] = Idle", "TRUE", "Exclusive"),
        (r"UNCHANGED <<deadline, owner>>",
         "UNCHANGED owner /\\ deadline' = [deadline EXCEPT ![\"read\"] = <<i, \"renewed\">>]", "DeadlineIsolation"),
        ("deadline' = deadline", "deadline' = [deadline EXCEPT ![\"read\"] = <<i, \"renewed\">>]", "DeadlineIsolation"),
        (r"UNCHANGED <<owner, deadline>>",
         r"UNCHANGED owner /\ deadline' = [deadline EXCEPT ![Dir(i)] = i]", "DeadlineIsolation"),
    ])
