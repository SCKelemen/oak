#!/usr/bin/env python3
"""Run a compiler CI shard only after checking the complete partition of the
package's tests, examples and fuzz targets."""
import json
import os
import re
import subprocess
import sys

COMPILER_PACKAGE = "github.com/SCKelemen/oak/compiler"


def ledger_lane(shard):
    """Return the per-test ledger lane for a compiler shard.

    Every compiler shard writes a ledger (roadmap G1 items 4-5;
    docs/notes/v1-roadmap-2026-12/release.md section 2.3), and the lane
    names the shard so the merge job can tell the shard results apart.
    """
    return "ci-" + shard

# Keep the race detector. The compiler-rest shards retain their complete
# name sets. CI run 48410149788 (job 148683192868) showed a-m hit Go's
# 90m deadline while still executing tests at 91m40s, so it was not a
# hang; its deadline became 150m. To keep CI under its deadline, split
# a-m after B: a-b owns TestA-B plus the examples and fuzz seed corpora
# with 150m, and c-m owns the remaining C-M names with 120m. Sibling n-z
# took 83m, so its deadline is 120m. The former stdlib-rest took 77
# minutes of root-test time on CI run 37770732969. Splitting after F
# gives measured loads of 39.92 / 37.24 minutes. Both halves retain its
# 90-minute timeout; stdlib T stays in the text shard.
# Split e2e A-R after J, preserving its complete name set and 90-minute timeout.
# Split a-b after M by measured CI timing: a-am owns TestAA-TestAM with
# 120m, and a-nz-b owns the remaining TestA names, TestB, examples and
# fuzz seed corpora with 180m of headroom for the unmeasured tail.
SHARDS = {
    "e2e-a-j": (r"^TestE2E[A-J]", "90m"),
    "e2e-k-r": (r"^TestE2E[K-R]", "90m"),
    "e2e-stdlib-text": (r"^TestE2EStdlibT", "60m"),
    "e2e-stdlib-rest-a-f": (r"^TestE2EStdlib[A-F]", "90m"),
    # Complement of A-F and T, including the old non-stdlib Std fallback.
    "e2e-stdlib-rest-g-z": (r"^TestE2EStd(lib[^A-FT]|[^l])", "90m"),
    "e2e-s-z": (r"^TestE2E(S[^t]|St[^d]|[T-Z])", "45m"),
    # The A-M names of the former A-B shard.
    "compiler-rest-a-am": (r"^TestA[A-M]", "120m"),
    # The remaining A names, TestB, examples and fuzz seed corpora (FuzzCheck)
    # of the former A-B shard; extra headroom for the unmeasured tail.
    "compiler-rest-a-nz-b": (r"^(TestA[^A-M]|TestB|Example|Fuzz)", "180m"),
    # The remaining C-M names of the former A-M half; the E2E names belong
    # to the e2e shards above.
    "compiler-rest-c-m": (r"^Test([C-D]|E[^2]|E2[^E]|[F-M])", "120m"),
    "compiler-rest-n-z": (r"^Test[^A-M]", "120m"),
}


# Check preservation against the old sets on the live inventory too.
REPLACEMENTS = {
    r"^TestE2E[A-R]": ("e2e-a-j", "e2e-k-r"),
    r"^TestE2EStd(lib[^T]|[^l])": ("e2e-stdlib-rest-a-f", "e2e-stdlib-rest-g-z"),
    r"^(Test([^E]|E[^2]|E2[^E])|Example|Fuzz)": (
        "compiler-rest-a-am", "compiler-rest-a-nz-b", "compiler-rest-c-m",
        "compiler-rest-n-z"),
}


def check_replacements(names):
    for old, replacements in REPLACEMENTS.items():
        for name in names:
            owners = [key for key in replacements if re.search(SHARDS[key][0], name)]
            if len(owners) != int(bool(re.search(old, name))):
                raise ValueError(f"{name}: replacement shards do not preserve {old}")


def check_partition(names, shards=SHARDS):
    if not names:
        raise ValueError("compiler test inventory is empty")
    if len(names) != len(set(names)):
        raise ValueError("compiler test inventory contains duplicate names")
    counts = dict.fromkeys(shards, 0)
    for name in names:
        owners = [shard for shard, (pattern, _) in shards.items()
                  if re.search(pattern, name)]
        if len(owners) != 1:
            raise ValueError(f"{name}: expected exactly one shard, got {owners}")
        counts[owners[0]] += 1
    return counts


def live_inventory():
    """Return the package's top-level test, example and fuzz names."""
    inventory = subprocess.run(
        ["go", "test", "-race", "./compiler", "-list", "^(Test|Example|Fuzz)"],
        check=True, text=True, stdout=subprocess.PIPE,
    )
    return [line for line in inventory.stdout.splitlines()
            if line.startswith(("Test", "Example", "Fuzz"))]


def shard_inventory(names, shard):
    """Return (package, test) pairs for every name the shard owns."""
    if shard not in SHARDS:
        raise ValueError(f"unknown compiler shard: {shard}")
    pattern = SHARDS[shard][0]
    return [(COMPILER_PACKAGE, name) for name in names
            if re.search(pattern, name)]


def host_gated_inventory():
    """Return the compiler tests tools/hosttests assigns to arm64 hosts.

    Host-gated tests skip on the x86-64 CI lanes by design and run in
    arm64-hosts.yml, so the x86 ledger's expected inventory excludes them.
    """
    inventory = subprocess.run(
        ["go", "run", "./tools/hosttests"],
        check=True, text=True, stdout=subprocess.PIPE,
    )
    gated = set()
    for line in inventory.stdout.splitlines():
        fields = line.split("\t")
        if len(fields) != 3:
            continue
        directory, name, gates = fields
        if directory != "./compiler":
            continue
        if not name.startswith(("Test", "Example", "Fuzz")) or not gates:
            raise SystemExit("hosttests: malformed compiler inventory: " + line)
        gated.add((COMPILER_PACKAGE, name))
    if not gated:
        raise SystemExit(
            "hosttests: no compiler host-gated tests found; refusing to "
            "narrow the ledger inventory")
    return gated


def ledger_inventory(names, shard):
    """The shard's expected tests on the x86 lane, minus host-gated tests."""
    host_gated = host_gated_inventory()
    return [pair for pair in shard_inventory(names, shard)
            if pair not in host_gated]


def run_with_ledger(shard, pattern, timeout, directory, lane):
    """Run one shard with `go test -json`, keep the log readable, reduce it.

    The ledger filename carries the shard so all shard ledgers can be
    downloaded into one directory and merged together.
    """
    os.makedirs(directory, exist_ok=True)
    events_path = os.path.join(directory, "go-test-events.jsonl")
    ledger_path = os.path.join(directory, f"test-ledger-{shard}.jsonl")
    command = ["go", "test", "-json", "-race", "-timeout", timeout,
               "./compiler", "-run", pattern]
    with open(events_path, "w", encoding="utf-8") as events:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
        for line in process.stdout:
            events.write(line)
            try:
                event = json.loads(line)
            except json.JSONDecodeError:
                # Keep the CI log readable; the reducer rejects the saved
                # stream, so a malformed line fails the shard closed.
                sys.stdout.write(line)
                continue
            if event.get("Action") == "output":
                sys.stdout.write(event.get("Output", ""))
        status = process.wait()
    sys.stdout.flush()
    if status:
        raise subprocess.CalledProcessError(status, command)
    commit = (os.environ.get("OAK_TEST_LEDGER_COMMIT")
              or os.environ.get("GITHUB_SHA"))
    if not commit:
        raise SystemExit(
            "test ledger commit is missing: set OAK_TEST_LEDGER_COMMIT")
    reducer = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "test_ledger.py")
    with open(ledger_path, "w", encoding="utf-8") as ledger:
        subprocess.run(
            [sys.executable, reducer, "reduce", "--input", events_path,
             "--commit", commit, "--lane", lane],
            check=True, stdout=ledger,
        )
    print(f"wrote {ledger_path}", flush=True)


def self_test(announce=True):
    names = [
        "TestE2EArray", "TestE2EStdlibText", "TestE2EStdlibMath",
        "TestE2EStdSomething", "TestE2ESelfHostedPlacement",
        "TestE2EStorage", "TestE2EZ", "TestAArch64", "TestArray",
        "TestBinary", "TestDifferentialCorpus", "TestExtract", "TestE2Other",
        "TestMathLibrary",
        "TestNativeBlake3", "TestTimehostCompilesEverywhere", "Test_Extra",
        "FuzzCheck", "ExampleCompilation",
    ]
    # Exercise both sides of the A-R split, including the J/K boundary.
    names += ["TestE2E" + initial + "Case" for initial in "ABCDEFGHIJKLMNOPQR"]
    # Exercise every stdlib initial, especially F/G and S/T/U boundaries, plus
    # non-alphabetic names and the historical Std-but-not-Stdlib fallback.
    names += ["TestE2EStdlib" + initial + "Case"
              for initial in "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_0123456789"]
    counts = check_partition(names)
    check_replacements(names)
    for name, expected in {
        "TestE2EA": "e2e-a-j",
        "TestE2EJ": "e2e-a-j",
        "TestE2EK": "e2e-k-r",
        "TestE2ER": "e2e-k-r",
        "TestE2EStdlibFloatDifferential": "e2e-stdlib-rest-a-f",
        "TestE2EStdlibGraphemeConformance": "e2e-stdlib-rest-g-z",
        "TestE2EStdlibText": "e2e-stdlib-text",
        "TestE2EStdlibUtf8Differential": "e2e-stdlib-rest-g-z",
        "TestE2EStdSomething": "e2e-stdlib-rest-g-z",
        "TestAArch64": "compiler-rest-a-am",
        "TestArray": "compiler-rest-a-nz-b",
        "TestBinary": "compiler-rest-a-nz-b",
        "TestDifferentialCorpus": "compiler-rest-c-m",
        "TestExtract": "compiler-rest-c-m",
        "TestE2Other": "compiler-rest-c-m",
        "TestMathLibrary": "compiler-rest-c-m",
        "FuzzCheck": "compiler-rest-a-nz-b",
        "ExampleCompilation": "compiler-rest-a-nz-b",
    }.items():
        assert re.search(SHARDS[expected][0], name), name
    assert sum(counts.values()) == len(names)
    # Both a missing assignment and an overlapping assignment must fail closed.
    for inventory, shards in [
        ([], SHARDS),
        (["TestE2EUnhandled"], {"only": (r"^TestNative", "45m")}),
        (["TestNative"], {"a": (r"^Test", "45m"), "b": (r"Native", "45m")}),
        (["TestNative", "TestNative"], SHARDS),
    ]:
        try:
            check_partition(inventory, shards)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid partition was accepted")
    if announce:
        print("compiler shard self-tests passed", flush=True)


def main():
    args = sys.argv[1:]
    if args == ["--self-test"]:
        self_test()
        return
    if len(args) == 2 and args[0] == "--inventory":
        shard = args[1]
        if shard not in SHARDS:
            raise SystemExit("unknown compiler shard: " + shard)
        # stdout is the machine-readable expected inventory; keep it clean.
        # Host-gated tests belong to arm64-hosts.yml, not this x86 lane.
        self_test(announce=False)
        names = live_inventory()
        check_partition(names)
        check_replacements(names)
        for _, name in ledger_inventory(names, shard):
            print(f"{COMPILER_PACKAGE}\t{name}")
        return
    self_test()
    if len(args) != 1 or args[0] not in (*SHARDS, "--check"):
        raise SystemExit(
            "expected --check, --inventory <shard>, or one compiler shard: "
            + ", ".join(SHARDS))
    shard = args[0]
    names = live_inventory()
    counts = check_partition(names)
    check_replacements(names)
    print(f"complete compiler partition: {counts}", flush=True)
    if shard == "--check":
        return
    if not counts[shard]:
        raise SystemExit(f"selected shard {shard} is empty")
    pattern, timeout = SHARDS[shard]
    ledger_dir = os.environ.get("OAK_TEST_LEDGER_DIR")
    if ledger_dir:
        # Every compiler shard writes a ledger when the directory is set;
        # the lane identifies the shard to the merge job.
        run_with_ledger(shard, pattern, timeout, ledger_dir,
                        ledger_lane(shard))
        return
    subprocess.run(
        ["go", "test", "-v", "-race", "-timeout", timeout,
         "./compiler", "-run", pattern], check=True,
    )


if __name__ == "__main__":
    main()
