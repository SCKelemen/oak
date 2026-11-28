"""Seed production faults and require the corresponding test assertion to fire."""
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"mutation site must occur once: {old}")
    return source.replace(old, new)


def check(command, *, cwd, failure=None):
    run = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=120)
    if failure is None and run.returncode == 0:
        return
    if failure and run.returncode == 1 and failure in run.stdout:
        return
    raise RuntimeError(f"{command} exited {run.returncode}\n{run.stdout}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oak", help="Oak CLI executable")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oak-rpc-mutations-") as work:
        scratch = Path(work)
        package = scratch / "protobuf"
        package.mkdir()
        (package / "oak.mod").write_text("module example.com/protobuf\n")
        source = (ROOT.parents[1] / "stdlib/protobuf.oak").read_text()
        # Compile the mutated source as a replacement Oak package. Only the
        # import path changes in the original black-box consumer tests.
        dep = package / "wire"
        dep.mkdir()
        oak_file = dep / "protobuf.oak"
        source = source.replace("package protobuf", "package wire", 1)
        oak_file.write_text(source)
        tests = (ROOT.parents[1] / "examples/protobuf/protobuf_test.oak").read_text()
        (package / "protobuf_test.oak").write_text(tests.replace(
            'import("protobuf")', 'protobuf := import("example.com/protobuf/wire")'))
        cli = [args.oak, "test", "--run", "^TestWireBoundaries$", str(package)]
        check(cli, cwd=scratch)
        for old, new, assertion in [
            ("length.bits > u64(len(src) - length.next)",
             "length.bits > u64(len(src))", "102"),
            ("octet <= u8(1)", "octet <= u8(2)", "108"),
        ]:
            oak_file.write_text(replace_once(source, old, new))
            check(cli, cwd=scratch, failure=assertion)
            print(f"killed Oak mutant at {old}")

        native = ROOT / "native"
        original = native / "transport.go"
        source = original.read_text()
        overlay = scratch / "overlay.json"
        mutant = scratch / "transport.go"
        overlay.write_text(json.dumps({"Replace": {str(original): str(mutant)}}))
        go = ["go", "test", "-count=1", "-run", "^TestUnaryCardinality$"]
        check(go, cwd=native)
        for old, new, case in [
            ("len(msg) > len(into)", "len(msg) >= len(into)", "exact_fit"),
            ('return 0, status.Error(codes.InvalidArgument, "multiple unary requests")',
             'return copy(into, msg), nil', "second_message"),
        ]:
            mutant.write_text(replace_once(source, old, new))
            check(go + ["-overlay", str(overlay)], cwd=native,
                  failure="--- FAIL: TestUnaryCardinality/" + case)
            print(f"killed Go mutant at {old}")


if __name__ == "__main__":
    main()
