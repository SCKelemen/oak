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
        for filename, test, changes in [
            ("address.go", "TestNetLookup", [
                ("dst[i] = encodeIP(a.Unmap())", "dst[i] = encodeIP(a)", ""),
                ("if family != 0 && ip[0] != family", "if family != 0 && ip[0] == family", ""),
            ]),
            ("transport.go", "TestUnaryCardinality", [
                ("len(msg) > len(into)", "len(msg) >= len(into)", "/exact_fit"),
                ('return 0, status.Error(codes.InvalidArgument, "multiple unary requests")',
                 'return copy(into, msg), nil', "/second_message"),
            ]),
            ("regex.go", "TestRegexCloseDuringLookup", [
                ("patterns.remove(int64(id))", "_ = id", ""),
                ("uint32(loc[1])", "uint32(loc[0])", ""),
            ]),
            ("http_reply.go", "TestHTTPReplyContent", [
                ("if r.method == http.MethodHead || len(body) == 0",
                 "if len(body) == 0", "/head"),
            ]),
            ("http_reply.go", "TestHTTPHeaderValues", [
                ("value := values[index]", "value := values[0]", ""),
            ]),
        ]:
            original = native / filename
            source = original.read_text()
            mutant = scratch / filename
            overlay = scratch / "overlay.json"
            overlay.write_text(json.dumps({"Replace": {str(original): str(mutant)}}))
            go = ["go", "test", "-count=1", "-run", "^" + test + "$"]
            check(go, cwd=native)
            for old, new, case in changes:
                mutant.write_text(replace_once(source, old, new))
                check(go + ["-overlay", str(overlay)], cwd=native,
                      failure="--- FAIL: " + test + case)
                print(f"killed Go mutant at {old}")


if __name__ == "__main__":
    main()
