"""Run the checkpoint release CLI against an independent v1 format oracle."""
import argparse
import concurrent.futures
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import select
import struct
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
LIMIT = 4096


def command(path, use_wasmtime=False):
    path = path.resolve(strict=True)
    if path.suffix == ".wasm":
        script = "run-wasmtime.py" if use_wasmtime else "run-wasi.mjs"
        runner = path.with_name(script)
        if not runner.is_file():
            runner = HERE / script
        engine = [sys.executable] if use_wasmtime else ["node", "--no-warnings"]
        return engine + [str(runner), str(path)]
    return [str(path)]


def record(payload):
    crc = 0xffffffff
    for byte in payload:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0x82f63b78 if crc & 1 else 0)
    return b"OAK1" + struct.pack("<II", len(payload), crc ^ 0xffffffff) + payload


def invoke(app, cwd, action, data=b"", status=0, expected=b"", extra_env=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("CHECKPOINT_")}
    proc = subprocess.run(app + [action], cwd=cwd, input=data, capture_output=True,
                          env=env | (extra_env or {}), timeout=30)
    if proc.returncode != status or proc.stdout != expected or (status and not proc.stderr):
        raise RuntimeError(f"{action}: exit {proc.returncode}, stdout {proc.stdout[:32]!r}, "
                           f"stderr {proc.stderr[:512]!r} (expected exit {status})")


def check_format(app, directory):
    path = directory / "checkpoint.v1"
    invoke(app, directory, "get", status=3)
    invoke(app, directory, "unknown", status=2)
    # Published CRC-32C check value for "123456789", independent of this oracle.
    fixture = bytes.fromhex("4f414b3109000000839206e3") + b"123456789"
    if record(b"123456789") != fixture:
        raise RuntimeError("v1 oracle disagrees with the golden file")
    path.write_bytes(fixture)
    invoke(app, directory, "get", expected=b"123456789")
    reader, writer = os.pipe()
    os.close(reader)
    with os.fdopen(writer, "wb") as closed_pipe:
        proc = subprocess.run(app + ["get"], cwd=directory, stdout=closed_pipe,
                              stderr=subprocess.PIPE, timeout=30)
    if proc.returncode != 1 or b"I/O failed" not in proc.stderr:
        raise RuntimeError(f"closed output pipe: exit {proc.returncode}, stderr {proc.stderr!r}")
    for n in (0, 1, 55, 56, 57, LIMIT):
        data = bytes(i % 251 for i in range(n))
        invoke(app, directory, "put", data)
        if path.read_bytes() != record(data):
            raise RuntimeError(f"incorrect file for {n} bytes")
        invoke(app, directory, "get", expected=data)
    invoke(app, directory, "put", b"x" * (LIMIT + 1), status=2)
    invoke(app, directory, "get", expected=data)
    for i in (0, 3, 4, 8, 12):
        damaged = bytearray(fixture)
        damaged[i] ^= 0xff
        path.write_bytes(damaged)
        invoke(app, directory, "get", status=4)
    for bad in (b"", fixture[:11], fixture[:-1], fixture + b"x", bytes(LIMIT + 13)):
        path.write_bytes(bad)
        invoke(app, directory, "get", status=4)
    path.unlink()
    (directory / "other").write_bytes(fixture)
    path.symlink_to("other")
    invoke(app, directory, "get", status=1)
    path.unlink()
    os.mkfifo(path)
    invoke(app, directory, "get", status=1)
    path.unlink()
    invoke(app, directory, "put", b"repaired")
    invoke(app, directory, "get", expected=b"repaired")


def check_recovery(app, probe, directory):
    for phase, visible, status in (("partial-write", b"old", 1), ("file-sync", b"old", 1),
                                    ("rename", b"old", 1),
                                    ("directory-sync", b"new", 5)):
        invoke(app, directory, "put", b"old")
        invoke(probe, directory, "put", b"new", status=status, extra_env={"CHECKPOINT_FAIL_AT": phase})
        invoke(app, directory, "get", expected=visible)
        if list(directory.glob(".checkpoint-*")):
            raise RuntimeError(f"handled failure leaked staging file at {phase}")
        invoke(app, directory, "put", b"old")
        env = os.environ | {"CHECKPOINT_STOP_AT": phase}
        with subprocess.Popen(probe + ["put"], cwd=directory, env=env,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as writer:
            writer.stdin.write(b"new")
            writer.stdin.close()
            try:
                ready, _, _ = select.select([writer.stderr], [], [], 30)
                if not ready or writer.stderr.readline() != f"paused before {phase}\n".encode():
                    raise RuntimeError(f"writer failed to reach {phase}")
            finally:
                writer.kill()
                writer.wait(timeout=10)
        invoke(app, directory, "get", expected=visible)
        invoke(app, directory, "put", b"restart")
        invoke(app, directory, "get", expected=b"restart")
        # Quiescent test directory. Abrupt pre-rename death can leave a private staging inode.
        for orphan in directory.glob(".checkpoint-*"):
            orphan.unlink()
    # Production builds ignore the fault controls.
    invoke(app, directory, "put", b"production", extra_env={"CHECKPOINT_FAIL_AT": "rename"})


def check_concurrency(app, directory):
    starting = b"first"
    invoke(app, directory, "put", starting)
    payloads = [bytes([i]) * LIMIT for i in range(1, 17)]
    allowed = set(payloads) | {starting}

    def reader():
        proc = subprocess.run(app + ["get"], cwd=directory, capture_output=True, timeout=30)
        if proc.returncode or proc.stdout not in allowed:
            raise RuntimeError("concurrent reader observed an incomplete or unrecognised record")

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        jobs = []
        for data in payloads:
            jobs.append(pool.submit(invoke, app, directory, "put", data))
            jobs.append(pool.submit(reader))
        for job in jobs:
            job.result()
    final = (directory / "checkpoint.v1").read_bytes()
    if final not in {record(data) for data in payloads} or list(directory.glob(".checkpoint-*")):
        raise RuntimeError("incomplete concurrent publication")
    invoke(app, directory, "get", expected=final[12:])


def check_upgrade(app, previous, directory):
    invoke(previous, directory, "put", b"before upgrade")
    invoke(app, directory, "get", expected=b"before upgrade")
    invoke(app, directory, "put", b"after upgrade")
    invoke(previous, directory, "get", expected=b"after upgrade")


def check_wasmtime_sync_error(app, directory):
    # Exercise the real guest and inject failure only into the embedding's
    # last fsync. A visible replacement must still be reported as uncertain.
    script = """import os, runpy, sys
from unittest.mock import patch
sys.argv = sys.argv[1:]
sys.path.insert(0, os.path.dirname(sys.argv[0]))
with patch("os.fsync", side_effect=OSError("injected directory sync failure")):
    runpy.run_path(sys.argv[0], run_name="__main__")
"""
    invoke([app[0], "-c", script, *app[1:]], directory, "put", b"uncertain", status=5)
    invoke(app, directory, "get", expected=b"uncertain")


def measure(app, directory, count):
    # Regular files avoid pipe backpressure. Linux wait4 can include pages
    # resident at exec, which sets a launcher-dependent floor for small CLIs.
    rows = {"put": [], "get": []}
    previous = Path.cwd()
    os.chdir(directory)
    try:
        measure_pairs(app, count, rows)
    finally:
        os.chdir(previous)
    result = {}
    for action, samples in rows.items():
        wall = sorted(row[0] for row in samples)
        result[action] = {
            "p50_ms": wall[math.ceil(count * .5) - 1] / 1e6,
            "p99_ms": wall[math.ceil(count * .99) - 1] / 1e6,
            "peak_rss_bytes": max(row[1] for row in samples),
            "samples_wall_ns_rss_bytes": samples,
        }
    return result


def measure_pairs(app, count, rows):
    with tempfile.TemporaryFile() as src, tempfile.TemporaryFile() as dst:
        redirects = [(os.POSIX_SPAWN_DUP2, src.fileno(), 0), (os.POSIX_SPAWN_DUP2, dst.fileno(), 1)]
        for i in range(count):
            value = bytes([i % 251]) * LIMIT
            src.seek(0)
            src.write(value)
            for action in rows:
                src.seek(0)
                dst.seek(0)
                dst.truncate()
                start = time.monotonic_ns()
                pid = os.posix_spawnp(app[0], app + [action], os.environ, file_actions=redirects)
                _, status, used = os.wait4(pid, 0)
                elapsed = time.monotonic_ns() - start
                dst.seek(0)
                if os.waitstatus_to_exitcode(status) or dst.read() != (value if action == "get" else b""):
                    raise RuntimeError(f"{action} failed during benchmark")
                rss = used.ru_maxrss if sys.platform == "darwin" else used.ru_maxrss * 1024
                rows[action].append([elapsed, rss])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", type=Path)
    parser.add_argument("probe", type=Path, help="same build with --test-hooks")
    parser.add_argument("--wasmtime", action="store_true", help="use the Wasmtime embedding for WASI")
    parser.add_argument("--previous", type=Path, help="exercise upgrade and rollback with this CLI")
    parser.add_argument("--samples", type=int, default=0, help="fresh 4 KiB put/get pairs")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.samples < 0:
        parser.error("--samples must be nonnegative")
    app = command(args.app, args.wasmtime)
    with tempfile.TemporaryDirectory() as work:
        directory = Path(work)
        check_format(app, directory)
        check_recovery(app, command(args.probe, args.wasmtime), directory)
        check_concurrency(app, directory)
        if args.wasmtime:
            check_wasmtime_sync_error(app, directory)
        if args.previous:
            check_upgrade(app, command(args.previous, args.wasmtime), directory)
        result = {"host": platform.platform(), "arch": platform.machine(), "artifact": args.app.name,
                  "sha256": hashlib.sha256(args.app.read_bytes()).hexdigest(), "payload_bytes": LIMIT,
                  "samples_per_operation": args.samples, "format_recovery_concurrency": "passed"}
        if args.wasmtime:
            from importlib.metadata import version
            result["wasmtime"] = version("wasmtime")
        elif args.app.suffix == ".wasm":
            result["node"] = subprocess.check_output(["node", "--version"], text=True).strip()
        if args.previous:
            result["upgrade_rollback_peer_sha256"] = hashlib.sha256(args.previous.read_bytes()).hexdigest()
        if args.samples:
            result["timings"] = measure(app, directory, args.samples)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{args.app.name}: format, recovery and concurrent publication passed", flush=True)
    for name, timing in result.get("timings", {}).items():
        print(f"{name}: p50 {timing['p50_ms']:.2f} ms, p99 {timing['p99_ms']:.2f} ms, "
              f"peak RSS {timing['peak_rss_bytes'] / 1048576:.1f} MiB")


if __name__ == "__main__":
    main()
