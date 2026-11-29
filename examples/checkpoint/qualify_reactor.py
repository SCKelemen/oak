"""Qualify the Wasmtime binding from the extracted WASI archive."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from time import monotonic_ns
from unittest import TestCase
from unittest.mock import patch


def summarize(samples):
    ordered = sorted(samples)
    return {"p50_ms": ordered[49] / 1e6, "p99_ms": ordered[98] / 1e6, "samples_wall_ns": samples}


# Wasmtime 51 consumes 53,874 units for the packaged 4 KiB read.
GET_FUEL_LIMIT = 70_000


def measure_get_fuel(module_path, directory, expected):
    import wasmtime

    settings = wasmtime.Config()
    settings.consume_fuel = True
    engine = wasmtime.Engine(settings)
    module = wasmtime.Module.from_file(engine, str(module_path))
    linker = wasmtime.Linker(engine)
    linker.define_wasi()
    with wasmtime.Store(engine) as store:
        wasi = wasmtime.WasiConfig()
        wasi.preopen_dir(str(directory), ".")
        store.set_wasi(wasi)
        store.set_fuel(1_000_000)
        guest = linker.instantiate(store, module).exports(store)
        guest["_initialize"](store)
        start = guest["checkpoint_buffer"](store)
        store.set_fuel(GET_FUEL_LIMIT)
        size = guest["checkpoint_get_bytes"](store)
        if size != len(expected) or guest["memory"].read(store, start, start + size) != expected:
            raise ValueError("metered get returned an incorrect payload")
        return GET_FUEL_LIMIT - store.get_fuel()


def main(bundle, native, report):
    sys.path.insert(0, str(bundle.resolve()))
    from checkpoint_wasmtime import Checkpoint, CheckpointError

    check = TestCase()
    with tempfile.TemporaryDirectory() as root:
        directory = Path(root, "store")
        directory.mkdir()
        path = directory / "checkpoint.v1"
        start = monotonic_ns()
        with Checkpoint(directory) as handle:
            open_ns = monotonic_ns() - start
            with check.assertRaises(CheckpointError) as missing:
                handle.get()
            check.assertEqual(missing.exception.status, 3)
            handle.put(b"123456789")
            golden = bytes.fromhex("4f414b3109000000839206e3") + b"123456789"
            check.assertEqual(path.read_bytes(), golden)
            snapshot = handle.get()
            second_dir = Path(root, "second")
            second_dir.mkdir()
            with Checkpoint(second_dir) as second:
                with check.assertRaises(CheckpointError) as missing:
                    second.get()
                check.assertEqual(missing.exception.status, 3)
                second.put(b"second store")
                check.assertEqual(handle.get(), snapshot)
                check.assertEqual(second.get(), b"second store")
            for n in (0, 1, 55, 56, 57, 4096):
                data = bytes([237]) * n
                handle.put(bytearray(data))
                check.assertEqual(handle.get(), data)
            with check.assertRaises(CheckpointError) as large:
                handle.put(bytes(4097))
            check.assertEqual(large.exception.status, 2)
            check.assertEqual(handle.get(), data)
            check.assertEqual(snapshot, b"123456789")
            path.write_bytes(golden[:-1])
            with check.assertRaises(CheckpointError) as corrupt:
                handle.get()
            check.assertEqual(corrupt.exception.status, 4)
            subprocess.run([native, "put"], cwd=directory, input=b"native", check=True)
            check.assertEqual(handle.get(), b"native")
            with Checkpoint(directory) as peer:
                peer.put(b"peer")
                check.assertEqual(handle.get(), b"peer")
                check.assertEqual(subprocess.check_output([native, "get"], cwd=directory), b"peer")

            with patch("os.fsync", side_effect=OSError("injected sync error")):
                with check.assertRaises(CheckpointError) as uncertain:
                    handle.put(b"published")
            check.assertEqual(uncertain.exception.status, 5)
            check.assertEqual(handle.get(), b"published")

            values = [bytes([i]) * 4096 for i in range(16)]
            def replace(value):
                handle.put(value)
                check.assertIn(handle.get(), values)

            with ThreadPoolExecutor(max_workers=4) as pool:
                list(pool.map(replace, values))

            put, get = [], []
            for i in range(100):
                value = bytes([i]) * 4096
                begin = monotonic_ns()
                handle.put(value)
                middle = monotonic_ns()
                result = handle.get()
                end = monotonic_ns()
                check.assertEqual(result, value)
                put.append(middle - begin)
                get.append(end - middle)

            get_fuel = measure_get_fuel(bundle / "checkpoint-reactor.wasm", directory, value)
            directory.rename(Path(root, "moved"))
            directory.mkdir()
            for operation in (handle.get, lambda: handle.put(snapshot)):
                with check.assertRaises(CheckpointError) as replaced:
                    operation()
                check.assertEqual(replaced.exception.status, 1)
            check.assertFalse(path.exists())
        handle.close()
        with check.assertRaises(ValueError):
            handle.get()
        with check.assertRaises(ValueError):
            handle.put(b"")
    binary = (bundle / "checkpoint-reactor.wasm").read_bytes()
    report.write_text(json.dumps({
        "engine": "wasmtime " + version("wasmtime"), "host": platform.system(), "arch": platform.machine(),
        "open_ns": open_ns, "sha256": hashlib.sha256(binary).hexdigest(), "payload_bytes": 4096,
        "get_guest_fuel": get_fuel, "get_guest_fuel_limit": GET_FUEL_LIMIT,
        "samples_per_operation": len(put), "timings": {"put": summarize(put), "get": summarize(get)},
    }, indent=2) + "\n")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
