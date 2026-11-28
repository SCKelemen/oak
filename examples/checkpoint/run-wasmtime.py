"""Run the Checkpoint WASI command using the Wasmtime Python embedding."""
import os
from pathlib import Path
import sys
import tempfile

import wasmtime
from checkpoint_wasmtime import CheckpointError, complete_put


def main():
    if len(sys.argv) != 3:
        print("usage: run-wasmtime.py checkpoint.wasm put|get", file=sys.stderr)
        return 2
    module_path, action = sys.argv[1:]
    if action != "get":
        return run_command(module_path, action)
    # Wasmtime can acknowledge writes to inherited stdout before a broken
    # pipe is reported. Capture the validated record and forward it synchronously.
    with tempfile.TemporaryFile() as output:
        status = run_command(module_path, action, output)
        if status:
            return status
        output.seek(0)
        data = output.read(4097)
    if len(data) > 4096:
        print("checkpoint: invalid checkpoint record", file=sys.stderr)
        return 4
    if data:
        try:
            with os.fdopen(sys.stdout.fileno(), "wb", closefd=False) as stream:
                stream.write(data)
        except OSError:
            print("checkpoint: I/O failed", file=sys.stderr)
            return 1
    return 0


def run_command(module_path, action, output=None):
    wasi = wasmtime.WasiConfig()
    wasi.argv = ["checkpoint", action]
    keys = ("CHECKPOINT_STOP_AT", "CHECKPOINT_FAIL_AT")
    wasi.env = [("CHECKPOINT_HOST_DIRSYNC", "1")] + [(k, os.environ[k]) for k in keys if k in os.environ]
    wasi.inherit_stdin()
    if output is None:
        wasi.inherit_stdout()
    else:
        wasi.stdout_file = f"/dev/fd/{output.fileno()}"
    wasi.inherit_stderr()
    engine = wasmtime.Engine()
    store = wasmtime.Store(engine)
    linker = wasmtime.Linker(engine)
    linker.define_wasi()
    module = wasmtime.Module.from_file(engine, Path(module_path))
    # Pin the same working directory as the guest before allowing publication.
    directory = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
    try:
        wasi.preopen_dir(".", ".")
        store.set_wasi(wasi)
        instance = linker.instantiate(store, module)
        try:
            instance.exports(store)["_start"](store)
        except wasmtime.ExitTrap as exit_trap:
            if exit_trap.code == 6 and action == "put":
                try:
                    complete_put(exit_trap.code, directory)
                except CheckpointError as err:
                    print(f"checkpoint: checkpoint published, directory sync failed: {err.__cause__}", file=sys.stderr)
                    return err.status
            elif exit_trap.code:
                return exit_trap.code
    finally:
        store.close()
        os.close(directory)
    return 0


if __name__ == "__main__":
    sys.exit(main())
