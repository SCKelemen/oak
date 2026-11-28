"""Run the Checkpoint WASI command using the Wasmtime Python embedding."""
import os
from pathlib import Path
import sys

import wasmtime
from checkpoint_wasmtime import CheckpointError, complete_put


def main():
    if len(sys.argv) != 3:
        print("usage: run-wasmtime.py checkpoint.wasm put|get", file=sys.stderr)
        return 2
    module_path, action = sys.argv[1:]
    wasi = wasmtime.WasiConfig()
    wasi.argv = ["checkpoint", action]
    keys = ("CHECKPOINT_STOP_AT", "CHECKPOINT_FAIL_AT")
    wasi.env = [("CHECKPOINT_HOST_DIRSYNC", "1")] + [(k, os.environ[k]) for k in keys if k in os.environ]
    wasi.inherit_stdin()
    wasi.inherit_stdout()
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
            if exit_trap.code != 6 or action != "put":
                return exit_trap.code
            try:
                complete_put(exit_trap.code, directory)
            except CheckpointError as err:
                print(f"checkpoint: checkpoint published, directory sync failed: {err.__cause__}", file=sys.stderr)
                return err.status
        return 0
    finally:
        os.close(directory)


if __name__ == "__main__":
    sys.exit(main())
