"""Synchronous access to a Checkpoint WASI reactor, scoped to a store directory."""
from functools import lru_cache
import os
from pathlib import Path
from threading import Lock

import wasmtime


class CheckpointError(Exception):
    def __init__(self, status):
        super().__init__(f"checkpoint exited with status {status}")
        self.status = status


def complete_put(status, directory_fd):
    """Complete the guest's delegated directory sync before acknowledging a put."""
    if status == 6:
        try:
            os.fsync(directory_fd)
        except OSError as err:
            raise CheckpointError(5) from err
    elif status:
        raise CheckpointError(status)


@lru_cache(maxsize=1)
def _compiled_module(data):
    engine = wasmtime.Engine()
    return engine, wasmtime.Module(engine, data)


class Checkpoint:
    def __init__(self, directory, module_path=None):
        if module_path is None:
            module_path = Path(__file__).with_name("checkpoint-reactor.wasm")
        with open(module_path, "rb") as source:
            engine, module = _compiled_module(source.read())
        linker = wasmtime.Linker(engine)
        linker.define_wasi()
        self._path = os.path.abspath(directory)
        self._lock = Lock()
        self._directory = os.open(self._path, os.O_RDONLY | os.O_DIRECTORY)
        self._store = None
        try:
            self._store = wasmtime.Store(engine)
            config = wasmtime.WasiConfig()
            config.env = [("CHECKPOINT_HOST_DIRSYNC", "1")]
            self._identity = os.fstat(self._directory)
            config.preopen_dir(self._path, ".")
            self._check_directory()
            self._store.set_wasi(config)
            guest = linker.instantiate(self._store, module).exports(self._store)
            guest["_initialize"](self._store)
            self._memory = guest["memory"]
            self._address = guest["checkpoint_buffer"](self._store)
            self._capacity = guest["checkpoint_capacity"](self._store)
            self._put = guest["checkpoint_put_bytes"]
            self._get = guest["checkpoint_get_bytes"]
        except BaseException:
            self.close()
            raise

    def _check_directory(self):
        if self._directory is None:
            raise ValueError("checkpoint handle is closed")
        try:
            current = os.stat(self._path)
        except OSError as err:
            raise CheckpointError(1) from err
        if not os.path.samestat(self._identity, current):
            raise CheckpointError(1)

    def put(self, data):
        with self._lock:
            self._check_directory()
            if not isinstance(data, (bytes, bytearray)):
                raise TypeError("put expects bytes or bytearray")
            if len(data) > self._capacity:
                raise CheckpointError(2)
            data = bytes(data)
            if data:
                self._memory.write(self._store, data, self._address)
            complete_put(self._put(self._store, len(data)), self._directory)

    def get(self):
        with self._lock:
            self._check_directory()
            size = self._get(self._store)
            if size < 0:
                raise CheckpointError(-size)
            return bytes(self._memory.read(self._store, self._address, self._address + size))

    def close(self):
        with self._lock:
            if self._directory is not None:
                try:
                    if self._store is not None:
                        self._store.close()
                finally:
                    os.close(self._directory)
                    self._directory = None

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
