import { readFileSync, statSync } from "node:fs";
import { resolve } from "node:path";
import { WASI } from "node:wasi";

let defaultModule;

export class CheckpointError extends Error {
  constructor(status) {
    super(`checkpoint exited with status ${status}`);
    this.status = status;
  }
}

// Each handle owns one WASI instance and one preopened store directory.
export function openCheckpoint(directory, module) {
  module ??= defaultModule ??= new WebAssembly.Module(
    readFileSync(new URL("./checkpoint-reactor.wasm", import.meta.url)),
  );
  const path = resolve(directory);
  const identity = statSync(path, { bigint: true });
  const wasi = new WASI({ version: "preview1", preopens: { ".": path } });
  let imports = wasi.getImportObject();
  const instance = new WebAssembly.Instance(module, imports);
  wasi.initialize(instance);
  let guest = instance.exports;
  const address = guest.checkpoint_buffer();
  const capacity = guest.checkpoint_capacity();

  function checkDirectory() {
    if (!guest) throw new Error("checkpoint handle is closed");
    // Node resolves guest file operations through the host preopen path.
    // Refuse a replacement directory between requests.
    let current;
    try {
      current = statSync(path, { bigint: true });
    } catch {
      throw new CheckpointError(1);
    }
    if (current.dev !== identity.dev || current.ino !== identity.ino) throw new CheckpointError(1);
  }

  return {
    put(bytes) {
      checkDirectory();
      if (!(bytes instanceof Uint8Array)) throw new TypeError("put expects a Uint8Array");
      if (bytes.byteLength > capacity) throw new CheckpointError(2);
      new Uint8Array(guest.memory.buffer, address, bytes.byteLength).set(bytes);
      const status = guest.checkpoint_put_bytes(bytes.byteLength);
      if (status) throw new CheckpointError(status);
    },
    get() {
      checkDirectory();
      const size = guest.checkpoint_get_bytes();
      if (size < 0) throw new CheckpointError(-size);
      return new Uint8Array(guest.memory.buffer, address, size).slice();
    },
    close() {
      if (guest) {
        // The sole preopen follows the three standard streams in this instance.
        const status = imports.wasi_snapshot_preview1.fd_close(3);
        guest = null;
        imports = null;
        if (status) throw new Error(`closing checkpoint directory: WASI errno ${status}`);
      }
    },
  };
}
