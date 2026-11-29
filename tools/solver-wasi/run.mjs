import { fstatSync, readFileSync, readSync } from "node:fs";
import { WASI } from "node:wasi";

const [path, mode, worker, slot, ...rest] = process.argv.slice(2);
const isWorker = mode === "bdd" && worker === "--worker" && /^[0-9]$/.test(slot) && !rest.length;
if (!path || !["sat", "lrat", "bdd", "cnf"].includes(mode) || (worker !== undefined && !isWorker)) {
  console.error("usage: node run.mjs solver.wasm sat|lrat|bdd|cnf");
  process.exit(2);
}

const env = isWorker ? { OAK_SOLVER_VARIANT: slot, OAK_SOLVER_CANCEL_FD: "3" } : {};
const wasi = new WASI({ version: "preview1", args: [path, mode], env, preopens: {} });
const imports = wasi.getImportObject();
let instance;
if (isWorker) {
  // The CLI passes its read-only cancellation bitmap as descriptor 3.
  // Oak polls exactly one byte at the theorem index. Keep the guest's
  // filesystem empty and forward this one operation on the dedicated fd.
  if (!fstatSync(3).isFile()) throw new Error("missing solver cancellation bitmap");
  const builtinPread = imports.wasi_snapshot_preview1.fd_pread;
  imports.wasi_snapshot_preview1.fd_pread = (fd, iovs, count, offset, nread) => {
    if (fd !== 3) return builtinPread(fd, iovs, count, offset, nread);
    if (count !== 1 || offset < 0n || offset > BigInt(Number.MAX_SAFE_INTEGER)) return 28; // EINVAL
    const buffer = instance.exports.memory.buffer;
    const view = new DataView(buffer);
    iovs >>>= 0;
    nread >>>= 0;
    if (iovs + 8 > buffer.byteLength || nread + 4 > buffer.byteLength) return 21; // EFAULT
    const address = view.getUint32(iovs, true);
    if (address >= buffer.byteLength) return 21;
    if (view.getUint32(iovs + 4, true) !== 1) return 28;
    try {
      const n = readSync(3, new Uint8Array(buffer, address, 1), 0, 1, Number(offset));
      view.setUint32(nread, n, true);
      return 0;
    } catch {
      return 29; // EIO
    }
  };
}
const module = await WebAssembly.compile(readFileSync(path));
instance = await WebAssembly.instantiate(module, imports);
process.exitCode = wasi.start(instance);
