// Runs one Wasm module for tools/lanes and prints its exit status (mod 256)
// on standard output, or "trap" when the engine traps.
//
// Two module shapes are accepted:
//   - Oak's direct core/wasm32 output: no imports; main() returns the status.
//   - A WASI command (Oak's C compiled for wasm32-wasi): _start runs main and
//     calls proc_exit. The host is minimal and stated: an empty environment,
//     no arguments, fd_write to standard error, proc_exit. Any other import
//     returns ENOSYS (52), so a program that needs more fails visibly.
//     (wasi-libc initializes the environment before main and exits with
//     EX_OSERR, 71, when that fails: Oak's measured constants read getenv.)
//     WASI preview 1: https://github.com/WebAssembly/WASI/blob/main/legacy/preview1/docs.md
import fs from "node:fs";

const bytes = fs.readFileSync(process.argv[process.argv.length - 1]);
const module = await WebAssembly.compile(bytes);

class Exit {
  constructor(code) { this.code = code; }
}

let memory;
// sizes_get(count_ptr, buf_size_ptr): zero entries, zero bytes.
const empty = (countPtr, sizePtr) => {
  const view = new DataView(memory.buffer);
  view.setUint32(countPtr, 0, true);
  view.setUint32(sizePtr, 0, true);
  return 0;
};
const wasi = {
  proc_exit(code) { throw new Exit(code); },
  environ_sizes_get: empty,
  environ_get() { return 0; },
  args_sizes_get: empty,
  args_get() { return 0; },
  fd_write(fd, iovs, iovsLen, nwritten) {
    const view = new DataView(memory.buffer);
    let written = 0;
    for (let i = 0; i < iovsLen; i++) {
      const base = view.getUint32(iovs + i * 8, true);
      const len = view.getUint32(iovs + i * 8 + 4, true);
      const chunk = new Uint8Array(memory.buffer, base, len);
      process.stderr.write(chunk); // stdout carries only the status
      written += len;
    }
    view.setUint32(nwritten, written, true);
    return 0;
  },
};
const imports = {};
for (const imp of WebAssembly.Module.imports(module)) {
  imports[imp.module] ??= {};
  if (imp.kind !== "function") continue;
  imports[imp.module][imp.name] =
    imp.module === "wasi_snapshot_preview1" && wasi[imp.name] ? wasi[imp.name] : () => 52;
}

const status = (n) => ((Number(n) % 256) + 256) % 256;
try {
  const instance = await WebAssembly.instantiate(module, imports);
  memory = instance.exports.memory;
  if (typeof instance.exports._start === "function") {
    instance.exports._start();
    console.log(0);
  } else if (typeof instance.exports.main === "function") {
    const r = instance.exports.main();
    console.log(r === undefined ? 0 : status(r));
  } else {
    console.log("nomain");
  }
} catch (e) {
  if (e instanceof Exit) {
    console.log(status(e.code));
  } else {
    console.error(String(e));
    console.log("trap");
  }
}
