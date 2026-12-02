// Runs one Wasm module for tools/lanes and reports its exit status (mod 256)
// or "trap" when the engine traps.
//
// Modes:
//   - Default (`run.mjs module.wasm`): prints only the status on stdout
//     (matching existing callers such as wasip1_cli_test.go and release
//     qualification scripts) and forwards all WASI fd_write output to stderr.
//   - Structured (`run.mjs --json [--max-stdout N] module.wasm`): captures WASI
//     fd_write bytes for fd 1 (stdout) separately up to N bytes (default 1 MiB),
//     forwards other descriptors (e.g. stderr) to process.stderr, and prints a
//     single JSON object on stdout:
//       {"status":"0","captures_stdout":true,"stdout_base64":"...","stdout_truncated":false}
//
// Two module shapes are accepted:
//   - Oak's direct core/wasm32 output: no imports; main() returns the status.
//   - A WASI command (Oak's C compiled for wasm32-wasi): _start runs main and
//     calls proc_exit. The host is minimal and stated: an empty environment,
//     no arguments, fd_write, proc_exit. Any other import returns ENOSYS (52),
//     so a program that needs more fails visibly.
//     (wasi-libc initializes the environment before main and exits with
//     EX_OSERR, 71, when that fails: Oak's measured constants read getenv.)
//     WASI preview 1: https://github.com/WebAssembly/WASI/blob/main/legacy/preview1/docs.md
import { Buffer } from "node:buffer";
import fs from "node:fs";

const argv = process.argv.slice(2);
let jsonMode = false;
let maxStdout = 1024 * 1024;
let modulePath = null;

for (let i = 0; i < argv.length; i++) {
  if (argv[i] === "--json") {
    jsonMode = true;
  } else if (argv[i] === "--max-stdout" && i + 1 < argv.length) {
    const parsed = Number(argv[++i]);
    if (!Number.isFinite(parsed) || parsed < 0) {
      process.stderr.write(`invalid --max-stdout: ${argv[i]}\n`);
      process.exit(2);
    }
    maxStdout = Math.floor(parsed);
  } else {
    modulePath = argv[i];
  }
}

if (!modulePath) {
  process.stderr.write("usage: run.mjs [--json] [--max-stdout bytes] module.wasm\n");
  process.exit(2);
}

const bytes = fs.readFileSync(modulePath);
const module = await WebAssembly.compile(bytes);

class Exit {
  constructor(code) { this.code = code; }
}

let memory;
const stdoutChunks = [];
let stdoutLen = 0;
let stdoutTruncated = false;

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
      if (jsonMode && fd === 1) {
        const remaining = maxStdout - stdoutLen;
        if (remaining > 0) {
          const take = Math.min(len, remaining);
          // Copy out of Wasm linear memory before subsequent writes or memory.grow mutate it.
          stdoutChunks.push(chunk.slice(0, take));
          stdoutLen += take;
        }
        if (len > remaining) {
          stdoutTruncated = true;
        }
      } else {
        process.stderr.write(chunk); // in plain mode stdout carries only the status
      }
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

const emit = (resultStatus) => {
  const text = String(resultStatus);
  if (!jsonMode) {
    // Write as a string so Deno never wraps numeric statuses in ANSI colors.
    process.stdout.write(text + "\n");
    return;
  }
  const payload = {
    status: text,
    captures_stdout: true,
    stdout_base64: Buffer.concat(stdoutChunks, stdoutLen).toString("base64"),
    stdout_truncated: stdoutTruncated,
  };
  process.stdout.write(JSON.stringify(payload) + "\n");
};

try {
  const instance = await WebAssembly.instantiate(module, imports);
  memory = instance.exports.memory;
  if (typeof instance.exports._start === "function") {
    instance.exports._start();
    emit(0);
  } else if (typeof instance.exports.main === "function") {
    const r = instance.exports.main();
    emit(r === undefined ? 0 : status(r));
  } else {
    emit("nomain");
  }
} catch (e) {
  if (e instanceof Exit) {
    emit(status(e.code));
  } else {
    console.error(String(e));
    emit("trap");
  }
}
