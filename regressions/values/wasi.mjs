// Runs one program of the value differential that was built for
// wasip1/wasm32, under Node, for the `wasip1` lane (README.md).
//
//   node wasi.mjs program.wasm 0-399,520-2499
//
// The second argument is the rows the program prints, as ranges of row
// numbers. The program prints a line for each row from the row it is given
// as its argument. When it traps (Oak's trap is `unreachable` here), the row
// after the last line is the one that trapped: this script prints `trap`
// and runs the program again from the row after that, in the same process.
// Standard output is the program's lines and the `trap` lines, in order.
//
// The host is the minimal one of tools/lanes/run.mjs with two additions the
// program needs: its argument, and standard output apart from standard
// error. Any import it does not name returns ENOSYS (52).
// WASI preview 1: https://github.com/WebAssembly/WASI/blob/main/legacy/preview1/docs.md
import fs from "node:fs";

const [file, ranges] = process.argv.slice(2);
if (!file || !ranges) {
  console.error("usage: node wasi.mjs program.wasm first-last[,first-last...]");
  process.exit(2);
}
const rows = [];
for (const range of ranges.split(",")) {
  const [first, last] = range.split("-").map(Number);
  for (let row = first; row <= last; row++) rows.push(row);
}
const module = await WebAssembly.compile(fs.readFileSync(file));

class Exit {
  constructor(code) { this.code = code; }
}

// run starts the program at a row and returns what it printed and how it
// ended: "exit" or "trap".
async function run(start) {
  const args = ["program", String(start)].map((text) => new TextEncoder().encode(text + "\0"));
  let memory;
  let printed = "";
  const decoder = new TextDecoder();
  const wasi = {
    proc_exit(code) { throw new Exit(code); },
    environ_sizes_get(countPtr, sizePtr) {
      const view = new DataView(memory.buffer);
      view.setUint32(countPtr, 0, true);
      view.setUint32(sizePtr, 0, true);
      return 0;
    },
    environ_get() { return 0; },
    args_sizes_get(countPtr, sizePtr) {
      const view = new DataView(memory.buffer);
      view.setUint32(countPtr, args.length, true);
      view.setUint32(sizePtr, args.reduce((n, arg) => n + arg.length, 0), true);
      return 0;
    },
    args_get(argvPtr, bufPtr) {
      const view = new DataView(memory.buffer);
      for (const arg of args) {
        view.setUint32(argvPtr, bufPtr, true);
        new Uint8Array(memory.buffer, bufPtr, arg.length).set(arg);
        argvPtr += 4;
        bufPtr += arg.length;
      }
      return 0;
    },
    fd_write(fd, iovs, iovsLen, nwritten) {
      const view = new DataView(memory.buffer);
      let written = 0;
      for (let i = 0; i < iovsLen; i++) {
        const base = view.getUint32(iovs + i * 8, true);
        const len = view.getUint32(iovs + i * 8 + 4, true);
        const chunk = new Uint8Array(memory.buffer, base, len);
        if (fd === 1) {
          printed += decoder.decode(chunk, { stream: true });
        } else {
          process.stderr.write(chunk);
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
  let end = "exit";
  try {
    const instance = await WebAssembly.instantiate(module, imports);
    memory = instance.exports.memory;
    instance.exports._start();
  } catch (e) {
    if (e instanceof Exit) {
      if (e.code !== 0) throw new Error(`the program exited with status ${e.code}`);
    } else if (e instanceof WebAssembly.RuntimeError) {
      end = "trap";
    } else {
      throw e;
    }
  }
  return { printed, end };
}

let next = 0; // the index in rows of the row that comes next
while (next < rows.length) {
  const { printed, end } = await run(rows[next]);
  process.stdout.write(printed);
  next += printed.split("\n").filter((line) => line !== "").length;
  if (end === "trap") {
    if (next >= rows.length) throw new Error("the program trapped after its last row");
    process.stdout.write("trap\n");
    next++;
  } else if (next < rows.length) {
    throw new Error(`the program ended before row ${rows[next]}`);
  }
}
