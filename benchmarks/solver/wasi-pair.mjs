import { closeSync, mkdtempSync, openSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { WASI } from "node:wasi";

const [before, after, frame, checkedOutput, checkedAfter = checkedOutput] = process.argv.slice(2);
if (!before || !after || !frame || !checkedOutput) {
  throw new Error("usage: node wasi-pair.mjs before.wasm after.wasm formula.frame checked-before.out [checked-after.out]");
}
const modules = [before, after].map(path => new WebAssembly.Module(readFileSync(path)));
const outputs = [checkedOutput, checkedAfter].map(path => readFileSync(path));
const dir = mkdtempSync(join(tmpdir(), "oak-wasi-bench-"));
const output = join(dir, "stdout");

function sample(module, expected) {
  const stdin = openSync(frame, "r");
  try {
    const stdout = openSync(output, "w");
    try {
      const wasi = new WASI({ version: "preview1", args: ["solver.wasm", "sat"], env: {}, preopens: {}, stdin, stdout });
      const cpu = process.cpuUsage();
      const start = process.hrtime.bigint();
      const instance = new WebAssembly.Instance(module, wasi.getImportObject());
      const status = wasi.start(instance);
      const elapsed = Number(process.hrtime.bigint() - start);
      const used = process.cpuUsage(cpu);
      if (status !== 0 || !readFileSync(output).equals(expected)) {
        throw new Error("WASI solver output disagrees with the checked result");
      }
      return [elapsed, used.user + used.system];
    } finally {
      closeSync(stdout);
    }
  } finally {
    closeSync(stdin);
  }
}

try {
  const samples = [[], []];
  for (let round = 0; round < 16; round++) {
    for (const index of round % 2 === 0 ? [0, 1] : [1, 0]) {
      const observation = sample(modules[index], outputs[index]);
      if (round >= 4) samples[index].push(observation);
    }
  }
  console.log(JSON.stringify({ node: process.version, units: ["wall_ns", "cpu_us"], before: samples[0], after: samples[1] }));
} finally {
  rmSync(dir, { recursive: true, force: true });
}
