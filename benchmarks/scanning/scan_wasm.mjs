import { readFileSync } from "node:fs";

const [modulePath, inputPath] = process.argv.slice(2);
if (!modulePath || !inputPath) throw Error("Usage: node scan_wasm.mjs scanner.wasm input.bin");
const module = new WebAssembly.Module(readFileSync(modulePath));
if (WebAssembly.Module.imports(module).length) throw Error("Expected an import-free module");
const scanner = new WebAssembly.Instance(module).exports;
if (scanner.main() !== 0) throw Error("Scanner self-test failed");

const input = readFileSync(inputPath);
if (input.length !== 64 * 1024 * 1024) throw Error("Expected the 64 MiB gen_input.c corpus");
const base = scanner.__heap_base.value;
const extraPages = Math.ceil((base + input.length - scanner.memory.buffer.byteLength) / 65536);
if (extraPages > 0) scanner.memory.grow(extraPages);
new Uint8Array(scanner.memory.buffer).set(input, base);

const samples = [];
for (let i = 0; i < 7; i++) {
  const start = performance.now();
  const count = scanner.http_count(base, input.length);
  const elapsed = performance.now() - start;
  if (count !== 16451) throw Error(`Expected 16451 matches, got ${count}`);
  if (i >= 2) samples.push(elapsed);
}
samples.sort((a, b) => a - b);
const median = samples[2];
console.log(`${process.version} ${process.platform}/${process.arch}, 16451 matches, ${median.toFixed(2)} ms, ${(64000 / median).toFixed(0)} MiB/s`);
