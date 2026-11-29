import { readFileSync } from "node:fs";

const [modulePath, inputPath, mode] = process.argv.slice(2);
if (!modulePath || !inputPath || (mode !== undefined && mode !== "--stream")) {
  throw Error("Usage: node scan_wasm.mjs scanner.wasm input.bin [--stream]");
}
const module = new WebAssembly.Module(readFileSync(modulePath));
if (WebAssembly.Module.imports(module).length) throw Error("Expected an import-free module");
const scanner = new WebAssembly.Instance(module).exports;
if (scanner.main() !== 0) throw Error("Scanner self-test failed");

const input = readFileSync(inputPath);
if (input.length !== 64 * 1024 * 1024) throw Error("Expected the 64 MiB gen_input.c corpus");
const base = scanner.__heap_base.value;
const carry = base + input.length;
const carrySize = 64 + 4; // LiteralsCarry.tail and its u32 length
const end = mode === "--stream" ? carry + carrySize : carry;
const extraPages = Math.ceil((end - scanner.memory.buffer.byteLength) / 65536);
if (extraPages > 0) scanner.memory.grow(extraPages);
const bytes = new Uint8Array(scanner.memory.buffer);
bytes.set(input, base);

function benchmark(label, length, expected, run, reset) {
  const samples = [];
  for (let i = 0; i < 7; i++) {
    reset?.();
    const start = performance.now();
    const count = run();
    const elapsed = performance.now() - start;
    if (count !== expected) throw Error(`Expected ${expected} matches, got ${count}`);
    if (i >= 2) samples.push(elapsed);
  }
  samples.sort((a, b) => a - b);
  const median = samples[2];
  const rate = length / (1024 * 1024) * 1000 / median;
  console.log(`${label}, ${expected} matches, ${median.toFixed(2)} ms, ${rate.toFixed(0)} MiB/s`);
}

benchmark(`${process.version} ${process.platform}/${process.arch}`, input.length, 16451,
  () => scanner.http_count(base, input.length));

if (mode === "--stream") {
  const length = 256 * 1024;
  const empty = scanner.http_carry();
  const initialCarry = bytes.slice(empty, empty + carrySize);
  for (const chunk of [16, 64, 1024]) {
    benchmark(`${chunk}-byte chunks`, length, 64, () => {
      let count = 0;
      for (let off = 0; off < length; off += chunk) {
        count += scanner.http_feed(carry, 1, base + off, chunk);
      }
      return count;
    }, () => bytes.set(initialCarry, carry));
  }
}
