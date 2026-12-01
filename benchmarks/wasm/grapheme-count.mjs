import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { arch, cpus, platform, release } from "node:os";

const paths = process.argv.slice(2);
if (paths.length !== 2) throw Error("usage: node grapheme-count.mjs before.wasm after.wasm");

function load(path) {
  const bytes = readFileSync(path);
  const module = new WebAssembly.Module(bytes);
  const { memory, __heap_base, bench_count } = new WebAssembly.Instance(module).exports;
  const offset = __heap_base.value;
  if (offset + 65536 > memory.buffer.byteLength) memory.grow(1);
  return { bytes, memory, offset, bench_count };
}

const guests = paths.map(load);
const result = {
  host: {platform: platform(), release: release(), arch: arch(), cpu: cpus()[0].model, node: process.version},
  modules: guests.map(({bytes}) => ({size: bytes.length, sha256: createHash("sha256").update(bytes).digest("hex")})),
  unit: "calling-thread CPU microseconds per count",
  callsPerSample: 16,
  cases: {},
};
const patterns = [
  ["ascii_crlf", "ready 12345678\r\n", 15],
  ["mixed", "ok e\u0301 🇺🇸!\r\n", 8],
  ["cjk", "世界", 2],
  ["emoji_zwj", "👨‍👩", 1],
];
for (const [name, pattern, clusters] of patterns) {
  const copies = Math.floor(65536 / Buffer.byteLength(pattern));
  const input = Buffer.from(pattern.repeat(copies));
  for (const {memory, offset} of guests) new Uint8Array(memory.buffer).set(input, offset);
  const pairs = [];
  for (let i = 0; i < 21; i++) {
    const pair = [];
    for (const k of [i % 2, 1 - i % 2]) {
      const guest = guests[k];
      const start = process.threadCpuUsage();
      let count = 0;
      for (let j = 0; j < result.callsPerSample; j++) count += guest.bench_count(guest.offset, input.length);
      const {user, system} = process.threadCpuUsage(start);
      if (count !== result.callsPerSample * copies * clusters) throw Error("incorrect count for " + name);
      pair[k] = (user + system) / result.callsPerSample;
    }
    if (i >= 6) pairs.push(pair);
  }
  result.cases[name] = {bytes: input.length, clusters: copies * clusters, pairs};
}
console.log(JSON.stringify(result, null, 2));
