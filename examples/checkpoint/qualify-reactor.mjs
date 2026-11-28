// Qualify the Node binding from the extracted WASI archive.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { WASI } from "node:wasi";

const [bundle, native, report, cliReport] = process.argv.slice(2);
const { openCheckpoint, CheckpointError } = await import(pathToFileURL(resolve(bundle, "checkpoint.mjs")));
const binary = readFileSync(join(bundle, "checkpoint-reactor.wasm"));
const root = mkdtempSync(join(tmpdir(), "checkpoint-"));
const directory = join(root, "store");
mkdirSync(directory);
const path = join(directory, "checkpoint.v1");
const status = (code) => (error) => error instanceof CheckpointError && error.status === code;
const now = process.hrtime.bigint;
const start = now();
const handle = openCheckpoint(directory);
const openNs = Number(now() - start);

function summarize(samples) {
  const sorted = samples.toSorted((a, b) => a - b);
  return { p50_ms: sorted[49] / 1e6, p99_ms: sorted[98] / 1e6, samples_wall_ns: samples };
}

try {
  assert.throws(() => handle.get(), status(3));
  handle.put(Buffer.from("123456789"));
  const golden = Buffer.from("4f414b3109000000839206e3313233343536373839", "hex");
  assert.deepEqual(readFileSync(path), golden);
  const snapshot = handle.get();
  for (const n of [0, 1, 55, 56, 57, 4096]) {
    const value = new Uint8Array(n).fill(0xed);
    handle.put(value);
    assert.deepEqual(handle.get(), value);
  }
  assert.throws(() => handle.put(new Uint8Array(4097)), status(2));
  assert.deepEqual(handle.get(), new Uint8Array(4096).fill(0xed));
  assert.equal(Buffer.from(snapshot).toString(), "123456789");
  const damaged = Buffer.from(golden);
  damaged[8] ^= 1;
  writeFileSync(path, damaged);
  assert.throws(() => handle.get(), status(4));
  execFileSync(native, ["put"], { cwd: directory, input: "native" });
  assert.equal(Buffer.from(handle.get()).toString(), "native");
  const peer = openCheckpoint(directory);
  try {
    peer.put(Buffer.from("peer"));
    assert.equal(Buffer.from(handle.get()).toString(), "peer");
    assert.equal(execFileSync(native, ["get"], { cwd: directory }).toString(), "peer");
  } finally {
    peer.close();
  }

  // Check the public reactor ABI independently of the binding's length check.
  const wasi = new WASI({ version: "preview1", preopens: { ".": directory } });
  const instance = new WebAssembly.Instance(new WebAssembly.Module(binary), wasi.getImportObject());
  wasi.initialize(instance);
  assert.equal(instance.exports.checkpoint_capacity(), 4096);
  assert.equal(instance.exports.checkpoint_put_bytes(-1), 2);
  assert.equal(Buffer.from(handle.get()).toString(), "peer");

  const put = [], get = [];
  for (let i = 0; i < 100; i++) {
    const value = new Uint8Array(4096).fill(i);
    const begin = now();
    handle.put(value);
    const middle = now();
    const result = handle.get();
    const end = now();
    assert.deepEqual(result, value);
    put.push(Number(middle - begin));
    get.push(Number(end - middle));
  }
  const timings = { put: summarize(put), get: summarize(get) };
  const coldGetMs = JSON.parse(readFileSync(cliReport, "utf8")).timings.get.p50_ms;
  assert.ok(timings.get.p50_ms <= coldGetMs / 4,
    `repeated get p50 ${timings.get.p50_ms} ms exceeds one quarter of command p50 ${coldGetMs} ms`);
  renameSync(directory, join(root, "moved"));
  mkdirSync(directory);
  assert.throws(() => handle.put(snapshot), status(1));
  assert.throws(() => handle.get(), status(1));
  assert.equal(existsSync(path), false);
  handle.close();
  handle.close();
  assert.throws(() => handle.get(), /closed/);
  assert.throws(() => handle.put(snapshot), /closed/);
  writeFileSync(report, JSON.stringify({
    engine: process.version, host: process.platform, arch: process.arch, open_ns: openNs,
    sha256: createHash("sha256").update(binary).digest("hex"), payload_bytes: 4096,
    samples_per_operation: put.length, cold_get_p50_ms: coldGetMs, timings,
  }, null, 2) + "\n");
} finally {
  handle.close();
  rmSync(root, { recursive: true });
}
