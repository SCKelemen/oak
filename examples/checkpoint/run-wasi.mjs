import { readFileSync } from "node:fs";
import { WASI } from "node:wasi";

const [modulePath, ...args] = process.argv.slice(2);
const wasi = new WASI({
  version: "preview1",
  args: ["checkpoint", ...args],
  preopens: { ".": process.cwd() },
  env: Object.fromEntries(["CHECKPOINT_STOP_AT", "CHECKPOINT_FAIL_AT"]
    .filter(key => process.env[key]).map(key => [key, process.env[key]])),
});
const module = new WebAssembly.Module(readFileSync(modulePath));
const instance = new WebAssembly.Instance(module, wasi.getImportObject());
process.exitCode = wasi.start(instance);
