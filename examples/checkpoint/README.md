# Checkpoint

Checkpoint stores one binary value of up to 4 KiB. A producer runs `checkpoint put` to replace the value using stdin. A consumer runs `checkpoint get` to read it on stdout. The current directory selects the store. This works for a job cursor, a restart token, or a small application snapshot.

## Run an installed build

Extract the archive for macOS ARM64, Linux ARM64, or WASI. Verify the release files with `shasum -a 256 -c SHA256SUMS` in the directory containing the archives and reports. The native archive contains the executable. The WASI archive contains a Preview 1 command, a reusable reactor, and Node and Wasmtime bindings for both. BUILD-INFO identifies the source revision and build tools.

From the extracted native archive, try a new, private store.

```sh
checkpoint="$PWD/checkpoint"
store=$(mktemp -d)
(cd "$store" && printf 'offset=417' | "$checkpoint" put)
(cd "$store" && "$checkpoint" get)
```

From the extracted WASI archive, Node 22 or later can open the same store. Only its working directory is preopened for the guest.

```sh
runner="$PWD/run-wasi.mjs"
module="$PWD/checkpoint.wasm"
(cd "$store" && node --no-warnings "$runner" "$module" get)
```

The Wasmtime launcher uses the Python package `wasmtime==51.0.0`. With it installed, run the same module from the same store.

```sh
wasmtime_runner="$PWD/run-wasmtime.py"
(cd "$store" && python3 "$wasmtime_runner" "$module" get)
```

## Repeated requests from one process

For a service or worker, open a store once and reuse its Wasm instance. Each get reads the current file, validates it, and returns an independent copy. Each put completes the same publication and sync steps as the CLI. All interfaces can share a store. Set `CHECKPOINT_DIR` to an existing private directory.

An ES module next to the extracted Node binding can use the following code.

```js
import { openCheckpoint } from "./checkpoint.mjs";

const store = openCheckpoint(process.env.CHECKPOINT_DIR);
try {
  store.put(new TextEncoder().encode("offset=417"));
  console.log(new TextDecoder().decode(store.get()));
} finally {
  store.close();
}
```

A Python worker can use the extracted binding on its module search path with `wasmtime==51.0.0` installed. Reopening the same module bytes reuses the compiled code. Each handle has its own Wasmtime store, memory, and preopened directory.

```python
import os
from checkpoint_wasmtime import Checkpoint

with Checkpoint(os.environ["CHECKPOINT_DIR"]) as store:
    store.put(b"offset=417")
    print(store.get().decode())
```

Operations are synchronous. The Python handle serializes calls from multiple threads. Both bindings raise `CheckpointError` with a numeric `status` from the table below for application errors. Keep the store path stable during each operation. If the directory moves or its path points to a different directory between requests, operations return I/O status 1. Close and reopen the handle to select the new store.

## Commit and recovery

Use a private directory on a local filesystem that supports exclusive creation, atomic same-directory rename, and syncing files and directories. Each writer creates a separate staging file, writes and syncs it, closes it, renames it to `checkpoint.v1`, then syncs the directory. macOS native builds use `F_FULLFSYNC` for the data file. The Node WASI host provides both sync operations. Wasmtime 51's Preview 1 implementation accepts file sync on regular files. When it refuses the final directory sync, the supplied Wasmtime bindings sync the same pinned directory before reporting success. A bare Wasmtime invocation can return status 5 after publication. Keep the directory private because the WASI host controls created-file permissions.

Readers validate a single opened file and see a complete old or new value. Concurrent successful writes replace each other in rename order. Repeating a put with the same bytes gives the same stored value. A retry can supersede an intervening writer. The interface provides unconditional replacement.

| Exit | Meaning |
| --- | --- |
| 0 | Get wrote the value, or put completed the file and directory syncs. An empty value is valid. |
| 1 | I/O failed. A put stopped before publication. |
| 2 | Invalid command or payload over 4096 bytes. |
| 3 | Get found no checkpoint. |
| 4 | Get rejected the file's version, size, or checksum before emitting any payload. |
| 5 | Rename succeeded and the directory sync failed. The new value is visible and its crash durability is uncertain. Read the current value before deciding whether to retry. |

After an unacknowledged put, restart and get the current value. A writer killed before rename can leave a `.checkpoint-*` file. Readers ignore it. Remove these staging files only while all writers are stopped. To back up a live store, save a successful get. Restore its bytes with put. CRC-32C detects accidental damage. Keep backups for media failure.

## Format and compatibility

V1 starts with the four ASCII bytes `OAK1`, then the payload length and CRC-32C as little-endian 32-bit integers, then exactly the payload. For `123456789`, the header is `4f414b3109000000839206e3`. All three targets read and write this format. Future releases can use a previously shipped executable in both upgrade directions through `CHECKPOINT_PREVIOUS`.

## Build and qualify

From the Oak repository root, use the Go toolchain in `go.mod`, a native C compiler, Zig 0.15.2, Python 3.9 or later, and Node 22 or later. The native build links an Oak-generated ARM64 object with the POSIX file adapter. The WASI build compiles Oak's emitted C with Zig and WASI libc. Record handling and validation use the same Oak source and the Oak endian and hash packages.

```sh
sh examples/checkpoint/build.sh native build/checkpoint/checkpoint
sh examples/checkpoint/build.sh wasi build/checkpoint/checkpoint.wasm
sh examples/checkpoint/release.sh
```

The release script builds both archives on the current ARM64 host, extracts them, and tests the installed commands and reactor bindings. CI also runs the Wasmtime suite on both hosts and tests upgrades from the preceding revision whenever it contains Checkpoint. Set `CHECKPOINT_WASMTIME_PYTHON` to the Python executable with Wasmtime installed to repeat that suite locally. By default it checks replacement and rollback between native and WASI. Set `CHECKPOINT_PREVIOUS` to an absolute path to an earlier native or WASI binary to test that upgrade as well. Results, archives, and checksums appear under `build/checkpoint/macos-arm64` or `build/checkpoint/linux-arm64`.

Qualification checks independent v1 bytes, binary and empty values, size limits, damaged records, concurrent readers and writers, and actual process kills after a partial write and immediately before file sync, rename, and directory sync. A separate instrumented executable pauses at each boundary and injects I/O errors. The public executable recovers the store. These tests exercise process failure. Device power-loss guarantees depend on the filesystem, hardware, and WASI host. The concurrent check gives each reader or writer 30 seconds. Set `CHECKPOINT_CONCURRENCY_TIMEOUT` to a positive number of seconds when qualifying on shared storage. The report records this setting.

Each CLI performance report records 100 fresh, checked 4 KiB puts and gets, median and p99 wall latency, and peak child RSS. The clock includes process launch, file I/O, and exit. WASI numbers include Node launch and module instantiation. Compare measurements from the same host and filesystem when setting an application latency budget.

The reactor reports record initial handle-open time separately and time 100 durable 4 KiB puts and 100 validated gets through one live handle. The clock covers the public binding, including the payload copy, filesystem operations and Oak execution. The release check requires the median repeated Node get to take at most one quarter of the median one-shot Node get on the same host and filesystem. Raw samples and p50 and p99 latency for each host and engine are included in the release checksums.
