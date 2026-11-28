# Checkpoint application qualification

The releases built from `3d5207b0` passed the format, failure, concurrency, restart, upgrade, and rollback checks on macOS and Linux ARM64. The same Wasm bytes passed on Node and Wasmtime on both hosts. A separate run used each of the four launch paths to write a single store, then read each replacement through all four paths. The packaged Linux executable also matched a build made entirely on Linux with Go 1.27.1. [Application and reproduction instructions](../../examples/checkpoint/README.md)

## End-to-end latency

Each measurement includes launching a command, processing a 4 KiB value and exiting. A successful put includes the file and directory syncs. Every measured get was checked against the preceding put. The host was an Apple M5 Max running other workloads. Linux ran inside Docker Desktop on that machine. These results describe the observed installations and load.

| Host and executable | Put p50 | Put p99 | Get p50 | Get p99 |
| --- | ---: | ---: | ---: | ---: |
| macOS ARM64 native | 13.59 ms | 38.86 ms | 8.52 ms | 26.80 ms |
| Linux ARM64 native | 28.84 ms | 114.32 ms | 0.98 ms | 34.12 ms |
| macOS, WASI on Node 26 | 366.84 ms | 1,023.84 ms | 326.74 ms | 762.35 ms |
| Linux, WASI on Node 22 | 588.77 ms | 2,910.78 ms | 602.95 ms | 3,729.95 ms |

Each row has 100 observations per operation. The WASI timings include a fresh Node process and compilation of the module on every command. Wasmtime ran the correctness and failure checks. The record includes peak child RSS from `wait4`. On Linux this measurement can include the launcher's resident pages at exec, so it is an upper bound for the small native process. [Raw samples, toolchain identities and artifact hashes](2026-11-28.json)
