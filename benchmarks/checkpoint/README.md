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

## Repeated requests through a WASI reactor

At `59a78ba8`, a worker can open a Checkpoint handle and use it across requests. The measurements below cover the public binding, payload copy, Oak record processing and filesystem operations. Each put completes the file and directory syncs. Each get reads and validates the file. Each row contains 100 checked 4 KiB put/get pairs. The macOS store used APFS on an Apple M5 Max. The Linux store used ext4 in a four-vCPU Debian 12 ARM64 VM on the same machine. Other workloads were active.

| Host | Interface | Put p50 | Put p99 | Get p50 | Get p99 |
| --- | --- | ---: | ---: | ---: | ---: |
| macOS ARM64 | Native command | 9.74 ms | 22.58 ms | 5.819 ms | 15.38 ms |
| macOS ARM64 | Node 26 command | 93.72 ms | 193.85 ms | 80.944 ms | 147.94 ms |
| macOS ARM64 | Node 26 reactor | 12.84 ms | 31.12 ms | 0.124 ms | 0.38 ms |
| macOS ARM64 | Wasmtime 51 reactor | 6.29 ms | 31.31 ms | 0.508 ms | 23.58 ms |
| Linux ARM64 | Native command | 1.98 ms | 12.79 ms | 0.349 ms | 0.69 ms |
| Linux ARM64 | Node 22 command | 61.34 ms | 277.32 ms | 56.187 ms | 295.18 ms |
| Linux ARM64 | Node 22 reactor | 0.96 ms | 2.06 ms | 0.043 ms | 0.15 ms |
| Linux ARM64 | Wasmtime 51 reactor | 1.23 ms | 2.48 ms | 0.377 ms | 2.27 ms |

Each release build measures the cold and repeated Node paths on the same host. The repeated-read median must be at most one quarter of the cold median. Wasmtime's macOS get p99 reached 23.58 ms in this run. The reports include individual observations and the first handle-open time. [Raw samples, build identities and release checksums](2026-11-28-reactor.json)

The two builds produced byte-identical command modules and byte-identical reactors. Each of the six native and reactor interfaces wrote a record that all six could read, using unchanged committed bytes copied between the hosts' local filesystems. A separate experiment with both operating systems accessing a single live Lima VirtioFS directory encountered a stale guest lookup after a host rename. Use local stores and transfer committed records between hosts.

A second qualification at `868b678f` produced identical bytes for each native executable, the WASI command, and the reactor. Both installed archives passed again on each host, including upgrades from `59a78ba8` and all 36 writer/reader combinations. Under heavier concurrent host load, repeated Node reads measured 0.147 ms p50 and 5.52 ms p99 on macOS and 0.066 ms p50 and 0.27 ms p99 on Linux. One-shot Node reads on the same runs measured 367.42 ms and 149.59 ms p50 respectively. Each release's checksummed JSON reports retain every sample.

## Native upgrade performance

When the qualification has a previous native binary, it runs both installed
commands on the same store with the same 4 KiB payloads. The two binaries
alternate first position over 100 put/get pairs each. The report includes
every child-process CPU observation, including process startup, and the
candidate-to-previous ratio for each operation. The gate permits each CPU
median to increase by up to 40%. Wall times and peak RSS are recorded
separately. In same-binary controls on an Apple M5 Max, ten macOS rounds
ranged from 0.97× to 1.03× and sixteen Debian ARM64 VM rounds ranged
from 0.91× to 1.11× across the two operations.

## Portable CRC-32C in the WASI reactor

The portable checksum processes four bytes per table lookup group. The
Checkpoint reactor grew from 14,771 to 17,248 bytes. Wasmtime 51 measured
the following instruction fuel for a read through the same open handle on
both macOS ARM64 and Linux ARM64.

| Payload bytes | Byte-table fuel | Four-byte-table fuel |
| ---: | ---: | ---: |
| 512 | 15,663 | 12,207 |
| 4,096 | 81,906 | 53,874 |

The comparison checked the on-disk header and payload against an independent
bit-by-bit Castagnoli checksum and read the record back at 225 payload sizes.
The runtime tests also compare the ARM64 hardware path with the portable path.
The Wasmtime release check limits a verified 4 KiB read to 70,000 fuel.

## Opening a Wasmtime handle in a running Python worker

Reusing compiled module bytes reduced the median CPU cost of opening a
handle, reading and checking a three-byte record, and closing the handle.
Each group opened ten handles and alternated between two directories with
different contents. Sixteen paired groups followed one warmup group.
Compilation on the first open is outside these warm measurements.

| Wasmtime 51 host | Compile each open | Reuse compiled code |
| --- | ---: | ---: |
| macOS ARM64 | 10.30 ms | 0.46 ms |
| Linux ARM64 | 10.06 ms | 1.10 ms |
