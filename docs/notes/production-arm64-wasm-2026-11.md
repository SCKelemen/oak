# Production readiness: darwin/arm64, linux/arm64 and Wasm

Opened 2026-11-28. This note sets the bar Oak must meet to be called
production ready on three targets, records where each target stands, and
orders the work. It complements [STATUS](../spec/STATUS.md) (what exists),
[STABILITY](../spec/STABILITY.md) (what will stay) and the
[target matrix](../targets.md); the Wasm-specific milestones stay in the
[Wasm/WASI/browser roadmap](wasm-wasi-browser-2026-09.md).

The three targets are darwin/arm64 and linux/arm64 native executables, and
WebAssembly: WASI preview 1 command modules for servers and CLIs, and core
modules for embedding. amd64, RV64, the freestanding boards and the Component
Model are out of scope for this bar; they keep their current status.

## The bar

A target is production ready when every gate below holds for it.

| Gate | Requirement |
| --- | --- |
| G1 Target CI | Tests run on the target's own hardware or engine for the newest commit of `specification` and in a nightly full run, and a test gated to that target cannot pass by skipping there. |
| G2 Agreement | The lane matrix (`tools/lanes`) runs in CI, and every lane that runs a corpus program agrees with the C reference lane. |
| G3 Known failures | Every known failure or excluded test is listed with its reason (`tools/hosttests`), and the list is empty for a release. |
| G4 Releases | Semver tags, release notes, and checksummed `oak` binaries for darwin/arm64 and linux/arm64 built from the tag; `oak version` reports the tag. |
| G5 Compatibility | A written policy covering the frozen language surfaces, the CLI, the standard library API and the `oak.mod` format; each release records its promotions and breaking changes, with a migration note for every breaking change ([STABILITY](../spec/STABILITY.md) §"The three marks"). |
| G6 Hosted runtime | What a CLI or service needs: arguments, environment, exit status, stdio, files, clocks, randomness, and memory beyond caller buffers, on all three targets (through WASI preview 1 on Wasm). |
| G7 Standard library | A frozen, documented v1 package cut ([75-standard-library](../spec/75-standard-library.md)). |
| G8 Diagnostics and tooling | Stable codes for parser, type and effect diagnostics; DWARF line tables for native executables; the language server's basic features ([115-tooling](../spec/115-tooling.md) §4). |
| G9 Performance | Benchmarks on target hardware with regression thresholds in CI. |

The verified native profile is Oak's distinguishing evidence, not a gate:
production means the default build is correct, tested and supported on the
target. Verified-profile coverage keeps growing on its own track
([94-assembler](../spec/94-assembler.md) §9).

## Where each target stands (2026-11-29)

| Target | Backends | CI on the target | Largest gaps |
| --- | --- | --- | --- |
| darwin/arm64 | Host C compiler, native AArch64 with C fallback, Oak-linked Mach-O executables (#805) | `arm64-hosts.yml` runs host-gated tests on `macos-15`. `checkpoint.yml` qualifies the installed application. | Whole-solver native build (G3), G4–G9 |
| linux/arm64 | Host C compiler, native AArch64, Oak-linked static ELF | `arm64-hosts.yml` runs host-gated tests on `ubuntu-24.04-arm`. `checkpoint.yml` qualifies the installed application. | Whole-solver native build (G3), G4–G9 |
| Wasm | Direct scalar Core Wasm, including fixed arrays of up to 64 scalar leaves, and hosted WASI preview 1 through the C backend | Node executes the direct output. Node and Wasmtime execute WASI applications and the packaged Oak solver. | Spans and general linear memory in the direct emitter, the frozen package cut and broader performance gates |

Checkpoint passed native and WASI qualification on macOS and Linux ARM64.
All 36 writer/reader combinations exchanged the same records. The release
workflow also builds the native program and the WASI reactor using each
extracted compiler archive and exchanges binary records in both directions.
The application workflow measures repeated WASI reads and compares native
CPU time for each operation with the previous executable.
[Application measurements](../../benchmarks/checkpoint/README.md) ·
[Archive qualification](../RELEASING.md)

The default self-hosted solver passed agreement checks on both hosts. A solver built with nine functions selected for native ARM64 lowering also passed all 17 files in the shell agreement corpus on macOS and Debian. The checks cover the Go reference results, compiled witnesses and Lean projection. On this selection, computing the shared program fingerprint once reduced mean cold-build CPU time by 33.5% on macOS and 10.9% in the four-vCPU Linux VM. Each mean covers two builds per revision. [Compiler measurements](../../benchmarks/native/README.md#compiling-the-native-solver) and [solver runtime measurements](../../benchmarks/solver/README.md).

The unrestricted native build remains the open solver gate. In cold runs on macOS ARM64 and Debian ARM64, the first law file was still compiling the solver when the 45-minute per-run limit expired. The macOS timeout stack was in native candidate validation. On Linux, validation of three assembly candidates each for `cnf_emit_binary` and `cnf_emit_mux` took 16.9 and 17.1 minutes respectively. All six received witness-checked verdicts. Those two functions accounted for about 34 of the 45 minutes. An earlier macOS test shard also expired after spending 53 minutes on the build.

## Work, in order

| # | Workstream | First deliverable | Gates | State |
| --- | --- | --- | --- | --- |
| P0 | Test on the targets | `arm64-hosts.yml` runs every host-gated test on `ubuntu-24.04-arm` and `macos-15`, failing on a skip where the gates hold; the BLAKE3 update proof runs on both hosts, and the nine-function native solver runs on push, and the unrestricted solver has a dedicated nightly and manual workflow | G1, G3 | All four host compiler test groups completed locally on both ARM64 targets. On darwin/arm64 the escalated-budget replica proof peaked at 14.6 GB and swapped the 7 GB runner past the two-hour package timeout until the BDD engine's memory was bounded (#827), and the tampered-image check falls back to `codesign` where the host does not enforce signatures (#825) |
| P1 | Release engineering | Qualify both ARM64 archives on a tag, draft the notes and publish the first 0.x release | G4, G5 | Both archives and their checksums passed the [hosted release rehearsal](https://github.com/SCKelemen/oak/actions/runs/46201614182) at `9b5b5502`. Both extracted archives passed local qualification at `55efc954`, including the bundled WASI solver. The first tagged release is pending. |
| P2 | WASI as a target | Register `wasip1/wasm32` through the C backend and a wasi-libc toolchain, and run the end-to-end corpus under Wasmtime and Node in CI; `checkpoint.yml` and `tools/solver-wasi` show the path works | G1, G2, G6 | In progress: the target, `oak run` through Wasmtime, the `wasip1` lane and the `WASI preview 1 target` CI job |
| P3 | Linear memory in the direct emitter | Support arrays, spans and strings | G2 | Fixed arrays of 1–64 scalar leaves support dynamic reads and writes with full-width bounds checks. Spans, strings and general linear memory remain open. |
| P4 | Hosted runtime | An allocator over OS pages (`mmap`, `memory.grow`); arguments, environment and process exit; clocks; randomness ([120-io](../spec/120-io.md)) | G6 | In progress: process inputs, byte streams and entropy follow one deterministic pattern — portable value, native edge, simulated realization, freestanding hook ([host capabilities](host-capabilities-2026-11.md)); clocks build on WASI; memory comes from `pagesnative` at the edge, with failure plans in arenas |
| P5 | Standard library v1 | The package cut, option type naming and API documentation | G7 | The opt-in prelude accepts `Option[T]` and `Optional[T]` with the same representation and constructors. The v1 API freeze is open. |
| P6 | Frontend soundness | The type-system audit items T1–T6 ([audit](../type-system-v1-audit.md)); parser and type checker fuzzing in CI | G3 | Open |
| P7 | Diagnostics and tooling | Stable codes, DWARF line tables, language server completion | G8 | In progress: the core type and syntax errors carry stable codes (`OAK-T1001`–`OAK-T1503`, `OAK-P1001`–`OAK-P1006`, #824); specialized type errors still use the fallback code. `oak build --debug` writes DWARF line tables that map executables to Oak source through the C path (#828); the native backend's DWARF and language server completion are open. |
| P8 | Performance gates | Benchmarks with regression thresholds on ARM64 hardware | G9 | Checkpoint gates repeated WASI reads and paired native CPU time. The WASI solver gates Wasmtime fuel and memory against independently checked SAT/BDD results. Broader compiler and runtime thresholds remain open. |

P0 comes first because no other gate can be checked without it. P1 starts the
compatibility clock: STABILITY.md requires a surface to survive a release
before it is frozen, and no release exists yet. P2 is the shortest path to
production Wasm because it reuses the C backend that already runs the solver
and the checkpoint example under WASI; P3 replaces it with the direct emitter
as linear memory lands.

## Application and solver qualification

Checkpoint has a 4 KiB binary record format and independent native, Node and
Wasmtime readers. A local deployment rehearsal checked all 36 writer/reader
combinations across Darwin ARM64 and Linux ARM64. The archive check also builds
the application with the extracted compiler and reads records in both directions.
The full application job covers interruption, concurrent replacement, recovery
and upgrade. Its native upgrade check compares 100 paired samples with a 1.40×
CPU median limit. On both ARM64 hosts, a verified 4 KiB WASI reactor read used
53,874 Wasmtime 51 fuel after the portable CRC-32C change, down from 81,906.
The measured limit is 70,000. [Application benchmarks](../../benchmarks/checkpoint/README.md)

The WASI solver runs the 17-file backend agreement corpus. Its deterministic
performance checks exercise BDD and SAT inputs, independently validate SAT
models and refutations, and impose per-input fuel and memory limits. The raw
source frontend declines unsupported refinement declarations. The public CLI
can use the checked Go frontend and the Oak decision engine for these programs.
An unrestricted native solver build requires both ARM64 hosts to finish the
cold verifier and then execute the agreement corpus with that binary.
[Solver qualification](../spec/125-verification.md)

## CI policy

On each branch, a push workflow that has started runs to completion. GitHub
keeps one pending push per workflow and branch, replacing it when a newer
push arrives. The main CI matrix holds a single slot through its aggregate
checks so its shards report on the same commit. Pull requests supersede
earlier automatic validations on the same PR. Manual runs, reruns and
the existing nightly suites keep their independent groups.
`verification-poc.yml` retains its commit-message opt-in.

The Darwin host job reached its two-hour compiler package limit after 102 of
197 tests. Four shards now partition the discovered host tests by name. The
four longest completed tests in that run fall in different shards. The
`Native host tests (darwin/arm64)` check requires all four shard results,
and the nine-function solver corpus runs once per host.
The Linux job runs all four groups in sequence on one runner. In a Debian
ARM64 VM with 7.75 GiB of RAM, one process running the 197 compiler tests
was killed during the Stage 2 replica test even with a 3 GiB Go heap target.
All four groups completed with that target and zero OOM kills when started
as separate processes. A subsequent local single-process run in the same
7.75 GiB VM completed all 197 discovered tests in 40 minutes 34 seconds.
It recorded 193 passes, four host-inapplicable skips and zero OOM kills.

The **Full native solver** workflow runs nightly and can also be dispatched
with `gh workflow run native-solver.yml --ref specification`. On each ARM64
host it builds one test executable. Thirty-two jobs partition native functions by
source name and run the standard compiler and verifier, with up to two shards
running per host. Each completed shard uploads its results so a failed-job
retry can retain them. Candidate names appear in the log before verification
starts, including when the runner is interrupted.
A final job starts in a fresh directory, restores those results for the same
host and test executable, builds the solver with unrestricted native selection,
and runs every file in `TestOakShellAgreesNative`. Cache misses undergo normal
verification. A passing final job is the qualification result for that host.
After that job passes, CI retains its verdict files under the host name,
SHA-256 of the test executable and solver source digest. On a matching
run the final job builds the unrestricted solver and runs the full corpus
again using those verdicts. A cold build uses all 32 shards. When a shard
fails, a retry can resume the candidates it completed.

Update the State column as work lands, with the commit or PR that moved it.
