# Host capabilities: one deterministic pattern for every host facility

Opened 2026-11-28 for plan item P4 ([production plan](production-arm64-wasm-2026-11.md),
gate G6). It applies the standard library's rule — "there is no ambient
standard-library authority … testing substitutes simulated realizations
without changing consumer source" ([75-standard-library](../spec/75-standard-library.md)
§12) — to every facility a hosted program needs, after surveying how other
languages expose them and how deterministic simulation testing (DST) is done
in practice.

## The pattern

The time port already had the shape; every facility now follows it.

| Part | Role | Effects |
| --- | --- | --- |
| Portable value (`time`, `process`, `buffer`, `crypto/drbg`, `random`) | A record and caller-owned storage, with pure operations. Library and application code take these and nothing else. | none |
| Native edge (`timenative`, `processnative`, `streamnative`, `entropynative`, `pagesnative`) | The one package that admits the host access, imported only by the platform layer (`main`), which fills or refreshes the values. | the facility's: `Os.Syscall`, `Host.Read`, `Host.Write`, `Host.Entropy`, `Memory.Allocate` |
| Simulated realization (`timesim`, `processsim`, `streamsim`, `entropysim`, `iosim`) | Drives the same values from the choice tape, with faults and a ledger. Pure Oak, so a `Sim` build admits it. | none |
| Freestanding realization (`timehost`, the weak `oak_host_read`/`oak_host_write`/`oak_host_entropy` hooks) | Reads the facility through hooks a kernel, firmware or emulator harness defines. | the facility's |

Rules:

1. **Functional core, imperative shell.** Inputs are read once at the edge into
   values (arguments and named environment variables into a `process.Inputs`
   snapshot; a refreshed `TimeSource`; a generator seeded from entropy), and
   streams are filled and drained at the edge around sans-I/O cores working on
   `buffer.Cursor`s.
2. **Effects are static.** A function that receives values carries no host
   effect, so a core or a simulation root can state `forbids { Host.Read,
   Host.Write, Host.Entropy, Os.Syscall }` and the compiler checks it
   transitively ([60-effects-allocation](../spec/60-effects-allocation.md) §2). This
   work found and fixed the one obstacle in the library: the SHA-256 and
   CRC-32C asm units had no effects clause, so no code that hashed could forbid
   anything.
3. **One tape.** Every simulated realization draws from the testing module's
   choice tape, so property tests, fuzzers and simulations steer the same
   decisions, and shrinking the tape shrinks the scenario. An exhausted tape
   reads as zero, and zero is the plainest choice everywhere: no arguments
   beyond the name, an unset variable, whole chunks, no faults, all-zero
   entropy.
4. **Faults are drawn, bounded and counted.** One roll in eight injects at
   most one enabled fault kind per call (`timesim`'s convention); the ledger
   records what fired for `testing_classify`.
5. **Pinned algorithms.** Generators are named and pinned (xoshiro256** with
   SplitMix64 seeding; HMAC_DRBG per NIST SP 800-90A), bit-exact across
   backends, so a seed reproduces a run anywhere.

## Facilities

| Facility | Portable | Native | Simulated | Freestanding | Notes |
| --- | --- | --- | --- | --- | --- |
| Arguments, environment | `process.Inputs` snapshot (bytes; zero-copy views via region-indexed returns) | `processnative_args`, `processnative_env(name)` over argv and getenv | `processsim`: argument shapes parsers mishandle, set/unset variables | none: no arguments, no environment | Variables are captured by name, not enumerated: portable to wasi-libc's lazy environment, and the program states what it reads |
| Standard streams | `buffer.Cursor` over caller storage; `stream.Transfer` and the `read_full`/`write_all`/copy machines ([122-stream](../spec/122-stream.md)) | `streamnative_fill/drain`, `streamnative_read/write` over read(2)/write | `streamsim`: short reads and writes, EIO, early end of input, as cursor counts or transfers | weak `oak_host_read`/`oak_host_write` | Sans-I/O cores; a full buffer is not the end of input; a transfer names the end, a failure and a stall instead of encoding them in a count |
| Entropy, generators | `crypto/drbg` (HMAC_DRBG), `random.Xoshiro` | `entropynative_fill`, `entropynative_drbg` over getentropy | `entropysim_fill` (draws per decision), `entropysim_drbg` (seeds), unavailability fault | weak `oak_host_entropy` (a hardware generator); fails when absent | The operating system only seeds |
| Clocks | `time.TimeSource` | `timenative` (generated `clock_gettime` shims; WASI since #817) | `timesim`: jumps, stalls, coarse, drift, bound breaks | `timehost` hooks | Monotonic never decreases; deadlines take it |
| Files | `io` port | `ionative` | `iosim`: torn and lost writes, errors | `oak_io_host_*` | Unchanged here |
| Memory | `arena` (offsets, with failure plans), `slab` over a caller span | `pagesnative_map/unmap` over mmap (macOS, Linux) and wasi-libc's allocator | `arena_failing`: fail after N successes; exhaustive and tape-drawn plans | weak `oak_host_pages_map/unmap` | The platform owns the region as a `Buffer[u8]`; code after setup can `forbids { Memory.Allocate }` |
| Threads | — | — | `sim_sched` | — | Oak creates no threads; a `Sim` build rejects atomics |

## How each kind of test uses it

- **Unit tests** build values directly: `inputs_add_arg`, `time_source_fixed`,
  a cursor filled by hand, `drbg_instantiate` from a fixed seed.
- **Property tests and fuzzing** run `Property…`/`Fuzz…` targets whose tape
  feeds the simulated realizations; replay and shrinking come with the tape.
- **Deterministic simulation** composes the simulated realizations with
  `SimClock` and `sim_sched` under a root that forbids host effects; strict
  replay reproduces a run from its tape.
- **End-to-end tests** run the native edges in a real process, natively and as
  a `wasip1/wasm32` module under Wasmtime (`host_capabilities_cli_test.go`).
- **Emulators and boards** take the freestanding hooks (`timehost`, the weak
  read/write/entropy hooks) from a harness or firmware, as the Cortex-M and
  RV32 fixtures already do for output and time.

## The survey (November 2026)

Sources are primary documentation and source; the full report with every
citation is in this note's pull request.

| Facility | Zig 0.16 | Rust | OCaml / Eio | Go | Swift | WASI 0.2 |
| --- | --- | --- | --- | --- | --- | --- |
| Arguments | `main(init: process.Init)`, raw bytes | global `env::args()`, panics on non-Unicode | global `Sys.argv`, not in Eio's `env` | global `os.Args` | global, lossy UTF-8 | host import, Unicode only |
| Environment | `init.environ_map` passed down | global; `set_var` is `unsafe` | global | global | global | host import, empty by default |
| Entropy, PRNG | `io.random`; `std.Random` interface | ambient; `rand` traits, unpinned `StdRng` | Eio `secure_random`; explicit `Random.State` | global `crypto/rand`; `rand.New(Source)` | ambient; `RandomNumberGenerator` protocol | import; host may fix it |
| Clock | `Timestamp.now(io, clock)` | ambient; tokio `pause` covers only tokio | Eio clocks, `Eio_mock.Clock` | ambient; `testing/synctest` bubble | `Clock` protocol | imports |
| Allocator | explicit `Allocator`; `FailingAllocator` | global allocator; OOM aborts | GC | GC | ARC | `memory.grow`, deniable |

Patterns, and where Oak stands:

- **A capability value from `main` or the platform** (Zig `process.Init`,
  Eio `env`, Roc platforms, WASI handles) is what the native edges produce;
  Oak's `main` takes no parameters, so the platform layer builds the values
  explicitly instead of receiving a bundle.
- **Interface parameters** (Zig `Allocator`, Rust traits, Swift protocols,
  TigerBeetle's `Time`) correspond to passing a record whose kind (native,
  simulated, fixed) decides behavior, as `TimeSource` does.
- **Build-time substitution** (TigerBeetle's comptime types, madsim's
  `--cfg`, Oak's module `replace` for `io`) remains the IO port's choice.
- **Effect handlers** (Koka, Unison, Roc's purity) are the closest relative
  of Oak's checked `effects`/`forbids`, without handlers: Oak checks absence
  rather than interpreting operations.
- **Global override hooks** (Go's `cryptotest.SetGlobalRandom`, Haskell's
  `withArgs`, Rust libtest's capture) are what Oak avoids: they are
  process-wide and race with parallel tests.

Lessons adopted: inputs read at the edge into values; arguments and values
kept as bytes (Rust panics, Swift substitutes, WASI 0.2 cannot carry
non-Unicode); entropy as a port and generator state as a pure value with a
pinned algorithm; simulated code draws each decision from the stream rather
than seeding a generator once and keeping it (Antithesis), hence
`entropysim_fill` beside `entropysim_drbg`; time fully virtual and pushed in
by the platform (TigerBeetle); faults in the OS model, not only the happy
path (FoundationDB's "weaker than believed" contracts); and no hidden
entropy (the hash tables use no seed; iteration order and addresses are
deterministic).

## Open

- **Allocation-failure helpers in the test runner**: arenas carry failure
  plans and a test can iterate them, but the runner does not yet drive the
  exhaustive loop or report a failure the code swallowed, as Zig's
  `checkAllAllocationFailures` reports `NondeterministicMemoryUsage`.
- **A determinism check** in the test runner that runs a simulation twice and
  compares its trace, as madsim and Marionette do.
- **Checked UTF-8 views** of arguments and values for code that wants text,
  over the `strings`/`unicode` packages.
- **WASI preview 2**, whose `list<string>` arguments cannot carry non-Unicode
  bytes; preview 1 is the target until then.
