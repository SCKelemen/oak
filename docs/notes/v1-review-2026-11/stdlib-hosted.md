# v1.0.0 readiness review: hosted runtime and simulation (gate G6)

Reviewer `stdlib-hosted`. Snapshot `6152059b` (`$OAK`). Head re-check with
`$OAK_HEAD`, which was built at `40d236d3` (three commits past the snapshot).
`origin/specification` has since moved three more commits (`b3da74ac`,
`928f58cd`, `df791979`); those were inspected by diff only, and I say so where
it matters. "Reproduces at head" below means: re-run with `$OAK_HEAD`.

All probe programs are under
`probes/stdlib-hosted`
(called `$WORK` below). `$WORK/tools/repro.sh <oak-binary> <label>` rebuilds
and re-runs every reproduction; its outputs are `$WORK/repro-snap.txt` and
`$WORK/repro-head.txt`.

## 0. Bottom line

The capability pattern (pure value, native edge, simulated twin, weak
freestanding hook) is a good design and the happy paths work on all three
tier-1 targets: I ran arguments, environment, stdin/stdout, clocks, entropy and
100 MB of page memory on darwin/arm64, linux/arm64 and wasip1. It is not ready
to freeze, for five reasons:

1. The default output path reports success for writes that failed (F1).
2. There is no usable general file API. The `io` port is a storage-engine
   port: its only "open" creates the file and needs write permission, and paths
   stop at 63 bytes (F2). The repository's own new CLI (`cmd/oakcurl`, at
   `df791979`) binds `fopen`/`fwrite` through FFI instead of using it.
3. Nothing in the hosted runtime exists outside the C backend, so the
   Oak-linked and verified profiles cannot build hello world (F3).
4. Gate G6 has no evidence on the tier-1 native hardware: its tests run only on
   x86-64 Linux and Wasmtime, and the flagship Checkpoint application does all
   host work in C (F4).
5. Names, the error convention, the entry-point contract and the
   realization-selection mechanism are each still in two or more shapes (§4).

Simulation works as an exploration tool (it found a counterexample in the
bundled write-ahead-log example, F10), but it is random-only, about a thousand
cases a second, and a strictly smaller world than the native realization (F8,
F11).

One serious defect outside my area surfaced while probing and is written up
under "Outside my scope" (X1): the C backend miscompiles string literals in
which a NUL, a control byte or a non-ASCII byte is followed by a hexadecimal
digit character. `str_bytes("\0a")` yields the bytes `0x0a, 0x00`, and
`str_bytes("über")` does not build.

## 1. Scope covered

**Read in full:** `stdlib/host.oak`, `process.oak`, `processnative.oak`,
`processsim.oak`, `streamnative.oak`, `streamsim.oak`, `entropynative.oak`,
`entropysim.oak`, `ionative.oak`, `pagesnative.oak`, `arena.oak`,
`timenative.oak`, `timehost.oak`, `objc.oak`, `sim_sched.oak`,
`stdlib/native/oak_io_host.c`; the shim emitters in `codegen/codegen.go`
(`emitEntryPoint`, `emitHostBoundary`, `emitHostReads`, `emitNativeClocks`,
`emitPages`, `programBindsExtern`); `docs/spec/120-io.md`;
`docs/notes/host-capabilities-2026-11.md`, `io-port-2026-09.md`,
`production-arm64-wasm-2026-11.md`; `docs/spec/STABILITY.md`;
`host_capabilities_cli_test.go` (to line 560), `clock_targets_cli_test.go`;
`examples/checkpoint/checkpoint.oak`, `host.c`, `build.sh`.

**Read in part:** `stdlib/time.oak` (durations, instants, time sources),
`iosim.oak` (header, geometry, state, `io_attach`), `objsim.oak` (header and
surface), `docs/spec/114-temporal.md` (§1–§5 start), `121-object-store.md`
(§1–§2), `110-testing.md` (tapes, campaigns, replay, simulation sections),
`90-backend.md` §2a, `75-standard-library.md` §12, `83-modules.md` (`replace`),
`borrowchecker/global_effects.go`, `compiler/text_literals.go`,
`tools/hosttests/main.go`, the CI workflows that name my tests.

**Ran:**
- darwin/arm64 natively: hello world, arguments and environment (including
  non-UTF-8 bytes), exit statuses and traps, `cat` and `wc -l` over stdin
  (30 MB), a file `cat` and a file copy over the `io` port, offsets and sizes
  above 4 GiB, both clocks, RFC 3339 edge cases, entropy, 100 MB through
  `pagesnative` and `arena` with failure plans.
- linux/arm64: the same programs cross-built with zig (static musl) and
  executed inside a throwaway container from an image already on the machine
  (`--network none`, read-only mount; nothing downloaded).
- wasip1/wasm32: the same programs under Deno's `node:wasi` (no Wasmtime here).
- freestanding/arm64: built to objects only, not executed.
- `oak test` on copies of `examples/timesim` and `examples/testing`, and on a
  small module of my own under both `replace io => iosim` and `ionative`.

**Not covered:** `timesim.oak`, `sim_storage.oak`, `time_calendar.oak` and the
`objsim` bodies line by line; the Lean models (`Oak.IoPort`, `Oak.ObjectStore`,
`Oak.TimeInterval`, the calendar laws); Wasmtime-specific behavior; execution
on a freestanding target; the networking transport (`lib/rpc`, `stdlib/net` at
head), which the `lib-networking` reviewer owns.

One operational note: an untracked, empty `a.o` appeared at the root of the
pinned worktree at 00:10:52 local and was gone by 00:20. None of my commands
wrote there (I have no `a.o` anywhere in my scratch directory); I did not touch
it.

## 2. What is solid

Only things I ran or read.

- **Arguments and environment** round-trip as bytes on the three targets:
  empty arguments, embedded spaces, `\xff\xfe` in an argument and in a value,
  set-but-empty versus unset. A capture that does not fit leaves the record
  unchanged and returns false.
- **Stream edges** copy 30 MB of random bytes stdin to stdout byte-identically,
  and `wc -l` agrees with the system's. The EINTR retry in the read shim is in
  the code (`codegen/codegen.go:2722`).
- **Clocks** read correctly on the three targets; the monotonic reading starts
  at zero and is clamped against regression (`stdlib/time.oak:691-707`).
- **RFC 3339** parse/format is exact at the edges I tried: 2038-01-19T03:14:08Z,
  2106, both ends of the `i64` nanosecond range (the next nanosecond is
  `Overflowed`), `+23:59` accepted and `+24:00` refused, a leap second refused
  as documented.
- **Entropy** fills 1000 bytes in one call (the 256-byte `getentropy` limit is
  handled) on the three targets.
- **Page memory**: 100 MB maps, arrives zeroed, takes an arena, refuses the
  101st megabyte, honors a fail-at-3 plan and unmaps, on the three targets.
  On Linux under `ulimit -v 50000` the map fails cleanly and the program exits
  1.
- **`io` port offsets**: a 3-byte `pwrite` at 5 GiB + 7, a short `pread` at
  end of file, `stat` (size in the window), `truncate` to 3 GiB and to 0 give
  identical completions on darwin, linux and wasip1.
- **`io` port directory operations**: `mkdir`, exclusive `create`, `pwrite`,
  `fsync`, `close`, `rename`, `readdir` and `unlink` complete without error on
  the three targets (`$WORK/fdir`); the one exception is F19.
- **Effect checking does what the pattern needs**: cores marked
  `forbids { Host.Read, Host.Write }` and `forbids { Memory.Allocate }`
  compiled in my probes while `main` did the I/O.
- **The simulation boundary is enforced**: a `Sim` test in a module with
  `replace io => ionative` is refused (`simulation boundary: undeclared extern
  io__ionative_uhost_uopen (oak_io_host_open)`), and admitted with `iosim`.
- **Campaign determinism**: `SimLeaseTwoClients` (5000 cases) and
  `SimWalEvents` (3000 cases) report identical counts and coverage classes
  with `--workers 1` and `--workers 8`; a saved failure replays with its trace.
- **Pay for use**: hello world's C contains only the write hook; a program
  gets `main(int argc, char **argv)` only when it binds the argument shims.

## 3. Findings

### F1. `host_write` reports success for writes that failed

**Severity: high** (a CLI exits 0 after its output was not written; if the
coordinator counts silent output loss as data loss, this is critical).
**CONFIRMED. Reproduces at head.**

The hosted definition of `oak_host_write` is `fwrite` followed by an unchecked
`fflush` (`codegen/codegen.go:2667-2670`). A write that fits in the stdio
buffer is copied, `fwrite` returns the full count, the flush fails, and the
shim returns the full count. `host_write`, `host_write_all`,
`streamnative_drain` and `streamnative_drain_all` all go through it.

```oak
import("host")

main: (): i32 {
  host.host_write_all(host.host_stdout(), str_bytes("hello")) ? i32(0) | i32(1)
}
```

```
$ oak build -o f1 f1.oak
$ ./f1 >&-;        echo $?    # stdout closed            -> 0
$ ./f1 1</dev/null; echo $?   # stdout opened read-only  -> 0
$ oak build --target linux/arm64 -o f1.linux f1.oak
(container) $ /w/f1.linux > /dev/full; echo $?   # ENOSPC -> 0
```

A second probe (`$WORK/p05/werr2.oak`) shows the size dependence on darwin:
13 bytes to a closed stdout return 13; 4000 bytes and more return 0. With
`SIGPIPE` ignored, 13 bytes into a pipe whose reader has exited also return 13.
On Linux 13 and 900 bytes to `/dev/full` return the full count, 5000 return 0.
Not verified on wasip1.

`stdlib/host.oak:28-32` documents "fewer when the host stopped early, and a
negative count for a host error"; the hosted hook can never return a negative
count. The flagship C host in the same repository does it right
(`examples/checkpoint/host.c:80`: `fwrite(...) == n && fflush(stdout) == 0`).

Why it matters: `host` is the only sanctioned way to print, so every Oak CLI
inherits this. Fix: call `write(2)` on the descriptor with an EINTR loop (as
the read shim does) and return its result; that also fixes F6.

### F2. The `io` port cannot express ordinary file access

**Severity: high** (blocks "you can write a CLI"; op 1's meaning is a freeze
risk). **CONFIRMED. Reproduces at head.**

The plan's facility table lists files as "`io` port / `ionative` / unchanged
here". The port is io_uring-shaped storage for a database engine
(`docs/spec/120-io.md` §2), and as a general file API it fails on first use:

| Behavior | Evidence |
| --- | --- |
| Opening a file to read it creates it when absent. | `stdlib/native/oak_io_host.c:61`: `open(path, O_RDWR \| O_CREAT, 0644)`. `120-io.md` §2 "Paths" specifies it. |
| A file the user may only read cannot be opened (`Access`). | Same line: always `O_RDWR`. |
| A file on a read-only file system cannot be opened, and the error is `IoFailed`. | `EROFS` has no mapping (`oak_io_host.c:30-45`); observed errno 30 in the container. |
| A path longer than 63 bytes is `Invalid`. | `oak_io_host.c:53`, `stdlib/ionative.oak:168`; `120-io.md` §2. |
| No sequential read or write, so a FIFO, a terminal or `/dev/stdin` cannot be read. | Only `pread`/`pwrite` (ops 3, 4). |
| No append, no read-only or write-only mode, no mode on create (files are always `0644`, directories `0755`), no `rmdir`, no symlink or metadata operations. | `oak_io_host.c`; `120-io.md` §8 "Open". |
| `stat` yields the size only; a file of 4 GiB or more completes with error `TooLarge` while the true size is written to the window. | `stdlib/ionative.oak:238-252`; ran: `result=0 error=8 size from the window=5368709130`. |
| One file table of 16 slots for the whole process; a second ring shares it; asking for more is silently clamped. | `stdlib/ionative.oak:104-107`, `:128`, `:138`. |

Minimal reproduction (`$WORK/min/open`, `oak.mod` has `replace io => ionative`):

```oak
package main

import("bytes")
import("io")

main: (): i32 {
  region: [64]u8
  _ = bytes.copy_at(span(&region), u32(0), str_bytes("missing.txt\0"))
  r: [1]io.IoRing
  rq: [1]io.IoRequest
  cq: [1]io.IoCompletion
  none: [1]u8
  io.io_attach(view(&none), u32(0))
  io.io_open_region(span(&r), span(&region), u32(1))
  _ = io.io_submit(span(&r), span(&rq), io.io_request(io.io_op_open(), u32(0), u64(0), u32(0), u32(12), u64(1), false))
  _ = io.io_wait(span(&r), span(&rq), span(&cq), span(&region), u32(1))
  i32_bits_u32(cq[0].error)
}
```

```
$ rm -f missing.txt; ./open; echo $?      -> 0, and missing.txt now exists (0 bytes)
$ chmod 444 missing.txt; ./open; echo $?  -> 3 (Access)
```

The consequences in real tools (`$WORK/fcat`, `$WORK/fcp`): `fcat nope.txt`
exits 0 and leaves an empty `nope.txt`; `fcat /etc/hosts` fails with `Access`;
`fcat` of a 73-byte relative path fails with `Invalid`; `fcp missing.bin
out.bin` exits 0 and creates both files.

Corroboration from the maintainers' own code: `cmd/oakcurl/main.oak` at
`df791979` implements `-o FILE` with
`open_file: (...) = c.extern("fopen")`, `c.extern("fwrite")`,
`c.extern("fclose")` and a `[4096]u8` path buffer, under the comment "The C
file handle is used only for the optional -o destination."

Why it matters: once `io` ships in a v1 cut, "op 1 creates" and the 64-byte
path rule are frozen. The general API has to exist, or `io` has to be named
for what it is, before the freeze.

### F3. No host facility exists outside the C backend

**Severity: high for the verification direction** (medium if the 1.0 promise is
only the default build). **CONFIRMED. Reproduces at head.**

Every hook is C text written by `codegen/codegen.go` over libc (`stdio`,
`read`, `getenv`, `getentropy`, `clock_gettime`, `mmap`, `posix_memalign`) or
the C file `stdlib/native/oak_io_host.c`.

```
$ oak build --link oak -o hello hello.oak
oak build: link: host__oak_uhost_uwrite is an extern binding to oak_host_write_call; a natively linked program has no C to provide it
$ oak build --verified -o hello hello.oak
oak build: verified profile: 3 bodies are not proven ...
  left to the C backend: a call to host__oak_uhost_uwrite (1): host__host_uwrite
```

So the profile that is Oak's distinguishing evidence cannot produce a program
that prints, reads an argument, opens a file or reads a clock. A native
replacement needs a specified host ABI below libc: `svc` system calls on
linux/arm64, `libSystem` stubs that `dyld` binds on darwin/arm64, WASI imports
in the direct emitter, each a small trusted table with a stated contract.

### F4. Gate G6 has no evidence on the tier-1 native targets

**Severity: high** (release readiness, not a freeze issue). **CONFIRMED** by
reading the workflows and running the test selector in list mode.

- The only workflow that names the hosted-runtime tests is
  `.github/workflows/wasm.yml:108`, on `ubuntu-24.04` (x86-64) with an x86-64
  Wasmtime. Their native halves therefore run on linux/amd64, which is not a
  tier-1 target.
- `arm64-hosts.yml` runs `tools/hosttests`, which selects only tests that call
  an arm64 or darwin gate (`tools/hosttests/main.go:1-20`). `go run
  ./tools/hosttests` lists 204 tests; none of
  `TestProcessInputsCapturedAtTheEdge`, `TestStreamEdgesPipeThroughAPureCore`,
  `TestEntropySeedsAGeneratorAtTheEdge`, `TestPagesMappedAtTheEdge`,
  `TestNativeClockOnEveryHostedTarget` or the `io` port test is among them.
- The plan cites Checkpoint as the qualified application. Its Oak source is 56
  lines of record format and CRC (`examples/checkpoint/checkpoint.oak`); `main`,
  argument handling, stdin, file creation, `fsync`, `rename`, entropy, `SIGPIPE`
  and exit statuses are 198 lines of C (`examples/checkpoint/host.c`). It
  qualifies the compiler and that C file, not the hosted runtime.

F1 is the kind of defect this lets through: the darwin behavior differs from
musl's, and no CI job runs the stream edge on darwin.

### F5. On wasip1, `pagesnative_map` near the documented maximum traps

**Severity: medium.** **CONFIRMED. Reproduces at head.**

`stdlib/pagesnative.oak:16` documents "at most 4 GiB - 1 bytes". The WASI shim
is `posix_memalign(&p, 65536, len)` then `memset(p, 0, len)`
(`codegen/codegen.go:2845`). In zig 0.16's wasi-libc, `posix_memalign` returns
0 with a small pointer for sizes from `0xFFFF0000` up:

```
posix_memalign(65536, 0xffffffff) -> rc=0 p=0x1030000
posix_memalign(65536, 0xffff0000) -> rc=0 p=0x1030000
posix_memalign(65536, 0xfffeffc0) -> rc=48 p=0
```

(C probe: `$WORK/p10/pm.c`.) The `memset` then runs off linear memory:

```oak
import("pagesnative")

main: (): i32 {
  ok: [1]Bool
  _ = pagesnative.pagesnative_map(u32(4294967295), span(&ok))
  ok[0] ? i32(1) | i32(0)
}
```

```
$ oak build --target wasip1/wasm32 -o f5.wasm f5.oak && deno run -A run-wasi.mjs f5.wasm
error: Uncaught (in promise) RuntimeError: memory access out of bounds
```

With `0xFFFE0000` the same program exits 0 (refused cleanly). The trap is what
saves it: before trapping, the `memset` zeroes everything above the returned
pointer, which matters for a reactor that is called again after a trap
(Checkpoint ships one). The existing test asks only for 1 MiB and for 0.

### F6. Writes ignore the descriptor: anything but 2 goes to stdout

**Severity: medium.** **CONFIRMED. Reproduces at head.**

`codegen/codegen.go:2667`: `FILE *out = fd == 2 ? stderr : stdout;`.
`stdlib/host.oak:5-6` says so; `stdlib/streamnative.oak:45` says
"writes the cursor's live bytes to descriptor fd". Reads do honor the
descriptor.

```oak
import("buffer")
import("host")
import("streamnative")

main: (): i32 {
  cur: [1]buffer.Cursor
  c: [*]buffer.Cursor = span(&cur)
  buffer.reset(c)
  store: [256]u8
  got: i64 = streamnative.streamnative_fill(c, span(&store), i64(3))
  ok: Bool = got > i64(0) && streamnative.streamnative_drain_all(c, view(&store), i64(4))
  wrote: i64 = host.host_write(i64(4), text_literal("host_write to descriptor 4\n"))
  ok && wrote > i64(0) ? i32(0) | i32(1)
}
```

```
$ ./fd3 3<in3.txt 4>out4.txt >stdout.txt; echo $?   -> 0
$ wc -c out4.txt stdout.txt                          -> 0 out4.txt, 62 stdout.txt
```

Either write to the real descriptor or replace the `fd: i64` parameter with a
two-value type before the signature is frozen.

### F7. The entry point has no specified contract

**Severity: medium** (freeze). **CONFIRMED. Reproduces at head**; `df791979`
(#826) does not touch these paths.

- `emitEntryPoint` casts whatever `main` returns to `int`
  (`codegen/codegen.go:460`). Observed exits: `i32(256)` → 0, `i32(300)` → 44,
  `i32(-1)` → 255, `i64(4294967298)` → 2, `u8(200)` → 200, `true` → 1.
  A failure status of 256 becomes success.
- `main` with a parameter, or a program with no `main`, emits no C `main`
  (`codegen/codegen.go:434`) and the build ends in
  `Undefined symbols ... "_main" ... ld: symbol(s) not found`.
- I found no spec text that defines `main`'s admissible signatures or the
  status range (`90-backend.md:143` says only "exits with its status").
- There is no `exit` facility, so a status can only be returned from `main`.

### F8. The simulated `io` realization is a smaller world than the native one

**Severity: medium.** **CONFIRMED** (4 KiB limit reproduced; the rest read).
`75-standard-library.md` §12 says "Simulation realizations implement the same
contract as native realizations".

- A simulated file holds at most 4096 bytes, the directory 16 entries, the
  table 16 slots (`stdlib/iosim.oak:86-93`). One program text, two manifests
  (`$WORK/par`): `save(4096)` passes under both; `save(4097)` returns 4097
  natively and `-108` (`pwrite` → `TooLarge`) under `iosim`.
- The simulation never completes with `Access` or `Interrupted` (each code is
  defined and never used in `iosim.oak`), never writes short (`120-io.md` §3
  states it; `io-port-2026-09.md` F8 leaves it open), and reports `NoSpace`
  only for a full directory, never for a write. A retry loop for short writes
  or `Interrupted` cannot be exercised.
- The device keeps its own cursor over a copy of the first 256 tape bytes
  (`iosim.oak:99`, `:108-109`, `io_attach` at `:156`), so the scenario's draws
  and the device's fault rolls read the same bytes unless the author slices the
  tape by hand (`testrunner/io_sim_test.go:140-143` does, and says why).
- All state is package-global: one disk, one process, one fault mask. Two
  simulated nodes, each with its own storage, cannot use the port.
- Leading `/` is `Invalid` in simulation and accepted natively
  (`120-io.md` §2 "Directories" versus `ionative_path_ok`, which checks only
  length and NUL).

### F9. A realization is chosen per manifest; the wrong choice is a linker error

**Severity: medium.** **CONFIRMED. Reproduces at head.**

`replace io => iosim | ionative` is one line in the root `oak.mod` and applies
to `oak build` and `oak test` alike; neither command has an override. To run
a module's tests under simulation and build its executable natively one edits
the manifest between commands (the repository's own test writes two modules:
`compiler/e2e_io_port_test.go:453-458`). With `replace io => iosim`:

```
$ oak build -o par .
Undefined symbols for architecture arm64:
  "_oak_test_host_classify", referenced from: ...
ld: symbol(s) not found for architecture arm64
oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
```

With `replace io => ionative`, `oak test` runs plain `Test…` functions against
the real file system and leaves their files in the package directory.

### F10. The bundled write-ahead-log simulation violates its own invariant

**Severity: medium.** **CONFIRMED. Reproduces at head.**

`examples/testing/sim_storage_test.oak:223` (`SimWalRecovery`) states
invariant 5041, "recovery never yields more records than were appended".

```
$ cp -R examples/testing /scratch/testing
$ oak test --json --sim '^SimWalRecovery$' --seed 11 --runs 100 /scratch/testing
  -> status fail, attempts 79, failure invariant:5041
```

Seed 2 fails at attempt 860; seeds 1 and 3–8 pass 1000 attempts. The trace:
three appends, fsync, crash; recovery finds one record (a fault truncated
acknowledged history) and truncates by rewriting the tail; one append, fsync,
crash; recovery finds three records with two appended. The truncation writes
run under the same fault mask (`sim_storage_test.oak` in the `op == 5`
branch), so a dropped blank leaves the old, valid record 2 in place, and it
resurfaces. Invariant 5040 has an "unless the block is untrusted" exemption;
5041 does not. Either the invariant is mis-stated or the example log is wrong.

CI cannot see it: `.github/workflows/testing.yml:32` runs
`oak test --runs 20 examples/testing ...` with the default seed.

This is also the best evidence that the engine works: it found a real
counterexample in the canonical example.

### F11. As an exploration engine, simulation is random-only and slow

**Severity: medium** against the direction "replace Stateright, and be fast".
**CONFIRMED** (measured; absence established by search).

- Throughput on this (shared) machine: `SimLeaseTwoClients`, 5000 cases, 8.4 s
  with one worker and 6.1 s with eight, build included. That is roughly
  10^3 cases a second, and eight workers buy 1.4×. Each case is a fresh fork
  (`oak help test`: "one fresh fork per case"); system time exceeds user time.
- Exploration is random tapes plus shrinking. `git grep -i` for `exhaustive`,
  `enumerat`, `visited`, `dpor`, `bfs`, `breadth`, `depth-first` in the
  non-test Go of `testrunner/` finds nothing: no bounded-exhaustive mode, no
  state fingerprint or visited set, no shortest counterexample.
- For the value pattern (process, streams, entropy, time) the simulated twin
  has a different signature from the native edge (`streamsim_fill` takes the
  script, mask and tape), so the edge loop in `main` is written against
  `streamnative` and cannot be compiled into a `Sim` package. The loop that
  handles short reads, a full buffer and end of input is exactly the code a
  simulation should drive, and it is outside it by construction.
- Bounds that turn long runs into scenario errors: the trace keeps 256 events,
  the `iosim` ledger asserts at 1024 events, the device reads 256 tape bytes.
- The design note lists "a determinism check in the test runner" as open; it
  is.

### F12. Five error conventions, closed error ADTs, and no policy for adding a variant

**Severity: high as a freeze risk.** **CONFIRMED** by reading and one probe.

| Convention | Where |
| --- | --- |
| `Result[T, ClosedAdt]` | `time` (`TimeError`, `stdlib/time.oak:27`), `buffer` |
| `u32` code in a completion record, codes as functions | `io` (`io_err_*()`), `objstore` |
| Negative `i64` count | `host_write`, `streamnative_fill/drain` (native: `-1`, the errno is discarded, `codegen/codegen.go:2722-2723`; simulated: `-5`, `stdlib/streamsim.oak:23`) |
| `Bool`, or a `[*]Bool` out-parameter | `processnative_*`, `entropynative_*`, `pagesnative_map(bytes, ok)` |
| A sentinel | clocks: "a failing call reads as zero" (`stdlib/timenative.oak:14`) |

Matches over ADTs must be exhaustive and there is no non-exhaustive marker:

```oak
import("time")

err_code: (e: time.TimeError): i32 = e ?
  | .Overflowed => i32(1) | .InvalidCivil => i32(2) | .InvalidFormat => i32(3)
  | .InvalidOffset => i32(4) | .InvalidDuration => i32(5) | .DestinationTooSmall => i32(6)

main: (): i32 {
  time.duration_seconds(i64(9223372036854775807)) ? | .Ok(d) => i32(0) | .Err(e) => err_code(e)
}
```

```
error[OAK-T0201]: exh.oak:4:40: match is not exhaustive
  = note: uncovered case: .Unattested
```

The cost is already visible in the repository: when the calendar API was added
the spec records "Existing `TimeError` variants are reused; no exhaustive match
is broken" (`docs/spec/114-temporal.md:130`), and so a nonzero time component
applied to a `Date` is reported as `InvalidDuration`. The `io` codes are open
by construction (a `u32`), which is the opposite choice in the same library.

### F13. `pagesnative` puts an `unsafe` block in every program that needs more than stack memory

**Severity: medium.** **CONFIRMED. Reproduces at head.**

`pagesnative_map` returns a raw `c.Ptr` and a `Bool` through an out-parameter;
the caller writes `unsafe { heap: Buffer[u8] = c.own[u8](p, size) ... }`. The
library cannot wrap it, because a `Buffer` cannot be returned:

```
error[OAK-T0000]: retbuf.oak:4:46: Buffer[T] is an owner of runtime memory, not a value: it cannot be returned; ...
```

The size given to `c.own` is not tied to the size mapped: mapping 4096 bytes
and owning 1 GiB compiles and the first write segfaults (`$WORK/p09/wrongsize.oak`,
exit 139). That is what `unsafe` means, but it is the user's `main` that
carries it. Other limits: sizes are `u32`; nothing grows a region; no page-size
query; a forgotten unmap is silent (`$WORK/p09/leak.oak` compiles).

### F14. The time port alone has two native packages, and the wrong one fails in the C compiler

**Severity: low.** **CONFIRMED.** Every other facility uses one package whose
shim falls back to a weak hook when freestanding; time has `timenative`
(hosted) and `timehost` (freestanding). A freestanding build that imports
`timenative` fails with three C errors, the first being the intended `#error`
text, followed by `oak build: C compilation for freestanding/arm64 failed`.

### F15. Monotonic clock behavior differs by host and is unspecified

**Severity: low.** Resolution **CONFIRMED** by run; suspend behavior
**SUSPECTED** from platform documentation (confirm by reading the clock across
a system sleep on both hosts). Both shims use `CLOCK_MONOTONIC`
(`emitNativeClocks`). On darwin the readings are whole microseconds
(`353049000`, `64026000`); on Linux they are nanoseconds. Darwin's
`CLOCK_MONOTONIC` keeps counting while the machine sleeps and Linux's does not.
A deadline taken on a laptop therefore behaves differently per host. The spec
says only "never decreases".

### F16. `entropynative` depends on a package marked experimental

**Severity: low.** **CONFIRMED.** `stdlib/entropynative.oak:20` imports
`crypto/drbg` ("Experimental, like the rest of `crypto/`", `stdlib/README.md`),
and `entropynative_drbg` has `drbg.Drbg` in its signature. A program that
wants sixteen random bytes also pulls in the SHA-256 and CRC-32C assembler
units; a wasip1 build prints two `asm:` notes about them.

### F17. The object-store port has no native realization

**Severity: low.** **CONFIRMED** by `121-object-store.md` ("Increment two ...
is specified and not built"). A program written against `import("objstore")`
runs only under simulation. It should not be in a v1 cut as it stands.

### F18. Stale text and a dead example in scope

**Severity: low.** **CONFIRMED.**
- `examples/io/io.oak` does not parse (`oak vet` on a copy: `parse failed:
  expected next token to be '(' ...`). It is a 2025-era design sketch with `fn`
  and `interface`.
- Path length is 64 in code and spec, "32" in three comments
  (`stdlib/ionative.oak:163`, `stdlib/iosim.oak:18`, `:458`).
- The `ionative.oak` header comment has three hook lines spliced into the
  middle of a sentence (lines 17–21).
- `process` lookups walk the length prefixes from the start for every index
  (`entry_offset`, `stdlib/process.oak:51-59`), so iterating n arguments is
  quadratic.

### F19. On wasip1 the directory-durability step fails, reported as `Closed`

**Severity: medium.** **CONFIRMED** under Deno's `node:wasi`; not run under
Wasmtime, whose refusal the Checkpoint README describes. `120-io.md` §3 states
directory durability for both realizations: a name is durable only after a
completed `fsyncdir`. The same probe on the three targets (`$WORK/fdir`):

```
darwin:  fsyncdir d result=0 error=0
linux:   fsyncdir d result=0 error=0
wasip1:  fsyncdir d result=0 error=7      (Closed: the shim maps EBADF)
```

A storage engine that follows the port's own rule cannot make a rename durable
on a tier-1 target, and the code it gets names a different condition. The spec
should say what the contract is on WASI, and the shim should map this refusal
to a code that says "not supported".

### Outside my scope

- **X1. The C backend miscompiles string literals (C backend reviewer).
  Severity: critical (miscompile). CONFIRMED. Reproduces at head, and the
  line is unchanged at `df791979`.** `codegen/codegen.go:629-631` writes every
  byte below 32 or above 126 as `\x%02x`. A C hexadecimal escape consumes
  every hexadecimal digit that follows, so the next character is absorbed when
  it is `0-9`, `a-f` or `A-F`.

  ```oak
  // "\0a" is two bytes, 0 then 97.
  main: (): i32 {
    s: []u8 = str_bytes("\0a")
    i32(s[0]) + (s[1] == u8(97) ? i32(100) | i32(0))
  }
  ```

  ```
  $ oak build -o a a.oak && ./a; echo $?     -> 10   (expected 100)
  $ oak build --emit-c -o a.c a.oak; grep str_lit_0 a.c
  static const u8 str_lit_0[] = "\x00a";
  ```

  The program sees `0x0a, 0x00`. `"tab\x01done\n"` prints `tab`, `0x1d`,
  `one\n` and a stray NUL. When the absorbed digits exceed a byte the build
  fails instead: `str_bytes("über 1é2 café\n")` gives
  `static const u8 str_lit_1[] = "\xc3\xbcber 1\xc3\xa92 caf\xc3\xa9\n";` and
  clang stops with one error at that line. `text_literal` is not affected (it
  lowers to an array of numbers). Any message with a non-ASCII letter before a
  digit or one of `a`–`f` is hit, and so is any NUL-separated table. It cost me
  a wrong result in my own probe (`"d/a\0d/b\0"`). Emit three-digit octal
  escapes, or split the literal after each escape.

- **Text literals and the borrow checker (borrowing reviewer).** At the
  snapshot, binding `text_literal("…")` to a local and then making any call
  that reaches an extern (all host I/O) fails with `OAK-B0103 owner
  "__oak_text_literal_0" cannot be written while read-only views are active`
  (`$WORK/p06/lit2.oak`). **Fixed at head by `2c9142b8`.** Still at head:
  `text_literal` is `undefined variable` in a file with no import
  (`compiler/stdlib.go:128` is the only caller of the lowering;
  `$WORK/p06/lit10.oak`), while `str_bytes("…")` works everywhere. Two
  spellings for the bytes of a literal is a naming decision to make.
- **Views of globals across host calls.** A view of any top-level array cannot
  be live across a call that reaches an extern (`$WORK/p06/lit7.oak`,
  reproduces at head). The comment in `borrowchecker/global_effects.go` says
  unknown callees may write every global owner; every host call is one.
- **Diagnostics leak addresses.** `fill(span(&data), len(data))` reports
  `writable span "$argument:0:0x6edaf82be5b0" keeps exclusive access`; the
  address differs per run (`0x3bc10e40a5b0` at head).
- **Test discovery.** `Test4096BytesRoundTrip` is not discovered and `oak test`
  prints `no matching Oak tests` with status 0; renamed to `TestRoundTrip4096`
  it runs.
- **Networking at `df791979`.** `stdlib/net/{tcp,udp,tls,quic,http,grpc}` bind
  an archive built by Go (`lib/net/native`, `compiler/sdk_archive.go`:
  "missing Oak networking archive ... build it with make -C lib/net native").
  Its style differs from the capability pattern in every respect (unprefixed
  names, `string` parameters, `Result[_, status.Code]`, opaque handles,
  blocking calls, no simulated twin).

## 4. Freeze risks

**R1. Names.** The hosted packages are importable only qualified
(`stdlib/source.go`: "library package only"), so their prefixes buy nothing:
`host.host_write_all`, `streamnative.streamnative_fill`,
`processnative.processnative_args`, `entropynative.entropynative_fill`,
`pagesnative.pagesnative_map`, `timenative.timenative_source`,
`arena.arena_reserve`, `io.io_submit`. Public names carrying the package
prefix: `host` 4 of 4, `streamnative` 6 of 6, `processnative` 3 of 3,
`entropynative` 3 of 3, `pagesnative` 2 of 2, `arena` 7 of 10. `buffer` has
none (`buffer.append`, `buffer.peek`) and is the style to follow. There are
also two ways to name stdout (`host.host_stdout()`,
`streamnative.streamnative_stdout()`) and two packages that write to it.
*Decision:* rename now. *Recommendation:* drop the prefixes; fold the write
side of `streamnative` and `host` into one package.

**R2. Hello world.** Today (README):

```oak
import("host")

main: (): i32 {
  _ = host.host_write_all(host.host_stdout(), text_literal("hello, world\n"))
  0
}
```

A first program states a descriptor, a retry policy, a literal-to-bytes
conversion, a discard and a status. Recommended for 1.0:

```oak
import("host")

main: (): () {
  host.print("hello, world\n")
}
```

`host.print(text: string): Bool` and `host.eprint` write all of the bytes or
return false; `host.write_all(host.stdout, bytes)` stays for programs that
care. `main: (): ()` already compiles and exits 0, and an unused result
already needs no `_ =`. The import keeps the "one place a program admits it
writes" property.

**R3. The port pattern is two patterns.** Process inputs, streams, entropy,
time and memory pass values and name the realization in the function
(`…native_…`, `…sim_…`). Files and objects swap a whole module with
`replace`. The first keeps `main` untested by simulation (F11); the second
tests the whole program but needs a manifest per realization (F9) and a
simulated world with the same reach (F8). *Decision:* which one is the
contract. *Recommendation:* keep the values as the data model
(`process.Inputs`, `buffer.Cursor`, `time.TimeSource`), and select every
OS-facing realization the way `io` is selected, with `oak test` defaulting
to the simulated realization and `oak build` to the native one, so no
manifest edit is needed and the shell loop is simulated too.

**R4. Error model (F12).** *Decision:* one convention for host failures, and
whether public error ADTs are closed forever. *Recommendation:* a marking on
the type (for example `pub(open)`) that makes a match outside the defining
module require a wildcard arm, used for every error type that reflects the
outside world; `Result[T, E]` everywhere a host call can fail, with the raw
code retrievable; keep closed ADTs for closed domains.

**R5. `io` as specified.** Op 1's create-on-open, the 64-byte path rule,
`result: u32`, `stat` as an error above 4 GiB, numeric op codes with 16 and up
"reserved: accept, recv, send" while networking went another way at head.
*Recommendation:* ship it as the storage port it is (for example under
`storage/io`), marked stabilizing, beside a small general file package (H3).

**R6. Entry point (F7).** *Recommendation:* `main: (): ()` or `main: (): u8`;
anything else is a diagnostic. `u8` makes the status range a type fact. If
`i32` must stay for compatibility with existing examples, reject or clamp
values outside 0..255 instead of truncating.

**R7. Exposed representations.** `process.Inputs`, `time.TimeSource`,
`arena.Arena`, `io.IoRing`, `streamsim.StreamSim` are public structs with
public fields, and `process` documents its store encoding. The library's own
functions assert the invariants a caller can break by writing a field.
`pub(opaque)` exists (used by `net/tcp` at head). *Recommendation:* make
them opaque before the freeze.

**R8. Effect names are part of every signature.** Arguments and stdin share
`Host.Read`; clocks and files share `Os.Syscall`; so a core cannot forbid
reading the clock while allowing file I/O, or forbid stdin while taking
arguments. *Decision:* the effect vocabulary for host facilities.
*Recommendation:* one effect per facility (`Host.Args`, `Host.Env`,
`Host.Stdin`, `Host.Stdout`, `Host.Clock`, `Host.File`, `Host.Entropy`,
`Memory.Map`).

**R9. Ambient file-system authority.** `75-standard-library.md` §12 says
file-system roots enter through explicit capability values. `ionative` takes
any path string, absolute included. WASI already forces preopened roots.
*Decision:* path strings or directory capabilities. *Recommendation:* a
directory handle the platform layer obtains and passes down; adding that
parameter after 1.0 is a breaking change.

**R10. `time`.** Two overlapping surfaces live in one package: `Civil`,
`Zoned`, `parse_rfc3339`, `format_rfc3339` and the newer `Date`, `DateTime`,
`OffsetDateTime`, `parse_rfc3339_datetime`, `format_rfc3339_datetime`, with
different treatment of `-00:00` and of the year range. *Recommendation:*
choose the newer one for v1 and keep the older names out of the cut.

## 5. Gaps against a 1.0 user's expectations

### 5.1 Capability matrix

`✓` ran here and worked; `◐` works with the caveat named; `hook` a kernel or
firmware must define the weak hook; `✗` absent. wasip1 was exercised under
Deno's `node:wasi`. Freestanding was built, not run.

| Facility | darwin/arm64 | linux/arm64 | wasip1 | freestanding | simulated | Missing for 1.0; addable later? |
| --- | --- | --- | --- | --- | --- | --- |
| Arguments | ✓ | ✓ | ✓ | none (count 0) | `processsim` | Fixed store sized by the caller; fine. |
| Environment | ◐ by name only | ◐ | ◐ | none | `processsim_env` | No enumeration (needed for spawn). Addable. |
| Exit status | ◐ F7 | ◐ | ◐ | n/a | n/a | Contract must be fixed before freeze. No `exit`. |
| stdin | ✓ | ✓ | ✓ | hook | `streamsim_fill` | No error kind (−1). |
| stdout, stderr | ◐ F1, F6 | ◐ F1, F6 | ◐ not verified for F1 | hook | `streamsim_drain` | Fix before freeze. |
| File open | ◐ F2: read-write-create or exclusive create only, ≤ 63-byte path | ◐ | ◐ relative to a preopen | hook (`oak_io_host_*`) | `iosim`: 16 files of 4 KiB | General open modes: decide before freeze. |
| File read, write | ◐ positional only | ◐ | ◐ | hook | ◐ never short | Sequential and non-seekable I/O: addable. |
| Seek | n/a (positional) | n/a | n/a | n/a | n/a | — |
| Truncate | ✓ | ✓ | ✓ | hook | ✓ | — |
| Stat | ◐ size only; ≥ 4 GiB is an error with the size in the window | ◐ | ◐ | hook | ◐ | Type, times, mode: addable; the error shape is not. |
| Remove | ◐ files only | ◐ | ◐ | hook | ✓ | `rmdir`: addable. |
| Rename | ◐ same directory by contract | ◐ | ◐ | hook | ✓ | — |
| mkdir, readdir | ◐ mode 0755; names only, whole listing must fit | ◐ | ◐ | hook | ✓ | — |
| fsync | ✓ (`F_FULLFSYNC`) | ✓ | ◐ file sync works; directory sync fails (F19) | hook | ✓ with lost-fsync fault | State the WASI contract before freeze. |
| Wall clock | ✓ | ✓ | ✓ | `timehost` hooks | `timesim` | — |
| Monotonic clock | ✓ (µs) | ✓ (ns) | ✓ | `timehost` hooks | `timesim` | Semantics unspecified (F15). |
| Sleep | ✗ | ✗ | ✗ | ✗ | advance `SimClock` | Needed for a service; addable. |
| Randomness | ✓ | ✓ | ✓ | hook, fails without | `entropysim` | — |
| Memory pages | ✓ | ✓ | ◐ F5 | hook, fails without | arena failure plans | `unsafe` in user code (F13). |
| TCP, UDP | ✗ in stdlib at the snapshot (`lib/rpc` module over a Go-built archive); `stdlib/net` at `df791979` | same | ✗ | ✗ | test doubles at head | Other reviewer. |
| DNS | ✗ as an API (address strings resolved inside the transport) | same | ✗ | ✗ | ✗ | Addable. |
| Subprocess spawn | ✗ | ✗ | ✗ | ✗ | ✗ | Addable. |
| Signals | ✗ (default `SIGPIPE` kills a writer; traps exit 133) | ✗ | ✗ | ✗ | crash events | A service needs `SIGTERM`; addable. |
| Threads | ✗ ("Oak creates no threads") | ✗ | ✗ | ✗ | `sim_sched` actors | Addable. |
| Current directory | ✗ | ✗ | ✗ | ✗ | ✗ | Addable. |
| Temporary files | ✗ | ✗ | ✗ | ✗ | ✗ | Addable once paths and exclusive create are general. |
| Terminal detection | ✗ | ✗ | ✗ | ✗ | ✗ | Addable. |
| Any of the above with `--link oak` / `--verified` | ✗ F3 | ✗ | n/a | n/a | n/a | Direction-dependent. |

For "you can write a CLI": blocked by F1, F2, F7. For "you can write a
service": additionally sleep, signals and sockets.

### 5.2 Hands-on friction (question 2)

Sizes of the programs I ended up with: hello 6 lines, stdin `cat` 19,
`wc -l` 45, file `cat` 95, file copy 95.

- **Partial writes.** `host_write_all` and `streamnative_drain_all` retry
  correctly when the hook reports a short count; F1 is the case where it does
  not report one. The `io` port leaves short `pwrite` to the caller by
  contract; my copy loop handles it and no test or simulation can reach that
  branch (F8).
- **EINTR.** Three policies: stream reads retry inside the shim; stream writes
  go through `fwrite`, and a zero count ends `host_write_all` with false; the
  `io` port returns `Interrupted` and retries nothing. Oak installs no signal
  handlers, so this is latent until a host program embeds Oak code.
- **Short reads** behave as documented; "a full buffer is not end of input" is
  easy to get wrong and is not simulable for `main` (F11).
- **Error mapping.** Stream errors are `-1` with no kind. `io` maps 17 errno
  values onto ten codes and everything else onto `IoFailed`: `EROFS`, `ELOOP`,
  `EMFILE`, `ENFILE`, `ESPIPE`, `ENOTEMPTY`, `EXDEV`. Removing a directory
  with `unlink` is `Access` on darwin and wasip1 and `Invalid` on Linux (the
  spec allows it). `ionative_last_errno` exists only in the native
  realization, so a program that prints it does not compile under `iosim`.
- **No way to clean up a directory.** There is no `rmdir`, so a program that
  calls `mkdir` leaves the directory behind (my probe did).
- **Files above 2 GiB and 4 GiB.** Offsets are `u64` and work. Counts are `u32`
  per request, which is fine. `stat` is the wart (F2).
- **Non-UTF-8 arguments and paths.** Preserved as bytes end to end. Paths are
  NUL-terminated windows the program assembles byte by byte in a region.
- **Borrowing around a region.** There is no span-to-view coercion, so writing
  bytes from the `io` region to stdout means never binding the region's span
  to a local: every call takes `span(&store)` afresh.
  `f(span(&x), len(x))` and `f(text_literal("…"), g())` where `g` does I/O are
  both rejected.
- **No formatted output.** Printing one integer is ten lines (a scratch array,
  a `TextBuilder`, `finish_text`, a subslice) in every probe.
- **Setup cost of one file read.** A ring, request storage, completion
  storage, a region, `io_attach`, `io_open_region`, the path copy, then
  submit and wait for each of open, read and close.

### 5.3 Simulation parity and determinism (question 5)

*Can one program run unchanged under simulation and natively?* For the `io`
port, yes, the whole program, provided its files stay within 4 KiB and 16
entries and the manifest is switched (F8, F9). For the value pattern, no: only
the pure core runs in both; `main` is native-only (F11).

*What is guaranteed* (from `110-testing.md`, and checked where I say so):
every finite tape is a complete run, and an exhausted tape reads as zero; each
attempt is a pure function of root seed, test name and attempt index; results
are identical for every worker count (checked on two suites); a `Sim` package
statically rejects `unsafe`, atomics and undeclared externs (checked); replay
checks the build fingerprint, the failure signature and the first 256 trace
events (checked once). Generators are pinned (SplitMix64, xoshiro256**,
HMAC_DRBG).

*What is not:* nothing checks that a scenario is itself deterministic (running
it twice and comparing traces is listed as open); behavior past 256 trace
events is unchecked; the corpus changes what a run does (a saved failure is
replayed first, which is why my second run of a failing test reported one
case).

### 5.4 Time (question 6)

- **Calendar.** Proleptic Gregorian; `Instant` is `i64` nanoseconds,
  1677-09-21 to 2262-04-11; the newer `Date` covers years 0000–9999.
- **RFC 3339.** Strict; lower-case `t` and `z` accepted on input; a space
  separator, more than nine fraction digits and five-digit years are refused.
- **Time zones.** None: no tz database, no way to learn the local offset;
  fixed offsets below a day only. Stated in `114-temporal.md`. Addable as a
  separate package without breaking anything.
- **Leap seconds.** `23:59:60` is `InvalidCivil`, as in Go. RFC 3339 admits it,
  so logs that contain one will not parse; document it.
- **2038.** No issue: I parsed and formatted `2038-01-19T03:14:08Z` and
  `2106-02-07T06:28:16Z`, and read the live clock on wasm32.
- **Monotonic versus wall.** `TimeSource` carries both; deadlines use the
  monotonic reading. A source is a snapshot: time moves only when the platform
  layer calls `timenative_refresh`, so a long computation in the core sees a
  frozen clock. Host differences are F15.

### 5.5 The page-allocator port (question 7)

Status: landed as `pagesnative` (two functions) with shims for mmap, wasi-libc
and weak freestanding hooks, plus failure plans in `arena`. It passes its one
test (1 MiB) and my 100 MB probe on the three targets. Open: the WASI defect
at the documented maximum (F5); `unsafe` in user code and the unchecked
pointer/size pair (F13); `u32` sizes; no growth, so a program must choose its
heap size up front; on WASI the region is zeroed eagerly, so 100 MB is
committed at once where mmap commits lazily; the allocation-failure loop in
the test runner, which the design note lists as open; and there is no general
allocator above pages, only `arena` (bump) and `slab`.

### 5.6 What a native replacement for the external tools needs here

- **Stateright-style checking** (F11): in-process case execution, a
  bounded-exhaustive mode over choice points, a state-fingerprint hook so
  visited states are skipped, and shortest-counterexample search.
- **`Oak.IoPort` / `Oak.ObjectStore` (Lean models of the port contracts):** the
  contract clauses as Oak theorems over the simulated realization, and a
  tape-driven differential between `iosim` without faults and `ionative` in a
  temporary directory in place of the fixed 68-tag consumer.
- **Calendar certificates** (`TimeGregorianLaws`, which uses `native_decide`
  over 3.65 million days): the same finite enumeration run by Oak's own
  evaluator.
- **The host boundary** (`Oak.Freestanding`, `Oak.Target.wasip1_profile`): a
  host ABI specified below libc (F3), since a contract over `fwrite` cannot be
  stated.

## 6. Debt and maintainability

- The hosted shims are C source assembled from Go string literals in
  `codegen/codegen.go` (about 200 lines across four emitters). They cannot be
  compiled, linted or unit-tested as C on their own, and F1 and F5 both sat in
  them. `stdlib/native/oak_io_host.c` shows the alternative: a real file.
- `ionative_execute` and `iosim_execute` remain long nested conditionals with
  no assertions (already recorded as F21 in `io-port-2026-09.md`).
- `iosim.oak` and `ionative.oak` each restate the port's types, op codes and
  error codes; nothing checks that the two surfaces agree except one e2e test.
  I diffed them: 45 shared public names, signatures equal apart from the effect
  clauses on `io_wait` and `io_poll`.
- `host_capabilities_cli_test.go` spells strings as byte arrays
  (`[8]u8{ u8(79), u8(65), ... }`); the tests would read better, and exercise
  more, with `str_bytes`.
- The WASI halves of the CLI tests skip without Wasmtime; their comment says
  "the minimal JavaScript WASI host has no args, environ, fd_read or
  random_get". `node:wasi` under Deno supplied all four, and the clock, for
  every wasip1 run in this review, so those halves could run wherever Node or
  Deno is present.
- Three files in scope do not carry a `package` clause and are spliced into
  the testing module (`sim_sched.oak`, `sim_storage.oak`, `testing.oak`), so
  their public names are global to every test.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| X1 | (C backend owner) Emit string bytes without greedy hexadecimal escapes | X1 | `str_bytes("\0a")` yields `0, 97`; `str_bytes("über 1é2 café")` builds and round-trips; a golden-corpus case covers a control byte and a non-ASCII byte each followed by `0`, `a` and `F`. | S | P0 | — |
| H1 | Write to the real descriptor and report failure | F1, F6 | The F1 program exits 1 with stdout closed (darwin, linux), with `/dev/full` (linux) and under Wasmtime; the F6 program leaves its bytes on descriptor 4. New test `TestHostWriteReportsFailure` in `host_capabilities_cli_test.go`. | S | P0 | — |
| H2 | Specify and enforce the entry point | F7, R6 | A spec section defines the admissible `main` signatures and the status range; `main` with a parameter, a missing `main` and an out-of-range type are Oak diagnostics with codes; an e2e test pins that 256 cannot exit 0. | S | P0 | decision Q3 |
| H3 | A general file package | F2, R5, R9 | `examples/cli/{cat,wc,cp}.oak` build for the three targets and pass one script: a missing input exits nonzero and creates nothing; a `0444` file and a file on a read-only mount are readable; a 300-byte path works; a FIFO works; the same sources pass under simulation. | L (read-only open and long paths alone: M) | P0 for the decision and the read path, P1 for the rest | Q1, Q6 |
| H4 | Run the hosted-runtime tests on the arm64 hosts | F4 | `arm64-hosts.yml` runs `host_capabilities_cli_test.go`, `clock_targets_cli_test.go` and `compiler/e2e_io_port_test.go` on `macos-15` and `ubuntu-24.04-arm` and fails on a skip. | S | P0 | — |
| H5 | Guard the WASI page shim | F5 | The F5 program exits 0 under Wasmtime and Node; `TestPagesMappedAtTheEdge` also requests `4294967295` bytes on every target and requires a clean answer. | S | P0 | — |
| H6 | One error convention and an open-ADT policy | F12, R4 | A spec section; the checker requires a wildcard arm for a type marked open outside its module (new diagnostic, tested); `oak mod bump` classifies a new variant accordingly; host APIs return `Result`. | M | P0 | Q2 |
| H7 | Rename the hosted packages and add `host.print` | R1, R2 | `oak doc host` lists no name starting with `host_`; the README hello world is the four-line form; the old names remain as aliases for one 0.x release. | M | P0 | — |
| H8 | One realization-selection mechanism | F9, F11, R3 | One module builds natively and runs its `Sim` tests with no manifest edit; building with a simulated realization selected is an Oak diagnostic; a stdin-to-stdout loop in `main` runs under `streamsim` faults. | M | P0 decision, P1 implementation | Q5 |
| H9 | Opaque port records and a host effect vocabulary | R7, R8 | The five records are `pub(opaque)` with constructors; each facility has its own effect; a test forbids `Host.Clock` in a core that does file I/O. | S | P0 | — |
| H10 | Fix `SimWalRecovery`, add a nightly campaign | F10 | `oak test --sim '^SimWal' --seed 11 --runs 1000 examples/testing` passes; a nightly workflow runs every `Sim` target for at least 10^5 attempts with a date-derived seed and uploads failing artifacts. | S | P0 for the example, P1 for the workflow | — |
| H11 | Simulation fidelity for `io` | F8 | Geometry (file size, entries, slots) is a parameter of attach; fault kinds for short write, short read, `Interrupted`, `Access` and `NoSpace` on write, each counted in the ledger; one tape cursor; state passed by span so two instances coexist; a property test runs random operation sequences against `iosim` without faults and `ionative` in a temporary directory and compares completions. | L | P1 | H8 |
| H12 | Exploration speed and exhaustive mode | F11 | A CI benchmark holds `SimLeaseTwoClients` above 10^5 cases a second on the arm64 runner; `oak test --exhaust depth` enumerates choice points with visited-state pruning and finds the F10 counterexample with no seed; `--check-determinism` runs each case twice and compares traces. | L | P1 | — |
| H13 | A host boundary the Oak linker can bind | F3 | `oak build --link oak hello.oak` produces a running executable on linux/arm64 and darwin/arm64; the `--verified` refusal for hello no longer names `host`. | L | P1 (P0 if Q4 is yes) | Q4 |
| H14 | Port Checkpoint's host to Oak | F4 | `examples/checkpoint` has no C source and `qualify.py` passes on the three targets. | M | P1 | H1, H3 |
| H15 | Page memory without `unsafe` in user code | F13 | The pages example compiles with no `unsafe` outside the standard library; sizes are `u64`. | M | P1 (API shape: P0) | language support for producing a `Buffer` from a library |
| H16 | Sleep, terminal detection, current directory | 5.1 | Each has a native realization on the three targets and a simulated one; a retry-with-backoff example passes under `timesim`. | M | P1 | H8 |
| H17 | Time: one civil API, specified monotonic semantics, one native package | R10, F14, F15 | The v1 cut exports one RFC 3339 parser; the spec states suspend behavior and resolution per host with a test; a freestanding build of a `timenative` program links against the weak hooks. | M | P1 (API choice: P0) | — |
| H18 | Housekeeping | F16, F17, F18, F19 | `examples/io` is replaced by the H3 examples; the three "32 bytes" comments say 64; `objstore` and `entropynative_drbg` are marked experimental or moved out of the cut; `io_open_region` reports a clamped file count; `120-io.md` states the directory-sync contract on WASI and the shim reports the refusal with a code other than `Closed`. | S | P2 (the WASI contract sentence: P0) | — |
| H19 | Emit the shims from real C files | §6 | The shim text lives in `stdlib/native/*.c`, is compiled with `-Wall -Werror` in CI for the three targets, and `codegen` includes it. | M | P2 | — |

## 8. Open questions for the maintainer

1. **Is `io` the 1.0 file API?** Recommended: no. Keep it as the storage port
   and add a small general file package; do not freeze "open creates".
2. **Are public error ADTs closed forever?** Recommended: add an open marking
   that forces a wildcard arm outside the defining module and use it for every
   host-facing error type.
3. **What may `main` return?** Recommended: `()` or `u8`.
4. **Does the 1.0 promise cover hosted programs under `--link oak` or
   `--verified`?** If yes, H13 gates the release. Recommended: state for 1.0
   that the verified profile covers closed programs only, and schedule H13 as
   the first 1.x item, unless verification of hosted programs is the headline.
5. **Value passing or module replacement?** Recommended: module replacement
   for every OS-facing realization, selected per command, with the values kept
   as the data model (R3).
6. **Path strings or directory capabilities for files?** Recommended:
   capabilities, since WASI needs them anyway and §12 of the library spec asks
   for them.
7. **Is the capability set for 1.0 "CLI" or "CLI and service"?** A service
   needs sleep, signals and sockets. Recommended: promise the CLI set in 1.0
   and list the service set as 1.x, which is compatible.
8. **Drop the package-name prefixes now?** Recommended: yes; it is cheap today
   and impossible after the freeze.
9. **Confirm "no time zone database and no leap seconds in 1.0".**
   Recommended: yes, documented, with zones as a later separate package.
10. **Should the simulated realizations be allowed to be smaller than the
    native ones?** Recommended: no; make the geometry a parameter and keep §12
    of the library spec as written.
