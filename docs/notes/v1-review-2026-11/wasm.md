# Reviewer `wasm`: WebAssembly (direct emitter, WASI preview 1 through C, playground)

Snapshot `6152059b`. Every reproduction below was re-run with `$OAK_HEAD` (`40d236d3`) and all of them reproduce at head. Between the snapshot and `origin/specification` (`df791979` when I checked) nothing in `wasm/`, `playground/`, `compiler/wasm*.go`, `tools/lanes`, `toolchain/`, `target/` or `run_cmd.go` changed; `cbuild.go` gained SDK link resolution only.

Local engines: Deno 2.9.6 (V8 15.0), whose `node:wasi` is a complete preview 1 host, so WASI modules were **executed** here, not only inspected. Zig 0.16.0 (CI pins 0.15.2). No Wasmtime: anything that depends on Wasmtime's own behavior is marked SUSPECTED.

## 1. Scope covered

**Read:** `wasm/` (emitter, `check`, `encoding`), `compiler/wasm.go`, `compiler/wasm_declarations.go`, `target/`, `toolchain/toolchain.go`, `cbuild.go`, `run_cmd.go`, `build_cmd.go` (Wasm paths), `tools/lanes`, `tools/solver-wasi`, `internal/wasmtest`, `playground/` (Go, page, workers, tests), `cmd/oak-browser`, the three root Wasm/WASI tests plus `host_capabilities_cli_test.go` and `clock_targets_cli_test.go`, `stdlib/{host,processnative,streamnative,entropynative,pagesnative,timenative,ionative}.oak`, `stdlib/native/oak_io_host.c`, the host shims in `codegen/codegen.go`, `examples/checkpoint`, `docs/spec/91-wasm.md`, `91-wasm-assembler-proofs.md` (first half), `90-backend.md` §2a, `docs/targets.md`, both Wasm notes, `.github/workflows/wasm.yml`, and the Wasm lines of `STATUS.md`, `STABILITY.md`, `formal.yml`.

**Ran:**
- The lane matrix (`tools/lanes`, lanes `c,wasm,wasip1`) at the snapshot and at head: 82 programs.
- WASI builds through `oak build --target wasip1/wasm32`, executed under Deno's `node:wasi`: hello world; arguments, environment and exit status; stdin to stdout; file reading through the `io` port (`replace io => ionative`); clock; entropy; page memory; traps (assert, bounds, division, oversized frame); exit codes.
- `examples/checkpoint` (its own `build.sh wasi` and `wasi-reactor`) and `tools/solver-wasi/build.sh`, both run under Deno.
- The self-hosted solver (22,991 lines) through the registered WASI target.
- Direct-emitter probes from JavaScript (aggregates, guards, deep tail recursion, multiple packages).
- A hand-linked reactor module exporting Oak functions, called from JavaScript.
- The browser compiler (`GOOS=js`) built outside the repository, timed under Deno; `playground/compiler-session_test.mjs` under Deno; `playground/browser_test.ts` in headless Chrome 158 against a scratch copy.
- `gh run list` for `wasm.yml` (last 200 runs).

**Not covered:** execution under Wasmtime; the clang plus `OAK_SYSROOT` toolchain route (no wasi-libc sysroot here); the Lean checks (`spec/lean` is not built); `91-wasm-execution.md` and the five `91-wasm-*-proof.md` documents beyond their summaries; the retained-bytes fixtures of the seven emitter paths; `benchmarks/wasm` beyond its claims about gates.

**Probe tools** (to re-run the reproductions): `probes/wasm/tools/run_wasi.mjs` (runs a WASI command under `node:wasi`; `--env K=V`, `--dir guest=host`; prints `[host] exit status N` or the trap), `run_core.mjs` in the same directory (instantiates an import-free module and calls one export), and `inspect.py` (lists sections, imports, exports, memory limits). Probe sources are in the sibling directories `p1` to `p14` and `head`.

**Incidents:**
- One of my commands ran `zig cc --version` with the working directory at the snapshot root, which makes Zig 0.16 write an empty `a.o` there. I reported it to the coordinator, who removed it; nothing else in the worktree changed.
- Before the environment script set a private `TMPDIR`, two native-lane builds of `tailsum.oak` (`--native`, `--link oak`) wrote four verdicts into the shared native verdict cache under the system temporary directory.

## 2. What is solid

- **WASI through C works for a real CLI.** Built through the registered target and executed: arguments (including an empty one), one environment variable, exit status, stdout and stderr, streaming stdin, file read through `ionative`, `clock_gettime`, `getentropy`, and 1 MiB of page memory. Native and WASI runs gave the same output and status in every case.
- **Corpus agreement.** 81 of 82 programs build for `wasip1/wasm32`; all 80 that run agree with the C lane (79 values, one shared timeout). Same result at head. One program (`section.check.oak`) builds for WASI where the Darwin C lane cannot.
- **Module hygiene.** A WASI module exports only `memory` and `_start`, imports only `wasi_snapshot_preview1`, and pays for what it uses: hello world is 2,873 bytes with 5 imports; the file reader is 36,888 bytes with 19.
- **Traps are fail-stop.** A failed `assert` prints `oak: assertion failed at file:line` and traps; bounds and division failures trap; a 32 MiB frame traps with `memory access out of bounds` (stack-first layout) where native gets SIGSEGV.
- **Direct emitter guards.** From JavaScript: Bool outside 0/1, a `u8` argument of 256 or -1, and an out-of-range sum tag all trap at entry; records and sums cross as flattened scalars and multi-value results as the spec says.
- **The byte validator is independent in code.** `wasm/check` imports only the standard library; `wasm/encoding` imports only `fmt`; the emitter uses `encoding` for LEB and calls `check.Validate` on final bytes (`wasm/emit.go:297-301`). Two fuzzers and an engine cross-check exist. It checks structure and types, not Oak meaning, and says so.
- **The playground works in a real browser.** `browser_test.ts` passes all eight checks in headless Chrome 158 (result 4950, cold start 710 ms, compile 66 ms cold and about 4 ms warm, infinite loop terminated). The nine session tests pass under Deno.
- **The two hand-rolled WASI builds work with Zig 0.16:** checkpoint `put`/`get` round-trips a record; the solver answers the README frame with `s SATISFIABLE`.

## 3. Findings

### Answers to the seven questions, in brief

| # | Question | Answer | Evidence |
| --- | --- | --- | --- |
| 1 | Direct emitter status, refusals, W3 | 46 of 80 admitted; the 34 refusals split 21 memory, 13 other (table in F8). Call it **experimental and outside the 1.0 promise**. W3 need not gate 1.0: the C path carries WASI. W3 alone will not admit the ten standard-library programs (F8). Milestones: W0 implemented subset, W1 partial, W2 planned, W3 partial (flattened aggregates only), W4 partial, B0 initial, B1 partial, H0/H1/C0/C1 planned. | F1, F8, F9 |
| 2 | WASI hands-on | Everything asked for builds and runs. Problems are in what the build does not pin or check (F2, F3, F4, F5). | §2, F2–F5 |
| 3 | Host packages on `wasip1` | `host`, `processnative`, `streamnative`, `timenative`, `entropynative`, `pagesnative`, `ionative` all work. Not available: `open_direct` (returns Invalid by design), `timehost` (freestanding only), `objc`, and networking (`lib/rpc` links a host-built Go archive). File access through `ionative` on WASI has no test. | §2, F6 |
| 4 | Embedding ABI, playground | Direct modules: scalars only, every function exported, no manifest from the CLI (F9). Through C: possible only by hand (object output plus a manual reactor link); spans cross as a pointer to `{base, len}` in linear memory. Playground: works, but its source gate is stale (F10). A hosted scalar playground is technically shippable; it cannot print or handle text. | F9, F10 |
| 5 | Scope decisions | Preview 2, components, threads, 64-bit memory: out of 1.0. SIMD128: no lane; works opt-in through LLVM (F12). Tail calls: needed for correctness in the direct emitter (F1); not needed on the C path. | §8 |
| 6 | STATUS.md claims | What is claimed is accurate and conservative. The gap is what has no row at all (F11), and one sentence in `targets.md` about Wasmtime (F6). | F6, F11 |
| 7 | CI health | Node 22 runs everything except one job that uses Wasmtime 51. 36 of 86 completed push runs were cancelled by supersession. The corpus agreement step uses a stub WASI host and cannot fail on refusals (F6, F14). | F6, F14 |

### F1. The direct emitter does not eliminate tail calls, so recursion the language accepts as constant-stack exhausts the engine stack

**Severity:** high (for any claim that `core/wasm32` agrees with the C lane; medium if the target is declared experimental). **Status:** CONFIRMED, reproduces at head.

```
$ cat tailsum.oak
sum_to: (n: u64, acc: u64): u64 = n == u64(0) ? acc | sum_to(n - u64(1), acc + n)

main: (): i32 {
  total: u64 = sum_to(u64(10000000), u64(0))
  total == u64(50000005000000) ? i32(42) | i32(1)
}
$ oak build -o t tailsum.oak && ./t; echo $?                       # 42
$ oak build --native -o t tailsum.oak && ./t; echo $?              # 42 (also --link oak)
$ oak build --target wasip1/wasm32 -o t.wasm tailsum.oak           # runs: exit status 42
$ oak build --target core/wasm32 -o t.core.wasm tailsum.oak        # admitted, 131 bytes
$ deno run --allow-read run_core.mjs t.core.wasm main
TRAP: RangeError Maximum call stack size exceeded
$ deno run --allow-read run_core.mjs t.core.wasm sum_to 100000n 0n
TRAP: RangeError Maximum call stack size exceeded
```

Mutual tail recursion (`is_even`/`is_odd` to 4,000,000) behaves the same: 42 through C, a trap in the direct module. The disassembly shows a plain `call 1` followed by `local.set`; `wasm/emit.go:698-716` emits opcode `0x10` for every `OpCall`.

The discipline spec accepts tail recursion because it "compiles to a loop in the C backend ... genuinely constant-stack" (`docs/spec/85-discipline.md:80-93`), and non-tail recursion is rejected (`OAK-D0101`). The Wasm profile says only that "execution resources are finite" (`91-wasm.md` §2). The note's claim that "every admitted program agrees with C except that divergent one" (`wasm-wasi-browser-2026-09.md:359-362`) holds on the corpus only because its single recursive program diverges by design, and `tools/lanes/main.go:251-256` counts an engine trap as agreeing with a timeout.

**Why it matters:** this is a silent behavioral difference between lanes on a program the checker certifies as bounded. It decides whether gate G2 means anything for the direct lane.

### F2. The WASI build is not fail-closed: it reports success for a module no engine accepts, and for a package with no `main`

**Severity:** medium. **Status:** CONFIRMED, reproduces at head.

(a) A `c.extern` binding whose prototype differs from wasi-libc's:

```
$ cat sig.oak
// write(2) bound with a 64-bit result, as prove/solver/lean.oak:22 binds it.
c_write: (fd: c.Int, data: c.Ptr, count: c.Size): c.UInt64 = c.extern("write")

main: (): i32 {
  msg: [3]u8 = [3]u8{ u8(104), u8(105), u8(10) }
  part: []u8 = view(&msg)
  n: u64 = u64(c_write(c.Int(1), c.span_of(part)))
  n == u64(3) ? i32(0) | i32(1)
}
$ oak build -o sig sig.oak && ./sig; echo $?
hi
0
$ oak build --target wasip1/wasm32 -o sig.wasm sig.oak; echo $?
Built sig.oak -> sig.wasm
0
$ deno eval "console.log(WebAssembly.validate(Deno.readFileSync('sig.wasm')))"
false
```

`WebAssembly.compile` reports `Compiling function #9 failed: local.set[0] expected type i64, found call of type i32`. Running `zig cc` by hand on the emitted C with Oak's flags gives the identical file with no diagnostic. The same happens for `open` bound as `prove/solver/shell.oak:20` binds it. In a larger build the linker instead warns and substitutes a trapping stub, and `oak build` still prints `Built`:

```
$ oak build --target wasip1/wasm32 -o solver.wasm <copy of prove/solver>
wasm-ld: warning: function signature mismatch: open
>>> defined as (i32, i32) -> i64 in .../program.o
>>> defined as (i32, i32, i32) -> i32 in .../libc.a(posix.o)
Built solver -> solver.wasm
```

`92-ffi.md` §2.3 makes a wrong binding the author's fault, so this is not a compiler bug in the narrow sense. But an `ssize_t` or `int` result bound as a 64-bit type is ABI-tolerated on both ARM64 tier-1 targets and wrong only on wasm32, where calls are typed, and Oak emits its own prototype so the C compiler cannot object. The repository's own solver has five such bindings (see "Outside my scope").

(b) A package with no `main`:

```
$ printf 'pub twice: (x: u32): u32 = x + x\n' > nomain.oak
$ oak build --target wasip1/wasm32 -o nomain.wasm nomain.oak; echo $?
Built nomain.oak -> nomain.wasm
0
$ deno run -A run_wasi.mjs nomain.wasm
[host] TRAP/ERROR: RuntimeError: unreachable
$ oak build -o nomain nomain.oak
clang: error: linker command failed with exit code 1
oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
```

wasi-libc declares the user's `main` weak, so the link succeeds and `_start` reaches a trap stub.

**Why it matters:** the direct emitter validates final bytes before returning anything; the tier-1 target does not check its output at all. A user porting FFI code from ARM64 gets an artifact that will not load and no hint why.

### F3. What a WASI module requires of its host comes from toolchain defaults that Oak neither sets nor records

**Severity:** medium (and a freeze risk). **Status:** CONFIRMED for Zig 0.16 and for the linker layout; SUSPECTED for the clang route as a whole.

- **Stack and memory.** `cbuild.go:96` and `toolchain.go:105-110` pass no stack or memory flag. With Zig 0.16 every module, including hello world, declares 257 initial pages (16.4 MiB), no maximum, and a 16 MiB stack (`__stack_pointer` = 16777216, data placed above it). With stock clang 23 and `wasm-ld` 23, the other documented route, a trivial link gets a 64 KiB stack (data at 65536, two pages). Oak programs put their buffers on the stack by design, so the same source can run under one toolchain and trap under the other. Confirming the clang route needs a wasi-libc sysroot.
- **Feature baseline.** `DefaultCPU()` is empty for hosted targets (`target/target.go`), so Zig's `generic` applies. A default build of a small stream program contains 20 bulk-memory instructions and one sign-extension instruction; `--cpu mvp` removes both. `--cpu lime1` (LLVM's named baseline) produces a byte-identical file to the default for that program.
- **Versions.** CI pins Zig 0.15.2 (`wasm.yml:65-67, 95-97`); no supported range is documented for users.

**Why it matters:** "tier-1 on WASI preview 1" has no stated meaning for which engines can load the output or how deep a frame can be.

### F4. The default WASI link removes the name section along with DWARF, so traps cannot be symbolized

**Severity:** medium. **Status:** CONFIRMED, reproduces at head.

`-Wl,--strip-debug` (`toolchain.go:109`) leaves hello world with **zero** custom sections. The same C linked without it is 939,965 bytes, of which `name` is 616 bytes and the rest DWARF, `producers` and `target_features`. A trap then surfaces as a bare `RuntimeError: unreachable`, and an engine that prints a backtrace has only function indices to show. Separately, bounds and division failures print nothing on any hosted target (native exits 133 silently); only `assert` prints a location.

**Why it matters:** G8 asks for usable diagnostics; on WASI a production trap gives the user nothing to act on. PR #828 (`oak build --debug`) is about DWARF; I did not check whether it also keeps names in default builds.

### F5. `main`'s result reaches the WASI host unreduced; native reduces it modulo 256

**Severity:** low to medium (a semantics decision). **Status:** CONFIRMED under Deno; Wasmtime's treatment of large codes SUSPECTED.

```
$ printf 'main: (): i32 = i32(300)\n' > exit300.oak
$ oak build -o e exit300.oak && ./e; echo $?                       # 44
$ oak build --target wasip1/wasm32 -o e.wasm exit300.oak
$ deno run -A run_wasi.mjs e.wasm
[host] exit status 300
```

`i32(0) - i32(1)` gives 255 natively and -1 through `proc_exit`. The spec says only that `_start` "exits with its status" (`90-backend.md` §2a). `tools/lanes/run.mjs:58` reduces modulo 256 before comparing, so the lane matrix cannot see the difference.

### F6. The evidence for gates G1, G2 and G6 on WASI is thinner than the documents suggest

**Severity:** medium. **Status:** CONFIRMED by reading the tests and workflow.

- **Files.** No test builds the `io` port for `wasip1/wasm32` (`git grep -l wasip1 -- '*_test.go'` finds `wasip1_cli_test.go`, `host_capabilities_cli_test.go`, `clock_targets_cli_test.go`, the target and toolchain unit tests and `wasm/encoding/lean_test.go`; none of their programs imports `io`). My probe (`replace io => ionative`, open, `pread`, write to stdout) passes, so this is missing evidence, not a known defect.
- **Checkpoint and the solver do not use the target.** `examples/checkpoint/build.sh:27-36` and `tools/solver-wasi/build.sh:16-22` run `oak build --emit-c` and then their own `zig cc -target wasm32-wasi -O2 -flto ...`. Checkpoint's file and stream I/O is 6.4 KB of hand-written C (`host.c`); its Oak part is 56 lines of record format and CRC. The production note's "Checkpoint passed native and WASI qualification" is true of that build, not of `--target wasip1/wasm32` or the Oak host packages.
- **The corpus step runs on a stub host.** `wasm.yml:109-114` sets `OAK_WASM_TEST_ENGINE=node`; `tools/lanes/run.mjs:30-56` implements `proc_exit`, `fd_write`, empty arguments and environment, and answers every other import with ENOSYS. `targets.md` says "CI runs it under Wasmtime"; that is true only of the `go test` step in the same job.
- **The corpus step cannot fail on refusals.** `tools/lanes/main.go:236-242` skips `refuse` and `-` cells. If every `wasip1` build were refused, or Zig were missing, the command would exit 0.
- **Tests on the target.** `oak test --target wasip1/wasm32` builds tests and reports them as built, not run (`STATUS.md:190`).
- **Skips.** Without Wasmtime the WASI execution tests skip locally, although Node 22 and Deno ship a complete `node:wasi` host that ran all of them for me.

### F7. `oak run --target wasip1/wasm32` gives the guest the whole working directory and no environment

**Severity:** medium (a defaults decision). **Status:** CONFIRMED by code (`toolchain.go:217-221`: `wasmtime run --dir=.`); the resulting behavior under Wasmtime is SUSPECTED, since Wasmtime does not pass the environment unless told to.

Native `oak run` inherits the environment; the WASI run does not, and its preopen is read-write. Through `OAK_EMULATOR` with my Deno host, arguments and exit status propagate correctly (`oak run ... -- alpha --beta` exits 3).

### F8. Two structural limits, not linear memory, keep standard-library programs out of the direct emitter

**Severity:** medium. **Status:** CONFIRMED, reproduces at head.

Refusals among the 80 programs the C lane runs (reproduced; matches the note's 34):

| Cause | Count | Example message |
| --- | ---: | --- |
| Span types `[*]T` | 12 | `ring_check: type [*]RingCursor is outside ...` (10 of these are this one prelude function) |
| Local arrays and index assignment | 7 | `zero-initialized local values of type [4]u8` |
| View types `[]T` | 2 | `tokens_count: type []u8` |
| Strings | 2 | `expression type string` |
| Floats | 2 | `norm: type f32` |
| Refinement types | 2 | `lookup: type Slot` |
| Extern bodies | 2 | `requires concrete, non-extern, non-dispatched functions` |
| Kernel, function value, variadic, method call, measured constant | 1 each | |

- **No reachability pruning.** `compiler/wasm.go:61-70` lowers every function in the module. An unreferenced helper refuses the whole program:

```
$ printf 'helper: (x: f64): f64 = x + 1.0\n\nmain: (): i32 = i32(42)\n' > unused.oak
$ oak build --target core/wasm32 -o u.wasm unused.oak
wasm: helper: type f64 is outside the scalar and flattened-aggregate OptIR subset
```

  Any `import(std)` program therefore stays refused until the entire flat prelude (strings, floats, SIMD) is admissible, whatever the program uses.
- **128 functions per module**, in the emitter (`compiler/wasm.go:83`, `wasm/emit.go:158`) and the validator (`wasm/check/validate.go:20`). The emitted C for `examples/stdlib_ring.oak` defines about 800.

**Why it matters:** the production plan's "P3: linear memory ... the cause of 21 of the 34 remaining refusals" overstates what W3 buys. Ten of those 21 also need pruning and a higher limit.

### F9. A core module exports every function, private ones included, and the CLI writes no description of them

**Severity:** medium (a freeze risk if the target is ever promised). **Status:** CONFIRMED, reproduces at head.

```
$ oak build --target core/wasm32 -o multi.wasm multi      # main.oak imports example.com/multi/util
export: func "example_dcom_smulti_sutil__hidden"            # not pub
        func "example_dcom_smulti_sutil__twice"
        func "main"
```

`wasm/emit.go:273-274` exports each function under its checked name. The typed manifest (`wasm.Export`, the only record of Bool versus `u32` versus `i32`, and of leaf order) is returned by the Go API and shown by the playground, but `build_cmd.go:183-197` writes only the bytes. An embedder must read the Oak source and know that records flatten in declaration order, that a sum is a `u32` tag plus every variant's payload, that inactive payloads must still be in range, that `u64` is a BigInt and that `u32` results arrive signed (`big()` returned -294967296).

### F10. The playground's source gate and text lag the emitter

**Severity:** medium for a hosted playground; low otherwise. **Status:** CONFIRMED, reproduces at head.

`playground/compile.go:52-57` refuses any top-level statement that is not a function. Scalar v2 admits records, sums and constant bindings:

```
"Point: type = struct { x: i32, y: i32 }\nmain: (): i32 = Point { x: 40, y: 2 }.x + 2"
  playground.Compile: "playground scalar profile accepts function declarations only; ..."
  oak build --target core/wasm32: 46 bytes, main() = 42
"LIMIT: u32 = 42\nmain: (): u32 = LIMIT"
  playground.Compile: same refusal;  oak build: 37 bytes, main() = 42
```

`TestCompile` pins the refusal of `data: u32 = 1`. The page header says "scalar v2" while its help line says "No imports, memory, floats or shifts yet" (`web/index.html:21`); shifts compile. The README still describes v1 and says the Chrome smoke test awaits a rerun; it passes (see §2) but is not in CI.

Measured payload: `oakc.wasm` is 42,836,622 bytes (the documents say about 39 MiB); 8.6 MB with gzip -9, 6.9 MB with brotli -q 9; `-ldflags='-s -w'` saves 1%. Under Deno: 0.5 s Go start, 112 ms first compile, about 5 ms warm, 30 MiB of Wasm memory.

### F11. STATUS.md and STABILITY.md barely cover Wasm; three documents disagree about WASI

**Severity:** low to medium. **Status:** CONFIRMED.

- `STATUS.md` has one Wasm row ("Wasm LEB integer prefixes", line 56) and a mention inside "Targets and cross builds" (line 190). There is no row for the scalar profile, the WASI target, the Lean execution, typing and module models (31 files, 6,552 lines under `spec/lean/Oak/Wasm*.lean`), or the playground, so the inventory test pins nothing about them. What the file does claim checks out: `--verified` refuses (`compiler/wasm.go:39-41`, `TestBuildWasm`), the finite Lean pins exist and are required in `formal.yml`, the seven v2 opcodes are stated as unmodeled.
- `STABILITY.md` does not mention Wasm, WASI, target spellings or profile identities.
- The W roadmap table still lists WASI (H1) as planned and its text says the first registered target is `core/wasm32` with a future `wasi/wasm32`; `targets.md` and the production note record `wasip1/wasm32` as landed. `targets.md` is headed "Snapshot: 2026-10-06" and contains 2026-11-28 results.
- `91-wasm.md` interleaves the normative profile with a dated log of byte counts and timing runs; a reader cannot tell which sentences are the contract.

### F12. Portable SIMD has no Wasm lane; it reaches SIMD128 only through LLVM's vectorizer, on request

**Severity:** low. **Status:** CONFIRMED.

`codegen/simd.go` has NEON, RVV and SVE branches and a scalar fallback (`struct { u8 lanes[16]; }` with loops). On wasm32 the fallback is used, and `arm64.*` calls take their portable definitions. Oak never passes `-msimd128`. For a program that adds a splat to four 16-byte chunks read from stdin: default build 0 vector instructions; `--cpu generic+simd128` 124 (including four `i8x16.add`), and the module runs correctly. `93-simd.md` does not mention Wasm and no test covers it.

### F13. Command-line rough edges on the Wasm targets

**Severity:** low. **Status:** CONFIRMED, reproduce at head.

- `--native` is silently ignored for `wasip1/wasm32` (output byte-identical to the plain build), while `--link oak` and `--verified` are refused.
- `oak run --target core/wasm32` with an emulator set fails with `target core/wasm32 uses wasm output, not EmitC`; without one it says no user-mode emulator exists. There is no CLI way to run a core module.
- The `--target` help text names `core/wasm32` as an example and not the tier-1 `wasip1/wasm32`.

### F14. CI: one engine family, frequent cancellation, a hand-kept allowlist

**Severity:** low. **Status:** CONFIRMED from `gh run list --workflow wasm.yml --limit 200` (2026-10-19 to 2026-11-28).

- Pushes to `specification`: 49 success, 36 cancelled, 1 failure, 2 in flight. The snapshot commit's own run was cancelled. The single failure was `TestWasmSolverBackendAgreement/arm64`.
- The nightly schedule was added on 2026-11-28 (`7dde726e`) and had not yet fired, so G1's nightly run is unproven.
- Direct-emitter modules are only ever executed by V8 (Node 22 in CI, Deno locally). Wasmtime 51 appears in one job, on x86_64 Linux, and in `checkpoint.yml` through its Python binding.
- `node:wasi`, used by the solver and checkpoint runners, is marked experimental by Node. `solver_wasi_test.go:22` hard-codes `node` instead of using `internal/wasmtest`.
- The `wasi-target` job selects tests by a literal regular expression (`wasm.yml:108`). All eight WASI-gated tests are in it today; a new one that is not added will skip everywhere else and run nowhere.

### What rests on Lean in this area, and what a native replacement needs

| Claim | Where it lives today | Native replacement |
| --- | --- | --- |
| LEB decode and encode laws; instruction and sequence round trips (58 v1 forms) | `Oak.WasmLEB`, `WasmEncoding`, `WasmInstruction`; Go outcomes pinned by generated `by decide` goals that need `lake` (`TestWasmLEBMatchesLean`, `TestWasmEncodingMatchesLean`) | These are **bounded bit-vector facts** (a u32 LEB is at most 5 bytes, an s64 at most 10; 65 opcode forms). State them as contracts over fixed-size byte arrays on the existing Oak writer (`asm/selfhost/wasm.oak`, 131 lines) and a new Oak reader, and discharge them with `oak prove`. No induction is required. Covering the seven v2 opcodes comes with it. |
| Target registry facts (`wasip1_profile`, `core_wasm_profile`, runner selection) | `Oak.Target`, all `by decide` over a 12-element enumeration | Exhaustive evaluation of an Oak table; trivial for any native prover. |
| Typed execution, control, calls, module decoding | `Oak.WasmExecution`, `WasmControl`, `WasmCalls`, `WasmModule`, `WasmTyping`, compared with the engine on 1,983 cases | Self-host the validator and a scalar interpreter in Oak. That part is execution. Validator soundness (well-typed modules do not get stuck) is an inductive metatheorem; whether `oak prove` can express induction over instruction sequences is the question for the prover reviewers. |
| Source-to-bytes correspondence (milestone W2) | Does not exist; execution tests on V8 stand in | Add a Wasm stack-machine semantics as a third lane of the per-body verifier that already checks AArch64 and RV64 bodies symbolically. The scalar profile has no flags, registers or memory, so it should be the cheapest lane to verify, and it would let `--verified` mean something for `core/wasm32`. |
| Source-pinned Core derivation for the bitwise module | `spec/wasm-core`, a hand transcription of the official rules | No native route without importing the official semantics; keep it out of the 1.0 claim. |

Speed is part of the requirement: the Lean steps carry 20- and 45-minute timeouts in `formal.yml`. A bounded native proof of the LEB and instruction laws should run in seconds, per push.

### Outside my scope

- **The `io` port's open always creates and always wants write access** (`stdlib/native/oak_io_host.c:61`, `O_RDWR | O_CREAT`). My file reader, run in an empty directory, exits 0 and leaves an empty `data.txt`; on a mode-0444 file it exits 13 (Access). Same natively and on WASI. A read-only preopen, the normal way to hand a WASI program its input, cannot be used. (Issue #106's area.)
- **Bounds and division traps carry no message** on hosted builds; only `assert` reports a location.
- **`prove/solver` binds libc with LP64-only types:** the results of `read`, `write`, `creat` and `open` as `c.UInt64` and of `pread` as `c.Int64`, and `open` with two parameters (`driver.oak:14`, `driver.oak:19`, `lean.oak:21-22`, `shell.oak:20`). `tools/solver-wasi/build.sh:19-20` works around it with `-Dread=...` and LTO.

## 4. Freeze risks

| Surface | Why it is hard to change later | Decision needed | Recommendation |
| --- | --- | --- | --- |
| Whether `core/wasm32` is in the closed, supported target set | Its exports, flattening rules, traps on non-canonical inputs and profile strings would all become promises | In or out of the 1.0 promise | Out. Mark it experimental in `STABILITY.md`; keep versioning it through the profile identity. |
| The `wasip1/wasm32` artifact contract | Users will build deployment around feature level, stack size, memory minimum and the export set | What the target guarantees (F3) | Pin an explicit `-mcpu` (LLVM `lime1`), an explicit stack size equal to the native default (8 MiB), `--stack-first`, exports limited to `memory` and `_start`. Write it in `90-backend.md` §2a and test it. |
| `main`'s result as exit status | Programs and scripts will depend on it (F5) | Reduce modulo 256 everywhere, or restrict the range | Reduce modulo 256 on every hosted target, as native already does; document that WASI hosts may reserve 126 and above. |
| `oak run` on WASI | The preopen and environment policy is observable behavior (F7) | Capability defaults | Keep the working directory preopen and inherit the environment, matching native `oak run`, which the source already describes as a convenience and not a sandbox. Say so in `115-tooling.md`. |
| Target spelling | `wasip1` leaves room for `wasip2`; fine as is | None now | Reserve `wasip2/wasm32`; do not ship it in 1.0. |
| The C ABI of Oak exports on wasm32 | If embedding through C is promised, `oak_<name>` symbols and the by-pointer span struct become an ABI | Whether embedding is in 1.0 | Not in the 1.0 promise; ship a library build mode in 1.x and specify the ABI then. |
| `ionative` open semantics on WASI | See "Outside my scope" | Read-only open | Add a read-only open before the IO surface freezes. |

## 5. Gaps against a 1.0 user's expectations

| Gap | Can it be added compatibly after 1.0? |
| --- | --- |
| No way to produce a library or reactor module; embedding through C needs a manual `zig cc -mexec-model=reactor -Wl,--export=...` on an object (`-o x.o --header x.h` works and I called the result from JavaScript) | Yes |
| `oak test --target wasip1/wasm32` does not run tests | Yes |
| Running a WASI program needs Wasmtime on PATH; the refusal is clear, but `node:wasi` hosts are not used as a fallback | Yes |
| No symbol names in traps, no debug information | Yes |
| No networking on WASI | Yes (preview 2) |
| No SIMD128 lane | Yes |
| Core modules: no memory, strings, floats, imports; no manifest or bindings; cannot be run from the CLI | Yes, while experimental |
| No user documentation for "Oak on WebAssembly"; the material is engineering notes | Yes, but should exist at 1.0 |
| Feature baseline, stack size, exit status, runner defaults undefined | **No.** These are the P0 decisions. |

## 6. Debt and maintainability

- **Two WASI build recipes outside the tool** (checkpoint, solver) with their own flags (`-O2 -flto -s`), so the shipped WASI examples do not exercise the shipped target.
- **Four JavaScript or Python WASI hosts:** `tools/lanes/run.mjs` (stub), `examples/checkpoint/run-wasi.mjs`, `tools/solver-wasi/run.mjs`, the Python Wasmtime bindings. One shared host module would do.
- **The proved assembler is not on the production path for v2 opcodes.** `wasm/encoding`, its Oak twin and the Lean model cover v1; the emitter writes the seven v2 opcodes directly (`wasm/integer.go:123`, `wasm/emit.go:776, 864`).
- **Seven lowering paths** (direct block, four-block loop, diamond, forward CFG, region loop, recursive structured, dispatcher), each with retained-byte fixtures. The recursive structured path looks able to subsume four of them; every extra path is another place for a path-specific miscompile.
- **The lane harness treats a trap as agreement with a timeout** and has no floor on admissions (F1, F6).
- **`91-wasm.md` is half specification, half changelog** (F11).
- **Stack bound unused.** Because recursion is bounded by the discipline, a static stack bound exists in principle; nothing computes it or checks it against the linked stack size.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| WASM-01 | State Wasm support for 1.0 | No document says what is promised (F11) | `STABILITY.md` marks `wasip1/wasm32` (through C) tier-1 and `core/wasm32` experimental and outside the promise; `targets.md`, the W roadmap and `oak help build` agree | S | P0 | maintainer decision |
| WASM-02 | Pin the WASI artifact contract | F3 | `toolchain.Resolve` adds an explicit `-mcpu`, stack size and `--stack-first` for WASI; a test parses a built module and asserts initial pages, the stack pointer, the export set, imports limited to `wasi_snapshot_preview1`, and no instruction outside the baseline; `90-backend.md` §2a records it and the supported Zig versions | M | P0 | WASM-01 |
| WASM-03 | Make the WASI link fail-closed | F2 | `sig.oak` above fails with a diagnostic naming `write`; `nomain.oak` fails with "package has no main" on every target; a built module is validated before `Built` is printed; the solver's five bindings use `c.Int`/`c.Long` | M | P0 | |
| WASM-04 | Tail calls in the direct emitter | F1 | Either `tailsum.oak` and the mutual example return 42 from `core/wasm32`, or the build refuses any recursive cycle with a stable message; the corpus gains a deep terminating tail-recursion program with `.exit42`; `agrees()` no longer accepts a trap for a value | S to refuse, M to lower | P0 | |
| WASM-05 | G6 evidence through the registered target | F6 | A test builds an `ionative` program for `wasip1/wasm32` and runs create, write, read, rename, readdir and unlink in a preopened temporary directory under Wasmtime; the corpus step runs WASI modules under Wasmtime; `tools/lanes` takes `--min-admitted wasip1=81` and CI passes it | M | P0 | |
| WASM-06 | Specify exit status and `oak run` defaults | F5, F7 | `90-backend.md` and `115-tooling.md` state both rules; a test runs exit codes 0, 42, 300 and -1 natively and under Wasmtime and compares | S | P0 | maintainer decision |
| WASM-07 | Keep function names in WASI modules | F4 | A trapping module's Wasmtime backtrace names the Oak function; hello world grows by under 1 KB | S | P1 | #828 |
| WASM-08 | Sync the playground with scalar v2 and test it in a browser in CI | F10 | The record and constant programs above compile in the playground; page and README text match the profile; `browser_test.ts` runs in `wasm.yml` | S | P1 | |
| WASM-09 | Prune and export by visibility in the direct emitter; write the manifest | F8, F9 | `unused.oak` compiles; only root `pub` functions and `main` are exported; `oak build --target core/wasm32` writes the typed export manifest beside the module | M | P1 | |
| WASM-10 | Run tests on WASI | F6 | `oak test --target wasip1/wasm32` executes tests through the resolved runner and reports pass or fail | M | P1 | |
| WASM-11 | Move checkpoint and the solver onto `--target wasip1/wasm32` | F6, debt | Both `build.sh` scripts call `oak build --target wasip1/wasm32`; `checkpoint.yml` qualifies that output | M | P1 | WASM-03 |
| WASM-12 | Rows in STATUS.md for the scalar profile, the WASI target, the execution models and the playground | F11 | The inventory test snapshots them | S | P1 | |
| WASM-13 | A second engine family for direct-emitter tests | F14 | The `wasi-target` job also runs the scalar execution corpus through `wasmtime --invoke` | S | P1 | |
| WASM-14 | Use `node:wasi` as the fallback WASI host in tests | F6, F14 | Without Wasmtime, the host-capability tests run under `internal/wasmtest` with a full host instead of skipping; `solver_wasi_test.go` stops naming `node` | S | P1 | |
| WASM-15 | Native proofs of the LEB and instruction laws | Direction: replace Lean | `oak prove` discharges round trips for u32, s32 and s64 LEB and all 65 opcode forms over the Oak writer and a new Oak reader, in under a minute, with no `lake` step | M | P1 | prover capacity |
| WASM-16 | Library (reactor) output through C | Embedding gap | `oak build --target wasip1/wasm32` on a package without `main` writes a module exporting its root `pub` and `export("...")` functions; the span ABI is specified; checkpoint's reactor uses it | L | P2 | WASM-03 |
| WASM-17 | Linear memory in the direct emitter (W3) | 21 refusals, of which 11 are unblocked by memory alone | Arrays, spans and views admitted; corpus admissions rise to at least 57 | L | P2 | WASM-09 |
| WASM-18 | Per-body translation validation for Wasm (W2) | Direction; makes `--verified` meaningful here | The native verifier accepts a Wasm lane; `oak build --target core/wasm32 --verified` succeeds on the scalar corpus | L | P2 | WASM-15 |
| WASM-19 | SIMD128 lane, preview 2 target, hosted playground with a console capability | 1.x features | Separate acceptance per item | L to XL | P2 | |

## 8. Open questions for the maintainer

1. **Is `core/wasm32` inside the 1.0 compatibility promise?** Recommended: no. Tier-1 Wasm means `wasip1/wasm32` through C; the direct emitter ships as experimental, with F1 fixed or refused first.
2. **Must linear memory (W3) land before 1.0?** Recommended: no. It changes no promised surface, and the C path already satisfies G6 in my runs. Restate G2 for Wasm as agreement of the `wasip1` lane; treat direct-emitter admission as information.
3. **Which Wasm feature level does a WASI build require?** Recommended: LLVM's `lime1`, passed explicitly, so a toolchain upgrade cannot change it.
4. **What stack does a WASI program get?** Recommended: 8 MiB, set explicitly, so a frame that fits on the native targets fits on WASI under either toolchain.
5. **What is `main`'s result on a hosted target?** Recommended: the status modulo 256, on all three targets.
6. **Should `oak run` on WASI inherit the environment and preopen the working directory?** Recommended: yes to both, documented as a development convenience.
7. **Is embedding (calling Oak from JavaScript) part of 1.0?** Recommended: no. Only the C path can pass strings and arrays, and it has no build mode yet; make it the first 1.x Wasm feature.
8. **Should a hosted playground ship with 1.0?** Recommended: only as a labelled experiment after WASM-08. It loads in under a second after a 7 MB download and runs scalar programs, but it cannot print or take text, which undersells the language as a front door.
9. **Preview 2, components, threads, 64-bit memory?** Recommended: none in 1.0; reserve `wasip2/wasm32`; state that Wasm targets are single-threaded and ILP32.
10. **Should flags that cannot apply be refused?** Recommended: yes; `--native` on a target without a native lane should fail like `--link oak` does.
