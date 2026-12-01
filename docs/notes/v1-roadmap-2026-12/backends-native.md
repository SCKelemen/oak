# Backends, native and Wasm: what remains

Stream `backends-native`: the parts of the road map's workstreams A, F and R
that come from the review reports `native-arm64` (N-01 to N-18),
`wasm` (WASM-01 to WASM-19) and `targets-rv64-cross` (T1 to T18, written
`X-T1` to `X-T18` below so that they are not read as the road map's
workstream T). Inventory at `specification` @ `98c4b0fb3`, read from the
snapshot and run with `oak-perf2`.

STATUS OF THIS FILE: complete (all eight sections written, 2026-12-01
01:05). Working notes with every command's result:
`roadmap/backends-native-work/notes.md`.

How the states were established. Code and tests were read in the snapshot.
Small programs were run with `oak-perf2`, one command at a time, under
`nice`, a time limit and private caches; the files are in
`roadmap/backends-native-work/` under `f3`, `g6`, `wasm`, `wio`, `wtest`,
`tgt`, `lin`, `callee` and `uni`. WASI modules were run under Deno 2.9.6's
`node:wasi`, which is on this machine; Wasmtime and a user-mode Linux
emulator are not. Four linux/arm64 outputs were run in a container of the
Docker VM that was already running (`--rm --network none --read-only`, a
local image, a read-only mount of the scratch directory; nothing pulled or
left behind). CI's state was read with read-only `gh run list` and
`gh issue view` between 00:25 and 00:40 on 2026-12-01. No Go test and no
build of the repository was run. Every native validation was of a program
of at most twenty-one lines; the largest took one second and 102 MB. Two
witnesses are named where used:
the verifiers' tables (`reverify-2026-11-30/` at `712782a3`, and
`reverify-2026-11-30-evening/` at `69d33c94`) and the note of the session
that works in `asm/verify.go`
(`roadmap-2026-12/the native-validation session's input`, "the native-validation session" below).

## 1. Finish line

The road map promises three targets (§1): darwin/arm64 and linux/arm64
executables, and WebAssembly through WASI preview 1. It claims (§1, "What
v1.0 will claim") that "the interpreter, the C lane, the native lane and the
WASI lane are held to one executable semantics by a differential gate that
runs on every commit", and it names the trusted boundary: the Go front end,
"the host C compiler on the C lane; the operating system, loader and
hardware". For this stream that is eight conditions. Each is a gate's
sentence made checkable.

1. **Each target is built and run by a gate on every commit (G1).** The
   road map: "A green run of the whole suite on a tier-1 host for every
   commit, with a per-commit ledger showing each test passed on some lane."
   Checkable: for the release commit, `arm64-hosts.yml` (darwin shards, the
   linux job and both lane-matrix jobs) and `wasm.yml` (`wasi-target`,
   under a pinned Wasmtime) have concluded `success`; a required lane that
   ran nothing fails; `native-solver.yml` has completed (N-07).
2. **The native lanes and the WASI lane agree with the reference (G10,
   which supersedes G2).** "The interpreter, the C lane at every
   optimization level, the native lane and the WASI lane agree on values
   and output over the corpus and over generated programs, checked on every
   commit." Checkable: the lane harness compares output as well as exit
   status, runs `--native`, `--link oak`, `--verified` and `wasip1` over the
   corpus and over generated programs, cannot pass by refusing, and does
   not take a trap for a timeout.
3. **The native lane keeps the contract of A15.** (a) No program the C lane
   builds fails under `--native`: a refusal or a mismatch falls back for
   that function, with a coded diagnostic (N-02). (b) Only `proven` selects
   an optimized body, and a `proven` verdict does not rest silently on a
   callee that is not proven. (c) `proven` is relative to the language,
   traps included in both directions: the machine traps exactly where Oak
   traps (N-03 and the two-way trap-domain obligation). (d) A verdict names
   the body it judged (the optimizer report's item; not this stream's).
4. **A `--verified` build never rests on a file its owner can rewrite
   (G14).** "Caches hold certificates or are bound to the compiler's
   content hash, live in an owner-checked directory, and are never the only
   basis of a `--verified` build."
5. **Validation is bounded and deterministic (G9, G18, row F5).** No body
   takes unbounded time or memory; every budget is a step count that is the
   same on every run; the CI lanes that validate natively finish. The
   review's target (N-10): every standard-library module verifies cold in
   under 60 CPU-seconds and 1 GB.
6. **The WASI artifact is a stated contract (R3, A17, L9, S4).** The feature
   level, the stack size and the export set are passed explicitly and
   asserted by a test (WASM-02); a link that produces a module no engine
   accepts fails (WASM-03); the exit status and what `oak run` gives a
   guest are specified (WASM-06); `STABILITY.md` says which Wasm target is
   promised (WASM-01, Q10); files work through the registered target under
   a real WASI host in CI (WASM-05), and `oak test` runs there (WASM-10).
7. **The target set is decided and recorded (R2, R4, R5, L4, G19).** A tier
   for every registered target, printed by `oak targets`; each target
   covered by a job or removed (Q12, X-T4, X-T9); release archives for the
   hosts Q12 names (X-T5); the data model in `STABILITY.md` and asserted in
   the emitted C (X-T1, X-T2); the processor vocabulary owned by Oak or
   marked outside the promise (Q33).
8. **What the Oak linker promises is stated (G6, Q9, Q15).** The road map's
   G6 row: "No host facility exists under `--link oak`." Q15 recommends
   that `--verified` is in the promise and `--native` a preview. Checkable:
   `oak help build` and `STABILITY.md` carry the status of `--native`,
   `--link oak` and `--verified`; a normative section defines the subset,
   the verdicts and their trusted base (N-08); the vocabulary and the
   report format are fixed before they freeze (N-05); no undocumented
   variable changes a build (N-06); an Oak-linked output is written
   atomically (N-18).

**Explicitly after 1.0** (road map §1, "Not part of the v1 promise", and
Q10, Q11): RV64 in every form (the native lane, `linux/riscv64`, the lane
matrix, its instruction model: X-T13, X-T15); the freestanding boards and
`--link oak-image` (X-T7, X-T10, the microcontroller half of X-T11);
`core/wasm32`, the playground and embedding (WASM-08, WASM-09, WASM-13,
WASM-16 to WASM-19) unless Q10 is answered the other way; amd64 beyond the
tier decision; WASI preview 2, components, threads. Also after 1.0 by the
review's own reading ("addable compatibly"): unwind and debug information
for native bodies (N-12 beyond a note), a hardened Oak-linked ELF (N-13),
wider lowering coverage (N-16), certificates for native verdicts (N-14),
host facilities under the Oak linker if Q9 is answered as recommended.

## 2. Where it stands at `98c4b0fb3`

Of the review's eleven critical and high rows in these three areas, the
verifiers' tables have five fixed (native-arm64 F1 and F2, wasm F1,
cross-targets F2 and F3: the five refused programs, the four model gaps,
tail calls in the direct emitter, the dispatch probe, the drivers), three
fixed in part (the verdict cache, the WASI link, the machine-sized names)
and three that reproduce (validation cost, the WASI defaults, the stripped
name section). Two things moved after those tables: the verdict-cache row
is closed for `--verified` at the tip by `98020e38` (my run), and the cost
row was not re-measured. What is not closed is of another kind. No gate
that completes runs two of the three v1 targets. The validator's `proven`
does not yet include "the machine traps where Oak traps". Validation has
no bound on one of its phases and no cap on a body. And nothing that the
targets, the WASI artifact or the native flags promise is written down:
`STABILITY.md` has no row for any of them, and five of the owner's
decisions (Q9, Q10, Q12, Q15, Q33) stand in front of that text.

**Counts.** 69 items listed: the 55 work items of the three reports (18 of
`native-arm64`, 19 of `wasm`, 18 of `targets-rv64-cross`), the native and
WASI part of road map row A18, 8 from the note of the session that works in
the validator (NV-1 to NV-8) and 5 that this inventory adds (BN-1 to BN-5).
Done 6, partly 16, open 41, decision 6, obsolete 0, not determined 0 (six
facts inside items are not determined; section 8). Of the 63 that remain,
46 precede 1.0 (30 S, 15 M, 1 L) and 17 follow it.

**The three targets.**

| Target | What is built | What a gate runs | What a release needs |
| --- | --- | --- | --- |
| darwin/arm64 | The C lane through the host's `cc`; `--native` (a companion object beside the C); `--link oak` and `--verified` (an ad-hoc signed Mach-O written by the Oak linker, `minos 12.0`). | The fix effort's merge gate, by hand, on this machine: the whole `./compiler` package (the host-gated native tests run here), the regression corpus (185 cases, 16 with a `native` line), a before-and-after differential over 1,193 programs on the C lane. The verifiers' evening run at `69d33c94`: 85 programs on the C lane, with `--native` and with `--verified` (27 accepted), each with an empty cache; no natively built program exits with another value than its C build. In CI: the four darwin shards and the lane matrix of `arm64-hosts.yml` (`macos-15`), with no successful run among the last 400. | R1 · N-07; the lane rows of 3.2; BN-3 (one deployment target); signing (Q13, the release stream). |
| linux/arm64 | Cross-built on this machine: the C lane through `zig cc` (a static musl `ET_EXEC`; hello is 1.39 MB, 4 KB of it text); `--native`; `--link oak` (a static ELF by the Oak linker: `ET_EXEC` at 0x10000, one `R E` segment). | Nothing on this machine: it has no user-mode Linux emulator, and the merge gate builds these outputs at most. In CI: the linux job and lane matrix of `arm64-hosts.yml` (`ubuntu-24.04-arm` hardware), `TestE2ENativeExecutableLinuxUnderUserQEMU` in `ci.yml` (x86-64, user-mode QEMU), the release qualification. The only one of these that has completed since 2026-11-29 is the `release.yml` rehearsal at `65de20dc` (06:45Z that day): one program on the C lane, `--native` and `--link oak`, `oakcurl`, `oak prove`, Checkpoint. Every linux/arm64 row of the verifiers' tables says "built, not run". By hand, this inventory ran four outputs built at the tip in a linux/arm64 container of the Docker VM that was already running (`lin/`; `--rm --network none --read-only`, a local image, nothing pulled): hello through the C lane prints its line and exits 0; a five-line program exits 42 on the C lane, with `--native` and with `--verified`. | R1 · N-07 or BN-5; X-T18. |
| wasip1/wasm32 | The C lane compiled against wasi-libc by `zig cc --target=wasm32-wasi` (zig 0.16.0 here; CI pins 0.15.2 and, in one job, 0.15.1), linked with `--strip-debug`; 257 initial pages and a 16 MiB stack by the toolchain's default. `--native` is ignored; `--link oak` and `--verified` are refused. | Nothing on this machine by a gate: there is no Wasmtime, the host-capability tests skip, and `wasip1_cli_test.go` falls back to a stub host that implements `proc_exit` and `fd_write`. By hand, the Wasm reviewer, the verifiers and this inventory ran modules under Deno's `node:wasi`. In CI: `wasi-target` of `wasm.yml` (Wasmtime 51 for the CLI tests, the stub host for the corpus), with no successful run among the last 400; the release qualification runs one module under the stub host. | WASM-01, WASM-02, WASM-03, WASM-05, WASM-06, WASM-10, WASM-14. |

**Gates, one sentence each, for this stream's part.**

- **G1** does not hold: `arm64-hosts.yml`, `wasm.yml` and `ci.yml` have no successful run on `specification` among their last 400, 400 and 300, and `native-solver.yml` has never completed.
- **G10 (and G2)** does not hold for these lanes: the lane harness has eight lanes and is wired to both ARM64 hosts, compares exit status only, has not completed in CI, and no generated program goes through `--native`, `--verified` or `wasip1`; the evidence of agreement is the verifiers' hand runs.
- **G11**, native part: the red team's and the backends' findings are fixed with `--native` too (verifiers), but a body whose machine code omits a trap its Oak body takes is `proven` today (NV-1), so on this lane a removed check is not yet a discharged obligation.
- **G12**, native analogue: the five programs build; a refusal or a mismatch still fails the build (N-02).
- **G14**, native verdict cache: holds for `--verified` at the tip (my run: a rewritten cache is not read); plain `--native` still believes what its owner rewrote.
- **G9, G18 (row F5)**: not known at the tip; 14 to 740 times the C path and up to 4.6 GB when last measured (`712782a3`), with one phase unbudgeted and no per-body cap.
- **G6**: holds through the C lane only; an Oak-linked program returns an exit status and can do nothing else (BN-4, Q9).
- **G4**: the archives are arm64 only and the qualification passed when it last ran (2026-11-29); amd64 waits on Q12.
- **G15, G17**, this area's share: `Oak.Target` and the Wasm encoding models are Lean (X-T14, WASM-15); RV64's model is after 1.0 (Q11).
- **G19, G5**: `STABILITY.md` has no row for a target, a tier, Wasm or a native flag, and its data-model row has no entries (WASM-01, N-08, X-T2, X-T4).

**Road map rows, this stream's part.**

| Row | Part | State |
| --- | --- | --- |
| A15 | N-01, N-02, N-03, N-08; "only proven selects" | N-01 and "only proven selects" done; N-03 partly; N-02 and N-08 open; NV-1 and NV-2 are the new content of "the verifier's reference model agrees with the language" |
| A17 | X-T3, WASM-03, WASM-04 | X-T3 and WASM-04 done; WASM-03 partly |
| A18 | the native and WASI lanes; N-03 | partly |
| B5 | N-05 | open |
| B7 | N-04, X-T16 | X-T16 done; N-04 done for `--verified`, partly otherwise |
| F3 | (X-T8) | done (`73e74e6f`) |
| F5 | (N-10) | partly; not measured at the tip |
| L4 | X-T1, X-T2 | X-T1 partly and waits on Q4; X-T2 open |
| L9 | WASM-06 | decision |
| S4 | WASM-01 | decision (Q10) |
| S6 | the host boundary the Oak linker can bind (BN-4) | decision (Q9); nothing exists |
| T1 | N-06 | open |
| T5 | (WASM-10) | partly |
| R1 | N-07 | open |
| R2 | X-T4, X-T9 | X-T4 open; X-T9 decision (Q12) |
| R3 | WASM-02, WASM-05 | WASM-02 open; WASM-05 partly |
| R4 | X-T5 | decision (Q12) |
| R5 | X-T6, X-T7, X-T10 | X-T6 partly and waits on Q33; X-T7 and X-T10 open, after 1.0 |

After the tip, on `origin/specification` (17 commits when first read at
00:20, more since): #1175 and, by the native-validation session's note, #1182, which repairs the
two exact-word tests #1175 turned red; #1181 (loads placed among events,
atomic ordering strength); `a6013f48` ("record native verifier costs").
None was examined here.

## 3. Remaining work

IDs: the road map's row first, then the report's item (`A15 · N-02`). `X-T…`
is the cross-targets report's item T…. `NV-…` is an item from the note of
the session that works in `asm/verify.go` (the native-validation session) that no report lists;
`BN-…` is an item this inventory adds, with the reason in the row. Rows are
in the order of section 4. "Nobody" in the last column means no session or
branch is known to be on it.

### 3.1 First: a gate that completes (v0.1.0 and everything after)

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| R1 · N-07 | Green native CI | native-arm64 F8; the native-validation session §4 | OPEN. `gh run list` at 00:30 on 2026-12-01: `arm64-hosts.yml` on `specification`, last 400 runs (since 2026-11-29): 398 cancelled, 1 pending, 1 scheduled run queued, none successful. `native-solver.yml`: 7 runs ever, 1 failed, 6 queued or pending, none completed with success. the native-validation session: one CI shard spent five hours inside `asm.canonical`; `TestOakShellAgreesNative` builds the whole verified solver cold and CI's lane for it ends at 330 minutes. | A run that completes on both ARM64 hosts for a commit (the release stream's R1 owns the queueing and cancellation); the native solver lane inside a time limit, which needs NV-3 and N-10 or the split of `TestOakShellAgreesNative` (section 5); a cache directory per job. | M | R1 (release stream); NV-3; decision D2 of section 5 | `arm64-hosts.yml` succeeds on `specification` for 14 consecutive nightly runs; `native-solver.yml` completes; CI sets `OAK_VERIFY_CACHE=0` or a per-job cache directory | Partly: the native-validation session has "the tests that are red on the tip"; its work on `TestOakShellAgreesNative` is paused. Nobody on the lane itself. |
| BN-5 | A linux/arm64 run and a WASI run in the merge gate while CI does not complete | this inventory: two of the three v1 targets are executed by no gate that has completed since 2026-11-29 06:45Z (the `release.yml` rehearsal at `65de20dc`); the local gate runs on darwin/arm64 only | OPEN. This machine has no user-mode Linux emulator (QEMU has none on macOS) and no Wasmtime. Both stand-ins are on it and were tried at the tip: four linux/arm64 outputs ran in a linux/arm64 container of the running Docker VM, as the cross-targets reviewer's did (`lin/`: exit 0 and 42, 42, 42 on the C lane, `--native` and `--verified`); Deno's `node:wasi`, named through `OAK_EMULATOR`, ran modules, a file reader and `oak test` (`wasm/`, `wio/`, `wtest/`). | A step of the local gate that runs the lane corpus's linux/arm64 outputs in a container and its `wasip1` outputs under a full WASI host. | S | WASM-14 for the host | The merge gate's record for a change names a linux/arm64 run and a WASI run of the lane corpus, with every exit status equal to the C lane's | Nobody |

### 3.2 Sound by default (v0.2: G10, G11, G12, G1)

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| NV-1 | The two-way trap-domain obligation: "Oak traps implies machine traps" | the native-validation session §1 and §2 | OPEN. the native-validation session: `proven` covers the result, package state, final span memory and "machine traps implies Oak traps"; it does not cover the converse, so "a dropped assert, a missing zero check, a caller passing a too-long length to a callee are all proven"; stores made before a trap and trap kinds are not judged either. The four rows the review found (N-03) were fixed case by case. | The obligation in the verifier, with a census of the verdicts it changes and the optimized candidates it loses. Whether stores before a trap and trap kinds are in the branch is not known. | M | – | A body whose machine code omits a trap its Oak body takes is `mismatch` or not `proven`, for an assert, a zero divisor, an index and a callee's precondition; the census is in the change | `sam/two-way-trap-domain` (the native-validation session): in progress, "will not be merged without" the census |
| NV-2 | A caller reported `proven` over a callee that is not | verifier's note of 2026-11-30 evening, Noticed 1; the native-validation session §1 | OPEN. My run (`callee/f12a.log`): "asm unit main: proven equal to its Oak body at the bit level … (callees taken at their Oak bodies: classify)" while `classify` is "left to the C backend". The verifier's note: since `211de423` the callee is taken as an unknown function of its arguments, the message still says its Oak body was taken, `--verified` refuses such a program at both commits, and plain `--native` now selects an optimized body on a verdict of this kind. | The verdict says what it rests on (a summary, not a body); the rule "only proven selects" is stated for a verdict of this kind. | S | NV-1 touches the same code | `--native` on the two programs of c-backend 12 prints a verdict that names the callee as assumed, and `--opt-report` shows no optimized form selected on it unless the rule says so | Nobody (the native-validation session: "passed to the two-way work") |
| A15 · N-02 | Native refusal policy: fall back to C for a function, do not fail the build | native-arm64 F1 | OPEN. `compiler/native_bodies.go:486-491`: a checker refusal is an error with no position (`lsp.Range{}`); `:541-544`: a mismatch is an error. `--native` is a boolean (`build_cmd.go:87`). The five known triggers are fixed (N-01); the policy is not. | The fallback, a coded warning with `file:line`, and `--native=strict`. | M | – | `--native` falls back to C per function on a checker refusal or a mismatch and emits a warning with a stable code and `file:line`; `--native=strict` keeps today's failure; a test with a forced refusal | Nobody |
| A15, A18 · N-03 | The verifier's Oak model held to the language by a generated suite | native-arm64 F2 | PARTLY. The four rows are fixed and are regression tests (section 7). No test evaluates the verifier's Oak-side model against the interpreter on generated bodies. `tools/scalar_differential` (#845) sweeps interpreter, C and native by hand and is in no workflow; `regressions/` has 16 cases with a `native` line among 185 and none from this report. | The generator-driven suite, in CI. | M | NV-1 (the trap half of the oracle) | A generator-driven test evaluates the verifier's Oak-side model and the interpreter on the same bodies and inputs, including out-of-range indices of every width, float truncation and record stores; zero divergences | Nobody |
| A18 (native and WASI lanes) | The lane differential, for the lanes of this stream | road map A18; wasm F1, F5, F6; G10 | PARTLY. `tools/lanes` builds eight lanes (`c`, `native`, `oak-link`, `verified`, `oak-link-linux`, `verified-linux`, `wasm`, `wasip1`; `tools/lanes/main.go:145-157`) and compares exit status only. `agrees()` still takes a trap or a crash as agreement with a timeout (`:283-288`). The WASI host reduces a status modulo 256 before comparing (`run.mjs:58`). `TestDifferentialGeneratedPrograms` compares the C lane with the interpreter; `TestWasmGeneratedPrograms` the direct emitter; no generated program goes through `--native`, `--verified` or `wasip1`. No run of the harness has completed in CI. | Output compared as well as status; generated programs on the native and `wasip1` lanes; a trap is not a timeout; a deep terminating tail recursion in the corpus. | M | R1 · N-07 to run it; the A18 rows of the other streams for the harness | G10's sentence for these lanes; WASM-04's remaining clauses: the corpus gains a deep terminating tail-recursion program with `.exit42`, and `agrees()` no longer accepts a trap for a timeout | Nobody |
| N-09 | A proven-only native mode | native-arm64 F5 | PARTLY. Done: no optimized form is selected on a verdict below `proven` (section 7). Not done: a body judged `trusted` or `witness-checked` still ships natively in its plain lowering (my run, `f3/step2.log`: `bump` "not verified … trusted", linked, exit 42); there is no `--native=proven`. | The mode: an unproven body compiles through C. | S after N-02 | N-02 | `--native=proven`: every natively linked body has verdict proven, the rest compile through C; `--opt-report` shows no "passed … trusted" line | Nobody |
| B7 · N-04 | Verdict cache integrity | native-arm64 F3; optimizer F6 | PARTLY. Done (section 7): place, mode, owner, key, and `--verified` no longer reads the cache. Left, my run (`f3/step4.log`): plain `--native` believes entries its owner rewrote ("verdicts: 2 proven … 2 of 2 verdicts from the verdict cache", beside "asm unit bump: not verified … trusted"), so a rewritten kind can still select a body there. The verifier's Noticed 4: `--verify-fresh` does not write over a rewritten entry. No size bound in `compiler/verdict_cache.go`. | A fresh verification replaces what it finds; an entry whose kind and message disagree is passed over; a bound on the cache's size. | S | – | The F3 reproductions are refused (done for `--verified`); after `--verify-fresh` the next plain build reads the fresh verdicts; the size is bounded | Nobody |
| BN-1 | `--verified` with an output name that ends in `.c` writes C and reports success | verifier's note of 2026-11-30 evening, Noticed 5 | OPEN. My run (`f3/`): `oak build --verified -o wide_out.c wide.oak` prints "Built … wide_out.c" for a program the profile refuses. Needed because the flag's name is the claim. | Refuse the combination, as `--debug` with `--verified` is refused (`build_cmd.go:184-187`). | S | – | The command exits non-zero and writes nothing | Nobody |
| N-18 | Oak-linked outputs written atomically | native-arm64 F11 | OPEN. `build_cmd.go:562`: `os.WriteFile(output, image, 0o755)` rewrites the file in place. The C link has staged its output since #850; this path was not changed. | Write to a temporary file beside the output and rename. | S | – | A darwin test rebuilds two different programs to one path 20 times with a 2 s pause after each run and every run exits with its expected status | Nobody |
| A17 · WASM-03 | A WASI link that fails closed | wasm F2 | PARTLY. Done: no `main` (`OAK-C0201`); a linker warning about a signature is an error (`cbuild.go:328-344`). Left, my run (`wasm/`): `sig.oak` (`write` bound with a 64-bit result) prints "Built", exits 0, and `WebAssembly.validate` of the module is false. No built module is validated. The solver's five libc bindings are as the review found them (`prove/solver/driver.oak:14`, `:19`, `lean.oak:21-22`, `shell.oak:20`). | Validate the linked module, or check an extern's prototype against the C library's declaration on a target whose calls are typed; fix the five bindings. | M | – | `sig.oak` fails with a diagnostic naming `write`; a built module is validated before `Built` is printed; the solver's five bindings use `c.Int`/`c.Long` | Nobody |
| R3 · WASM-05 | G6 evidence through the registered WASI target | wasm F6 | PARTLY. Done: the corpus step fails on a refusal (section 7). Left: no test builds the `io` port for `wasip1/wasm32` (no `*_test.go` names both), though it works by hand at the tip (my run, `wio/`: the Wasm reviewer's file reader, built for `wasip1/wasm32`, prints its file under Deno's `node:wasi` with the directory preopened, exit 0); the corpus step still runs on the stub host (`OAK_WASM_TEST_ENGINE: node`, `tools/lanes/run.mjs`: `proc_exit`, `fd_write`, every other import ENOSYS); `wasm.yml` has no successful run among its last 400. | The file test under Wasmtime; the corpus under a full host. | M | R1 to see it pass | A test builds an `ionative` program for `wasip1/wasm32` and runs create, write, read, rename, readdir and unlink in a preopened temporary directory under Wasmtime; the corpus step runs WASI modules under Wasmtime | Nobody |
| WASM-14 | A full WASI host where Wasmtime is absent | wasm F6, F14 | OPEN. `host_capabilities_cli_test.go:66-74` and `clock_targets_cli_test.go:55-59` skip without Wasmtime; `solver_wasi_test.go` names `node`; `internal/wasmtest` knows `node` and `deno` and has no WASI host of its own. | A `node:wasi` host behind `internal/wasmtest`, used when Wasmtime is absent. | S | – | Without Wasmtime, the host-capability tests run under `internal/wasmtest` with a full host instead of skipping; `solver_wasi_test.go` stops naming `node` | Nobody |

### 3.3 Bounded, deterministic validation (v0.3: G18, G9, row F5)

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| NV-3 | A bound on canonicalization | the native-validation session §3 and §4 | OPEN. the native-validation session: one CI shard spent five hours inside `asm.canonical` under `decideEqual`/`decideSpans`; "no budget covers canonicalization". Every other budget of the verifier is a step or node count. | A step budget on canonicalization, with a reason code when it is spent. | M | – | No call of the verifier runs without a step budget; the shard that took five hours ends with a verdict and a reason | Nobody |
| F5 · N-10 | Bound and cut validation cost | native-arm64 F4; compiler-pipeline F8 | PARTLY. Landed: the BDD memory bound (#827), `51f5c420`, compositional call-chain summaries (`211de423`), candidate storage released (`9cd87110`). Last measured at `712782a3` (verifier, morning of 2026-11-30): 14 to 740 times the C path's CPU; `p19_mixed` 94 CPU-s and 4.6 GB; a 240-statement loop body 81 CPU-s. Not measured since: the evening run withdrew the cost rows. Unchanged in the tree: three candidates validated per function (`opt/search.go:153`); no per-body cap behind a flag (`OAK_VERIFY_BUDGET` only escalates, `asm/verify.go:13238`); no location map from the lowering to the verifier. the native-validation session: about 90% of verification time goes to functions that are never proven, three candidates each; proven verdicts cost about one second per shard in total. | The three parts of the criterion, and the measurement that says where the tip stands. | L | NV-3; decision D1 of section 5 for part (a) | (a) no second or third validation of a shape after an inconclusive first; (b) a deterministic per-body fuel cap with a flag; (c) the lowering passes location maps that the verifier checks instead of searching; every stdlib module verifies cold in under 60 CPU-s and 1 GB, and the unrestricted solver build finishes in under 45 min | the native-validation session works in `asm/verify.go` daily (#1146, #1152, #1166 before the tip; #1181 and `a6013f48`, "record native verifier costs", after it). The performance agent is measuring at the tip (`S/perf2/report.md`; its native section did not exist at 00:40). Part (a) waits on the owner. |
| NV-4 | Budget charging across racing variable orders is not deterministic at the edge | the native-validation session §4 | OPEN. The review found verdicts machine-independent because budgets are counts; the native-validation session reports that the charge is not deterministic where orders race. The tree records one case: "`utf16_to_utf8` is proven in some runs and witness-checked in others" (`94-assembler.md` §9.as, written with #1060). Needed by G18 ("deterministic budgets") and by a `--verified` admission that is the same on every machine. | A deterministic charge, or a deterministic winner among the orders. | M | – | The same body gets the same verdict and the same node count on 50 runs at `GOMAXPROCS` 1, 4 and 16 | Nobody |
| NV-5 | About half of the functions of the prover written in Oak are unprovable; `TestOakShellAgreesNative` does not finish | the native-validation session §3 to §5; fix ledger, tip health of 2026-11-30 | OPEN. the native-validation session: `witness_fold` takes 20 minutes a candidate, `cnf_emit_binary` and `cnf_emit_mux` 5 to 14 minutes; local shards 0 to 2 of 32 took 24, 39 and 31 minutes. The ledger: the test "never finishes" in the whole-suite run; one compiler test of the lane is red on the tip (`TestNativeShapesSearchElidesGuards`). | The split of the test (decision D2 of section 5); the unprovable functions either proven or left to C by rule. | M | N-10; NV-3 | The root test finishes inside its lane's limit on both hosts; the share of the solver's bodies that are proven is published (N-11) | the native-validation session: investigation paused |
| N-11 | Standard-library native CI and a coverage report | native-arm64 §8; the native-validation session §4 ("a census of the standard library's verdicts, tracked over time") | OPEN. No workflow builds a library module with `--native` or publishes verdict counts (no match for `--native`, `census` or a verdict count in `.github/workflows/`). The newest tally in the tree was taken by hand for #1060 (`94-assembler.md` §9.as, line 11953): the flat prelude lowered whole from `examples/stdlib_builder.oak`, 591 bodies, 447 proven, 47 witness-checked, 95 trusted and 2 mismatches (`unicode_is_cased`, `unicode_is_case_ignorable`), in 3,432 s on a loaded machine. Through the qualified `unicode` package the two are proven at the tip (my run, `uni/native.log`: 4 of 4 proven, exit 42). | The job and the published counts; the two mismatches of the flat form explained (section 8). | S | N-10 (the review measured small modules at 20 to 236 CPU-s and up to 3.5 GB each; the tally above took 57 minutes) | A CI job builds every stdlib module with `--native` in library mode and publishes lowered / proven / sampled / unverified / C counts; it fails on a build error and on a drop in the proven count | Nobody |

### 3.4 Replacing Lean in this area (v0.4, as Q1 scopes it)

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| WASM-15 | Native proofs of the LEB and instruction laws | wasm §3, "What rests on Lean" | OPEN. `asm/selfhost/wasm.oak` is the Oak writer and states no theorem; there is no Oak reader. The one Wasm row of `STATUS.md` (line 56) cites `Oak.WasmLEB`, `Oak.WasmEncoding` and `Oak.WasmInstruction`. | The Oak reader and the laws. Only needed before 1.0 if the evidence statement cites the Wasm encoder; Q10 keeps `core/wasm32` out of it. | M | prover capacity (stream C1); Q1; Q10 | `oak prove` discharges round trips for u32, s32 and s64 LEB and all 65 opcode forms over the Oak writer and a new Oak reader, in under a minute, with no `lake` step | Nobody |
| X-T14 | An executable target conformance in place of `Oak.Target` | targets-rv64-cross §6a | PARTLY. The executable matrix exists for the processor facts (`toolchain/conformance_test.go`, #1095). `spec/lean/Oak/Target.lean` (14 KB) is still in the tree, and `STATUS.md`'s row "Targets and cross builds" and `90-backend.md` §2a cite its theorems. | Extend the matrix to the registry facts the Lean file states (runner, driver order, container), then retire the file and reword the citations. | S | Q1; the replace-Lean stream's ledger | The matrix test is the only authority; the Lean file and its sync test are retired | Nobody |

### 3.5 The cut (v0.5: G19, G5, G6, G4): what the three targets and the native flags promise

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| S4 · WASM-01 | Wasm support for 1.0, stated | wasm F11 | DECISION (Q10). `STABILITY.md` has no row that names Wasm, WASI, a target or a tier. `docs/install.md:106` and `90-backend.md` §2a call `core/wasm32` experimental; `oak help build` gives `core/wasm32` as its `--target` example and does not name `wasip1/wasm32`; `docs/targets.md` is headed "Snapshot: 2026-10-06" and has no tier column. | After Q10: the rows and the documents that agree with them. | S | Q10 | `STABILITY.md` marks `wasip1/wasm32` (through C) tier-1 and `core/wasm32` experimental and outside the promise; `targets.md`, the W roadmap and `oak help build` agree | Nobody |
| R3 · WASM-02 | The WASI artifact contract, pinned | wasm F3 | OPEN. `toolchain/toolchain.go:121-125` adds `-Wl,--strip-debug` for WASI and nothing else. My runs (`wasm/sig.wasm`, `wasm/hello.wasm`, zig 0.16.0): 257 initial pages, no maximum, stack pointer 16777216, exports `memory` and `_start`. Verifier row wasm F3 REPRODUCES at `712782a3`. CI pins zig 0.15.2 in four workflows and 0.15.1 in `ci.yml`; no document gives users a supported range. | The flags, the test, the text. Section 5, D5, has the two values to choose. | M | WASM-01; D5 | `toolchain.Resolve` adds an explicit `-mcpu`, stack size and `--stack-first` for WASI; a test parses a built module and asserts initial pages, the stack pointer, the export set, imports limited to `wasi_snapshot_preview1`, and no instruction outside the baseline; `90-backend.md` §2a records it and the supported Zig versions | Nobody |
| L9 · WASM-06 | Exit status and the defaults of `oak run` on WASI | wasm F5, F7 | DECISION (road map row L9; it has no Q number). `90-backend.md` §3a states today's behavior ("A POSIX host reports the low 8 bits … A WASI module passes the 32-bit value to `proc_exit` unreduced") and says the rule "is not decided". My run (`wasm/e300.wasm`): `main` returning 300 hands the WASI host 300. `oak run` on WASI is `wasmtime run --dir=.` (`toolchain/toolchain.go:446`): the working directory read-write, no environment. No test compares statuses across targets. | The two rules, then the text and the test. | S | D6 of section 5; the freeze stream's L9 | `90-backend.md` and `115-tooling.md` state both rules; a test runs exit codes 0, 42, 300 and -1 natively and under Wasmtime and compares | Nobody |
| WASM-07 | Function names kept in WASI modules | wasm F4 | OPEN. The flag is unchanged; verifier row wasm F4 REPRODUCES at `712782a3`, and at the tip (my run, `wasm/hello.wasm`): 2,276 bytes and no custom section. `--debug` (#828) keeps the debug sections in a debug build only (`cbuild.go:213-217`). | Keep the name section in a default build. | S | – | A trapping module's Wasmtime backtrace names the Oak function; hello world grows by under 1 KB | Nobody |
| T5 · WASM-10 | Tests run on WASI | wasm F6; testing-infra F2 | PARTLY. It works: my run (`wtest/wtest.log`), with Deno's `node:wasi` named as the runner through `OAK_EMULATOR`, reports `PASS … TestAdd` and `FAIL … TestAddWrong` with a replay line and exits 1 (`testrunner/runner.go:490-508`, `native.go:745-751`). It is not held: the one test of it names a runner that does not exist and asserts "built" (`testrunner/wasi_build_test.go`), and no CI run has completed. `oak help test` and `90-backend.md` §2a still say a foreign target is built and not run. | A test that executes a passing and a failing test on WASI; the two texts. | S | WASM-14, or Wasmtime in the gate | `oak test --target wasip1/wasm32` executes tests through the resolved runner and reports pass or fail | Nobody known; the tools stream lists the same under T5 |
| WASM-11 | Checkpoint and the solver built by the registered target | wasm F6 | OPEN. `examples/checkpoint/build.sh:28-34` and `tools/solver-wasi/build.sh:17-25` still run `oak build --emit-c` and their own `zig cc -target wasm32-wasi -O2 -flto`. The release qualification and the shipped `solver.wasm` are built that way. | Move both once the link fails closed. | M | WASM-03 | Both `build.sh` scripts call `oak build --target wasip1/wasm32`; `checkpoint.yml` qualifies that output | Nobody |
| WASM-12 | `STATUS.md` rows for the scalar profile, the WASI target, the execution models and the playground | wasm F11 | OPEN. One Wasm row (`STATUS.md:56`, the LEB prefixes) and a mention inside "Targets and cross builds". | The rows. | S | WASM-01 | The inventory test snapshots them | Nobody |
| BN-2 | Flags that cannot apply are accepted in silence on the Wasm targets | wasm F13 and its question 10; no work item. Listed because the command line is in the promise. | OPEN. My runs (`wasm/`): `--native --target wasip1/wasm32` writes the plain build's bytes and says nothing; `oak run --target core/wasm32` with an emulator set prints "target core/wasm32 uses wasm output, not EmitCBuild". `--link oak` and `--verified` are refused with a reason. | Refuse `--native` where the target has no lane; a message for `oak run` on a core module; `wasip1/wasm32` in the `--target` help. | S | – | `--native` on a target without a native lane fails as `--link oak` does; `oak run --target core/wasm32` says what cannot be run | Nobody |
| L4 · X-T1 | Machine-sized integers, decided and fixed | targets-rv64-cross F1 | PARTLY; DECISION Q4. Done: annotated names (section 7). Left, my run (`tgt/pi2.oak`): `x: int = int(5)` passes `oak vet` ("no recorded assumptions") and fails in the C compiler ("call to undeclared function 'oak_id_int'"). `repl/lean.go:1645` maps `int` and `uint` to 64 bits and `rune` to a signed 32-bit type, where the checker and the target say 32 bits and `u32`. | After Q4: the conversions built, or refused by the checker; one width table. | S | Q4 (the language stream owns L4) | `TestE2EMachineSizedIntegers`: locals and parameters of the five names run on the host and compile for `freestanding/arm`, or the checker rejects them with an Oak code; `repl/lean.go` widths equal `FixedWidthName` | Nobody known |
| L4 · X-T2 | The data model in `STABILITY.md`, asserted in the emitted C | targets-rv64-cross freeze risks 1 and 2 | OPEN. `STABILITY.md:49` has a row "Data model and emitted C dialect (LP64/ILP32 targets, C99/C11)", stabilizing, with no entry for the length width, the byte order, `u128` or atomics. No byte-order assertion is emitted (`__BYTE_ORDER__` occurs nowhere in `codegen/`). `u128` builds and runs for `wasip1/wasm32` (my run, `tgt/u128.wasm`). | The entries and the assertion. | S | X-T1 | Entry for `int`, `uptr`, length width, byte order, `u128`, atomics; emitted C fails on a big-endian compiler | Nobody |
| R2 · X-T4 | A tier policy, `oak targets`, a generated `docs/targets.md` | targets-rv64-cross §3a, §3c | OPEN. `oak targets`: "unknown command". Twelve targets are registered (the list an unknown `--target` prints); `docs/targets.md` has no tier and is dated 2026-10-06. | The policy (Q12), the command, the generated table. | M | Q12 | `oak targets --json` lists tier, routes and driver per target; the doc table is generated from it and checked in CI | Nobody |
| R2 · X-T9 | Every registered target covered or pruned | targets-rv64-cross F9 | DECISION (Q12 for the amd64 targets; the report's question 4 for `freestanding/amd64`). No test builds or runs a `darwin/amd64` program (the one mention is a `--link oak` refusal); `freestanding/amd64` appears in the processor and conformance tests only; the microcontroller fixture still pins `cortex-m3` (`compiler/e2e_mcu_test.go:96`). The cross tests are in a no-skip suite (`required_backend_tests.py cross-compiler`, job "Cross targets (zig)" of `ci.yml`), and `ci.yml` has no successful run among its last 300. | The prune, then jobs for what stays. A target removed after 1.0 is a break, so the prune precedes the freeze although the boards are outside the promise. | S to prune, M for the jobs | Q12 | `darwin/amd64` Rosetta smoke job; `freestanding/amd64` removed or built in CI; M4, M0 and M33 fixtures; all cross tests in a no-skip suite | Nobody |
| R4 · X-T5 | A linux/amd64 `oak` release binary | targets-rv64-cross F10 | DECISION (Q12). `release.yml:31-36` builds and qualifies darwin-arm64 and linux-arm64 only. | After Q12: the matrix entry and its qualification. | S | Q12 | `release.yml` builds and qualifies it on `ubuntu-latest` (C mode exits 42) | Nobody |
| R5 · X-T6 | Processor names owned by Oak | targets-rv64-cross F3, freeze risk 3 | PARTLY; DECISION Q33. Done: one object for a target whichever driver builds it, with a conformance test (section 7). Left: the names are zig's; `90-backend.md` §2a says "Not settled here: the vocabulary", and that a clang without the target's backend is still tried before a GNU cross compiler, and that the companion object of a freestanding RISC-V target declares lp64 whatever the processor. `--cpu` and `OAKCPU` belong to a command line that is in the promise. | The decision; then the names, or a mark that puts the values of `--cpu` outside the promise. | S to mark, M to rename | Q33 | The conformance test (exists); `--cpu rv64gcv` works (it does) or is refused by Oak; the names as decided | Nobody |
| X-T12 | `oak run` and help fixes | targets-rv64-cross F11 | OPEN. `toolchain/toolchain.go:453-456`: a foreign Darwin target "cannot run … no user-mode emulator exists for it"; there is no Rosetta path. `oak help test` (`testrunner/command.go:51`) and `90-backend.md` §2a say a foreign target is built and not run; the runner runs it under an emulator. | The Rosetta path if `darwin/amd64` stays (X-T9); the texts. | S | X-T9 | Rosetta path runs `darwin/amd64`; consistent exit code; `oak help test` and §2a match the emulator behavior | Nobody |
| X-T18 | Debug data stripped from Linux static builds | targets-rv64-cross F5 | OPEN. My run (`tgt/hello-linux-arm64`): 1,385,472 bytes, 4,184 of them text, "with debug_info, not stripped". linux/arm64 is a v1 target. | Strip the C library's debug data by default; keep it under `--debug`. | S | – | linux hello below 100 KB; `--debug` keeps it | Nobody |
| BN-3 | One macOS deployment target | native-arm64 question 6 and "Outside my scope"; no work item. Listed because the promise names darwin/arm64 executables and no document says the oldest system they start on. | DECISION. My runs: a C-lane executable carries `minos 26.0`, the build host's version (`tgt/hello-darwin`); an Oak-linked one `minos 12.0` (`g6/closed-darwin`; `asm/macho_executable.go:69`); the companion object 11.0 (`asm/object.go:572`). | A stated minimum, passed to the C compiler and written by the Oak linker. | S | D7 of section 5 | One `minos` on the three kinds of output; the release build sets it | Nobody |
| A15 · N-08 | The 1.0 contract for native, stated | native-arm64 §9 and freeze risks | OPEN; waits on Q15. `oak help build` describes `--native`, `--link` and `--verified` with no status; `docs/cli/README.md:78-82` likewise; `STABILITY.md` has no row for them; `94-assembler.md` §9 is 9,000 lines of dated increments with no short normative section. | The statuses and the section. | S | Q15; N-05 | `oak help build` marks the three flags as decided; a normative section defines the subset, the verdicts, their trusted base and the refusal policy; `STABILITY.md` lists them | Nobody |
| B5 · N-05 | Verdict vocabulary and report format | native-arm64 F10 | OPEN. One verdict has two spellings: `witness-checked` (`asm/verify_verdict.go:64`) and `witnessed` (`opt/search.go:31`; the verified profile's refusal list, `compiler/compilation.go:1418-1420`). `trusted` still means not verified. No `--verdicts` flag. A native build of a 21-line program prints six lines of prose on stderr (`f3/step1.log`). | One spelling, the JSON report, one summary line. Before any tool parses the text. | S | – | One spelling per verdict in code, messages and docs; `--verdicts out.json` with a versioned schema; default stderr output is one summary line | Nobody |
| T1 · N-06 | Environment variable policy for the native lane | native-arm64 F7 | OPEN. `oak help environment` lists 16 variables. Read and not listed: `OAK_NATIVE_ONLY` (`compiler/native_bodies.go:42`), `OAK_NATIVE_LOOP_RESULT_HOMES`, `OAK_NATIVE_UNROLL_SMALL`, `OAK_NATIVE_REALIZE`, `OAK_OPT_SKIP`, `OAK_OPT_BEAM`, `OAK_VERIFY_BUDGET`, `OAK_VERIFY_OFF`, `OAK_VERIFY_ONLY`. `docs/cli/README.md:407-414` documents `OAK_VERIFY_CACHE`, `OAK_OPT_REPORT` and `OAK_SOLVER_NATIVE`. No test bounds the set. `arm64-hosts.yml:77` uses `OAK_NATIVE_ONLY`. | The list, or one debug switch; the test. | S | the tools stream's T1 | Every variable that changes output is listed by `oak help environment` or sits behind one documented debug switch that prints a notice; a test asserts no undocumented `OAK_` read in `asm/`, `nativegen/`, `opt/`, `compiler/` | Nobody |
| N-12 (first part) | `--debug` with `--native` | native-arm64 F6 and question 9 | OPEN. `--debug` is refused with `--link oak` and `--verified` ("the Oak assembler does not write DWARF yet", `build_cmd.go:184-187`) and accepted with `--native`, whose bodies carry no line information. | Drop to C with a note, or refuse. | S | – | `--debug` disables native lowering with a note | Nobody |
| N-13 (the decision) | The Oak-linked ELF: promised or not | native-arm64 F6, freeze risk "container facts" | OPEN. My run (`g6/closed-linux`): `ET_EXEC`, entry 0x10000, one program header, one `R E` segment that holds text and constants, no `PT_GNU_STACK`, no note (`asm/executable.go:375-411`). If Q15 puts `--verified` in the promise, these become facts a user can depend on. | The hardening (row N-13 of 3.6), or one sentence in N-08's section that the container is not promised. | S for the sentence | Q15 | A documented decision | Nobody |
| N-15 | Per-compilation state in `nativegen` | native-arm64 F9 | PARTLY. Left: two package-level maps keyed by token, `fillBlockIndices` (`nativegen/fill_unroll.go:50`) and `rewriteProven` (`nativegen/reduction.go:292`), behind one mutex and never emptied. Peak memory before and after was not measured. | Move the two into the compilation; measure. | S | – | No package-level mutable map in `nativegen`; `go test -race` on two concurrent compilations passes; peak RSS on the stdlib build measured before and after | Nobody |
| N-17 | Issue hygiene | native-arm64 F8 | OPEN. `gh issue view`: #541 open, last updated 2026-09-16; #576 open, last updated 2026-09-17. | Close or restate both. | S | N-15 for #576 | #541 closed or restated; #576 reproduced in CI or closed with the cause | Nobody |
| BN-4 | Host facilities under the Oak linker | road map G6 ("No host facility exists under `--link oak`"), row S6, Q9 | DECISION (Q9). What exists: `allNative` (`compiler/compilation.go:1425-1474`) admits a program whose every reached body is native or an asm unit, with no global other than a constant and no extern binding. The Linux start stub is `bl main; movz w8, #93; svc #0` (`asm/executable.go:102`); the Mach-O names libSystem and imports nothing from it (`asm/macho_executable.go:30-39`). My run (`g6/link-oak.log`): the six-line hello that writes to standard output is refused: "host__oak_uhost_uwrite is an extern binding to oak_host_write_call; a natively linked program has no C to provide it". An Oak-linked or verified program therefore returns an exit status and does nothing else. | If Q9 puts hosted programs in the verified profile: system-call stubs on Linux and imports from libSystem on Darwin, each with a model the verifier accepts (it holds system instructions back from `--verified` today, the native-validation session §1). If not: one sentence in the evidence statement. | L if in; S if out | Q9; the stdlib-hosted stream's S6 | G6's list (arguments, environment, exit status, stdio, files, clocks, randomness, memory) through `--link oak` on both ARM64 targets, or the statement | Nobody |

### 3.6 After 1.0 (outside the promise; listed so that nothing is lost)

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| N-12 (rest) | Unwind and debug information for native code | native-arm64 F6 | OPEN. The Mach-O of my run (`g6/closed-darwin`) has no function-starts command; neither writer emits unwind tables (`asm/executable.go`, `asm/macho_executable.go`: no `.eh_frame`, no `__unwind_info`). | The frame record, the tables, line tables. | L | #828 (landed) | Non-leaf native functions set `x29`; Mach-O carries `__unwind_info` and function starts, ELF `.eh_frame`; an `lldb` backtrace through three native frames passes in a test on both formats; line tables for native bodies | Nobody |
| N-13 (rest) | A hardened Oak-linked ELF | native-arm64 F6 | OPEN (state in 3.5). | Static PIE, a read-only segment for constants, a stack header, a build-id note. | M | – | `llvm-readelf` shows `ET_DYN` static-PIE, `.rodata` in an `R` segment, `PT_GNU_STACK RW`, a build-id note; the QEMU end-to-end test still passes | Nobody |
| N-14 | Certificates gate native verdicts | native-arm64 §7 | OPEN. `asm.ExportNativeEqualityCNF` and `prove.CheckNativeEqualityCertificate` exist and have no caller outside tests; `STATUS.md` (rows "Native scalar equality certificates (audit)", "Native bitwise equality LRAT replay (audit)") and `docs/targets.md` say audit only. G14's sentence is about the prover's rows and about caches; nothing in the v1 evidence statement asks a certificate of a native verdict. | For the call-free, loop-free slice first. | XL | N-03; the prover stream's B10 (its input: only SAT obligations carry a certificate, and BDD certificates have nobody on them) | For the call-free, loop-free slice, `proven` is issued only when the Oak LRAT kernel accepts the exported certificate; coverage of the slice reported; a plan for loops | Nobody |
| N-16 | Lowering coverage | native-arm64 Q2, Q7 | OPEN. A frame over 4,080 bytes is still not lowered (`nativegen/nativegen.go:2791`); a homogeneous float aggregate as a parameter or a result is left to C (`:2590`, `:2720`, `:3812`). No census (N-11) says where the tip stands; the review counted 225 library functions left to C. | The shapes of the criterion, by the census's numbers. | L | N-11 | HFA parameters and results, string locals, slice expressions, function values, records with span fields, frames over 4 KiB with stack probes; tracked by N-11's numbers | Nobody |
| NV-8 | No carry instructions in the native lane | the native-validation session §4 | OPEN. `94-assembler.md` §9.as, "Limits": "`ADCS`/`SBCS` have no instruction function (they read and write a flag), so a carry chain is not realized". | An instruction function with a flag result, and its verifier term. | M | – | `bits.add_carry` and `sub_borrow` chains are realized as carry instructions, proven | Nobody |
| NV-6 | The seam checker refuses `reallocate` forms that reuse a subslice start register | the native-validation session §4 | OPEN (the session's statement; not reproduced here). | The checker's rule. | S | – | The forms are admitted and proven | Nobody |
| NV-7 | RV64 has no atomic strength table | the native-validation session §4 | OPEN. the native-validation session: on RV64 "a weak access is only ever trusted"; on AArch64 atomic accesses are held to ordering strength since #1181, which landed after the tip. | The table. RV64 is outside the promise. | M | Q11 | A weakened atomic access on RV64 is a mismatch | Nobody |
| R5 · X-T7 | The freestanding link contract | targets-rv64-cross F4, F6 | OPEN. `90-backend.md` §2a still says the final link supplies `memset` from "libgcc from a GNU toolchain", which the review showed does not hold. My run (`tgt/hello-arm.o`): the freestanding object defines a global `main` beside `oak_main`. | The symbol list, the `mem*` sentence, the entry symbol. | S | the report's questions 10 and 11 | The specification lists every symbol; a GNU `-nostdlib -lgcc` link of the portable object succeeds or the specification names `mem*` as required | Nobody |
| R5 · X-T10 | `oak-image`: a trap is reported; the mode has a scope | targets-rv64-cross F7 | OPEN. `asm/executable.go:26-27`: "A trap … has no handler: the machine stops there." Only a Darwin target is refused for `--link oak-image` (`build_cmd.go:144`); a Linux target still takes it. | A trap vector in the stub; base and stack flags or a narrower name; refuse Linux. | S | – | A failed assertion exits non-zero within 1 s under QEMU on both lanes; base and stack flags exist or the mode is renamed; Linux targets refuse it | Nobody |
| X-T11 | Oak diagnostics for target limits | targets-rv64-cross F8, F13 | PARTLY. Done: atomics without the A extension (section 7). Left: `u128` on `freestanding/arm` is the C compiler's error (my run, `tgt/u128.oak`: "use of undeclared identifier 'u128'"); `timenative` on a freestanding target is a C `#error` (`codegen/codegen.go:3658`); a 64-bit atomic on a 32-bit board is a C static assertion. None of the three concerns a v1 target. | Oak codes for the three. | S | – | `u128`, unavailable atomics and `timenative` on a target without them produce an `OAK-` code naming target, processor and remedy | Nobody |
| X-T13 | RV64 lanes in `tools/lanes`; an experimental label | targets-rv64-cross F14 | OPEN. The harness has eight lanes and none for RV64 (`tools/lanes/main.go:145-157`). The README and the help do not mark RV64 native experimental. | The lanes; the label (the label is S and belongs with X-T4). | M | X-T3 (done); an emulator in CI | `oak-link-rv64` and `verified-rv64` lanes run under `qemu-riscv64` in CI; README and help mark RV64 native experimental | Nobody |
| X-T15 | A per-build layout validator and one source of RV64 semantics | targets-rv64-cross §6a | OPEN. Not examined beyond the instruction-models stream's findings; Q11 puts RV64's model after 1.0. | As the criterion. | L | Q11; workstream E | Relaxed layouts are validated on every build; verifier and emulator derive from one definition; Sail runs as a nightly differential | Nobody |
| WASM-08 | The playground follows the emitter | wasm F10 | PARTLY. Done: the browser test runs in CI. Left: `playground/compile.go:52-57` still refuses every statement that is not a function; `web/index.html:21` says "No imports, memory, floats or shifts yet"; the README describes scalar v1. | The gate and the texts. | S | Q10 | The record and constant programs of the report compile in the playground; page and README text match the profile | Nobody |
| WASM-09 | Prune and export by visibility in the direct emitter; write the manifest | wasm F8, F9 | PARTLY. Done: `--wasm-exports`. Left, my run (`wasm/unused.oak`): without the flag an unreferenced helper still refuses the program; a module still exports every function by default (`90-backend.md` §3a); no manifest file is written; the limit of 128 functions stands (`compiler/wasm.go:109`, `wasm/check/validate.go:26`). | Pruning and visibility by default; the manifest. | M | Q10 | `unused.oak` compiles; only root `pub` functions and `main` are exported; `oak build --target core/wasm32` writes the typed export manifest beside the module | Nobody |
| WASM-13 | A second engine family for the direct emitter's tests | wasm F14 | OPEN. `internal/wasmtest` runs `node` or `deno`, both V8; no step invokes Wasmtime on a core module. | The step. | S | – | The `wasi-target` job also runs the scalar execution corpus through `wasmtime --invoke` | Nobody |
| WASM-16 | Library (reactor) output through C | wasm §5 | OPEN. Checkpoint's reactor is still linked by hand (`examples/checkpoint/build.sh`). | The build mode and the span ABI. | L | WASM-03 | `oak build --target wasip1/wasm32` on a package without `main` writes a module exporting its root `pub` and `export("...")` functions; the span ABI is specified; Checkpoint's reactor uses it | Nobody |
| WASM-17 | Linear memory in the direct emitter | wasm F8 | PARTLY (section 7). The admission count at the tip was not measured. | The rest of W3. | L | WASM-09 | Arrays, spans and views admitted; corpus admissions rise to at least 57 | Direct pushes of 2026-11-29 worked here; nothing known since |
| WASM-18 | Per-body translation validation for Wasm | wasm §3 | OPEN. `compiler/wasm.go:50-51`: "source-to-bytes formal verification is not implemented; --verified is unavailable". | A Wasm lane in the verifier. | L | WASM-15 | `oak build --target core/wasm32 --verified` succeeds on the scalar corpus | Nobody |
| WASM-19 | A SIMD128 lane, a preview 2 target, a hosted playground with a console | wasm F12, §8 | OPEN. The road map's §1 puts preview 2 and components outside the promise. | Each has its own criterion. | L to XL | – | Separate acceptance per item | Nobody |

## 4. Order

The releases are the road map's (§5). Section 3 is in this order.

1. **A gate that completes (v0.1.0, and under everything after).** R1 · N-07
   with the release stream; BN-5 until CI completes. v0.1.0's condition is
   "Host tests pass on both ARM64 hosts; the commit is qualified before it
   is tagged": today no host run completes, and the qualification last
   passed at `65de20dc`, 39 hours and 578 commits before the tip. The release notes
   of the tag list, from this stream: NV-1, N-02, WASM-02, WASM-03 and "an
   Oak-linked program cannot write" as known limits. 1 M, 1 S.
2. **Sound by default (v0.2).** Three lanes that do not touch one another's
   files, so they run in parallel:
   - *The validator's meaning* (`asm/`, the session already there): NV-1,
     then NV-2, then N-03's generated suite, which needs NV-1 for the trap
     half of its oracle.
   - *The native build's policy* (`compiler/`, `build_cmd.go`): N-02, then
     N-09; N-04's remainder; BN-1; N-18.
   - *WASI and the lanes* (`toolchain/`, `cbuild.go`, `tools/lanes`, tests):
     WASM-14, then WASM-05 and the A18 row; WASM-03.
   6 M, 6 S. The breaking changes of step 5 that are cheap (N-05's names,
   BN-2, the exit-status rule of WASM-06, the prune of X-T9) belong here as
   soon as their decisions exist: the road map puts cheap breaking changes
   in v0.2 "because each later release makes them dearer".
3. **Bounded validation (v0.3).** NV-3 first: it is one budget, it is what
   makes a CI shard take five hours, and N-07's native-solver lane cannot
   finish without it. Then N-10 (part (a) once D1 is decided; parts (b) and (c)),
   NV-4 and NV-5 beside it, and N-11 when a whole-library pass costs
   minutes and not an hour. NV-3 and N-10 are in the same files as NV-1,
   so they queue behind it unless a second session takes them. 3 M, 1 L,
   1 S.
4. **Lean in this area (v0.4, as Q1 scopes it).** X-T14 and WASM-15. 1 M,
   1 S. WASM-15 waits on the prover's capacity and X-T14 on Q1; neither
   waits on this stream.
5. **The cut (v0.5).** Three parallel groups, each waiting on the owner:
   - *WASI*: Q10, then WASM-01, WASM-02 (D5), WASM-12; WASM-06 (D6);
     WASM-07; WASM-10; WASM-11 after WASM-03; BN-2.
   - *Targets*: Q12, then X-T4, X-T9, X-T5; Q4, then X-T1 and X-T2; Q33,
     then X-T6; X-T12; X-T18; BN-3 (D7).
   - *The native surface*: N-05, then Q15 and N-08 with N-13's sentence;
     N-06; the first part of N-12; N-15; N-17; Q9 and BN-4.
   21 S, 4 M. Nothing here is hard; sixteen of the twenty-five wait on a
   decision, and most of the rest is text.
6. **The candidate (v1.0-rc).** Every condition of section 1 on the release
   commit: fourteen consecutive green nightly runs of the host workflow
   (N-07's criterion), the lane matrix with generated programs, the WASI
   contract test.

**Critical path.**

1. A gate that completes on the three targets (N-07 with R1; BN-5 meanwhile).
2. NV-1, the two-way trap obligation, then NV-2 and N-03: until then
   `proven` is weaker than the claim of section 1.
3. NV-3, then N-10, then N-11: until then the native CI lanes do not
   finish and no number says what the library's verdicts are.
4. N-02 and WASM-03 with WASM-14 and WASM-05: the two places where a valid
   program still gets a failed build or an invalid artifact.
5. The owner's decisions Q15, Q10, Q12, Q9 and Q33, then the text of the
   promise (N-08, WASM-01, WASM-02, X-T4, BN-4).

The longest chain is 2 into 3: NV-1 (M), NV-3 (M), N-10 (L), N-11 (S), then
fourteen nightly runs; about fifteen weeks at the upper bounds of the
sizes, in files where two sessions already work every day. That chain, not the count of
items, sets this stream's date.

**Totals by size.** Before 1.0: 46 items, 30 S, 15 M, 1 L (BN-4 becomes an
L if Q9 puts hosted programs in the verified profile). By release: v0.1.0,
1 M and 1 S; v0.2, 6 M and 6 S; v0.3, 3 M, 1 L and 1 S; v0.4, 1 M and 1 S;
v0.5, 4 M and 21 S. After 1.0: 17 items and the second parts of N-12 and
N-13: 6 S, 5 M, 6 L, 1 L to XL, 1 XL.

## 5. Decisions needed

The road map's numbers first, then the ones that have none (D1 to D9). The
last line of each is this inventory's recommendation.

**Q15. Is `--native` in the promise?**
Options: (a) `--verified` is in the promise and `--native` is a preview
(the road map's recommendation); (b) all three native flags are previews,
and the promise is one sentence, "a native build behaves as the C build or
fails to build" (the native review's recommendation); (c) all three are in.
Blocks: N-08, N-13's decision, the first part of N-12, and it decides
whether Q9 matters before 1.0.
Recommendation: (a), promised as the flag's meaning (every reached body
proven, or the build is refused) and not as a set of admitted programs,
and only once NV-1 holds; `--native` and `--link oak` previews; the
container outside the promise.

**Q9. Are hosted programs in the verified profile at 1.0?**
Options: (a) no: the verified profile covers closed programs, and the host
boundary is first in 1.x (the road map's recommendation); (b) yes: BN-4
before 1.0, an L, with models of system calls the verifier does not have.
Blocks: BN-4, row S6's "a host boundary the Oak linker can bind", the
wording of G6 and of the evidence statement.
Recommendation: (a), with one sentence where the flag is documented: a
verified program returns an exit status and does nothing else.

**Q10. Is `core/wasm32` in the promise?**
Options: no, tier-1 Wasm is `wasip1` through C (the road map's and the Wasm
review's recommendation); yes.
Blocks: WASM-01, WASM-02, WASM-12; and it decides whether WASM-08,
WASM-09, WASM-13, WASM-15, WASM-17 and WASM-18 precede 1.0.
Recommendation: no.

**Q12. Tiers and hosts.**
Options: linux/amd64 tier 1 through the C lane with a host archive (the
road map's recommendation), or tier 2 without one; `darwin/amd64` at the
lowest tier, or tier 2 with a Rosetta job; `freestanding/amd64` removed or
covered; Windows stated as out.
Blocks: X-T4, X-T5, X-T9, X-T12, and the list of archives G4 needs.
Recommendation: the road map's, and with it: remove `freestanding/amd64`,
keep `darwin/amd64` at the lowest tier with a Rosetta smoke job. Decide
the removals before the freeze: a target removed after 1.0 is a break.

**Q33. Cross targets: who owns processor names.**
Options: Oak-owned names translated for each driver; or zig's names kept
and the values of `--cpu` and `OAKCPU` marked outside the promise.
Blocks: X-T6, and the freeze of `--cpu` as part of the command line.
Recommendation: mark the values outside the promise for 1.0. Every target
that needs `--cpu` is outside it already, and the half of Q33 that could
break a build (one instruction set and ABI whichever driver is found) is
done by #1095.

**Q4, Q1, Q11** are other streams' and block X-T1 and X-T2 (Q4), X-T14 and
WASM-15 (Q1), X-T15 and NV-7 (Q11).

**D1. Stop validating sibling candidates after one runs out of budget**
(the native-validation session §5; part (a) of N-10).
Options: stop (the native-validation session: about a quarter of native verification time, and an
optimized form that would have been proven may be missed); keep three.
Blocks: N-10 (a); the running time of N-07's lanes.
Recommendation: stop by default; the flag of N-10 (b) raises the budget
for a build that wants the search.

**D2. Split `TestOakShellAgreesNative`** into a cheap half without
verification and a nightly verified half (the native-validation session §5).
Blocks: N-07, NV-5.
Recommendation: split. The verified half is what `native-solver.yml`
exists for, and that workflow has never completed.

**D3. What `--native` does with a body that is not proven** (native review,
questions 2 and 5).
Options: the body compiles through C (the review's recommendation); the
body ships in its plain native lowering (today).
Blocks: N-02, N-09.
Recommendation: C on a refusal or a mismatch at once (N-02); for a body
that is merely unproven, the plain lowering under `--native` and C under
`--native=proven`, so that the preview keeps measuring the lowering.

**D4. The names of the verdicts** (native review, freeze risks).
Options: `proven` / `sampled` / `unverified`; or today's `proven` /
`witness-checked` (also spelled `witnessed`) / `trusted`.
Blocks: N-05, N-08.
Recommendation: rename before any tool parses the text; `trusted` reads as
its opposite.

**D5. The two numbers of the WASI contract** (Wasm review, questions 3
and 4).
Options, feature level: LLVM's `lime1` passed explicitly; `mvp`; the
toolchain's default (today). Stack: 8 MiB set explicitly with
`--stack-first`; the toolchain's default (16 MiB under zig 0.16, 64 KiB
under clang with `wasm-ld`).
Blocks: WASM-02.
Recommendation: `lime1` and 8 MiB, with the supported Zig range written
beside them.

**D6. Exit status, and what `oak run` gives a WASI guest** (road map L9;
Wasm review, questions 5 and 6).
Options: reduce `main`'s result modulo 256 on every hosted target, pass it
unreduced (today on WASI), or trap outside 0..255; `oak run` preopens the
working directory and passes the environment, or neither.
Blocks: WASM-06 and the text of L9.
Recommendation: modulo 256 on all three targets; the preopen and the
environment, documented as a convenience and not a sandbox.

**D7. The macOS deployment target** (native review, question 6; BN-3).
Options: one stated minimum for every output (12.0 is what the Oak linker
writes); or the build host's version (today on the C lane).
Blocks: BN-3 and the release build.
Recommendation: one minimum, set by `oak build` unless
`MACOSX_DEPLOYMENT_TARGET` is given.

**D8. Is the trap status part of the contract** (native review, question
8: exit 133 on every lane today).
Belongs to L9 and F8 of the road map. Recommendation as the review's:
specify abnormal termination, document 133, do not freeze it.

**D9. Smaller questions of the three reports that nothing above covers**,
each with the report's recommendation: the freestanding object exports
`oak_main` only (cross targets, question 10); the `oak_host_*` hook set is
frozen as listed, with the `mem*` requirement (question 11); zig is the one
promised cross toolchain, with a version range (question 7; the road map's
R2 asks for "a named, tested set of C compilers"); host Linux builds are
dynamic glibc and cross builds static musl, to be documented with a
`--static` flag (question 9); embedding and a hosted playground are not in
1.0 (Wasm review, questions 7 and 8); `wasip2/wasm32` is reserved and not
shipped (question 9). All but the toolchain range concern surfaces outside
the promise.

Also waiting on the owner in the native-validation session's note, and not this stream's: whether
`freestanding/riscv64` defaults to a processor with the atomic extension
(outside the promise; leave until Q33), a named cache-line-size constant
(the road map's S10) and the design of the formatting sink.

## 6. Risks and unknowns

- **`proven` says more than it holds.** Four gaps are known, each with a
  program: a dropped trap is proven (NV-1); a caller is proven over a
  callee that is not, and the message says the callee's Oak body was taken
  (NV-2); a caller of a dispatched function is proven on the assumption
  that every realization equals the Oak body (optimizer F11, REPRODUCES,
  the C-lane stream's); a hand-written unit that calls a function is
  "not verified (instruction bl) — trusted" and links on the default lane,
  where the verifiers built one that exits 214 for 42. `--verified` refuses
  all four. Anyone who reads `proven` in a plain `--native` build reads
  more than was shown.
- **Closing NV-1 will cost verdicts.** The census is not in yet. The share
  of the corpus `--verified` admits (47 of 82 at the review) can fall, and
  optimized candidates can be lost. Q15's promise should be the flag's
  meaning for that reason.
- **One file, three sessions.** The critical path (NV-1, NV-3, N-10) is in
  `asm/verify.go` and beside it, where the native-validation session and the prover session work
  daily and the fix effort has had to send both a number for a shared
  limit. #1175 turned two tests red at 00:08 and #1182 repaired them the
  same night; one native test of the compiler package is red on the tip
  (`TestNativeShapesSearchElidesGuards`, fix ledger).
- **No completed gate on two targets.** A regression that only shows on
  linux/arm64 or under a WASI host is seen by nobody until CI completes or
  BN-5 exists. The cross-built outputs agree in the few runs made by hand.
- **The cost may not come down far enough.** If N-10's target (a library
  module cold in a minute and a gigabyte) is out of reach, `--verified`
  stays a tool for small closed programs, the native CI lanes stay
  unfinished, and the second commitment's "fast" fails for this lane. The
  fallback is scope: the verified profile at 1.0 as it is today, said so.
- **Verdicts that differ between runs.** One is recorded in the tree
  (`utf16_to_utf8`), and the native-validation session reports the cause (NV-4). Until it is
  closed, an admission under `--verified` is not a fact about the source
  alone.
- **Toolchain drift decides the WASI artifact.** The stack, the initial
  memory and the instruction set of a module come from zig's defaults
  (0.16.0 on this machine, 0.15.2 and 0.15.1 in CI); clang with `wasm-ld`
  gives a 64 KiB stack for the same source. Until WASM-02, a toolchain
  upgrade can change what a module needs from its host.
- **Decisions late.** Sixteen of the twenty-five items of step 5 wait on a
  decision of the owner (Q4, Q9, Q10, Q12, Q15, Q33, D4 to D7). Four items
  of that step are breaking changes to the command line or the target set
  (verdict names, flags that are refused, the exit status, a target
  removed); each release that ships before them makes them dearer.
- **Third-party material under the native lane.** The encoder's tables are
  generated from Arm's XML (road map §7, Q18, row E2). Not examined here;
  the instruction-models and release streams have it.
- **Unknown: whether the WASI corpus step can pass.** `docs/targets.md`
  records one refusal on `wasip1` in the corpus; `--require-execution`
  makes a refusal a failure. No run has completed to say.
- **Limits of this inventory.** No test suite was run. States rest on the
  snapshot's code, on the verifiers' tables and on about fifty small
  commands; a state marked from a table that predates the tip
  (`712782a3` for the Wasm and cross-target rows) is that table's.

## 7. Done since the review

Whole items first, then the parts of items that section 3 still lists. "My
run" is a command of this inventory with `oak-perf2` (`98c4b0fb3`); its log
is in the scratch directory named.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| A15 · N-01 | The five valid programs that `--native` refused (an odd-sized record and `mx.fp4_quantize`, a record with an array field stored through a span, a ninth `f32` parameter on linux/arm64, two programs that trap at run time) | `16e86ca7` | Verifier row native-arm64 F1, FIXED at `69d33c94`: five of five build under `--native` and match the C path; the linux/arm64 case is built, not run. Tests in `compiler/e2e_native_soundness_test.go` (`TestNativeOddSizedRecordZeroInit`, `TestNativeLinuxArm64StackFloatParam`, `TestNativeFloatTruncLowerBoundAndNaNTrap`, `TestNativeRecordSpanArrayFieldStoreAndBoundsTrap`, `TestNativeU64IndexTrapMatchesMachine`). |
| A17 · WASM-04 | Tail calls in the direct emitter | `d1b3053a` | Verifier row wasm F1, FIXED at `69d33c94`: 42 for the three programs from `core/wasm32`; `sum_to(10000000, 0)` returns 50000005000000. What the criterion also asked of the harness is in row A18 of section 3. |
| A17 · X-T3 | The linux/riscv64 dispatch probe (`syscall` undeclared under `-std=c99`) | #1095 (`3154a6e7`) | Verifier row targets-rv64-cross F2, FIXED at `712782a3`: built and linked for linux/riscv64, arm64 and amd64; not run (no emulator). `TestCrossDispatchProbeLinuxRISCV64` (`compiler/e2e_cross_libc_test.go:139`) is in the required cross suite (`.github/scripts/required_backend_tests.py:691`). No CI run has completed with it. |
| B7 · X-T16 | The verdict cache under `OAKCACHE`, private, owner and mode checked | #849 (`c09724a1`) | Verifier row optimizer F6: `$OAKCACHE/proof/verdict` at 0700, entries 0600, a directory at 0777 or an entry at 0660 passed over. `buildcache/private_unix.go:25-28` compares the owner with the effective user; `TestProofCacheDirRefusesSharedDirectories`, `TestCheckPrivateRefusesAnotherOwner`. The two-user run the criterion names was not made (single-user host). |
| X-T8 | Section-per-function output and dead stripping | `73e74e6f` | `cbuild.go:222-231` passes `-ffunction-sections -fdata-sections` and `-Wl,--gc-sections` (ELF) or `-Wl,-dead_strip` (Mach-O); `TestBuildDeadStripsUnusedStdlibCode` holds an empty `import(std)` program under 64 KiB on darwin. My runs (`tgt/`): a freestanding/arm object has one text section per function; the linux/arm64 hello has 4,184 bytes of text (21 to 28 KB in the review); the darwin hello is 50,240 bytes. The criterion's two sizes are in section 8. |
| X-T17 | `section(...)` on Mach-O | #826 (`df791979`) | My run (`tgt/`): `section.check.oak` on darwin is `error[OAK-R0401]` at the declaration, with the Mach-O spelling in the message, where it was a linker error. `65-machine-memory.md`, "Placement of statics", makes the spelling the target's. Closed as a specified refusal; the criterion asked for a mapping. |
| A15 (part) | Only `proven` selects an optimized body | `16e86ca7` | Verifier row optimizer F3, FIXED at `69d33c94`; `opt/search.go:397-409`, `compiler/native_search.go:350` (`RequireProven: true`). My run (`f3/step1.log`): "the rotate-loops+schedule form was judged trusted (only proven selects an optimized body): the identity form is kept". The second clause of N-09. |
| A15 · N-03 (part) | The four places where the verifier's Oak model was not the language (a 64-bit index, float truncation, a record store past the length, a dropped array-field store) | `16e86ca7` | Verifier row native-arm64 F2, FIXED at `69d33c94`: every body proven, no disagreement. The same test file as N-01, and `asm/trap_domain_test.go`. |
| B7 · N-04 (part) | The cache's place, mode, owner and key; `--verified` verifies fresh | #849; `98020e38` | #849 as in X-T16; the key holds the compiler's content digest (`compiler/verdict_cache.go:96-107`, verifier: a copy with one byte appended reads "0 of 1"). My run (`f3/`): after every cached kind is rewritten to proven, `--verified` reads "0 of 4 verdicts from the verdict cache" and refuses as before; `--verified` writes no verdict file. The verifiers' reproduction (accepted at `69d33c94`) is refused at the tip. |
| N-15 (part) | Lowering facts carried by the function, not by package-level tables | #835 (`22df3437`) | `nativegen/lowering_facts.go` ("Independent compilations share no table"); `nativegen/concurrent_test.go`. |
| F5 · N-10 (part) | Memory bound of the BDD engine; faster validation; compositional call-chain summaries; candidate storage released | #827 (`1071dcbb`), `51f5c420`, `211de423`, `9cd87110` | History only. Not measured at the tip by anyone yet (section 8). |
| R5 · X-T6 (part) | One instruction set and float ABI for a target whichever driver builds it | #1095 | Verifier row targets-rv64-cross F3, FIXED at `712782a3`; `toolchain/conformance_test.go:50` (`TestCrossDriversBuildOneTarget`); `90-backend.md` §2a, "The processor, for each driver". |
| L4 · X-T1 (part) | Annotated `int`, `uint`, `uptr`, `byte`, `rune` build | `f0d3dbc5` | Verifier row targets-rv64-cross F1, PARTLY FIXED. |
| X-T11 (part) | An atomic cell on a RISC-V processor without the A extension is Oak's diagnostic | #962 (`7f50ad29`) | `compiler/atomic_extension.go:25` (`OAK-R0402`); `atomic_extension_cli_test.go`. |
| A17 · WASM-03 (part) | A package without `main` is refused on every target; a linker warning about a signature is an error | #869 (`90b1b3b5`); `ccef6c3a` | Verifier row wasm F2, PARTLY FIXED; `entry_point_cli_test.go:59`; `cbuild.go:328-344`. |
| R3 · WASM-05 (part) | The corpus step fails when a lane refuses or runs nothing; the lane matrix is wired to both arm64 hosts | `e86cca88`; #830 (`86b54692`) | `tools/lanes/main.go:231-282` (`--require-execution`), `.github/workflows/wasm.yml:138`, `arm64-hosts.yml:114-149` (`--require`). |
| L9 · WASM-06 (part) | Today's entry point and exit status are written down | #869 | `90-backend.md` §3a, which says the rule itself is not decided. |
| WASM-08 (part) | The playground is run in a browser in CI | `3d0347af` | `.github/workflows/wasm.yml`, step "Execute the browser compiler and guest in Chrome". |
| WASM-09 (part) | A build can name its exports; only they and their callees are linked | `1e45e970` | My run (`wasm/`): `--wasm-exports main` builds the program that the default build refuses. |
| T5 · WASM-10 (part) | `oak test --target wasip1/wasm32` builds, and runs when a runner resolves | `bd1ccdcf` | Landed-log row T1 (built; not run there). My run (`wtest/`): one passing and one failing test executed under Deno's `node:wasi` and reported as such. |
| WASM-17 (part) | Checked byte views and spans, and arrays of up to 64 scalar leaves, in the direct emitter | `b2aad2ee`, `8412ee9a` and others of 2026-11-29 | `docs/targets.md`, row `core/wasm32`. |

## 8. Not determined

No item's state is undetermined. Six facts inside items are.

1. **What validation costs at the tip (F5 · N-10).** Not measured here, as
   instructed. The last figures are the verifiers' at `712782a3`; the
   evening run withdrew the cost rows; `211de423` (compositional
   summaries) has no before-and-after measurement (the native-validation session §3). The
   performance agent's report (`S/perf2/report.md`) had no native section
   at 00:40; its raw log holds five small native builds (0.4 to 14 billion
   instructions, 49 to 102 MB).
2. **Whether the two mismatches recorded for the flat prelude stand
   (N-02, N-11).** `94-assembler.md` line 11953, written with #1060 on
   2026-11-30, records `unicode_is_cased` and `unicode_is_case_ignorable`
   as `mismatch` when `examples/stdlib_builder.oak` is lowered whole (591
   bodies, 57 minutes). Tried: the two functions through the qualified
   `unicode` package, which are proven in one second at the tip. Not
   tried: the flat form, which is the 591-body pass. A mismatch fails a
   `--native` build, so if they stand, a program that reaches them through
   `import(std)` does not build natively.
3. **X-T8's two sizes.** The criterion asks for a Cortex-M link of the
   portable program under 40 KB and a darwin hello under 20 KB. The
   darwin hello is 50,240 bytes with page-rounded segments; the Cortex-M
   link needs the reviewer's startup and linker script and was not made.
   The item is counted done on its mechanism (sections per function, dead
   stripping, a size test), not on these numbers.
4. **Whether `wasm.yml`'s jobs pass at the tip.** No run has completed
   among the last 400; the CLI tests under Wasmtime and the corpus step
   with `--require-execution` have therefore not been seen to pass since
   they were written.
5. **The two-user case of the verdict cache (X-T16).** Read in the code
   and held by a test that fakes another owner; not run with two users
   (single-user host), as in the verifiers' tables.
6. **Rows taken from a table older than the tip.** The Wasm rows F2 to F4
   and the cross-target rows F1 to F3 were last run by the verifiers at
   `712782a3`. This inventory re-ran, at the tip, the Wasm rows' `sig.oak`,
   module facts and section list, the cross-target row F1's `int(5)`, and
   builds for linux/arm64 on four lanes; it did not re-run the feature
   count of the Wasm row F3 (`--cpu mvp` against the default), the
   clang-only and GNU-only driver builds of the cross-target row F3, or
   the linux/riscv64 build of F2.
