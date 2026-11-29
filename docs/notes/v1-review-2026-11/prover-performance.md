# Prover performance: how fast is Oak's native verification, and what would make it fast?

Reviewer `prover-performance`. Snapshot `specification` @ `6152059b` (`$OAK`); the reproductions were re-run with `$OAK_HEAD` (`40d236d3`), and each finding says which parts were and were not. Host: darwin/arm64, 16 cores, 64 GiB.

Short answer: on the fragment it handles (bitwise logic, shifts, rotations, linear arithmetic over at most four or five 64-bit operands, constant multipliers and divisors) `oak prove` is fast: 0.11 s warm for a trivial file, 0.13–0.4 s for 64-bit identities, with exact, reproducible node counts. Outside that fragment it does not get slower gradually, it stops: there is no word-level reasoning, so `x * y == x * y` over `u64` is `open`; one more operand, one more loop trip or one more quantifier turns a 0.2 s proof into `open` or into a run that does not end. Failing is also the expensive case everywhere (default budget race, certificate rung, native validation). "Fast" therefore needs an architectural layer that is missing (word-level normalization, deterministic budgets, compiled enumeration and exploration), more than it needs a faster BDD or SAT core.

## 0. Measurement conditions (read before any number)

- **Deterministic measures are primary**: BDD nodes created, CNF variables/clauses, conflicts at give-up, LRAT steps, reachable states, and instructions retired. Every such number quoted twice below was identical between the snapshot and head binaries or across repeated runs (for example 765,494 nodes, 176,442 LRAT steps, 320,701 conflicts, 50,816 states).
- **Instructions retired** come from `/usr/bin/time -l` and cover the `oak` process only. They exclude child processes (the Oak solver processes and the C compiler): `oak prove --cross none spec/oak/protocols.oak` reports 2.5 G instructions although its solver child used about 1.3 CPU-seconds. For work done in Go (interpreter enumeration, Go witness pass, Go BDD replay, native validation, compiling the solver) the count is exact; for Oak-solver work I use node/conflict counters and user CPU seconds (which do include waited-for children). Run-to-run spread of the instruction count was ±0.05% (1.9412–1.9419 G over three warm runs).
- **Load.** Two periods, both on a machine shared with about 35 reviewers:
  - *Moderate load* (00:25–00:40, load average 10–61): latency floor and cold starts at the snapshot (10–14); default-mode addition, mixed, shift and division families (16–26); default-mode multiplication family (16–43); `--solver sat` and `--solver self` multiplication runs (25–61); CaDiCaL (18–24).
  - *Heavy load* (from 00:41, load average 90–340, 8.7 of 10 GB swap in use): native builds, operand-count and quantifier families, protocols, loops, reflexivity probes, CPU profiles, corpus timing, Kissat at k=11, all Z3 runs, and **all head re-checks**. Wall-clock numbers from this period are not usable as absolutes; I quote user CPU seconds and ratios between back-to-back runs.
- Wall time over three runs exists only for the warm floor. Other wall/CPU numbers are single observations with the load beside them.
- Stopped runs: `q3_32`, `q2w_32`, `q3w_32` (killed, see finding 3); the `--conflicts 3000000` experiment on the Oak CDCL (stopped at the coordinator's request, no result).
- Probe files: `probes/prover-performance/` (`fam/` theorem families, `proto/` protocol family, `native/` build probes, `floor/`, `prof/` profiles, `bin/run1.sh` the runner).

## 1. Scope covered

Read: `prove/prove.go`, `prove/sat.go`, `prove/liveness.go` (explorer), `prove/protocols.go`, `prove_cmd.go`, `prove_sat.go`, `oaksolver.go` (cache, process race, clause mode), `asm/theorem.go`, `asm/blast.go`, `asm/bdd.go`, parts of `asm/verify.go` (term constructors, quantifier evaluation, witness inputs, the equality ladder at 12100–12200), `compiler/verdict_cache.go`, `compiler/native_search.go` (validation entry), headers and budget code of `prove/solver/sat.oak`, `shell.oak`, `certify.oak`, `driver.oak`; `typechecker/hm.go:363` (hot spot); the four notes named in the assignment, `benchmarks/solver/README.md`, the validator sections of `benchmarks/native/README.md`, `bitwisecheck/README.md`, the production plan's solver-gate paragraph; PR #827 (description and file list); CI run history for `formal.yml`, `formal-sail.yml`, `model-check.yml`, `temporal.yml`.

Ran: about 200 `oak prove` invocations over generated families (addition, multiplication, division/modulo, shifts, rotations, mixed, loops, arrays, 2–8 operands, nested quantifiers), a two-phase-commit protocol family (2–7 participants) and the repository's protocol examples; native versus C builds of seven small programs; CaDiCaL 3.0.1 and Kissat 4.0.4 on exported DIMACS; Z3 5.1.0 on equivalent SMT-LIB queries; four CPU profiles (`prove` and `asm` benchmarks, the solver cold build); the spec law corpus (15 files).

Not covered: LRAT checker throughput (`internal/lrat`, `lrat_bench_test.go`; I rely on the repository's numbers); `--solver self` internals beyond end-to-end runs; SAT statistics for successful runs (not exposed through `oak prove`); the unrestricted native solver build and `cnf_emit_binary`/`cnf_emit_mux` individually (beyond the run limit); `spec/oak/extents.oak` (documented at 35–52 s); float, record and sum-type scaling; anything on Linux; `bitwisecheck/` beyond its documented cost (about 3 minutes for a fresh build of the Lean closure, about 8 s and 2.34 GiB per request, `bitwisecheck/README.md:47,73`).

## 2. What is solid

- **Determinism.** Node counts, certificate lengths, conflict counts at budget and reachable-state counts were identical across repeats and across the two binaries. This is the right basis for CI gates (appendix D).
- **The supported fragment is fast.** At 64 bits: `x + y == y + x` 18,275 nodes; `(x | y) - (x & y) == x ^ y` 321; `x - y == x + ^y + 1` 24,450; variable shift round trip 9,048; rotate round trip 18,329; `x * 7 == (x << 3) - x` 94,885; `x % 16 == x & 15` 65; `x % 7 < 7` 371,793. All between 0.13 and 0.25 s wall at load 16–26, 83–115 MB.
- **Refutation is immediate.** A wrong identity (`mix_avg`) was refuted by the witness pass with zero nodes at every width in 0.13–0.16 s.
- **Exhaustive rung.** 65,536 cases of simple arithmetic cost about 0.3 G instructions above the floor in `oak` (the Go interpreter's cross-check; the Oak enumerator runs in a child and added about 0.05 CPU-seconds).
- **Fail-closed.** Every budget exhaustion I produced became `open`, never `decided` (soundness itself is `prove-engine`'s).
- **Solver cache hit path.** Keyed on SHA-256 of the compiler, the C compiler and the sources; warm overhead of the Oak-solver path over `--solver go` is 0.12 G instructions and about 30 ms.
- **Small verified builds beat the C path.** `--verified` on straight-line programs: 0.16–0.18 s against 0.23–0.28 s through the C compiler.
- **The external-solver hook already exists** (`OAK_SAT_SOLVER`, CaDiCaL's LRAT interface, `prove/sat.go:59-69`), with both kernels checking the certificate. Read, not run.

## 3. Findings

### 1. The theorem decider has no word-level layer: syntactic reflexivity over a product, a six-operand sum and a 64-trip counted loop are `open`

Severity **high**. **CONFIRMED**; reproduces at head (the third theorem below was run at the snapshot only).

```
$ cat refl_mul.oak
p: theorem (x: u64, y: u64) { x * y == x * y }
$ $OAK_HEAD prove refl_mul.oak
open      p: parameter x: u64 is not a finite scalar, enum, or record type; stated for Lean (bit-level: the Oak solver exceeded its node budget)
oak prove: 1 open
```

Also `open`:

```
p: theorem (x: u64, y: u64) { (x * y) + u64(0) == x * y }
p: theorem (x: u64, y: u64, z: u64) { (x * y) + z == z + (x * y) }
p: theorem (a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) { ((((a + b) + c) + d) + e) + f == a + (b + (c + (d + (e + f)))) }

sum_to: (x: u32): u32 {
  acc: u32 = 0
  i: u32 = 0
  while i < u32(64) {
    acc = acc + x
    i = i + u32(1)
  }
  acc
}
p: theorem (x: u32) { sum_to(x) == x * u32(64) }
```

Why: `decideLowered` (`asm/theorem.go:241-272`) goes from the witness pass straight to the BDD race. Terms are not hash-consed (`&term{...}` at `asm/verify.go:1166,1298`), `cmpTerm` has no `left == right` fold (`asm/verify.go:1151-1173`), and the blaster must build the product's diagram before it can compare anything. The native validator in the same package already has the missing steps: a linear normal form (`asm/verify.go:12117`), structural term equivalence (`:12127`, `asm/equivalent.go:17`), a case split (`asm/loops.go:7033`); `asm/theorem.go` references none of them. The validator proves `sum16` equal to its body as "linear normal form 120*n + 0 (mod 2^32)", while the theorem form of the same fact is `open` from 64 trips.

Each such `open` costs 0.9–2.2 user CPU-seconds across up to six solver processes (three Oak-lowered orders plus the Go-lowered variants; the largest peaked at about 105 MB), all discarded.

Why it matters: these are the first theorems a user writes about arithmetic. A prover meant to replace Lean cannot return `open` on `t == t`.

### 2. Nonlinear arithmetic stops at about 10 bits in every engine, and a faster SAT core would not move that

Severity **high**. **CONFIRMED**; reproduces at head.

Family `((x & m) * (y & m)) & m == ((y & m) * (x & m)) & m` over `u32`, `m = 2^k - 1`:

| k | BDD nodes (winning order) | Default `oak prove` | CNF vars / clauses | Oak CDCL (`--solver sat`) | CaDiCaL 3.0.1 conflicts, s | Kissat 4.0.4 conflicts, s |
| ---: | ---: | --- | ---: | --- | ---: | ---: |
| 4 | 877 | decided | 177 / 381 | | | |
| 6 | 13,380 | decided | 369 / 1,027 | | 1,959, 0.01 | |
| 8 | 87,761 (blocks) | decided | 649 / 1,969 | certificate, 176,442 steps | 39,906, 0.42 | 37,174, 0.63 |
| 9 | 259,251 (blocks) | decided | 822 / 2,551 | not measured | 158,026, 2.28 | |
| 10 | 765,494 (blocks) | decided | 1,017 / 3,207 | gave up at 320,701 conflicts | 656,669, 11.3 | 568,346, 9.9 |
| 11 | over 2,000,000 in every order | **open** | 1,234 / 3,937 | | 1,879,566, 38.3 | 2,016,558, 38.7 |
| 12 | | open | 1,473 / 4,741 | gave up at 474,101 | over 3,756,464 in 100 s | |
| 16 | | open | 2,649 / 8,697 | gave up at 869,701 | | |

(CaDiCaL at load 18–24; Kissat at load 22–108; the conflict counts are the robust part.)

- The BDD grows 2.95× per bit; the 2M-node budget ends at 11 bits, 16 bits would need about 5×10⁸ nodes. At 12 bits the engine is bound by cache misses in its hash tables (appendix A.9), so a larger budget is not an answer.
- CaDiCaL and Kissat need about 4× the conflicts per bit on the same formulas. The Oak solver's rate is roughly half of CaDiCaL's here (about 30k against 58k conflicts/s at k=10, estimated from command CPU time), and its default budget, `max(200000, 100 × clauses)` (`prove/solver/sat.oak:1128-1129,1145-1148`), is below what CaDiCaL itself needs at k=10.
- Z3 5.1.0 decides `x*y == y*x`, `x*(y+1) == x*y + x`, `(x*y)*z == x*(y*z)` and `(x+y)*(x-y) == x*x - y*y` at 16, 32 and 64 bits in 0.05–0.36 s each (load above 100), by word-level normalization, not by search.
- Full-width results: `x * y == y * x` is exhaustive at `u8` and `open` at `u16`, `u32`, `u64`; associativity over three `u8` takes 222,902 nodes and is `open` from `u16`.
- Division and modulo: by a constant power of two 33–65 nodes; `x % 7 < 7` and `(x / 3) * 3 <= x` decide (371,793 and 228,613 nodes at 64 bits); with a variable divisor `y == 0 || (x / y) * y + (x % y) == x` and `y == 0 || x / y <= x` are `open` from 16 bits. The second is literally one of the facts the decider assumes (`unsignedDivisionFacts`, `asm/theorem.go:209-239`); the only product in that obligation is in the other assumed fact, `a − q·b < b`. Z3 times out at 60 s on the first at 16, 32 and 64 bits, so Oak's definition of `%` as `a − q·b` is an opportunity once a word-level normal form exists: the identity is then true by linear arithmetic over the atom `q·b`.

Why it matters: checksums, hashes with data-dependent multiplies, field and bignum arithmetic (PR #662 is X25519) and anything with `%` are out of reach, and the tempting fix (a modern CDCL core) is measured not to help.

### 3. The witness pass enumerates bounded quantifiers with no budget: two nested `u8` binders cost 182 G instructions for a 764-node theorem; three do not finish

Severity **high**. **CONFIRMED**; reproduces at head.

```
$ cat q2b_32.oak
p: theorem (y: u32) { forall (a: u8) { exists (b: u8) { (u32(a) + u32(b)) & u32(255) == (y & u32(255)) } } }
$ /usr/bin/time -l $OAK_HEAD prove q2b_32.oak
decided   p: at the bit level (764 BDD nodes; lowered and decided in Oak); the Go lowering and decider agree (745 nodes)
# 15.24 s user; 181.77 G instructions retired in `oak` (snapshot binary: 185.08 G)
$ cat q3_32.oak
p: theorem (y: u32) { forall (a: u8) { forall (c: u8) { exists (b: u8) { (u32(a) + u32(b) + u32(c)) & u32(255) == (y & u32(255)) } } } }
$ $OAK prove q3_32.oak        # killed after 289 s wall; the solver child had used 2 min 51 s of CPU
```

| Binders | BDD nodes | Instructions in `oak` (G) |
| --- | ---: | ---: |
| one `exists` over `u8` | 84 | 2.26 |
| `forall u8`, `exists u8` | 764 | 181.8 |
| `forall u8`, `forall u8`, `exists u8` | not reached | did not finish |
| two or three `u16` binders | not reached | killed after 40 s; 2³² to 2⁴⁸ evaluations per input |

Why: before any diagram, `witnessRefutation` evaluates the claim on at least 274 fixed inputs for one 32-bit parameter (18 boundary values plus float patterns plus 256 pseudo-random, `asm/verify.go:10601-10645`), and the evaluator's quantifier case loops over all `2^width` values of each binder with a fresh `mapMemo{}` per iteration (`asm/verify.go:1422-1443`). The Oak twin does the same (`prove/solver/driver.oak:499-514`). Node count does not predict time at all.

The repository's own corpus shows it: `spec/oak/quantifiers.oak` (six theorems, 3,437 nodes in total) took 31.1 of the 49.8 user CPU-seconds that 15 corpus files and 232 theorems needed (heavy load).

Why it matters: the bounded quantifier is a documented language feature (`125-verification.md` §2); `forall (a: u16) { exists (b: u16) { … } }` hangs the prover, and finding 4 means the hang cannot be stopped cleanly.

### 4. `oak prove` cannot be interrupted or time-boxed, and its solver processes outlive it

Severity **high** for CI use. **CONFIRMED**; reproduces at head.

```
$ $OAK_HEAD prove q3_32.oak & pid=$!; sleep 4; kill -TERM $pid; sleep 5; kill -0 $pid && echo STILL RUNNING
STILL RUNNING
$ kill -TERM $pid; sleep 2; ps -Ao pid,ppid,command | grep oak-solver
81579     1 …/oak-solver-…/solver-…          # orphan, still consuming a core
```

Why: `clix`'s `App.Main` turns the first SIGINT/SIGTERM into a context cancellation (`clix/v2@v2.10.0/app_main.go:45-66`), but the command never passes the context on (`prove_cmd.go:65-66`), and the solver is started under `context.Background()` (`oaksolver.go:933-935`). The second signal ends `oak` by default action, so the deferred kills never run. There is no `--timeout`, no progress output and no wall-clock or step bound on the witness pass or the explorer. It follows that `timeout N oak prove …` does not stop a run, since GNU `timeout` sends one SIGTERM (inferred from the test above, not observed separately).

Why it matters: a CI job that hits finding 3 keeps a runner busy until the job-level kill, and leaves a solver process behind on self-hosted runners.

### 5. Protocol checking is an interpreter-driven explicit-state search: about 2.1–2.6 million instructions per reachable state, about 4 KB per state, capped at 65,536 states by default

Severity **high** against the goal of replacing TLA+/TLC, Apalache and Stateright. **CONFIRMED**; N=5 and N=6 reproduce at head with identical state counts (N=7 was not re-run: it needs 1.2 GB).

Two-phase commit after `golden/quint/two_phase_commit.oak`, generated for N participants (three invariants, one shared graph):

| N | Reachable states | User CPU (s) | Peak RSS (MB) | Instructions in `oak` at head (G) | Load |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 56 | 0.13 | 40 | | 246 |
| 3 | 288 | 0.16 | 45 | | 246 |
| 4 | 1,568 | 0.34 | 55 | | 246 |
| 5 | 8,832 | 1.66 | 84 | 20.3 | 246 |
| 6 | 50,816 | 12.86 | 237 | 135.8 | 206 |
| 7 | 296,448 (needs `--cases 400000`) | 93.6 | 1,203 | | 190 |

- States grow 5.2–5.8× per participant; cost is 2.1 M instructions per state at N=5 and 2.6 M at N=6, 3–4 thousand states per CPU-second, single-threaded. `exploreProtocol` calls the interpreter for every (state, step) with two deep copies of the data and a string key per state (`prove/liveness.go:211-248`).
- With the default `--cases`, N=7 runs for 8.5 CPU-seconds and then reports `open … more than 65536 reachable states (raise --cases)`; the work is thrown away.
- There is no symbolic or inductive fallback: every invariant's step obligation is `open` as soon as the data record holds an array ("`[5]u8` is not a finite scalar, enum, or record type"), so the answer is always bounded reachability.
- The repository's Stateright pilot job (`model-check.yml`, `remap`) takes 0.7 minutes in CI including the Rust build. From general knowledge, TLC explores on the order of 10⁴–10⁵ distinct states per second per worker on a model this simple and stores 8-byte fingerprints; Stateright reaches 10⁵–10⁶ per core. Oak is one to two orders of magnitude below TLC and uses about 500× the memory per state.

Why it matters: ten million states, a small model by TLC standards, would need about an hour and 40 GB.

### 6. Native-body validation costs 16× the C path on a one-call SHA-256 program, and the time goes to proofs that fail

Severity **high** (this is the production plan's open gate G3). Measurements **CONFIRMED** (heavy load; instructions are exact); the SHA-256 row reproduces at head, the other rows are snapshot only; the shares attributed to causes are from one timing run.

| Program | C build, instructions (G) | `--native --verify-fresh` (G) | Notes |
| --- | ---: | ---: | --- |
| `add3` + `main` | 1.84 | 1.88 | 1 verdict |
| mix/clamp/16-trip loop | 1.87 | 2.89 | 2 verdicts |
| sum over `[]u64` | 1.85 | 3.55 | loop coupled inductively |
| FNV-1a over `[]u8` | 1.86 | 3.00 | |
| bitwise CRC-32 | 1.85 | 5.13 | |
| `hash.sha256` over 64 bytes | 6.67 (6.84 head) | 109.0–110.0 (107.7 head) | 19 verdicts, 234–241 MB |

(The floor, 1.81 G, is included in every cell; net of it the SHA-256 row is 4.9 G against 107 G, 22×.)

- With the verdict cache warm (18 of 19 verdicts cached) the same build still costs 21.8 G, 3.3× the C build: the candidate search lowers 22–93 candidates per body regardless of the cache.
- `OAK_NATIVE_TIMING=1` at head (wall seconds under load 330, ratios only): `hash__sha256_ufinal (identity)` 5.10 s ending **witness-checked**, `hash__sha256` 1.22 s proven, `hash__sha256_uupdate` 0.69 s proven, the rest under 0.4 s. One validation that does not produce a proof is 66% of the validation time. The production plan reports the same shape at scale: three candidates each for `cnf_emit_binary` and `cnf_emit_mux`, 16.9 and 17.1 minutes, all six witness-checked.
- Structure that makes failure expensive: each candidate is verified from scratch against the same Oak body (`compiler/native_search.go:112-131`), at most three per body ("3 of 3 validations spent on cheaper candidates"); the equality ladder has no escalation schedule, so a failing proof spends the whole 2M-node budget in every order, and the second, width-truncated structural check runs only after that (`asm/verify.go:12150-12180`); a loop proof may spend 16M nodes (`asm/loops.go:6577-6578`).
- User CPU was 0.95–1.27× wall over four runs of this build, so bodies appear to be validated essentially serially (SUSPECTED; a per-body trace would confirm).
- `--verified` refuses this program: nine bodies not proven. That is `native-backend`'s finding; here it means the 107 G were spent and the build was still rejected.
- **PR #827** bounds memory only: a lossy operation cache capped at 2²² entries, 8-byte unique-table slots, 12-byte nodes, at most `GOMAXPROCS` escalated orders at once, and a 2²⁹ cap on numeric `OAK_VERIFY_BUDGET`. Its own table shows the time unchanged (24.2 → 22.2 s) with the same diagrams and node counts (14.6 → 3.9 GB). It is necessary and it does not address this finding.

### 7. First use costs about 17 s, 217–231 G instructions and 0.5–0.6 GB, because the solver is compiled from source into the temporary directory; 72% of the Oak-side compile is one quadratic walk in the type checker

Severity **medium**. **CONFIRMED**; reproduces at head.

| Run (fresh `TMPDIR`) | Wall (s) | User (s) | Instructions (G) | Peak RSS (MB) | Load |
| --- | ---: | ---: | ---: | ---: | ---: |
| snapshot, first | 17.46 | 19.58 | 217.0 | 603 | 13.9 |
| snapshot, second (C compiler wrapped) | 16.63 | 17.83 | 217.2 | 596 | 9.8 |
| head | 104.5 (swapping) | 28.95 | 230.6 | 509 | 203 |
| warm, three runs | 0.11, 0.12, 0.11 | 0.09 | 1.941–1.942 | 41 | 12–13 |

- Breakdown: the C compiler (`cc -O1` on the generated `program.c`) 4.5 s wall and 360 MB; the Oak compiler about 12 s. In a CPU profile of the same build path, `typechecker.CheckProgram` is 8.19 s of 10.49 s, and `GeneralizeWithFacts → freeTypeVarBinders → typeVarsIn → walkTypeVariables` is 7.51 s (72%). `freeTypeVarBinders` (`typechecker/hm.go:363-400`) walks every scheme of every enclosing scope for each generalized declaration, so each local declaration in a 22k-line package visits every top-level function.
- The cache directory is `os.TempDir()/oak-solver-<key>` (`oaksolver.go:698-738`): lost at reboot or temp cleanup, cold on every CI run, keyed on the compiler binary so every compiler build is cold again, and never evicted (at least ten such directories had accumulated in this user's temp directory).
- The cold build prints C compiler warnings about the generated solver (`program.c:2184:10: warning: returning 'const void *' …`, `expression result unused`) into the user's `oak prove` output.
- `OAK_VERIFY_CACHE=0` is the native verdict cache's switch; `oak prove` has no theorem cache at all, so "cold" for the prover means only this build.

### 8. Both caches live in the shared temporary directory without ownership or integrity checks; the verdict cache keys the compiler by size and modification time

Severity **high**, critical if the exploit is confirmed. The code facts are **CONFIRMED** by reading; exploitation is **SUSPECTED** (not run; it needs two accounts on a Linux host with a shared `/tmp`; macOS gives each user a private `TMPDIR`).

- `oakSolverCachedBinary` (`oaksolver.go:794-852`) reads `manifest.json` from `os.TempDir()/oak-solver-<key>`, checks that the manifest names the key and that the binary's SHA-256 equals the manifest's digest, and returns the path, which is then executed. It never checks who owns the directory or the files. The key is a hash of inputs any local user can reproduce (the same `oak` binary, the same `cc`, default settings), so a local user can create the directory first and plant a manifest and binary.
- The benign variant follows from the same code: if another user ran `oak prove` first, the directory is theirs with mode 0700, the manifest is unreadable, `os.MkdirTemp(dir, "build-")` fails, and the second user's `oak prove` fails with a permission error.
- The verdict cache is `os.TempDir()/oak-verify-cache/<sha256>.verdict` (`compiler/verdict_cache.go:55-60`), a bare JSON `{version, kind, message, callees}` accepted as `proven` if it parses (`:201-230`). Its key identifies the compiler by executable **size and mtime** (`:73-77`), while the solver cache moved to a content hash. Installations with normalized mtimes (Nix, reproducible archives) reduce that to the size. A verifier fix that does not change the size can reuse stale `proven` verdicts; a planted file is a forged proof for `--verified`.

What would confirm it: on Linux, as user A create `/tmp/oak-solver-<key>` (mode 0755) with a manifest and a marker binary, then run `oak prove` as user B.

### 9. The default cross-check multiplies the cost of enumeration-bound files by about six

Severity **medium**. **CONFIRMED**; reproduces at head.

`spec/oak/protocols.oak` (four theorems of 65,536 cases, two of 2,048, one bit-level), back-to-back at load 170–210:

| Mode | User CPU (s) | Instructions in `oak` (G) |
| --- | ---: | ---: |
| default (`--solver oak --cross go`) | 8.49 (8.89 head) | 81.8 (83.7 head) |
| `--cross none` | 1.45 (1.43 head) | 2.50 (2.52 head) |
| `--solver go` | 9.31 | 101.7 |

The Oak-compiled enumerator handles about 200k cases per second on these bodies; the Go interpreter that re-decides them, about 38k (about 300k instructions per case). The profile of the Go side: `evaluator.Eval` 59% cumulative, `evalMatchExpression` 47%, `findADTTypeForVariant` 15%, `runtime.madvise` 16%, `runtime.usleep` 11%.

### 10. The certificate rung is not on the default path, and where it runs, failing takes 19–48 CPU-seconds per theorem

Severity **medium**. **CONFIRMED**; the give-up at 320,701 conflicts reproduces at head, the `fold` pair and the `--solver self` timings are snapshot only.

- Default `oak prove` runs enumeration and the BDD race only; `certificateRung` runs under `--solver sat` or `--cnf` (`prove_cmd.go:149-153`). `fold(x, y) ^ u64(0) == fold(x, y)` (a 16-trip loop) is `open` by default and `decided` under `--solver sat` ("the obligation folds to a constant, lowered in Oak").
- Time to `open`: default 0.9–2.2 user CPU-seconds; `--solver sat` 22.8, 39.8, 47.5 s at k = 12, 14, 16 of the multiplication family; `--solver self` 18.9 and 40.8 s at k = 12 and 16 (load 25–61).
- An `open` theorem under `--solver sat` peaks at 690–850 MB in the `oak` process, because the Go ladder races three orders to the node budget in-process first. PR #827 lowers that.

### 11. Budget and capacity exhaustion are reported in ways a user cannot act on

Severity **medium**. **CONFIRMED**; reproduces at head.

- The row leads with `parameter x: u32 is not a finite scalar, enum, or record type; stated for Lean`, which reads as a type error; the reason is the trailing parenthesis.
- Under `--solver sat`, `(x * y) + u64(0) == x * y` over `u64` reports `the certificate rung gave no verdict (the solver gave up (s UNKNOWN 7))`. Status 7 means "admission and lowering failures" (`oaksolver.go:338,355`): the clause region is sized at `6144 × terms + 65536` words (`oaksolver.go:1327`) and a 64×64 multiplier needs about 74,000 clauses (the Go clause engine exports 22,111 variables and 73,949 clauses for it). No solver ran.
- `--solver self` says only `the certificate rung gave no verdict`.
- Nothing names the operator that blew up, how far the engine got, or which budget to raise. There is no machine-readable reason.

### 12. Every `oak` invocation spends 68 ms and 1.8 G instructions in package initialization

Severity **low** (medium for editor and watch-mode use). **CONFIRMED**; reproduces at head.

`GODEBUG=inittrace=1 oak --version`: `init github.com/SCKelemen/oak/stdlib @0.83 ms, 68 ms clock, 6872936 bytes, 3890 allocs`; all other inits total under 1 ms. `var Source = baseSource + flattenBytes(…) + …` (`stdlib/source.go:385-403`) runs the regex-based flattening of the standard library at start-up, for every command. `oak --version` retires 1.81 G instructions; the warm prove floor of 0.11 s is 60% this.

### 13. The reported variable order and node count may depend on scheduling

Severity **low**. **SUSPECTED**.

The batch race is across processes and the first verdict within budget wins (`oaksolver.go:1048-1141`), so when two orders both fit, the row's order label and node count are decided by wall-clock arrival. I did not observe a flip. Running `mul_comm_8` a few hundred times under varying load and diffing the rows would confirm or dismiss it. It matters only for gates: pin per-order counts, not the winner's.

## 4. Freeze risks

1. **The decided set is a compatibility surface that nobody has declared.** A user's CI exit status depends on the node budget (2,000,000), the conflict budget (`max(200000, 100 × clauses)`), `--cases` (65,536), the witness inputs and the variable orders. Any engine change in 1.x can turn `decided` into `open`. Decision: state that the decided set is monotone across 1.x for a fragment defined syntactically (bitwise, shifts, linear arithmetic, constant multipliers and divisors, ring identities once work item PP-02 lands), with everything else best-effort; make budgets deterministic step counts so the set does not depend on machine speed.
2. **Row text and counters.** Rows embed engine internals (`at the bit level (4531 BDD nodes; lowered and decided in Oak); the Go lowering and decider agree (4531 nodes)`), and golden files pin parts of them (`golden/quint/two_phase_commit.oak` expects "holds on all 288 reachable states"). Decision: a versioned `--json` output with status and reason code is the stable surface; the human text and all counters are explicitly unstable.
3. **Flag names tied to the bootstrap.** `--solver oak|go|sat|self` and `--cross go|none` name the Go twin. If Go is retired after 1.0 these names are wrong forever. Recommendation: `--engine` (with `auto`) and `--check twin|none` before the freeze, and decide the default of the cross-check (finding 9).
4. **`--cases` means three things**: the enumeration product, the number of step values and the reachable-state cap. Recommendation: separate `--max-states`.
5. **Environment switches that change verdicts are undocumented.** `OAK_VERIFY_BUDGET` decides whether a body is `proven` and so whether a `--verified` build succeeds; `OAK_SAT_SOLVER` changes the rung. Neither appears in `oak help environment` (which lists 13 variables). Recommendation: budgets belong in `oak.mod` or a flag recorded in the build, not in the environment.
6. **Cache location and trust** (finding 8) become part of user and CI setups once people depend on them. Decide before 1.0 that caches live under `OAKCACHE`, are owner-checked, and hold certificates that are re-checked, not verdicts.
7. **Bounded-quantifier cost model.** The language admits `forall (x: u16)` nests whose only implemented semantics in the witness pass is enumeration. Either the prover bounds that work (PP-03) or the spec must state a nesting limit.

## 5. Gaps vs. a 1.0 user's expectations

All of these can be added compatibly after 1.0 unless noted.

- No `--timeout`, progress or per-theorem timing; no way to see which theorem is slow (must precede 1.0 together with finding 4).
- No theorem result cache: every `oak prove` re-decides everything.
- No statistics output (`OAK_SOLVER_STATS`, `OAK_SOLVER_TRACE` are internal switches; SAT counters are not reachable from `oak prove`).
- No word-level reasoning, no ring identities, no nonlinear arithmetic past 10 bits (finding 1 must precede 1.0; the rest is a decision, see question 3).
- No exhaustive rung beyond 65,536 cases although two `u16` parameters (2³² cases) are within reach of compiled enumeration.
- No symbolic or inductive protocol engine; no counterexample trace (a state is named, not a path; digest).
- No unbounded induction, as the digest states; this is `prove-engine`'s and the Lean-replacement reviewers' subject.

## 6. Debt and maintainability

- **Two ladders with different strength.** The theorem decider and the native equality decider share the term language and blaster but not the word-level steps (finding 1). Every later improvement risks landing in one.
- **Twin engines.** Each optimization must land in Go and Oak node for node, and the twins already disagree on lowering size: for the same theorem the Oak lowering built 46,873 nodes where the Go lowering built 29,269 (k=7), and 84 where Go built 1,058 (`low_byte_exists`). Gates must pin both.
- **Benchmarks do not cover what is slow.** `prove/bench_test.go` has four whole-file benchmarks; nothing times an `open` theorem, a quantifier, the CLI floor or the cold start. `benchmarks/solver` measures the SAT solver on pigeonhole and random 3-SAT, not on the bit-vector formulas the prover emits. Recorded results are wall-clock on shared machines, described in the notes themselves as noisy.
- **Text-based analyses in the prover.** `loopHeavy` and `writesGlobals` decide by `strings.Contains` on stringified bodies (`prove/prove.go:553,694`): safe (over-approximate) but O(theorems × functions × text).
- **Witness evaluator allocation.** A fresh map per quantifier iteration (`asm/verify.go:1431`).
- **No cache eviction** for `oak-solver-*` directories.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| PP-01 | Word-level pre-pass in the theorem decider: hash-consed terms, `t == t`, identity folds, the validator's linear normal form and `termEquivalent`, in Go and in `lower.oak` | Finding 1 | The five theorems of finding 1 plus `add8_64`, `addperm6_64`, `loop_sum_4096` are `decided` with 0 BDD nodes and under 0.05 G instructions above the floor; node counts of the existing corpus unchanged; new test `TestTheoremWordLevel` | M | P0 | |
| PP-02 | Polynomial normal form modulo 2^w for `*` (commutative, associative, distributive), with uninterpreted quotients as atoms so `%` is `a − q·b` at word level | Finding 2 | `mul_comm`, `mul_dist`, `mul_assoc`, `sq_diff`, `divmod`, `div_le` at 16, 32 and 64 bits `decided` with 0 nodes; each rewrite rule has a checked statement (Lean today) | M | P0 | PP-01 |
| PP-03 | Deterministic fuel for the witness pass; quantified claims go to the cofactor rung when fuel runs out | Finding 3 | `q3_32`, `q2w_32`, `q3w_32` decided under 1 G instructions above the floor; `spec/oak/quantifiers.oak` under 2 G; a refuting witness is still found for a false quantified claim | S | P0 | |
| PP-04 | Cancellation and time limits: pass the command context to the solver, kill the process group, children exit when the parent dies; `--timeout` with its own exit status | Finding 4 | Test: one SIGTERM, `oak prove` exits within 1 s with status 143 and no solver process remains; same for SIGINT | S | P0 | |
| PP-05 | One deterministic step budget per theorem with a geometric escalation schedule over all rungs (word level, small BDD, CDCL, full BDD), the certificate rung included by default; reason codes for exhaustion | Findings 6, 10, 11; freeze risk 1 | For a fixed input the engine, counters and verdict are identical on any machine; time to `open` for `mul_comm_16` under 5 CPU-seconds in every mode; every `open` row carries one of a closed set of reason codes | M | P0 | PP-01 |
| PP-06 | `oak prove --json` with per-theorem counters; `benchmarks/prover/` suite and a CI gate on counters (appendix D) | Holds "fast" through the freeze; freeze risk 2 | CI fails when any pinned counter grows or any status regresses without a baseline change in the same PR | M | P0 | |
| PP-07 | Cache hardening: caches under `OAKCACHE`, mode 0700, owner checked before read and before exec; verdict key uses the compiler's content hash; store re-checkable certificates, not bare verdicts | Finding 8 | Test with a pre-created foreign-owned directory: `oak` refuses it and builds privately; flipping any byte of a cache entry never yields `proven`/`decided` | M | P0 | |
| PP-08 | Decide and implement the cross-check default | Finding 9; freeze risk 3 | Default `oak prove spec/oak/protocols.oak` under 3 G instructions in `oak`; CI keeps the twin check | S | P0 (decision) | |
| PP-09 | Native validation cost: budgets escalate from small; structural hashing of the two sides before any diagram; share the Oak-side terms across a body's candidates; stop after the first candidate when the obstacle is in the Oak body; validate bodies in parallel with ordered output | Finding 6; gate G3 | SHA-256 probe: fresh native build under 20 G instructions (107 G now); `cnf_emit_binary` and `cnf_emit_mux` validated in under 60 s each; unrestricted solver build under 10 minutes | L | P0 | PP-01 |
| PP-10 | Compiled explicit-state explorer: packed states, fingerprint set with collision check, parallel breadth-first search, `--max-states`, counterexample traces | Finding 5 | Two-phase commit N=7 (296,448 states) under 2 s and 100 MB on one core; N=9 completes under 60 s; state counts equal the interpreter's on N=2..6 | L | P0 | |
| PP-11 | Symbolic invariants: the transition relation as bit-level terms, k-induction (then IC3) with each query certified by LRAT | Finding 5: step obligations are `open` for array data | `agreement` for two-phase commit proved inductive for N=3..8 with three checked certificates each, under 5 s | L | P1 | PP-05 |
| PP-12 | Compiled exhaustive rung up to 2³² cases, parallel, case count as the budget | Gap; cheap, robust fallback | `mul_full_16`, `sq_diff_16`, `divmod_16` decided in under 30 s on one core | M | P1 | |
| PP-13 | Ship a prebuilt solver with the release archive (or build it at `oak install`) | Finding 7 | First `oak prove` after install under 1 s; no C compiler needed to prove | S | P1 | PP-07 |
| PP-14 | Fix the generalization walk (levels, or cache the environment's free variables) | Finding 7 | Solver package type-checks in under 2 s; `GeneralizeWithFacts` under 5% of the profile | S | P1 | type-checker owner |
| PP-15 | Theorem certificate cache keyed on the normalized obligation | Gap | Second `oak prove` on an unchanged file spends under 5% of the first run's solver work; entries are re-checked on read | M | P1 | PP-05, PP-07 |
| PP-16 | Lazy standard-library flattening | Finding 12 | `oak --version` under 0.2 G instructions | S | P1 | |
| PP-17 | Support the external-certificate configuration officially; modernize `sat.oak` only if profiles after PP-01/02 still point at search | Finding 2 shows search is not the limit | `OAK_SAT_SOLVER=cadical` documented and tested in CI on the corpus | S | P2 | |

## 8. Open questions for the maintainer

1. **Is "a theorem decided in 1.0 stays decided in 1.x" part of the promise?** Recommended: yes, for a syntactically defined fragment; text and counters excluded.
2. **Does the Go twin's cross-check stay on by default for users?** Recommended: no; default to the Oak engines with certificates, keep the twin in CI.
3. **How much nonlinear arithmetic does 1.0 promise?** Recommended: ring identities at any width (PP-02) and constant multipliers/divisors; general nonlinear properties best-effort with a clear reason code.
4. **Are certificates from an external solver acceptable in the "native" story?** Recommended: yes. The kernel is native and checks everything; search is untrusted by construction. The measured ceiling is the encoding level, not the solver.
5. **Budget units.** Recommended: deterministic steps define the verdict; wall-clock `--timeout` only aborts, with a distinct exit status, and never produces `open`.
6. **Protocol checking at 1.0: bounded reachability only, or inductive proofs too?** Recommended: compiled explicit-state search (PP-10) in 1.0, k-induction with certificates (PP-11) as soon after as possible, since without it every protocol result is a bounded check.
7. **First-run latency.** Recommended: ship the solver prebuilt (PP-13).

---

## Appendix A. Scaling curves

Default mode (`oak prove file.oak`) unless stated. One theorem per file. Engine picked: exhaustive when the parameter domain product is at most 65,536, otherwise the BDD race; the certificate rung never by default.

### A.1 Addition, by width and operand count (BDD nodes)

| Theorem | 8 | 16 | 32 | 64 |
| --- | ---: | ---: | ---: | ---: |
| `x + y == y + x` | exhaustive | 1,115 | 4,531 | 18,275 |
| `(x + y) + z == x + (y + z)` | 2,239 | 10,339 | 44,395 | 183,931 |
| four operands, reassociated | 6,172 | 29,956 | 131,668 | 551,668 |
| five operands | | | 289,068 | 1,221,900 |
| six operands | | | 534,545 | **open** |
| eight operands | | | 1,369,688 | **open** |
| four operands, permuted | | | 134,764 | 564,044 |
| six operands, permuted | | | 523,615 | **open** |

Nodes grow about 4.1–4.6× per doubling of width (quadratic) and about 2–3× per added operand. Peak RSS of the `oak` process (the Go replay) is about 0.45 KB per node: 262 MB at 551,668 nodes, 551 MB at 1,221,900. User CPU 0.13–1.6 s (load 16–216).

### A.2 Mixed arithmetic-logic, shifts, rotations (BDD nodes)

| Theorem | 16 | 32 | 64 |
| --- | ---: | ---: | ---: |
| `x + y == (x ^ y) + ((x & y) << 1)` | 1,444 | 5,956 | 24,196 |
| `(x \| y) - (x & y) == x ^ y` | 81 | 161 | 321 |
| `x - y == x + ^y + 1` | 1,506 | 6,082 | 24,450 |
| `k < w` implies `(x << k) >> k == x & (max >> k)` | 598 | 2,334 | 9,048 |
| rotate left then right by variable `k` | 1,475 | 5,243 | 18,329 |
| `x * 7 == (x << 3) - x` | exhaustive | 21,013 | 94,885 |

8-bit two-parameter versions are exhaustive (65,536 cases, 0.14–0.19 s).

### A.3 Multiplication

See finding 2 for commutativity. Distributivity `x * (y + 1) == x * y + x` at masked width k: 1,028 (4), 11,161 (6), 111,397 (8), 289,030 (9), 819,793 (10), open from 11.

### A.4 Division and modulo

| Theorem | 8 | 16 | 32 | 64 |
| --- | --- | --- | ---: | ---: |
| `x % 16 == x & 15` | exhaustive | exhaustive | 33 | 65 |
| `x / 8 == x >> 3` | exhaustive | exhaustive | 33 | 65 |
| `x % 7 < 7` | exhaustive | exhaustive | 84,961 | 371,793 |
| `(x / 3) * 3 <= x` | exhaustive | exhaustive | 54,949 | 228,613 |
| `y == 0 \|\| (x / y) * y + x % y == x` | exhaustive | open | open | open |
| `y == 0 \|\| x / y <= x` | exhaustive | open | open | open |

### A.5 Loops and arrays

| Theorem | Result |
| --- | --- |
| `sum_to(x) == x * n`, loop of n additions over `u32` | n=4: 8,328 nodes; n=16: 178,718; n = 64, 256, 1024, 4096: open |
| `fold(x, y) == fold(x, y) + 0`, n iterations of `acc = (acc ^ x) + (acc << 1)` over `u64` | open from n=4 |
| swap two elements of `[4]u32` at masked symbolic indices, sum preserved | 305,860 nodes, control bits first |
| three-element sort network: ordered and sum preserved | 511,681 nodes |

### A.6 Quantifiers

See finding 3.

### A.7 Protocols

See finding 5. Repository examples (heavy load, user CPU): `spec/oak/protocols.oak` 8.5 s (no reachability, enumeration); `machines.oak` 0.17 s (3 states); `golden/quint/ewd426.oak` 0.14 s (40 states); `fairness.oak` 0.13 s (2 and 4 states); `examples/verification_synthesis.oak` 0.17 s (256 states); `verification_quantum.oak` 0.28 s (3 states).

### A.8 Law corpus, default mode (heavy load; user CPU seconds; RSS in MB)

adts 0.75 (130); discharge 0.27 (83); effects 3.01 (623); floats 1.94 (135); generalization 0.76 (48); intrinsics 1.57 (829); lattice 5.23 (708); layout 0.22 (83); machines 0.17 (46); mono 0.86 (261); patterns 0.70 (84); **quantifiers 31.14 (105)**; shapes 0.49 (141); sums 1.70 (526); witnesses 0.95 (89). Total 49.8 s for 232 theorems, all decided. Not run: `extents.oak`, `extents_lean.oak`; `protocols.oak` separately above.

### A.9 Profiles (taken under load 57–125; shares are the usable part)

- **12-bit multiplier in the Go BDD** (`BenchmarkBDDMul12`, 1,063,805 nodes, 345 MB allocated per run, 3.7 M nodes/s against 14 M nodes/s for the 64-bit adder): `opTable.lookup` 18.5%, `uniqueTable.lookup` 18.5%, `bdd.mk` 14.8%, `opTable.place` 12%, `uniqueTable.place` 6.5%. The engine is bound by cache misses in two hash tables.
- **`spec/oak/lattice.oak`** (largest diagram 1,097,495 nodes): `bdd.apply` 37% cumulative, `bdd.mk` 30%, table lookups 20%, the witness evaluator 17%.
- **`spec/oak/protocols.oak`**: see finding 9.
- **Solver cold build**: see finding 7.

## Appendix B. The replaced tools and reference solvers

- **Lean in CI** (`formal.yml`, run 46197251781): job "Lean 4" 42.8 minutes; "Native executable images (fixtures)" 23.1; "LRAT kernel soundness" 7.2. Creation-to-completion of the last 12 successful runs: median 83 minutes (44–154), queueing included; most recent runs were cancelled by newer pushes.
- **Sail** (`formal-sail.yml`): "Sail bridges and oracles" 31.6 minutes, "RV64 bridge" 22.2; median 50 minutes over 12 successes.
- **Stateright pilot** (`model-check.yml`, which runs nothing else): 0.7 minutes. Per the digest, TLC runs inside six Go tests in `ci.yml` and Apalache is never run; I did not time TLC.
- **Lean at run time** (`bitwisecheck`): about 8 s and 2.34 GiB to admit one two-`u32` AND/OR/XOR body (documented). For scale only: the native rung decides a 64-bit AND/OR/XOR identity in 321 nodes and about 0.15 s; the two checks do not establish the same thing.
- **Installed solvers**: `z3` 5.1.0, `kissat` 4.0.4, `cadical` 3.0.1 (no `cvc5`, `bitwuzla`). Results are in finding 2. Z3 on `(x / y) * y + x % y == x` with `y ≠ 0`: timeout at 60 s at 16, 32 and 64 bits; on `x / y <= x`: 0.09–0.35 s.
- **Reading.** On the overlapping class (bit-vector facts), state of the art is word-level preprocessing first and SAT second (Z3 measured above; Lean's `bv_decide` also normalizes before bit-blasting, from general knowledge). Oak has the second half (a certificate-producing CDCL within about 2× of CaDiCaL on these formulas, and two LRAT kernels) and lacks the first. On protocols, explicit-state tools compile the model and store fingerprints; Oak interprets and stores objects.

## Appendix C. Architecture for "fast", in priority order

| # | Change | Expected gain | Risk to the trusted base | Acceptance (measurable) |
| --- | --- | --- | --- | --- |
| 1 | Word-level front end: interned terms, rewriting to normal forms (identities, AC-sorting, linear form mod 2^w, polynomial form) before any bit-level engine | Finding-1 and finding-2 theorems go from `open` to microseconds; fewer and smaller bit-level obligations everywhere; Z3 shows 0.05–0.36 s at 64 bits | Rewrite rules become trusted unless justified. Keep the rule list finite; state each rule once (Lean today, the native kernel at widths 1–64 later); or emit the rule sequence and re-check it with a small checker | PP-01, PP-02 |
| 2 | Deterministic step budgets with geometric escalation and a round-robin portfolio that includes the SAT rung (the Oak shell already rotates BDD orders every 4,096 transitions) | Bounds time-to-fail (now up to 48 CPU-s per theorem, 17 minutes per native body); makes verdicts machine-independent | None | PP-05 |
| 3 | Bounded witness pass and real cancellation | Removes the hang class | None | PP-03, PP-04 |
| 4 | Structural hashing and sweeping for native validation: both sides into one hashed graph, identical cones merge, simulation proposes internal equivalences, small SAT calls prove them; diagrams only for what remains | Candidates that differ by scheduling or register allocation are the same graph after symbolic execution; the common case becomes linear in term size | SAT calls carry LRAT; the hashing itself is a function on terms | PP-09 |
| 5 | Certificates as the unit of trust and of caching: content-addressed store keyed on the normalized obligation, value an LRAT record or an enumeration receipt, re-checked on read (the Oak checker reads the largest corpus certificate, 132 MB, in 0.42 s per the notes) | Warm runs cost parsing plus checking; the twin cross-check becomes optional | Smaller than today: a verdict cache is trusted, a certificate cache is not | PP-07, PP-15 |
| 6 | Compiled enumeration and compiled exploration | Estimates: enumeration 10²–10³× (now about 0.2 M cases/s on the UTF-8 machine theorems and about 1 M on a one-line body, from CPU time); exploration 10²× and 50× less memory | The compiler, which the `--witness` path already relies on | PP-10, PP-12 |
| 7 | k-induction, then IC3, over the bit-level transition relation | Unbounded protocol invariants instead of bounded reachability | Each query is a certified SAT call; the invariant is re-checked by three obligations | PP-11 |
| 8 | Parallelism where work is independent: bodies in native validation, theorems (already done), explorer frontier | Up to core count on builds that are serial today | None; outputs ordered by declaration | PP-09, PP-10 |
| 9 | A stronger CDCL core, or official external certificates | About 2× on search-bound rows; none on multipliers (measured 4× per bit for CaDiCaL and Kissat too) | None with LRAT | PP-17 |
| 10 | Larger or smarter BDDs (garbage collection, reordering, PR #827's compaction) | Memory, and perhaps one or two more bits | None | Not recommended beyond PR #827 |

## Appendix D. Deterministic performance gates and a public benchmark suite

**Counters** (`oak prove --json`, one object per theorem): `status`, `reason`, `rung`, `order`, `bdd_nodes` per order, `bdd_apply_calls`, `cnf_vars`, `cnf_clauses`, `sat_conflicts`, `sat_decisions`, `sat_propagations`, `lrat_steps`, `witness_evaluations`, `enumerated_cases`, `explorer_states`, `explorer_transitions`, `steps_total`. For native builds: per body, candidates lowered, validations run, nodes per validation, verdict.

**Gates**

1. *Exact counters.* `benchmarks/prover/baseline.json` holds the counters for the suite; CI fails on any increase or any status regression unless the baseline changes in the same PR. Node counts are already exact and already compared between the twins, so tolerance is zero. Pin per-order counts (finding 13).
2. *Ceilings.* No theorem in `spec/oak` may exceed N witness evaluations, M nodes, K conflicts (initially today's maxima plus 10%). This would have caught `quantifiers.oak`.
3. *Time to fail.* A "known-open" set (16-bit and wider products until PP-02, then harder ones) must return within a fixed number of steps.
4. *Instructions.* `oak --version` and warm `oak prove trivial.oak`, measured with `perf stat -e instructions:u` on Linux and `/usr/bin/time -l` on macOS, with a 2% tolerance (observed spread 0.05%). Today 1.81 G and 1.94 G; targets after PP-16: 0.2 G and 0.4 G.
5. *Native validation.* Per body: validations ≤ 3, total nodes ≤ budget; for the solver package, the sum over bodies pinned.
6. *Explorer.* Instructions per state and bytes per state on two-phase commit N=5 and N=6 (today 2.1–2.6 M and about 4 KB).

**Suite** (`benchmarks/prover/`, generated by a script, expected status beside each): addition with 2–8 operands at 8/16/32/64 bits; masked multiplication commutativity and distributivity for k = 4…16, full-width at 16/32/64; associativity; difference of squares; division and modulo by constants and by variables; variable shifts and rotations; the mixed identities of A.2; counted loops with 4…4096 trips; the array swap and the sort network; quantifier nests of depth 1–3 over `u8` and `u16`; reflexivity and identity probes of finding 1; two-phase commit N = 2…8 and `ewd426`; the `spec/oak` corpus. The generator and all files used here are in the probe directory named in section 0.

## Outside my scope

- **Type checker**: the quadratic generalization walk (finding 7, `typechecker/hm.go:363-400`) affects every large Oak program's compile time, not only the solver.
- **CLI start-up**: the standard-library initialization (finding 12) is paid by `oak check`, `oak fmt`, the LSP launch and every other command.
- **Native backend**: `oak build --verified` refuses a program that calls `hash.sha256` (nine bodies not proven: two trusted with no Oak fallback, one left to C for hardware dispatch, one trusted call shape, one witnessed loop condition, four resting on those).
- **Signal handling in other commands**: only `oak prove` was tested; any command that ignores the context `clix` cancels has the same first-signal behaviour.
