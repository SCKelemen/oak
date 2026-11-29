# Self-hosting: where it stands and what v1 should require of it

Reviewer: `selfhost-strategy`. Snapshot `6152059b`; re-checks with `$OAK_HEAD` (`40d236d3`). Nothing in my scope
changed between the snapshot and `origin/specification` (`git diff --stat 6152059b origin/specification` over
`prove/solver`, `oaksolver.go`, `prove_cmd.go`, `prove_sat.go`, `asm/selfhost`, `tools/solver-wasi`, the roadmap and
ledger, and the native-solver workflows is empty).

The machine ran at load averages between 16 and 380 during this review. Where a comparison matters I give CPU
seconds, which were stable across re-runs; wall-clock figures are marked.

Probe files, scripts and raw outputs are under
`probes/selfhost-strategy`
(`$WORK` below): `probes/`, `diff/` and `diff2/` (the 90 differential theorems and their per-mode outputs),
`corpus/snap/` (per-file outputs and `summary.tsv`), `wit/`, `kernel4/` (the driver pasted in finding 6), `scale/`,
`oos/`.

## 1. Scope covered

Read: `prove/solver/*.oak` headers and `lrat.oak`, `certify.oak`, the record code in `sat.oak` in full;
`oaksolver.go`, `prove_cmd.go`, `prove_sat.go`; `spec_solver_test.go`, `spec_syntax_test.go`,
`solver_backend_agreement_test.go`, `lrat_bench_test.go`; `asm/selfhost/README.md`; `tools/solver-wasi/*`;
`native-solver.yml`, `native-solver-host.yml`, `release.yml`, the shard script; the solver roadmap and its JSON
ledger; `selfhost-performance`, `selfhost-scheduling`, `architecture-consolidation`, `syntax-walk-performance`,
`production-arm64-wasm`; `docs/architecture/a01-inventory.md`; `125-verification.md` §7 and the first 135 lines of
`126-verification-chain.md`; `benchmarks/solver/README.md`, `benchmarks/native/README.md`; the README table; both
hardening branches; the digest and the finished reports named in my prompt.

Ran: cold and warm `oak prove` in four solver modes; the same with no C compiler on `PATH`; the whole `spec/oak`
corpus (18 files, 268 rows) in four modes; 90 hand-written differential theorems in four modes; a 1.27M-node
diagram in Go and in Oak; the Oak-to-C stage and the C stage of the solver build separately; a compile-time
scaling series; the LRAT kernel through the C lane, `--native` and `--verified`; read-only `gh` queries for CI
durations and workflow history.

Not done: no Go test was run (the root package test binary is too heavy for the shared machine), so the agreement
tests are described from their source and from the last green CI run. I did not review the Lean proofs about the
extracted solver, the SAT search itself, or the native verifier; `prove-engine`, `formal-estate` and `replace-lean`
own those. I could not test `df791979` (#826, C-stage failures as Oak diagnostics), which landed after `$OAK_HEAD`
and may change the message in finding 1.

## 2. What is solid

- **The twins agree on verdicts.** 90 probe files (operator precedence, layout, literals, traps, conditionals,
  loops, calls) through `--solver go`, `--solver oak --cross none`, `--solver self --cross none` and `--solver sat`:
  11 were rejected identically by the front end, 79 were admitted, and no pair of modes gave decided against
  refuted. The only differences were four rows that `--solver sat` decides and the others leave open (finding 9).
  All 90 files gave identical output at head.
- **The corpus holds in every mode.** Over the 18 law files, `--solver self --cross none` prints 268 rows: 267
  decided, 1 open (by design, in `extents_lean.oak`). 119 rows carry an LRAT certificate checked in Oak, 73 fold to
  a constant in the clause engine, 60 are exhaustive, 7 are reachable-state or guard rows, and 8 rest on the
  diagram alone (finding 5).
- **The Oak engine already beats Lean's share of the corpus.** `extents_lean.oak` holds four laws the repository
  leaves to Lean. In self mode two of them (`div_bound_scaled_512`, `scaled_under_bound_512`) are decided by LRAT
  certificates of 2,145 and 3,591 steps, the whole file in 2.7 CPU-s.
- **Oak-compiled code is fast enough at run time** (through the C lane). Details in section 3.2.
- **The solver build is reproducible on one host.** 25 cold builds by 17 reviewers under three different cache
  keys all produced the same binary, `sha256 9492df3b…`.
- **The cache is integrity-checked.** `oakSolverCachedBinary` re-hashes the binary against its manifest on every
  use and publishes atomically (`oaksolver.go:794-852`).
- **The certificate rung fails closed.** In every anomaly I produced (finding 3), no row was promoted on unchecked
  evidence.
- **The roadmap is candid.** It marks 0 of 15 gates complete, and what I found matches that.
- **The hardening branches hold nothing unmerged.** Each is one commit ahead of its merge base, patch-identical
  (`git patch-id --stable`) to the squash merges #798 (`f48c2762`) and #800 (`a542313d`).

## 3. Inventory and measurements

### 3.1 What is written in Oak

| Component | Oak lines | What it does | Go counterpart | What holds them together | Shipped? |
| --- | ---: | --- | --- | --- | --- |
| `bdd.oak` | 1,532 | ROBDD engine and bit blaster | `asm/bdd.go` 420, `asm/blast.go` 1,206 | default `--cross go` replays every verdict node for node at run time; `TestOakSolverAgrees` | yes, default decider |
| `lower.oak` | 3,499 | Oak expressions to bit-level terms, traps, hypotheses | theorem lowering in `asm/verify.go` (12,512 in all) | verdict agreement only (its terms are its own) | yes |
| `syntax.oak` | 2,308 | resolves names, types the subset, builds the syntax table | `asm/syntax.go` 1,164 | `TestOakSyntaxAgrees`: word for word over the corpus | yes |
| `tree.oak` | 2,255 | lexer and parser for the law-file subset | `scanner` 626, `parser` 7,401 | through the syntax-table comparison | yes |
| `protocol.oak` | 1,458 | protocol projection | `compiler/protocols.go` 2,284 | row status on two corpus files | yes |
| `explore.oak` | 2,034 | invariants and liveness over reachable states | `prove/protocols.go` 130, `prove/liveness.go` 601 | row status | yes |
| `lean.oak` | 4,317 | Lean projection | `codegen/lean` 3,982 | byte-for-byte text equality | yes |
| `shell.oak`, `driver.oak`, `witness.oak` | 2,055 | `oak prove` from file to rows; compiled witness | `prove/prove.go` 1,164, `prove/witness.go` 252, `prove_cmd.go` | `TestOakShellAgrees`: status per row | yes |
| `cnf.oak`, `certify.oak` | 661 | Tseitin clauses; the certificate rung | `asm/cnf.go` 475, `prove_sat.go` 306 | exact ordered formula identity at run time; Lean over extracted source | yes |
| `sat.oak`, `sat_entry.oak` | 1,990 | CDCL solver emitting LRAT | none (CaDiCaL through `OAK_SAT_SOLVER`) | untrusted; brute-force and fixture tests | yes |
| `lrat.oak`, `lrat_entry.oak`, `model.oak` | 403 | the checking kernel: RUP, formula binding, model admission | `internal/lrat/lrat.go` 617 | both must accept under `--solver sat`; Lean over extracted source | yes |
| driver `main` | 546 | reads the stream, races the orders | — | a Go string constant, `oaksolver.go:149-694` | yes |
| `main.oak` | 479 | the package's own self-check | — | `TestOakSolverSelfCheck` | no |
| `asm/selfhost/*.oak` | 841 | relocations, text-object linking, minimal ELF64, a Wasm scalar assembler | production assembler and linker in `asm` | seven `TestE2ESelfHosted*` tests compare bytes with the Go tools | no: no non-test Go file references it |
| `spec/oak/*.oak` | 1,519 | the law corpus (not a tool) | Lean statements | — | no |

About 23,000 lines of Oak ship inside the `oak` binary through `//go:embed`. They use `import("host")` in one file
and otherwise call libc directly through `c.extern` (`malloc`, `free`, `read`, `pread`, `open`, `creat`, `write`,
`close`, `getenv`, `posix_spawn`, `waitpid`), with 42 `unsafe` blocks in the `.oak` files (7 of them in the
unshipped self-check) and 12 more in the embedded driver. None of the standard library's containers or strings is
used.

No Oak-written type checker, borrow checker, effect checker, C emitter or optimizer exists. The Wasm emitter under
`wasm/` is Go.

### 3.2 Oak against Go, same work

| Workload | Go | Oak (C lane, `-O1`) | Source |
| --- | --- | --- | --- |
| One theorem, 1,268,708 BDD nodes | 0.60 s wall, 509 MB peak | 0.50 s wall, 97 MB peak (largest process) | mine, best of 3 |
| `quantifiers.oak` (protocol exploration) | 29.8 CPU-s | 2.1 CPU-s | mine, at head |
| `protocols.oak` | 8.6 CPU-s | 1.4 CPU-s | mine, at head |
| Corpus minus `extents` and `witnesses` (16 files) | 46.2 CPU-s | 15.9 CPU-s, certificates included | mine |
| `extents.oak` | 0.68 CPU-s | 23.6 CPU-s | mine (finding 4) |
| `witnesses.oak` | 0.76 CPU-s | 54.5 CPU-s | mine (findings 3, 4) |
| LRAT check, 439,601 additions | 1.0 s | 0.42 s | `STATUS.md:216` |
| SAT, 8 pigeons | CaDiCaL 30.4 ms | 38.9 ms | `benchmarks/solver/README.md` |
| SAT, 9 pigeons | CaDiCaL 338 ms | 792 ms | same |
| Same SAT code through the native ARM64 lane | — | 20–26% slower than the C lane | same |

Building is the weak side:

| Step | Measurement |
| --- | --- |
| Oak to C for the solver (49,223 lines of C) | 19.5 CPU-s, 593 MB |
| `cc -O1` on that C | 6.9 CPU-s |
| Whole cold `oak prove` | 17.7 s wall at load 18; 46.1 s wall at load 157; 20–27 CPU-s |
| Native build, nine functions selected | 62–65 CPU-s (`benchmarks/native/README.md`) |
| Native build, unrestricted | does not finish in 45 minutes; `cnf_emit_binary` and `cnf_emit_mux` take about 17 minutes each to validate (`production-arm64-wasm-2026-11.md:48`) |

### 3.3 How the solver reaches users

`oakSolverBinary` (`oaksolver.go:698-738`) writes the embedded sources into a temporary directory, compiles them
with the Go compiler in the running `oak` process, hands the C to the host C compiler, and keeps the result in
`$TMPDIR/oak-solver-<key>/solver-<sha256>`. The key hashes the `oak` executable, the C compiler driver path's
file, the target, flags, a few environment settings and the sources.

| Run | Wall | Peak memory |
| --- | --- | --- |
| Cold, README's `add_commutes` example, snapshot | 17.74 s | 615 MB |
| Cold, same, `$OAK_HEAD` (new key because the compiler binary differs) | 46.12 s | 601 MB |
| Warm, default (`--solver oak --cross go`) | 0.12 s | 87 MB |
| Warm, `--solver go` | 0.10 s | 40 MB |
| Warm, `--solver self --cross none` | 0.15 s | 90 MB |

## 4. Findings

### 1. The default `oak prove` does not run without a host C compiler
Severity: high. CONFIRMED. Reproduces at head.

Every theorem goes to the Oak solver by default, including ones the exhaustive rung decides in two cases, so the
solver must be built first.

```sh
mkdir -p $WORK/nocc-bin $WORK/nocc-tmp
printf 'b: theorem (a: Bool) { a || !a }\n' > bool.oak
( export TMPDIR=$WORK/nocc-tmp PATH=$WORK/nocc-bin; $OAK prove bool.oak; echo exit=$? )
# oak prove: no C compiler (cc, zig, clang) on PATH; use --emit-c to write C instead, or set OAK_CC
# exit=2
( export TMPDIR=$WORK/nocc-tmp PATH=$WORK/nocc-bin; $OAK prove --solver go bool.oak; echo exit=$? )
# decided   b: all 2 cases
# exit=0
```

The message recommends `--emit-c`, which is a build flag, and does not mention `--solver go`, which works. On the
same machine `oak build --link oak` produces a running darwin/arm64 executable with no C compiler, so the prover
is the one tier-1 feature that needs one. `release.yml` ships only the Go binary and its qualification job never
runs `oak prove`.

### 2. The first `oak prove` after an install, an upgrade or a temp-directory cleanup takes 18–46 seconds
Severity: high. CONFIRMED. Reproduces at head (the head binary rebuilt the solver although the sources are identical).

- The cache lives under `os.TempDir()` (`oaksolver.go:722`), not `$OAKCACHE`. `oak clean --cache` does not remove
  it, `oak env` does not show it, and `OAKCACHE=off` does not disable it. macOS and Linux both clear temporary
  directories on their own schedule.
- The key includes the digest of the `oak` binary, so every upgrade rebuilds. In this review the snapshot and head
  compilers produced the same solver bytes under different keys; old directories are never removed.
- The native verdict cache sits in the same place (`compiler/verdict_cache.go:59`; see `optimizer.md` F6).
- About 70% of the cold cost is the Go compiler turning 23,000 lines of Oak into C (finding 8); the C compiler is
  the rest.

For a release whose point is the proof system, the README's first proof example should not take half a minute and
600 MB the first time.

### 3. A full certificate record is reported as "refused by the checker", after 52 CPU-seconds
Severity: medium. CONFIRMED. Reproduces at head (same row text, 52.8 CPU-s).

```sh
cat > pop64.oak <<'EOF'
swar_popcount64: (x: u64): u64 {
  a: u64 = x - ((x >> u64(1)) & u64(0x5555555555555555))
  b: u64 = (a & u64(0x3333333333333333)) + ((a >> u64(2)) & u64(0x3333333333333333))
  c: u64 = (b + (b >> u64(4))) & u64(0x0F0F0F0F0F0F0F0F)
  (c * u64(0x0101010101010101)) >> u64(56)
}

swar_popcount64_is_cnt: theorem (x: u64) { swar_popcount64(x) == arm64.cnt64(x) }

main: (): i32 = 0
EOF
$OAK prove --solver self --cross none pop64.oak
# decided   swar_popcount64_is_cnt: at the bit level (138036 BDD nodes); the certificate was refused by the checker
#   52.2 CPU-s, 441 MB
$OAK prove --solver self --cross none --conflicts 3000000 pop64.oak
# decided   swar_popcount64_is_cnt: at the bit level (138036 BDD nodes); an LRAT certificate of 1652060 steps, lowered to clauses in Oak and checked in Oak
#   52.2 CPU-s, 705 MB
$OAK prove --solver go pop64.oak
# decided   swar_popcount64_is_cnt: at the bit level (138036 BDD nodes)      0.16 CPU-s
```

The theorem is `spec/oak/witnesses.oak:29`, part of the agreement corpus. With a larger budget the same search
yields an accepted certificate, so the proof is valid and the checker never refused anything. The record is sized
at 64 words per budgeted conflict (`sat.oak:1135-1142`); when it fills, `sat_record_word` switches recording off
and the search carries on (`sat.oak:1406-1415`); `sat_record_finish` then returns 0 and `certify.oak:203` maps
that to `CERT_REFUSED`. Six other sites set the same code: a non-accepting checker status, two `malloc` failures
and three capacity checks (`certify.oak:212, 243-249`). I did not instrument the binary, so the overflow as the
cause is inferred from the code and the second run; printing the cause would confirm it.

Why it matters: a user reads "refused by the checker" as a kernel rejecting a proof. 52 of the 94 CPU-seconds the
self-hosted corpus run costs go into this one search, whose result is thrown away. `TestOakShellAgrees` compares
statuses only (`spec_solver_test.go:135-140`), so the corpus has carried this row unnoticed.

### 4. In self mode the certificate rung makes two corpus files 35 and 70 times dearer than the Go ladder
Severity: medium. CONFIRMED. Reproduces at head (`extents.oak`: 0.78 against 29.2 CPU-s).

`extents.oak`: 0.68 CPU-s with `--solver go`, 23.6 with `--solver self --cross none`. `witnesses.oak`: 0.76
against 54.5. The shell runs the SAT search on every bit-level row after the diagram has already decided it, one
theorem at a time on one core, with no time limit short of the conflict budget.

On the other 16 files together the Oak shell uses a third of the Go ladder's CPU (15.9 against 46.2 CPU-s). Almost
all of that comes from the two protocol-exploration files; on eleven small files the Go ladder is the cheaper one,
by up to about two times. The default mode pays for both twins, and its Go replay of enumerated rows is serial:
`quantifiers.oak` costs 30.8 CPU-s by default against 2.1 in self mode (32 s against 2 s wall when the machine
was at load 20).

### 5. `decided` does not say what it rests on, and some rows rest on one uncertified implementation
Severity: high (the meaning of `decided` and of exit status 0 is about to be frozen). CONFIRMED. Reproduces at head.

- Default mode, `spec/oak/intrinsics.oak`:
  `decided   div_same_operands: at the bit level (128 BDD nodes, parameters in blocks; lowered and decided in Oak); the Go decider does not take it`.
  `--solver go` leaves the same theorem open. The row stands on `lower.oak` and `bdd.oak` alone, with `--cross go`
  in force and exit status 0 (`prove_cmd.go:205-219`: "else the verdict stands alone").
- Self mode: 8 of 268 corpus rows are decided on the diagram alone (7 "gave no verdict", 1 "refused"). Five of
  them are the quantified laws of `quantifiers.oak`, which the clause engine does not take.
- Diagram verdicts carry no certificate in any mode.
- The summary line and the exit status are the same for all of these, and there is no machine-readable output.
  `prove_cmd.go:182-186` itself decides what to cross-check by searching the row text for "the Oak solver",
  "decided in Oak" and "enumerated in Oak".

Gate S07 of the project's own roadmap says only checked evidence may settle a row. None of these rows is wrong as
far as I can tell; the problem is that a reader cannot tell a certified row from an uncertified one.

### 6. Oak's verified native profile cannot compile Oak's own proof kernel
Severity: medium. CONFIRMED. Reproduces at head.

`kernel/main.oak`, beside an unmodified copy of `prove/solver/lrat.oak` and an `oak.mod`:

```oak
package main

// A minimal driver over the LRAT kernel: the formula (x) and (!x), and the
// one-step certificate deriving the empty clause from clauses 1 and 2.
main: (): i32 {
  words: [32]u32
  words[u32(0)] = LRAT_MAGIC
  words[u32(1)] = u32(1)   // variables
  words[u32(2)] = u32(2)   // clauses
  words[u32(3)] = u32(4)   // literal words: {1, lit} {1, lit}
  words[u32(4)] = u32(6)   // step words: {0, id, n, m, h1, h2}
  words[u32(5)] = u32(3)   // max id
  words[u32(6)] = u32(2)   // store words
  words[u32(7)] = u32(0)
  words[u32(8)] = u32(1)
  words[u32(9)] = u32(1)   // x
  words[u32(10)] = u32(1)
  words[u32(11)] = u32(0)  // !x
  words[u32(12)] = u32(0)  // addition
  words[u32(13)] = u32(3)  // id 3
  words[u32(14)] = u32(0)  // empty clause
  words[u32(15)] = u32(2)  // two hints
  words[u32(16)] = u32(1)
  words[u32(17)] = u32(2)
  starts: [4]u32
  lengths: [4]u32
  alive: [4]u8
  store: [4]u32
  assign: [4]u8
  trail: [4]u32
  out: [3]u32
  w: []u32 = view(&words)
  status: u32 = lrat_check(subslice(w, u32(0), u32(18)), span(&starts), span(&lengths), span(&alive), span(&store), span(&assign), span(&trail), span(&out))
  status == LRAT_ACCEPTED && out[u32(1)] == u32(1) ? i32(42) | i32(1)
}
```

```sh
mkdir kernel && cp $REPO/prove/solver/lrat.oak kernel/      # then add main.oak above
printf 'module oak.kernel\noak 0.1.0\n' > kernel/oak.mod
$OAK build -o kernel-c ./kernel && ./kernel-c; echo $?          # 42: the certificate is accepted
$OAK build --verified -o kernel-v ./kernel
# oak build: verified profile: 3 bodies are not proven (docs/spec/94-assembler.md §9):
#   left to the C backend: the span parameters and locals exhaust the callee-saved registers (2): lrat_check, lrat_rup
#   proven, resting on a callee that is not proven (1): main (via lrat_check)
```

`lrat_check` takes eight span or view parameters and `lrat_rup` thirteen parameters, seven of them spans or
views; the native backend declines both before verification starts. In this build only `lrat_fits` and
`lrat_undo` were proven. The machine code of the kernel is therefore whatever the host C compiler emits at `-O1`,
and gate S11 is blocked on a register-pressure limit in `nativegen`, not on proof depth.

### 7. Two front ends sit on the self-hosted proof path, and three places say there is no Go on it
Severity: medium. CONFIRMED (read). Unchanged at head.

`selfProve` type-checks the file with the Go front end (`prove_cmd.go:391-392`), then gives the same bytes to the
Oak solver, which lexes, parses and types them again with `tree.oak` and `syntax.oak` (4,563 lines). What keeps
the two parsers together is `TestOakSyntaxAgrees` over the 17 corpus files. There is no differential fuzzing, and
PR #822 fuzzes only the Go side. My 90 probes found no divergence, so this is a gap in assurance, not a known bug.

The roadmap's S10 says "never label Go frontend validation as fully self-hosted source admission". Against that:
`125-verification.md:1417-1418` ("with no Go anywhere on the path"), `prove/solver/certify.oak:5`, and `STATUS.md:216`
("From the law file to the checked certificate nothing is Go"). The Go compiler also compiled every line of the
solver.

As long as the compiler is Go, a second parser removes nothing from the trusted base. A proof is about the program
the compiler builds only if the prover reads the tree the compiler read.

### 8. The Go compiler's Oak-to-C time grows faster than the program
Severity: medium. CONFIRMED. Reproduces at head (chain series: 0.81, 5.88 and 24.14 CPU-s).

Generated programs of identical small functions (`$WORK/scale/gen.py`), `oak build --emit-c`, CPU seconds:

| Lines | Functions | Chain of calls | Flat calls |
| ---: | ---: | ---: | ---: |
| 10,992 | 1,000 | 0.89 | 0.93 |
| 43,992 | 4,000 | 6.09 | 6.04 |
| 87,992 | 8,000 | 22.37 | 21.93 |

Doubling from 4,000 to 8,000 functions multiplies the time by 3.6. The real solver, at 23,000 lines, takes 13–19
CPU-seconds. This is most of finding 2, and it bounds how much of the toolchain can move to Oak while the Go
compiler is the seed. The `performance` reviewer owns the cause; I did not profile it.

### 9. The Oak lowering is weaker than the Go lowering on division by a variable
Severity: low. CONFIRMED (behavior), cause SUSPECTED. Reproduces at head.

```oak
s_udiv_var: theorem (x: u32, y: u32) { y == u32(0) || x / y <= x }
```

`--solver sat` (Go lowering, Oak clauses, Oak SAT): `decided … an LRAT certificate of 5262 steps`.
`--solver self --cross none` (Oak lowering, same clause engine and solver): `open … the certificate rung gave no
verdict`. The same holds for `x % y < y`, `u32(100) / x <= u32(100)` and its `&&` form. All four statements are
true. I suspect `lower.oak` keeps the quotient uninterpreted where the Go lowering constrains it; comparing the two
problem tables would confirm it. It shows that the twins drift in strength even while they agree in verdict.

A second, cosmetic drift: for `s_srem: theorem (x: i32) { x % i32(2) == i32(0) || x % i32(2) == i32(1) }` the Go
ladder prints `counterexample x=4294967295` and the Oak shell prints `counterexample x=-1`. The Oak shell is the
one that prints a value of the parameter's type. No test compares counterexample text.

### 10. The solver cache key does not identify the C compiler on macOS
Severity: low. CONFIRMED. Unchanged at head.

`oaksolver.go:712` hashes `drv.Path`. On macOS that is `/usr/bin/cc`, a 118,880-byte `xcrun` stub with 78 hard
links and the same digest as `/usr/bin/clang`; the compiler is the 290 MB
`/Library/Developer/CommandLineTools/usr/bin/clang`. Updating the toolchain leaves the key unchanged. S13 lists
"nonhermetic subtools" as open; on a tier-1 host that includes the compiler itself.

### 11. The full native solver workflow has never produced a result
Severity: medium. CONFIRMED (CI state at about 2026-11-28 23:45 UTC).

`gh run list --workflow native-solver.yml` shows three runs, all `queued`, none completed. The workflow budgets 32
shards of up to 340 minutes plus a 195-minute agreement job on each of two hosts. On `specification` the last
completed `arm64-hosts.yml` run (`46186466711`, `3b205d17`) failed in the darwin job after 122.7 minutes. Gate S12 has no
evidence yet, and the known open decision (e) has no measurement newer than the 45-minute timeouts.

### 12. The ledger and the branch list are a month behind
Severity: low. CONFIRMED. Unchanged at head.

- `selfhost-solver-v1-requirements.json` still gives wave two as `"state": "integrated_locally"`; it merged as #800
  on 2026-10-27. `reviewed_commit` is `23709cd8`.
- `codex/selfhost-v1-hardening-wave1` and `-wave2` are fully merged and can be deleted.
- A02 (#793, trusted LRAT binding) and A05 (#792, architecture evidence ledger) are open and 100 commits behind.
- Two numbering schemes overlap: the consolidation note's stages A1–A7 and the work items A01–A05 on the branches
  (A3 is the LRAT kernel boundary in one, A03 is the native target interface in the other).

## 5. Status against the gates

### Solver roadmap S01–S15

The ledger marks none complete. My reading agrees; the evidence column is what I checked.

| Gate | Ledger | My reading | Evidence |
| --- | --- | --- | --- |
| S01 Supported semantics and contract | in progress | not started beyond the document | no versioned profile or conformance list exists; `int` parameters, a comparison of two conditionals, and a binding pattern over a scalar are all "outside the subset" with different messages per mode |
| S02 Checked serialized input | in progress | partial | admission tests exist and passed in CI run `46186466667`; the Go-to-Oak stream has no magic or version word (`oaksolver.go:854-900`) |
| S03 Allocation failures | in progress | partial | tests exist; in the shell an allocation failure in the rung prints "refused by the checker" (finding 3) |
| S04 Source to term | open | not started | twin drift on division (finding 9); width inference is syntactic in both lowerings |
| S05 CNF state invariants | in progress | partial | Lean modules over extracted source exist (`CNFEmissionExtracted`, 534 lines); not reviewed |
| S06 Term to CNF | open | partial | local gate and fold proofs; no whole traversal |
| S07 Verdict authority | in progress | partial | finding 5 |
| S08 Counterexample reconstruction | open | partial | on my seven refuted probes every mode named the same input; the Go ladder prints a signed parameter as an unsigned number (finding 9) |
| S09 Runtime failures | open | partial | finding 3 is one cell of the missing failure matrix |
| S10 Admission boundary | open | not started; needs a decision | finding 7 |
| S11 Checker executable refinement | open | blocked | finding 6 |
| S12 Target qualification | open | partial | WASI runs SAT and LRAT only; nine native functions on push; unrestricted native never completed (finding 11) |
| S13 Reproducible bootstrap | in progress | partial | identical bytes across 25 builds; findings 2 and 10 |
| S14 Performance | open | partial | standalone SAT benchmarks exist; no whole-prover budget; section 3.2 gives a first set |
| S15 Acceptance | open | not started | — |

### Consolidation stages A3–A7

| Stage | Status | Evidence |
| --- | --- | --- |
| A3 Trusted LRAT checker against prover and producer | partial | import guard merged (#748, `internal/lrat/dependency_boundary_test.go`); kernel word boundary (#638); the isolation of the binding and the assumption inventory are in open PR #793 |
| A4 Type identity and authority | partial | #796 and #801 merged; the rest belongs to the type-system review |
| A5 Native generation and code shape | partial | A03 target interface (#795), explicit object target (#786), shared dominators (A01.6, November) |
| A6 Compiler bootstrap replacement | not started | no Oak compiler component exists outside the prover's law-file front end; no stage comparison is possible yet |
| A7 Cross-target proof composition | not started as a whole | narrow checked bundles exist for bitwise programs |

## 6. The double implementation: what it costs and when a copy can go

**In code.** About 23,000 lines of Oak mirror about 14,000 lines of Go (`asm/bdd.go`, `blast.go`, `cnf.go`,
`syntax.go`, `internal/lrat`, `prove/*.go`, `prove_sat.go`, `codegen/lean`, `compiler/protocols.go`), not counting
the scanner, parser and the lowering inside `asm/verify.go`.

**In CI.** In the last green `ci.yml` run on `specification` (`46186466667`), the three root-package solver shards
took 40.6 of 311 job-minutes (13%): `root-solver` 20.6, `root-cnf-a-g` 11.5, `root-cnf-h-z` 8.5. `formal.yml` adds
10.3 minutes (LRAT kernel soundness, SAT model soundness) besides the 42-minute Lean job, `wasm.yml` 2.6. The
nightly native solver is budgeted at up to about 370 job-hours and has not completed. Every job that touches the
solver pays the cold build of finding 2.

**At run time.** The default mode runs both twins for every user: 62.6 CPU-s over the corpus against 47.7 for Go
alone and 15.9 for Oak alone on the 16 files without heavy certificates.

**When a Go copy can be deleted.**

| Go code | Can go when | Note |
| --- | --- | --- |
| `prove/prove.go` rungs, `liveness.go`, `protocols.go`, `witness.go` | the Oak shell ships prebuilt (SH-01), takes package directories, and covers `--synthesize` | today `--solver self` takes one file, and synthesis is Go only |
| `codegen/lean` or `lean.oak` | now: keep one | Lean is to be replaced; `formal.yml` uses the Go one, so `lean.oak` (19% of the solver) is the redundant copy |
| scanner, parser, `asm/syntax.go` against `tree.oak`, `syntax.oak`, `protocol.oak` | never while the compiler is Go | the Oak copies are the ones to take off the shipped path (SH-06) |
| `asm/bdd.go`, `blast.go`, `cnf.go`, the lowering in `verify.go` | when the native verifier is no longer Go | they are the production translation validator's engine, not only the prover's twin |
| `internal/lrat` | keep | 617 lines; a second, independently written kernel is cheap insurance |

## 7. Trust chain for a `decided` row under `--solver self --cross none`

1. The Go front end admits the file (about 45,000 lines: scanner, parser, type checker, borrow checker, discipline).
2. `tree.oak` and `syntax.oak` read the same bytes again and must reach the same meaning. Tested on 17 files.
3. `lower.oak` turns Oak expressions into terms with trap and hypothesis roots. Trusted; no proof (S04).
4. The blaster in `bdd.oak` and `cnf.oak` turn terms into clauses. Local Lean proofs over extracted source; no
   whole-path proof (S05, S06).
5. `sat.oak` searches. Untrusted.
6. `lrat.oak` checks the record against the retained formula. Lean soundness for the RUP relation and for
   extracted pieces; the executable is not connected (S11).
7. `shell.oak` decides which evidence promotes the row (S07).
8. The Go compiler translated items 2–7 to C. Trusted; covered only by lane agreement on small inputs.
9. The host C compiler at `-O1`, and libc. Trusted.
10. Lean and the Go extractor, offline, for the proofs in 4 and 6.

A diagram-only row replaces 5–6 with `bdd.oak` alone. A default-mode row adds the Go replay where the Go lowering
takes the theorem.

What would shrink it, cheapest first:

- **Certificates for every settled row**, so `bdd.oak` leaves the base. Either certificate-producing diagrams or a
  time-boxed SAT rung that actually finishes (SH-03, SH-11).
- **Exportable certificates** (DIMACS plus text LRAT) so an independent verified checker can re-check Oak's
  results in CI. This is an anchor that needs neither Lean nor Go (SH-10).
- **One front end on the path** (SH-06), removing item 2.
- **Lane comparison as a gate**: the solver built by clang, by `zig cc`, for WASI, and with the admitted native
  functions must print identical rows and certificates over the whole corpus (SH-08). This is diverse compilation
  applied to items 8 and 9; today it covers one small source file and five SAT formulas.
- **The kernel alone under `--verified`** (SH-09), removing item 9 for item 6.
- **Whole-path proofs** for 3 and 4 (S04–S06), the long pole.

## 8. The strategic question

### What the reviews so far imply

A native proof system proves things about what it can read. Oak's prover reads Oak source through one lowering.
It cannot read the Go walkers where the confirmed holes are, and the Lean files model those walkers' decisions
without being derived from them. So "replace Lean with native proofs" and "proofs about the implementation" both
come down to one question per component: is its load-bearing decision made by Oak source, or checked by Oak
source?

The repository already contains both patterns and the evidence for which works. Oak source extracted to Lean
(`LRATCheckerExtracted`, `SATModelExtracted`, `CNFEmissionExtracted`) gives proofs about the code that runs. Go
transliterated by hand into 24 `*Refinement` modules gave proofs about a model, and the holes sat between the model
and the walker.

### Classes of component

| Class | Members | What v1 needs |
| --- | --- | --- |
| **Kernel**: its "yes" is the proof | LRAT RUP checker, model admission, formula binding; later a reachable-set certificate checker for protocols and a proof-term kernel for induction | Oak source, small, two independent implementations, exportable input format |
| **Encoders**: they define what is being proved | `lower.oak`, `syntax.oak`'s typing, the blaster, `cnf.oak` | Oak source; one of them must be named the executable definition of Oak's semantics, with every other realization held to it |
| **Assumption makers**: the compiler relies on their "yes" | bounds-check elision, match exhaustiveness, strict-profile loop and recursion recognizers, effect checking, borrow checking, type checking | either emit an obligation the prover discharges, or emit a certificate a small Oak checker validates, or be Oak source |
| **Producers**: wrong output is caught downstream | SAT search, diagram search, optimizer, native code generation, register allocation, C emission | may stay Go; need a checker or a differential gate behind them |
| **Tooling** | CLI, modules, LSP, test runner, formatter | may stay Go indefinitely |

Three of the assumption makers reduce to obligations the existing prover already knows how to decide, with no new
trusted code:

- **Bounds-check elision.** Each elided check is "index < length under the path's hypotheses", a comparison of
  fixed-width values. The signed-index and global-index holes become refuted or open obligations, and the check
  stays in.
- **Match exhaustiveness.** "Some arm's pattern holds" is a bit-level statement over the tag and payload leaves.
  The prover already takes sum-type parameters with a tag hypothesis and already generates pairwise-exclusivity
  obligations for protocol guards.
- **Strict-profile loops.** A counted loop's bound and step are a theorem per loop; recursion is a topological
  order of the call graph, checked in one pass.

Effects need a small checker: for each call edge, the callee's effects are within the caller's. Borrow checking
does not reduce this way, because validating a provenance assignment means re-deriving it. It is also the smallest
front-end checker (4,233 lines of Go) with the most serious holes, which makes it the first candidate to be written
in Oak.

### Three options

**(a) Go compiler plus an Oak-native verification stack, as the roadmap has it.** Finish S01–S15.
- Cost: the S gates, of which S04–S06 are the long pole (L to XL), and they are Lean proofs today.
- Risk: low for the schedule, high for the claim. The prover's results would be well founded while the checkers
  that admit the program stay outside every proof.
- Honest claim: "Oak theorems are decided by an engine written in Oak and checked by a kernel written in Oak. The
  compiler and every checker that admits your program are Go and trusted."

**(b) Self-host the compiler before 1.0.**
- Cost: about 95,000 lines of Go for a C-lane compiler (front end 45,000, `semir` and lowering 4,300, C emitter
  12,700, driver 26,500, modules, layout, interpreter), about 210,000 with the native lane. The solver's 23,000
  lines took eleven weeks. Every change would be made twice for the duration. The seed's compile time is already
  superlinear (finding 8), and the native lane cannot build even the solver.
- Risk: highest. It stresses the language exactly while it is being frozen, and porting proves nothing by itself:
  proofs about a 100,000-line Oak compiler need the inductive prover that does not exist yet.
- Honest claim: "self-hosted", and nothing more about correctness than today.

**(c) Staged: a trusted core in Oak now, the Go compiler held to it by obligations and gates, the front end after 1.0.** Recommended.
- Before 1.0: the kernel and encoders complete with every settled row certified; compiler-derived obligations for
  bounds, exhaustiveness and loop bounds; one front end on the proof path; lane-differential gates; the solver
  shipped prebuilt.
- 1.x: Oak-written effect, discipline and borrow checkers, first as second opinions and then as the authority;
  instruction-set semantics and the model checker's certificates in Oak; the induction kernel.
- 2.0: parser, type checker and C emitter in Oak; the Go seed retired by stage comparison (A6).
- Cost before 1.0: the P0 rows in section 12, about one L and several M.
- Risk: the derived obligations make the prover's speed part of every build, so finding 4 has to be fixed first.
  Borrow checking stays Go and trusted at 1.0 unless SH-17 lands; an interim dynamic monitor (SH-18) covers it.
- Honest claim at 1.0: "Every `decided` row is backed by a certificate that a kernel written in Oak checked, and
  that an independent checker can re-check. Every bounds check the compiler removed and every match it accepted as
  exhaustive is a discharged obligation. Every lane is held to one executable semantics by test. Parsing, typing
  and borrow checking are Go and are the declared trusted boundary."

### Order in which things must become Oak source

1. Kernel: done for SAT certificates. Add the certificate formats still missing (diagram verdicts, reachable sets).
2. The lowering as the single executable semantics, taking the target's data model as a parameter so that a proof
   and a build cannot disagree about the width of `int`.
3. Obligation generation for bounds, exhaustiveness and loops (Go emits, Oak decides).
4. Effect and discipline checkers (hundreds of lines each).
5. Borrow checker.
6. Instruction-set semantics, replacing the Go `step` functions and Sail.
7. Induction kernel, replacing Lean.
8. Type checker, parser, C emitter.

### Interim cover for the Go parts

- Per-compilation obligations (item 3 above).
- Per-body translation validation, which exists; it must name the body it validated (the pre-inlining source, by
  hash), so that a `proven` verdict cannot refer to a rewritten body.
- A lane gate: interpreter, C, native, Wasm and the Oak enumerator agree on the corpus and on generated programs.
  PR #830 is the start.
- A dynamic exclusivity monitor in the interpreter or an instrumented C build, run over the corpus and under fuzz,
  as the check on the borrow checker until an Oak one exists.
- Where an Oak twin exists, run it beside the Go one in CI and treat any difference as a bug.

## 9. Freeze risks

| Surface | Problem | Decision | Recommendation |
| --- | --- | --- | --- |
| `oak prove --solver oak\|go\|sat\|self`, `--cross go\|none` | names the transitional implementations; meaningless once a Go copy is deleted | freeze or mark unstable | stable flags name the evidence wanted (`--require certificate`, `--cross-check`); keep `--solver` and `--cross` as documented-unstable developer flags |
| The row text | prose with engine names and node counts; the tool itself branches on substrings of it | is the text an interface | add `--json` with status, evidence class, engine, steps; declare the prose unstable |
| Exit status | `open` and `refuted` both exit 1 | split or keep | split before the freeze: a refuted theorem is a bug, an open one is a budget |
| The meaning of `decided` | covers certified, constant-folded, exhaustive and diagram-only rows alike | what `decided` promises | `decided` requires checked evidence in the release profile; diagram-only is reported as such |
| Solver cache | in `$TMPDIR`, outside `$OAKCACHE` and `oak clean` | where it lives | under `$OAKCACHE`; `oak clean --cache` removes it |
| 19 `OAK_SOLVER_*`, `OAK_PROVE_*`, `OAK_SAT_SOLVER`, `OAK_RECORD_FILE` variables | read by the prover, absent from `oak help environment` | public or internal | all internal except `OAK_SAT_SOLVER`; say so in the help text |
| Go-to-Oak stream and LRAT word frames | no version word | needed once the solver ships as a separate file | magic and version in the stream header; the `oak` binary pins the solver's digest |
| The C compiler as a prerequisite of `oak prove` | undocumented | state it or remove it | remove it for tier-1 by shipping the solver |

## 10. Gaps against a 1.0 user's expectations

| Gap | Compatible to add after 1.0? |
| --- | --- |
| `oak prove` works on first run without a C toolchain and without a 20-second pause | technically yes, but it is the first experience of the feature v1 is about; do it before |
| Machine-readable results | yes, but scripts will parse the prose meanwhile; do it before |
| `--solver self` on a package directory (today: "takes one law file") | yes |
| Exporting certificates in standard formats from self mode | yes |
| Parallel deciding in the Oak shell | yes |
| The whole prover on WASI (today SAT and LRAT only) | yes |
| A self-hosted assembler and linker in production (`asm/selfhost` is test-only, and the README says so) | yes |
| A self-hosted compiler | yes; the README already calls it work in progress, and 1.0 should say plainly that it is not included |

## 11. Debt and maintainability

- The shipped driver is 546 lines of Oak inside a Go raw string, out of reach of `oak fmt`, `oak vet`, the language
  server and the package's own self-check, which has a different `main.oak`.
- `c_open`, `c_creat`, `c_read` and `c_write` are declared as returning `c.UInt64`; the emitted C carries
  `extern uint64_t open(const char*, int)`. It works because the result is truncated at once, and it is why the
  WASI build needs `-Dread=oak_solver_read`. Issue #48 (no unsigned-to-signed conversion) is the likely reason.
- `CERT_REFUSED` is set at seven sites with different causes (finding 3).
- `prove_cmd.go:182-186` branches on English substrings of row details.
- The agreement corpus is 17 files, and its shell test compares statuses only.
- 40.6 CI job-minutes per push go to the root-package solver shards.
- Cache directories accumulate in the temporary directory without eviction.
- The two merged hardening branches and two month-old open PRs (#792, #793) remain.

## 12. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| SH-01 | Ship the solver prebuilt in tier-1 archives; cache under `$OAKCACHE` | Findings 1, 2 | With no `cc`, `zig` or `clang` on `PATH` and an empty cache, `oak prove` on the README example exits 0 in under 1 s on both tier-1 hosts; `release.yml`'s qualify job runs that and `oak prove --solver self --cross none spec/oak/layout.oak`; `oak clean --cache` removes the solver; a solver whose digest differs from the one embedded in `oak` is refused | M | P0 | — |
| SH-02 | Until SH-01: fall back or say how | Finding 1 | Without a C compiler the default `oak prove` either runs the Go ladder with a one-line notice or fails naming `--solver go`; `TestProveWithoutCCompiler` | S | P0 | — |
| SH-03 | Record overflow: stop, name the cause, size the record | Finding 3 | "refused by the checker" is printed only when `lrat_check` ran and returned non-zero; on a full record the search stops within 1 s and the row names the capacity; `TestOakShellAgrees` fails on any corpus row containing "refused" | S | P0 | — |
| SH-04 | Evidence class per row, `--json`, `--require certificate` | Finding 5 | `oak prove --json` gives name, status, evidence (`exhaustive`, `certificate`, `constant`, `diagram`, `reachable`) and engine per row; `--require certificate` exits non-zero when a decided row is `diagram`; `prove_cmd.go` no longer calls `strings.Contains` on `Detail` | M | P0 | — |
| SH-05 | Freeze the prove flags without implementation names | Section 9 | `oak help prove` separates stable flags from developer flags; `115-tooling.md` matches; `oak help environment` lists the prover's variables as internal | S | P0 | SH-04 |
| SH-06 | One front end on the proof path (gate S10) | Finding 7 | Either the Go front end hands the engine a versioned syntax table bound to the source digest and the Oak parser leaves the shipped binary, or both stay behind a differential fuzz gate with zero word differences over at least a million generated law files nightly; the three "no Go on the path" sentences are replaced by S10's wording | M | P0 for the decision and the wording, P1 for the fuzz gate | — |
| SH-07 | Compiler-derived obligations for bounds elision, exhaustiveness and strict-profile loops | Section 8 | Each elided bounds check, each `match` and each strict loop yields an obligation decided with a certificate; an undischarged one keeps the check or fails the build; the reproductions in `type-system.md` F1, `effects-discipline-memory.md` F1 and F10–F12, and `adt-patterns-records.md` F3 come out refuted or open; standard-library build time rises by no more than 10% | L | P0 | SH-03, SH-11 |
| SH-08 | Lane gate for the solver over the whole corpus | Section 7 | One CI job builds the solver with clang, `zig cc`, for WASI and with the nine native functions; all four print byte-identical rows and certificates over `spec/oak/*.oak` | M | P0 | — |
| SH-09 | The kernel under `--verified` | Finding 6 | `oak build --verified` succeeds on `lrat.oak`, `model.oak` and the binding gate with no body left to C; a test in `arm64-hosts.yml` holds it | M to L | P1 | native spill support for span parameters |
| SH-10 | Certificate export and independent re-check | Section 7 | `oak prove --certificates dir` writes DIMACS and text LRAT per certified row; CI re-checks all corpus certificates with an external verified checker | S to M | P1 | SH-03 |
| SH-11 | Time-boxed, parallel certificate rung | Finding 4 | Self-mode CPU per corpus file is at most twice `--solver go`'s; `extents.oak` and `witnesses.oak` each finish in 5 s wall on a 16-core M-series | M | P1 (P0 if SH-07 is taken) | SH-03 |
| SH-12 | Linear compile time in the Go seed | Finding 8 | Oak to C for `prove/solver` in 3 CPU-s; a benchmark shows at most 2.3 times the time for twice the functions between 4,000 and 8,000 | M | P1 | — |
| SH-13 | Keep one Lean projection | Section 6 | `lean.oak` deleted, or frozen with a note that it gets no new features | S | P1 | maintainer decision |
| SH-14 | Unrestricted native solver completes | Finding 11 | `native-solver.yml` finishes green on both hosts within 6 hours; a candidate that exceeds 60 s of validation is dropped with a logged reason | L | P1 | — |
| SH-15 | Driver on disk; honest FFI prototypes | Section 11 | The driver is a `.oak` file covered by `oak fmt --check` and `oak vet`; libc declarations match libc; `tools/solver-wasi/build.sh` needs no `-Dread=` | S | P2 | #48 |
| SH-16 | Ledger and branches current | Finding 12 | The JSON ledger is regenerated at a current commit with a CI run per gate; wave branches deleted; #792 and #793 merged or closed; one numbering scheme | S | P1 | — |
| SH-17 | Borrow checker in Oak, as a second opinion | Section 8 | An Oak checker runs beside the Go one over the compiler's borrow tests and corpus; any difference fails CI; the reproductions of `borrowing-ownership.md` F1, F2, F3, F5 and F7 are rejected by it | L to XL | P2, start at P1 | SH-12 |
| SH-18 | Dynamic exclusivity monitor lane | Section 8 | A monitored run of the corpus and of generated programs reports any accepted program that violates exclusivity at run time; the same five reproductions are caught where they have a run-time witness | M to L | P1 | — |

## 13. Open questions for the maintainer

1. **What does 1.0 claim about self-hosting?** Recommended: "an Oak-native proof engine and kernel; the compiler is
   a Go bootstrap whose assumptions are discharged as obligations." Not "self-hosted compiler".
2. **Is the Go kernel permanent?** Recommended: keep `internal/lrat` as a second independent checker for good;
   delete the Go ladder once the Oak shell ships prebuilt and covers directories and synthesis.
3. **What is the default mode at 1.0?** Recommended: the Oak engine with certificates, the Go cross-check off for
   users and on in CI. Today's default pays for both twins and certifies nothing.
4. **Does the Lean projection stay in Oak?** Recommended: no. Keep the Go extractor until Lean is retired.
5. **Is the host C compiler part of the 1.0 trusted base for the prover?** Recommended: yes for 1.0, behind the
   lane gate (SH-08), with the kernel under `--verified` as the 1.x reduction.
6. **Do tier-1 archives carry a prebuilt solver?** Recommended: yes.
7. **Which artifact is the executable definition of Oak?** Recommended: the Oak lowering with its enumerator,
   parameterized by the target's data model. The Go interpreter becomes one more lane that must agree.
8. **May the kernel's own soundness proof stay in Lean, offline, at 1.0?** Recommended: yes. A kernel cannot
   certify itself; until the Oak induction kernel exists and has a second implementation, Lean is the outside
   anchor, and exported certificates (SH-10) are a second one.
9. **Should bounds, exhaustiveness and loop obligations gate the build at 1.0 (SH-07)?** Recommended: yes for
   bounds elision and exhaustiveness, where confirmed holes exist; loops can follow.

## 14. Outside my scope

- **Whether a call reaches a user function named like a primitive type depends on the callee's size.** Reproduces
  at head.
  ```oak
  f16: (x: u32, y: u32): u32 {
    b: u32 = x
    i: u32 = 0
    while i < u32(2) {
      b = b + y
      i = i + u32(1)
    }
    b
  }
  main: (): i32 = f16(u32(1), u32(2)) == u32(5) ? i32(0) | i32(1)
  ```
  `oak build` gives `error[OAK-T1201]: 10:24: [type error] primitive constructor f16 expects 1 argument, got 2`.
  The same program with the function named `g16` builds. So does `f16` with a one- or two-line body, and so does
  a small function named `u8`. `f16` with thirty straight-line bindings fails like the loop. I suspect small
  callees are substituted before the type checker resolves the name (compare `optimizer.md` F1); I did not trace
  it.
- **A line that begins with `^` continues the previous statement; one that begins with `-` does not.** Reproduces
  at head.
  ```oak
  main: (): i32 {
    x: u32 = 5
    a: u32 = x
    ^a == ^x ? i32(0) | i32(1)
  }
  ```
  gives `error[OAK-T1001]: 4:4: [type error] undefined variable: a`; the same shape with `i32` and `-a == -x`
  builds.
- **Both lowerings infer widths from syntax.** `(a ? x | y + u32(1)) == (a ? x | (y + u32(1)))` is `open` with
  "the body contains a comparison with no parameter operand (its width is unknown)", although the type checker
  knows both sides are `u32`.
- **No word-level algebra.** `x * y + x == x * (y + u32(1))` over `u32` is `open` in every mode after the full
  conflict budget (minutes on the loaded machine).
