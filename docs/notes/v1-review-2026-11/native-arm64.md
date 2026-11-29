# Review: native ARM64 backend, assembler, validator and Oak linker

Reviewer `native-arm64`. Snapshot `specification` @ `6152059b` (`$OAK`); every reproduction was re-run with `$OAK_HEAD` (`40d236d3`) and is marked. Host: darwin/arm64, 16 cores, shared with ~35 reviewers (load average ~39), so wall times are noisy; CPU seconds and peak RSS are the reliable columns.

All probe sources, logs and binaries are under
`probes/native-arm64/` (`src/`, `gen/`, `out/`, `out-head/`, `traps/`, `ft/`, `mix/`, `cov/`, `timing/`, `forge*/`).

## 1. Scope covered

**Read:** `compiler/native_bodies.go`, `native_search.go`, `verdict_cache.go`, `compilation.go` (verified profile, `allNative`), `inline.go` (header); `opt/search.go`, `opt/transform.go`, `opt/fact.go`, `opt/artifact.go` (parallel run); `nativegen/opt.go` (transform registry), `rewrite.go`, `inline.go`, `nativegen.go` (frame, prologue, offsets, side tables), `reduction.go`, `fill_unroll.go`; `asm/verify_verdict.go`, `verify_native_policy.go`, `verify.go` (decision tail, budgets), `loops.go` (budgets, `verifyOff`), `trap_domain.go` (header), `executable.go`, `macho_executable.go`, `native_certificate.go`; spec `94-assembler.md` §5, §9 (selected increments), `126-verification-chain.md` §1–§2.5, §4, `90-backend.md` §16, `docs/targets.md`, `production-arm64-wasm-2026-11.md`, `benchmarks/native/README.md` (solver sections); workflows `native-solver.yml`, `native-solver-host.yml`, `arm64-hosts.yml`, `arm64-conditional-proofs.yml`; PRs #827, #828; issues #576, #541; commit `f1f963e1`.

**Ran:**
- `tools/lanes` over the 82-program corpus, six native lanes (271 s wall, 1,140 CPU-s).
- 26 differential checksum programs of my own (arithmetic at every width, division, shifts, comparisons, conversions, immediates, >8 arguments, records, spans, ADTs, tail recursion, frames, many locals, floats, float↔int edges, index types, arrays by value, evaluation order, globals, odd-sized records), each on C / `--native` / `--link oak` / `--verified` / `--link oak --target linux/arm64` (build only). `--native` refuses one of them (odd-sized records, F1b), which I ran with verification skipped; the other 25 were re-run at head.
- 18 trap programs (two of which `--native` refuses, F1d/e), one uninitialized-locals program, 36 float-truncation edge programs, and one mixed native/C ABI program in four configurations (`OAK_NATIVE_ONLY`); all re-run at head.
- Coverage: native diagnostics of 104 programs; library-mode lowering of 61 stdlib modules; full verification of 14 small stdlib modules.
- Timings with `/usr/bin/time -l`; reproducibility (fresh/fresh/cached/`GOMAXPROCS=1`); Mach-O and ELF inspection (`otool`, `codesign`, `nm`, `llvm-readelf`, `lldb`); the two #541 tests with `OAK_VERIFY_CACHE=0`.

**Not covered:** timings were not re-measured at head; RV64 lane (out of scope); `asm/selfhost`; encoder-vs-LLVM tests (not run; I only observed that `otool` disassembles every image); the Lean models themselves (`spec/lean` not built); #576 could not be reproduced without `lake build`; running Linux executables (no user-mode QEMU: ELF findings are static); SIMD/SME lowering; `.oakasm` units beyond what the stdlib uses; whole-stdlib verification (documented at 612 s / 10.5 GB, over the machine budget).

## 2. Answers to the assigned questions (short form; evidence in §4)

**Q1. Pipeline and verdicts.** Per function: source-level inlining → layer-A body rewrites (decided per site or law-licensed) → identity lowering plus transform candidates (beam 4) → seam checker (`asm.CheckWithFacts`) → cost order → verifier on at most 3 candidates (`opt/search.go:148`) → cheapest proven, else strongest verdict → encode → companion object (system link) or Oak-linked image.

- **proven**: for all inputs, the machine code's result (at the result type's width) and modeled memory effects equal those of *the verifier's own symbolic lowering* of the inlined/rewritten Oak body, relative to callee summaries taken at the callees' Oak bodies. Trusted base: the verifier (`asm/verify.go` 12.5k lines, `loops.go` 9.2k, BDD/CNF), its Oak-side model (F2 shows it is not the language semantics in four places), the instruction semantics table, the seam checker (4.1k lines), the front end and source inliner, the Go matcher of law-licensed rewrites (laws are string references to Lean theorems, `nativegen/opt.go:811`), the encoder and object/executable writers, the verdict cache (F3), and for system-linked builds the C compiler and linker for everything else.
- **witnessed** (`witness-checked`, "agrees …"): the proof attempt ran out of budget or a coupling/trap-domain obligation stayed open, and the verifier's two interpreters agreed on a finite input sample (0 to ~360 inputs). It is a smoke test inside the same models; nothing runs on hardware.
- **trusted**: no semantic check; only the seam checker passed. Ungated optimizations may still be applied (F5). The trusted base is the whole backend for that body.

In an ordinary `--native` build: *unsupported* bodies go to C silently (info line, exit 0); *witnessed/trusted* bodies ship natively (no fallback); a *mismatch* on the selected body or a checker refusal of the plain lowering **fails the build** (F1). There is no wall-clock budget anywhere (`grep time.Now` finds only tracing); budgets are node/step counts, so verdicts are machine-independent. I confirmed bit-identical executables across fresh/fresh/cached/`GOMAXPROCS=1` builds of three programs. There is no time or memory cap either: a body can take minutes to hours, and an OOM kill is a failed build. Outputs do depend on undocumented environment variables (F7) and on cache contents (F3).

**Q2. Coverage.** Reached bodies over 104 programs (the 79 lane-corpus programs that build natively + 25 probes): 372 bodies, **72.0 % proven, 6.2 % witnessed, 11.3 % trusted, 10.5 % left to C**; every reached body native in 77/104 programs, every one proven in 58/104. Lane matrix: `--link oak` admits 53/82, `--verified` 47/82, zero disagreements. Stdlib lowering (library mode, 48 modules that build standalone, closures overlap): 3,007 bodies lowered, 380 left to C (**88.8 %**); 225 distinct stdlib functions stay in C. Stdlib verdicts on 14 small modules (`varint`, `endian`, `filters`, `bitset_algebra`, `hash_table`, `arena`, `random`, `sort`, `slab`, `reduce`, `rings`, `array_list`, `unicode`, `std`): 229 bodies, 82.5 % proven, 8.7 % witnessed, 8.7 % trusted. These are the cheap, integer-heavy modules; `strings`, `json` and `float` are not in the sample. Top reasons a body stays in C: identifiers naming globals/function values (56 stdlib functions), calls to functions that stayed in C or are extern (40), records holding span/view fields (≈46, `tensor`), `is_nan` (8), `[N]Bool` arrays (7), callee-saved registers exhausted by spans (8), span/view results (9), HFA parameters, string locals, slices, variadics, frames over 4,080 bytes, locals without initializer. Top reasons for *trusted*: unsummarizable calls, narrow frame-slot stores in loops, path/unrolling budgets. No current whole-stdlib tally exists; the spec's last one (2026-09-13) is 92 proven / 5 witnessed / 304 trusted.

**Q3. Cost.** See F4 for the table. Small programs: 1–16× the C path in CPU; a 79-line ADT program 111× and 1.7 GB; a 353-line program 180× (106 CPU-s); a 240-statement loop body 168×; a 1,200-statement body was still running after 6 min (C: 0.3 s). Small stdlib modules cost 20–236 CPU-s and 0.6–3.5 GB each. With a warm verdict cache the same builds take ~0.45 s. The 45-minute solver build: two functions (`cnf_emit_binary`, `cnf_emit_mux`) take ~17 min each because the search validates three candidates per function and each runs every budget to exhaustion before ending `witnessed`. **PR #827 does not change that**: it bounds BDD memory (operation cache capped, 12-byte nodes, at most `GOMAXPROCS` escalated orders at once), cutting the escalated-budget peak from 14.6 GB to 3.9 GB and stopping the macOS runner from swapping; node counts and verdicts are unchanged by design. My recommendation for 1.0 and the conditions for a default are in §9.

**Q4. Correctness probes.** No runtime mismatch anywhere: 82 corpus programs × lanes, 26 checksum probes, 18 trap probes, 36 float-truncation edges, four ABI-mixing configurations (the corpus lane matrix at the snapshot only; the rest also at head). Five kinds of valid program are *rejected* by `--native` (F1).

**Q5. Executable quality.** Mach-O: PIE, `__TEXT` r-x only, no writable segment, valid ad-hoc signature (`codesign --verify --strict` passes), `minos 12.0`, local symbols; no unwind info, no function starts, no DWARF, and `lldb` shows one frame. ELF: `ET_EXEC` at fixed `0x10000`, one `R E` segment holding `.text` and `.rodata`, no `PT_GNU_STACK`, no notes, no unwind (F6). The output file is rewritten in place, which on macOS intermittently gets the rebuilt executable killed at launch (F11).

**Q6. ABI.** Mixed native/C builds agree in all four directions for narrow returns, 13 mixed stack arguments (Darwin packing), small/two-chunk/by-reference records, Bool fields, unions, and nine-plus float arguments. HFAs and variadics are refused natively (correct refusals). No `x18` use in 203 disassembled binaries. On linux/arm64 a stack-passed `f32` parameter cannot be built natively (F1c).

**Q7. Limits.** No literal pools (wide moves, `adrp+add`). Frames above 4,080 bytes are not lowered (`nativegen/nativegen.go:2753`), so native code never needs a stack probe; the C path gets `___chkstk_darwin` and canaries from clang. Branch ranges could not be exercised: verification cost makes a >1 MiB function unbuildable long before the encoder's range check matters. No TLS on the native lane; globals other than constant tables make `--link oak` refuse. Oak-linked code is position-independent; the Linux container is not PIE.

**Q8. Test health.** #541 is stale: both tests pass at the snapshot with the cache bypassed. #576 is open since 2026-09-17 and not reproducible here; no non-test code consults `.lake`. `arm64-hosts.yml` has **no green run** on `specification` among its 40 runs (33 cancelled, 5 failed); the nightly full native solver has never completed (3 queued). See F8.

## 3. What is solid (checked)

- **Runtime agreement.** Zero disagreements with the C path over everything listed in Q4, including division `MIN / -1`, shift-count traps at every width, 64-bit indices, float→int truncation at 36 range edges (trap and value), NaN comparisons, evaluation order through spans, record copies, and stores into odd-sized records (with verification skipped, since the normal build refuses that program).
- **Trap agreement.** Bounds, division by zero, shift overflow, `assert`, float truncation: exit 133 (SIGTRAP) on C, native, Oak-linked and verified alike.
- **Reproducibility of the happy path.** Bit-identical system-linked and Oak-linked executables across cold, warm-cache and single-threaded builds; diagnostics identical; no output-path or timestamp embedding; Mach-O UUID is content-derived.
- **Darwin C-ABI interop** as in Q6.
- **Mach-O container.** Signature verifies; kernel and dyld load it; W^X by construction (no `__DATA`).
- **Verified-profile logic.** `Compilation.verifiedProfile` (`compiler/compilation.go:937`) closes proven verdicts over their callees to a fixpoint and refuses with an actionable burn-down list. `OAK_VERIFY_ONLY` cannot satisfy it (I checked: `--verified` refuses when verification is skipped).
- **Gating did its job on the bug fixed after the snapshot.** At `6152059b` the `reallocate` candidate drops outgoing stack arguments (fixed by `f1f963e1`). It is a gated transform, the verifier judged it `trusted` ("unbound register read at … bl"), and the proven plain form won in my >8-argument probes. In my runs it reached a binary only through a rewritten verdict cache (F3).

## 4. Findings

### F1. `oak build --native` rejects valid programs with internal errors; there is no per-function fallback to C

**Severity: high. CONFIRMED. All five reproduce at head.**

When the seam checker refuses the *plain* lowering, or the verifier reports a mismatch on the selected body, the whole build fails (`compiler/native_bodies.go:214`, `:256`). The message carries code `OAK-0000`, no file or line, and verifier-internal terms. `STATUS.md:220` says "with fallback on refusal"; that fallback is to the plain lowering, not to the C backend. I found five independent triggers in one session, one of them in the standard library.

(a) A record local whose size is not a multiple of four, declared without an initializer (also `stdlib/mx.oak:105`, `fp4_quantize`):

```
B17: type = struct {
  packed: [16]u8
  scale: u8
}

make: (k: u8) -> B17 {
  block: B17
  block.scale = k
  i: u32 = u32(0)
  while i < u32(16) {
    block.packed[i] = u8_trunc_u32(i) + k
    i = i + u32(1)
  }
  block
}

main: () -> i32 = {
  b: B17 = make(u8(3))
  i32_bits_u32(u32(b.packed[5]) + u32(b.scale))
}
```
```
$ oak build -o c.bin b17.oak && ./c.bin; echo $?        -> 11
$ oak build --native -o n.bin b17.oak
error[OAK-0000]: native backend: the checker refuses the lowering of make: make:7: str touches record bytes [16, 20) through x8, outside its 17 bytes
```
The flagged instruction is a 4-byte store at the declaration line that covers the record's last byte and three bytes past it. Any program that reaches `mx.fp4_quantize` fails the same way (checked with a 6-line caller, snapshot and head).

(b) Storing a record that has an array field through a span (verifier false mismatch; the machine code is right, exit 42 with `OAK_VERIFY_ONLY=__none__`):

```
R5: type = struct {
  a: [4]u8
  b: u8
}

set5: (s: [*]R5, i: u32, k: u8) -> () {
  s[i] = R5 { a: [k, k + u8(1), k + u8(2), k + u8(3)], b: k + u8(4) }
}

main: () -> i32 = {
  xs: [3]R5
  set5(span(&xs), u32(1), u8(10))
  assert(xs[1].a[3] == u8(13))
  assert(xs[1].b == u8(14))
  assert(xs[2].a[0] == u8(0))
  i32(42)
}
```
```
$ oak build --native -o n.bin r5.oak
error[OAK-0000]: native backend: asm unit set5 (the span s.a) disagrees with its Oak body at i=0, k=1, len(s)=1, s.a[?]=1: asm yields 2, Oak yields 89 (asm term … ; Oak term s.a[s.a[?]])
```
The Oak-side term is the untouched memory: the verifier's model dropped the array-field store.

(c) linux/arm64 only: a ninth `f32` parameter (stack-passed under AAPCS64):

```
sum9: (a: f32, b: f32, c: f32, d: f32, e: f32, f: f32, g: f32, h: f32, i: f32, n: u32) -> f32 {
  s: f32 = a + b + c + d + e + f + g + h
  t: u32 = u32(0)
  while t < n {
    s = s + i
    t = t + u32(1)
  }
  s
}

main: () -> i32 = {
  r: f32 = sum9(f32(1.0), f32(2.0), f32(3.0), f32(4.0), f32(5.0), f32(6.0), f32(7.0), f32(8.0), f32(0.5), u32(4))
  r == f32(38.0) ? i32(42) | i32(1)
}
```
```
$ oak build --native -o n.bin f9.oak && ./n.bin; echo $?                 -> 42 (darwin)
$ oak build --native --target linux/arm64 -o n.elf f9.oak
error[OAK-0000]: native backend: the checker refuses the lowering of sum9: sum9:1: ldr reads the vector parameter i other than whole into a vector register
error[OAK-0000]: native backend: the checker refuses the lowering of sum9: sum9:1: read of s16 before any write or binding
```
`--link oak --target linux/arm64` fails identically. linux/arm64 is a tier-1 target.

(d) and (e) Programs that trap at run time on the C path (exit 133) do not build natively, because the verifier's Oak model does not trap there:

```
opaque: (x: u64, n: u32) -> u64 {
  r: u64 = x
  i: u32 = u32(0)
  while i < n {
    r = r + u64(1)
    i = i + u32(1)
  }
  r
}

main: () -> i32 = {
  xs: [4]u32 = [u32(3), u32(5), u32(7), u32(9)]
  i: u64 = opaque(u64(4294967295), u32(2))
  v: []u32 = view(&xs)
  i32_bits_u32(v[i])
}
```
```
$ oak build --native -o n.bin t02.oak
error[OAK-0000]: native backend: asm unit main disagrees with its Oak body at  (fixed element contents): the machine traps where Oak yields a value
```
The same error for `main` = `x: f64 = f64_bits_u64(opaque(u64(9221120237041090559), u32(1)))` then `i32_trunc_f64(x)` (a NaN).

**Why it matters:** a user cannot work around these (there is no "keep this function in C" switch; `OAK_NATIVE_ONLY` is an undocumented positive list), and each is a compiler defect surfacing as a user error. This alone rules out native as a default.

### F2. The verifier's Oak-side model is not the language semantics; `proven` is relative to it

**Severity: high (an unsound reference model; no miscompile found). CONFIRMED by the tool's own output. Reproduces at head.**

`126-verification-chain.md` §4 states it plainly: the verifier proves the instructions equal to "*its own* lowering of the Oak body". I found four places where that lowering differs from the specification and from the C backend:

| Construct | Spec / C backend | Verifier's Oak model | Evidence |
| --- | --- | --- | --- |
| `v[i]` with `i: u64 ≥ 2³²` | traps (`50-borrowing.md:217`, `oak_index` compares 64 bits) | index taken mod 2³² | `at64s`: "asm yields 1, Oak yields 0 (asm term (((i shr 32) ne 0) and (i lo len(v))); Oak term 0)" |
| `iM_trunc_fN` out of range or NaN | traps (`20-types.md` §11.3.4) | yields a value | F1(e) |
| `s[i] = R{…}` with `i ≥ len(s)` | traps | no trap | `set3`: "disagrees with its Oak body at i=0, len(s)=0: asm yields 1, Oak yields 0" |
| array field of a record literal stored through a span | bytes written | store dropped | F1(b): "Oak term s.a[s.a[?]]" |

Today the machine code is right in all four, so the result is a false alarm (F1) or a demotion to `witnessed`. The risk is the mirror image: a lowering bug that matches a model gap (for example a truncated 64-bit index compare) would be reported **proven**, and `--verified` would link it. Three of the four are trap-domain gaps, which `Oak.LoweringRefinement` explicitly leaves out ("the theorem speaks where the extraction has a value"); the fourth is a dropped memory effect.

The handling is also inconsistent: a concrete trap-domain disagreement is `mismatch` (build fails) for a parameterless body and "value/effect comparison **proven** (evidence, not proof: … disagrees …)" (`witnessed`) for a parameterized one.

**Why it matters for 1.0:** the maintainer's direction makes `proven` the product. Its meaning has to be anchored to one executable definition of Oak that the C backend, the interpreter and the verifier are all tested against, including traps.

### F3. The verdict cache is unauthenticated, shared, keyed on the compiler's size and mtime, and `--verified` trusts it; a rewritten entry produces a wrong "verified" executable

**Severity: high (security and integrity of the verification claim). CONFIRMED by reproduction. The acceptance reproduces at head; the wrong-code outcome is specific to the snapshot's `reallocate` bug (fixed at head by `f1f963e1`).**

`compiler/verdict_cache.go:59` puts verdicts in `os.TempDir()/oak-verify-cache/<sha256>.verdict` as plain JSON `{"version":2,"kind":N,"message":…,"callees":[…]}`. The key's only compiler identity is the executable's size and mtime (`:75`). `--verified` reads the cache unless `--verify-fresh` is given, and `verifiedProfile` looks only at `Kind`.

Reproduction 1 (acceptance; use a private `TMPDIR`; reproduces at snapshot and head). `wide.oak`:
```
Wide: type = struct {
  a: u64
  b: u64
  c: u32
  tag: u8
}

bump: (w: Wide, k: u64, n: u32) -> Wide {
  i: u32 = u32(0)
  while i < n {
    w.a = w.a + k
    w.tag = w.tag + u8(1)
    i = i + u32(1)
  }
  w
}

main: () -> i32 = {
  w: Wide = bump(Wide { a: u64(1), b: u64(2), c: u32(3), tag: u8(4) }, u64(10), u32(3))
  i32_bits_u32(u32(w.tag)) + i32(35)
}
```
```
$ export TMPDIR=/some/private/dir
$ oak build --verified -o v1 wide.oak
oak build: verified profile: 2 bodies are not proven (docs/spec/94-assembler.md §9):
  proven, resting on a callee that is not proven (1): main (via bump)          (exit 1)
$ for f in $TMPDIR/oak-verify-cache/*.verdict; do python3 -c 'import json,sys;p=sys.argv[1];d=json.load(open(p));d["kind"]=1;d["callees"]=[];open(p,"w").write(json.dumps(d))' "$f"; done
$ oak build --verified -o v2 wide.oak
Built wide.oak -> v2 (linked by the Oak assembler)                             (exit 0)
```
Reproduction 2 (wrong code; snapshot only). `args11.oak`:
```
tail11: (a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32, h: u32, i: u32, j: u32, k: u32) -> u32 {
  total: u32 = i + j
  total = total ^ k
  total = total * u32(31) + a
  total = total + b * u32(3)
  total = total + c * u32(5)
  total = total + d * u32(7)
  total = total + e * u32(11)
  total = total + f * u32(13)
  total = total + g * u32(17)
  total = total + h * u32(19)
  total = total ^ (i << u32(3))
  total = total ^ (j << u32(7))
  total = total ^ (k << u32(11))
  total
}

caller: (x: u32, y: u32, z: u32) -> u32 {
  first: u32 = tail11(x, y, z, x, y, z, x, y, x, y, z)
  tail11(x, y, z, x, y, z, x, y, z, first, x)
}

main: () -> i32 = {
  i32_bits_u32(caller(u32(1), u32(2), u32(3)) & u32(127))
}
```
```
snapshot:  oak build (C path)             exit 12
           oak build --native             exit 12
           (rewrite every cached "kind" to 1 as above)
           oak build --native             exit 65
           oak build --verified           builds (exit 0); the executable exits 65
head:      the same steps                 C, native and native-with-rewritten-cache all exit 12
                                          (the bad candidate no longer exists); --verified builds
```
The rewritten verdict makes the search pick the cheaper `reallocate` candidate, which at `6152059b` drops stack arguments.

Consequences and related defects:
- **Linux:** `os.TempDir()` is `/tmp`. `os.MkdirAll(dir, 0o700)` (`:247`) succeeds on a directory another user pre-created, and neither read nor write checks ownership. Any local user can then control another user's verdicts. (Read from the code; not run on Linux. On macOS `$TMPDIR` is per-user.)
- **Staleness without an attacker:** two compiler builds with equal size and mtime share entries. A one-constant verifier fix keeps the size; Nix, Bazel and reproducible tarballs normalize mtime. The spec records that this already happened: "a proof cached by an earlier verifier can hide a regression until the cache is bypassed … which the cache masked" (`94-assembler.md:8813`).
- **CI transports verdict files as artifacts** (`native-solver-host.yml:78`, `:99`) and builds "from the verified candidates", so the file format is already a trust-bearing interchange format.
- The cache is outside `$OAKCACHE`, absent from `oak env`, untouched by `oak clean`, unbounded (18,667 files / 73 MB on this machine when first measured, over 20,000 an hour later), and shared by every session of the user. During this review another session emptied it mid-run, which silently turned my "cached" timing column into cold builds.

### F4. Validation cost is superlinear, unbounded in time, and memory-heavy; it blocks native as a default and conflicts with "the prover must be fast"

**Severity: high. CONFIRMED (measured at the snapshot). Applies at head: `git diff --stat 6152059b origin/specification` is empty for `asm/verify.go`, `asm/loops.go`, `asm/blast.go`, `asm/bdd.go`, `asm/check.go` and `opt/`; not re-timed.**

`/usr/bin/time -l`, `OAKCACHE=off`, fresh verdicts, CPU user seconds / peak RSS:

| Program | C path | `--native` | Multiplier (CPU) | Bodies |
| --- | ---: | ---: | ---: | ---: |
| `golden/records` | 0.16 s / 45 MB | 0.18 s / 43 MB | 1.1× | 2 |
| `p01_narrow` (75 lines) | 0.19 s / 50 MB | 1.14 s / 177 MB | 6× | 2 |
| `p09_spans` (93 lines) | 0.18 s / 51 MB | 2.82 s / 173 MB | 16× | 9 |
| `p13_locals` (70 lines) | 0.19 s / 49 MB | 2.36 s / 758 MB | 12× | 5 |
| `p10_adts` (79 lines) | 0.19 s / 50 MB | 21.2 s / 1,748 MB | 111× | 8 |
| `p19_mixed` (353 lines, 27 functions; RSS not recorded) | 0.59 s | 106 s | 180× | 25 |
| generated loop body, 240 statements | 0.19 s / 49 MB | 31.9 s / 91 MB | 168× | 1 |
| generated loop body, 1,200 statements | 0.26 s / 61 MB | > 369 s, killed | > 1,400× | 1 |
| `examples/stdlib_ring` (C compiles the stdlib) | 3.58 s / 243 MB | 5.29 s / 249 MB | 1.5× | 5 |

`--link oak` and `--verified` cost the same as `--native` minus the C compile. Warm-cache rebuilds: 0.40–0.48 s.

Library-mode verification of small stdlib modules: `endian` 36 bodies 20 s / 618 MB; `bitset_algebra` 26 bodies 23 s / 587 MB; `filters` 29 bodies 162 s / 2.9 GB; `hash_table` 36 bodies 236 s / 3.5 GB; `rings` 16 bodies 11 s / 2.3 GB; `literals` 16 bodies > 170 s (killed). The repository's own figures: whole stdlib 612 s / 10.5 GB (`94-assembler.md` §9, entry reachability); solver `utf8_valid` three candidates at 49–67 s each, all witnessed; `cnf_emit_binary` and `cnf_emit_mux` ~17 min each.

Structural causes I can point to:
1. **End-to-end equivalence per candidate.** Each candidate is compared to the source body as a whole by BDD/SAT (2,000,000-node budget per variable order, several orders raced, `asm/blast.go:100`, `asm/verify.go:12147`). Cost grows with body size, not with the size of the change.
2. **The search pays for failure three times.** `budget = 3` (`opt/search.go:148`); when the body is beyond the prover, each candidate exhausts every budget and ends `witnessed`. The "same shape" skip only covers gated shape-neutral transforms.
3. **Couplings are rediscovered by search.** The lowering knows which register holds which variable at each loop head; the verifier searches for it ("the coupling search exceeded its budget", "no register is an affine image of …"). I found no hint interface from `nativegen` to `asm` (grep for hint/homes in `asm/unit.go`, `asm/loops.go`).
4. **No cap.** There is no per-body or per-build limit in time or memory and no flag to set one.

### F5. Unverified bodies ship in ordinary native builds, with unvalidated optimizations applied

**Severity: medium. CONFIRMED. Reproduces at head (same report lines).**

In `--native` and `--link oak`, every verdict except `mismatch` is accepted (`compiler/native_bodies.go:256–262`): 17.5 % of reached bodies in the corpus are `trusted` or `witnessed` native code. `opt/transform.go:100–107` says a non-gated transform "ships on the seam checker's admission alone"; 18 transforms are non-gated, including loop-invariant motion, reduction/map/fold vectorization and unrolling, strength reduction, late cleanup and value selection (`nativegen/opt.go`). Example from `--opt-report` on my `p08_records_x.oak`:

```
odd_mix:
  passed    hoist-invariants   1 site(s), trusted
  analysis  search   69 candidate(s) considered, 69 lowered, 3 verified; selected hoist-invariants (trusted, cost 21676.0; identity 21930.0)
```
`90-backend.md` §16 rule 3 says "A natively lowered body passes the seam checker and the verifier whatever transforms produced it … No optimization is trusted because its pass is believed correct." For bodies the verifier cannot judge, the implementation does the opposite. For a correctness-first language the conservative choices are: unproven bodies take the plain lowering, or go to the C backend.

### F6. Oak-linked executables: the ELF lacks standard hardening, and neither format can be unwound or debugged

**Severity: medium. CONFIRMED (static inspection; `lldb` on darwin). Reproduces at head (same headers, same one-frame backtrace).**

`oak build --link oak --target linux/arm64` (`llvm-readelf -h -l -S`):
```
Type: EXEC   Entry point address: 0x10000   Number of program headers: 1
LOAD 0x001000 0x0000000000010000 … R E 0x1000        Section to Segment: 00 .text .rodata
```
- Not PIE (`asm/executable.go:79`): code and constants at fixed addresses.
- `.rodata` is executable (one `R E` segment).
- No `PT_GNU_STACK`. On arm64 Linux the kernel default is still a non-executable stack, but scanners and distribution policy flag the binary.
- No build-id, no `.eh_frame`, no `.note.gnu.property`.
RELRO is moot (no dynamic section, no writable data).

Mach-O (`otool -hv -l`, `codesign -dvvv`, `nm`): `NOUNDEFS DYLDLINK TWOLEVEL PIE`; `__TEXT` maxprot/initprot 5; `__LINKEDIT` 1; ad-hoc linker-signed, verifies; `minos 12.0`; symbols `_oak_<name>`. Missing: `__unwind_info`, `LC_FUNCTION_STARTS`, DWARF.

Backtrace after a bounds trap in a callee:
```
system-linked --native:   frame #0 oak_at64 + 84 / frame #1 oak_main + 76 / frame #2 dyld`start
--link oak:               frame #0 oak_at64 + 84          (nothing else)
```
Non-leaf native functions save `x29`/`x30` but never set `x29` (`sub sp,#0x60; stp x29,x30,[sp]; bl …`), so frame-pointer walkers (crash reporter, `sample`, Instruments) skip native frames. Native bodies carry no line information, and PR #828 refuses `--debug` with `--link oak`/`--verified`; `--debug --native` will produce executables whose native functions are invisible to the debugger.

### F7. Native output depends on undocumented environment variables

**Severity: medium. CONFIRMED. Reproduces at head (the same three hashes).**

The native lane reads `OAK_NATIVE_ONLY`, `OAK_NATIVE_LOOP_RESULT_HOMES`, `OAK_NATIVE_UNROLL_SMALL`, `OAK_OPT_SKIP`, `OAK_OPT_BEAM`, `OAK_VERIFY_BUDGET`, `OAK_VERIFY_OFF`, `OAK_VERIFY_ONLY`, `OAK_VERIFY_CACHE` and a dozen trace switches. None appears in `oak help environment` or `oak env`. Same source, same flags:
```
oak build --link oak                                  sha256 81d5df37…
OAK_OPT_SKIP=reallocate,schedule oak build --link oak sha256 29500ad3…
OAK_VERIFY_ONLY=nosuchfn oak build --link oak         sha256 332f204e…   (exit 0, every body "skipped under OAK_VERIFY_ONLY")
```
A stray variable in a CI environment silently changes or disables validation. (`--verified` correctly refuses under `OAK_VERIFY_ONLY`.)

### F8. The native lane has no green CI signal on `specification`, and two tracked issues are stale or unresolved

**Severity: medium. CONFIRMED (`gh run list`, test run).**

- `arm64-hosts.yml`, branch `specification`, all 40 runs: 33 cancelled (superseded pushes), 5 failed, 1 in progress, 1 pending, **0 successful**. In the failed run I opened (46168026013) the linux/arm64 job passed in 23 minutes and the darwin/arm64 job failed after two hours.
- `native-solver.yml` ("Full native solver", nightly): 3 runs, all queued; it has never produced a result.
- 194 uses of `requireArm64Host` in `compiler/*_test.go`: the native tests skip on the x86 shards, so the host jobs are the only place they run.
- #541: `OAK_VERIFY_CACHE=0 go test ./compiler -run 'TestE2ENativeIfConversion$|TestE2ENativeVectorMap$' -count=1 -v` → both PASS (2.2 s, 2.4 s). The first test now exempts `order`; the issue should be closed or restated.
- #576 (seven shape tests fail when `spec/lean/.lake` is built): open for ten weeks. No non-test Go file references `.lake`, so the coupling is indirect: shared process state in the test binary (F9) or the shared verdict cache. Not reproduced.
- Tests read the shared verdict cache by default; the spec documents a regression that this masked.

### F9. `nativegen` keeps about forty process-global side tables keyed by `*asm.Function`

**Severity: low. CONFIRMED (`nativegen/nativegen.go:2274–2404`, `rewrite.go:43`, and peers).**

`rewriteSitesOf`, `pressured`, `reallocated`, `elidedGuards`, … are written on every candidate and never deleted, and the `*asm.Function`-keyed tables have no lock. Every candidate body stays reachable for the life of the process (part of the multi-GB footprint on large programs), and two compilations in one process (language server, playground, parallel tests) race on plain maps. `rewriteProven` and `fillBlockIndices` are keyed by `token.Token` values across compilations; the seam checker makes a stale hit harmless for safety, but it can change which candidate is tried, a plausible ingredient of #576.

### F10. Verdict vocabulary is inconsistent and one word misleads

**Severity: low (it becomes a freeze risk, §5). CONFIRMED.**

The same outcome is spelled `witness-checked` (`VerdictKind.String`), `witnessed` (`opt.Outcome`, docs) and "agrees with its Oak body … (evidence, not proof)" (messages). `trusted` means "not verified". A body with a concrete trap-domain disagreement is reported as "value/effect comparison proven (evidence, not proof: …)". Proven messages can say "0 concrete inputs agree".

### F11. Rebuilding an Oak-linked executable over its previous output intermittently yields a binary that macOS kills on launch

**Severity: medium. CONFIRMED (intermittent; 1 of 1 at the snapshot in the first trial, 5 of 12 at head with a pause between run and rebuild, 0 of 18 with no pause).**

`build_cmd.go:361` writes the image with `os.WriteFile(output, image, 0o755)`, which truncates and rewrites the existing file (same inode). macOS caches a signed file's code-signature state per vnode, so a rewritten file that was executed moments before can be killed with SIGKILL although its new signature is valid.

```
$ oak build --link oak -o t p01.oak && ./t; echo $?        -> 91      (ls -i t: inode 732198263)
$ oak build --link oak -o t p06.oak && ./t; echo $?        -> 137     (same inode)
$ codesign --verify --strict t; echo $?                    -> 0
$ cp t t2 && ./t2; echo $?                                 -> 51
```
Six alternating rebuilds to one path at head, exits expected `91 51 91 51 91 51`: with a 1.5 s pause after each run `91 51 91 137 137 137`; with 4 s `91 51 91 51 137 137`; with no pause all correct. (`p01`/`p06` are any two programs; mine are `gen/p01_narrow_x.oak` and `gen/p06_imm_x.oak`.) The system-linked path did not show it in my trial (the system linker creates a new file, and `buildcache.Copy` renames a temporary). An edit, rebuild, run loop with `--link oak` or `--verified` therefore fails at random with "Killed: 9".

## 5. Freeze risks

| Surface | Why it would hurt to keep | Decision needed | Recommendation |
| --- | --- | --- | --- |
| `--native` semantics | Today: "native where supported, unverified code may ship, build may fail on backend defects". Hard to promise. | What `--native` guarantees. | Freeze only: "same observable behavior as the C path". Mark the flag *preview* in `oak help build`; add `--native=proven` (unproven → C) and `--native=strict`. |
| `--verified` | Name suggests the program is verified; it means "every reached body proven, Oak-linked". Admission set is small (47/82) and depends on verifier strength. | Whether the admitted set may shrink between releases. | Promise monotonic admission per release notes, not a fixed set. State the trusted base in `--help`. |
| Verdict labels | `trusted` reads as "trustworthy"; three spellings of witnessed. Tests and `tools/lanes` parse the text. | Names before any tool depends on them. | `proven` / `sampled` / `unverified`; one spelling everywhere. |
| stderr `native: native backend: …` lines | Free-form prose, 5–63 lines per build by default; already parsed by tests. | Is it an interface? | Declare unstable; quiet by default; add `--verdicts <file.json>` with a versioned schema. |
| `OAK_VERIFY_*`, `OAK_NATIVE_*`, `OAK_OPT_*` | Undocumented build inputs (F7). | Keep, document, or gate. | Move behind one documented `OAK_DEBUG=…` list, print a note when active, exclude from the 1.0 promise. |
| Verdict cache file format and location | Already exchanged between CI jobs; unauthenticated (F3). | Supported artifact or internal. | Internal until bound to a compiler content hash; then a documented, integrity-checked bundle. |
| Oak-linked container facts | `minos 12.0` (the C path stamps the *host* version, 26.0 here); signing identifier `oak-<16 hex>`; ELF load address `0x10000`, `ET_EXEC`. | Deployment target policy; PIE. | One deployment target for both paths; static-PIE on Linux before the format is promised. |
| Trap ABI | `brk #1` → SIGTRAP → exit status 133 on every lane; scripts will come to depend on it. | Is the status part of 1.0? | Specify "abnormal termination by trap" and document 133 as current, not frozen. |
| Symbol naming (`oak_<name>`, `<module>__<name>`, `_u` escape) | Visible to debuggers, profilers and C callers. | Owned with the C backend. | Freeze once, for both lanes together. |
| `94-assembler.md` §9 as normative text | 7,000 lines of dated increments, duplicate heading `9.x`; not a specification of behavior. | What the frozen native contract is. | Extract a short normative section (subset, ABI, verdict meanings, refusal policy); keep the log as history. |

## 6. Gaps against a 1.0 user's expectations

| Gap | Addable compatibly after 1.0? |
| --- | --- |
| A native mode that never fails where the C path succeeds (F1) | Must precede any promotion of `--native`; additive as a flag. |
| A cap on verification time and memory, and a progress indication | Yes. |
| Per-function control (keep in C / require proven) | Yes (attribute or flag). |
| Debug info, unwind tables and frame records for native code (F6) | Yes, but before `--debug` is promised for native builds. |
| Oak-linked programs that can do I/O (externs, writable globals are refused; only an exit status comes out) | Yes. |
| Lowering of HFAs, strings, slices, function values, variadics, frames > 4,080 bytes, uninitialized locals | Yes. |
| Linux PIE and separated segments (F6) | Yes, if the container is not frozen first. |
| A published coverage number per release (proven / sampled / unverified / C over the stdlib) | Yes. |
| A statement of what `proven` means, with its trusted base, in user documentation | Should precede 1.0 given the direction. |

## 7. Lean and Sail dependence, and what a native replacement needs

Where this area rests on external provers today:
- **Rewrite licenses.** Unrolling, vectorization, map/fold blocking and span forwarding are licensed by Lean theorems named in Go strings (`Oak.Reduction.unrolled4_eq`, `Oak.Map.blocked_eq`, `Oak.Fold.blocked_eq`, `Oak.BlockedFill.blocked_fill_eq`, `Oak.SpanForward.let_forward`). The compiler asserts provenance `ProvedKernel` (`nativegen/opt.go:811`); nothing checks it at build time, and the Go matcher that decides a site is an instance of the law is trusted. For such bodies `proven` means "machine code equals the *rewritten* body".
- **Model correspondence.** `Oak.AssemblerSemantics`, `Oak.LoweringRefinement`, `Oak.ObjectLayout`, `Oak.ObjectRelocation`, the `AArch64ControlFlow`/`ConditionProvenance`/`EdgeCopies`/`SpillMemory` models and the OptIR certificates are Lean. Go is pinned to them by tests that shell out to `lake` (63 test files reference it) and skip without it unless an `OAK_REQUIRE_*` variable is set.
- **ISA semantics.** The encoding table is generated from Arm's XML; the semantics are tied to Arm's ASL through Lean and to Sail exports (`formal-sail.yml`).

What replacing them needs, in order of leverage for this area:
1. **One executable Oak semantics** (an interpreter, ideally written in Oak) that defines traps, and a CI differential that runs the verifier's Oak-side evaluator against it (F2). This is a prerequisite for any native proof to mean what it says.
2. **Proof-carrying verdicts.** The verifier emits a certificate (LRAT for bit-level queries, the coupling relation and invariants for loops) and an Oak-native kernel checks it. The pieces exist: the Oak LRAT checker (`prove/solver/lrat.*.oakasm`, root `lrat_native_*` tests) and `ExportNativeEqualityCNF`, which is audit-only and limited to call-free, loop-free scalar bodies (`asm/native_certificate.go`). Making certificates gate verdicts shrinks the trusted base from ~30k lines of Go to the kernel, and makes the cache safe by construction (store the certificate, not the verdict).
3. **Induction in `oak prove`.** The bit-level decider (`asm.DecideTheoremWith`) already proves per-site rewrites. The loop laws quantify over span lengths and need an induction principle before Lean can be dropped for them.
4. **Instruction semantics as Oak definitions** (the `arm64.*` instruction functions are already called the semantic anchor), with an importer or differential against Arm's machine-readable specification to replace the Sail bridges, plus hardware differential runs.
5. **Speed.** Per-step translation validation with witnesses supplied by the lowering (location maps at block boundaries), so each obligation is local and linear in the change, instead of whole-function equivalence by search (F4).

## 8. Debt and maintainability

- `asm/verify.go` (12,512 lines), `asm/loops.go` (9,244), `nativegen/nativegen.go` (10,441): single files holding the trusted core and the main lowering.
- Global side tables (F9).
- Two cost centers with no guard rails: 69 candidates lowered for a ten-line function (F5 example); three full validations of unprovable bodies (F4).
- The verdict cache is read by tests by default (F8).
- CI: ~13 shards of 10–35 minutes plus host jobs of hours; the darwin host job only fits after sharding and #827.
- `OAK_VERIFY_OFF`, `OAK_VERIFY_ONLY`, `OAK_NATIVE_ONLY` are debugging aids living in release code paths (F7).
- No test builds the standard library through `--native` module by module; `mx.fp4_quantize` has been unbuildable natively without anyone noticing (F1a).
- No test compiles the same program for darwin and linux natively and compares admission; F1(c) is exactly that gap.

## 9. Recommendation on what 1.0 can promise for native

- **Ship `--native`, `--link oak` and `--verified` as opt-in previews**, outside the compatibility promise except for one sentence: a native build either behaves as the C build or fails to build.
- **Scope `--verified`** to what it is: closed programs (no externs, no writable globals), frames under 4 KiB, every reached body proven relative to the stated trusted base. Publish the admitted share of the corpus and stdlib per release.
- **For native to become a default**, all of these must hold: (1) no build failure where the C path succeeds (F1, policy flag); (2) unproven bodies go to C or to the plain lowering (F5); (3) the Oak model is tested against one reference semantics including traps (F2); (4) verdicts are certificates or the cache is bound to the compiler's content hash and private (F3); (5) cold verification of the stdlib fits a stated budget, for example under 60 CPU-s and 1 GB, with a hard per-body cap (F4); (6) debug and unwind information on par with the C path (F6); (7) both ARM64 host jobs and the nightly native solver green for a sustained period (F8).

## 10. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| N-01 | Fix the five F1 defects | Valid programs and a stdlib function do not build natively | New e2e tests build and run `b17`, `r5`, `f9` (darwin and linux/arm64 admission), `t02`, `t11` with `--native`; exit equals the C path; `oak build --native` of a program calling `mx.fp4_quantize` succeeds | M | P0 | — |
| N-02 | Native refusal policy and diagnostics | A backend defect must not become a user build failure | `--native` (default policy) falls back to C per function on checker refusal or mismatch and emits a warning with a stable code and `file:line`; `--native=strict` keeps today's failure; test with a forced refusal | M | P0 | — |
| N-03 | Oak-model conformance suite | `proven` must be relative to the language, traps included | A generator-driven test evaluates the verifier's Oak-side model and the interpreter (or C path) on the same bodies and inputs, including out-of-range indices of every width, float truncation, record stores; zero divergences; the four F2 rows are regression cases | L | P0 | — |
| N-04 | Verdict cache integrity | A rewritten or stale entry yields a "verified" build | Key includes a content hash or build ID of the compiler; cache lives under `$OAKCACHE` with 0700 and an ownership check; `--verified` either re-verifies or accepts only integrity-checked entries; the F3 reproductions are refused; `oak clean --cache` removes it; size is bounded | M | P0 | — |
| N-05 | Verdict vocabulary and report format | Names freeze with the CLI | One spelling per verdict in code, messages and docs; `--verdicts out.json` with a versioned schema; default stderr output is one summary line | S | P0 | — |
| N-06 | Environment variable policy | Hidden build inputs | Every variable that changes output is listed by `oak help environment` or sits behind one documented debug switch that prints a notice; a test asserts no undocumented `OAK_` read in `asm/`, `nativegen/`, `opt/`, `compiler/` | S | P0 | — |
| N-07 | Green native CI | No signal on the branch | `arm64-hosts.yml` succeeds on `specification` for 14 consecutive nightly runs; `native-solver.yml` completes; CI sets `OAK_VERIFY_CACHE=0` or a per-job cache directory | M | P0 | #827 |
| N-08 | State the 1.0 contract for native | Users need to know what is promised | `oak help build` marks the three flags preview; a normative section defines the subset, the verdicts, their trusted base and the refusal policy; STABILITY lists them as direction | S | P0 | N-05 |
| N-09 | Proven-only native mode | Unverified optimized code ships today | `--native=proven`: every natively linked body has verdict proven, the rest compile through C; non-gated transforms are never selected on a `trusted` verdict; `--opt-report` shows no "passed … trusted" line | M | P1 | N-02 |
| N-10 | Bound and cut validation cost | F4 | (a) no second or third validation of a shape after an inconclusive first; (b) a deterministic per-body fuel cap with a flag; (c) lowering passes location maps that the verifier checks instead of searching; target: every stdlib module verifies cold in < 60 CPU-s and < 1 GB, and the unrestricted solver build finishes in < 45 min | L | P1 | — |
| N-11 | Stdlib native CI and coverage report | Regressions like `mx` go unseen | A CI job builds every stdlib module with `--native` in library mode and publishes lowered / proven / sampled / unverified / C counts; the job fails on a build error and on a drop in proven count | S | P1 | N-01 |
| N-12 | Unwind and debug information for native code | F6 | Non-leaf native functions set `x29`; Mach-O carries `__unwind_info` and function starts, ELF `.eh_frame`; `lldb` backtrace through three native frames passes in a test on both formats; line tables for native bodies, or `--debug` disables native lowering with a note | L | P1 | #828 |
| N-13 | Harden the Oak-linked ELF | F6 | `llvm-readelf` shows `ET_DYN` static-PIE (or a documented decision), `.rodata` in an `R` segment, `PT_GNU_STACK RW`, a build-id note; QEMU e2e still passes | M | P1 | — |
| N-14 | Certificates gate verdicts | Removes the Go verifier and the cache from the trusted base; first step off Lean | For the call-free, loop-free slice, `proven` is issued only when the Oak LRAT kernel accepts the exported certificate; coverage of the slice reported; extension plan for loops | XL | P1 | N-03 |
| N-18 | Write Oak-linked outputs atomically | F11: random "Killed: 9" after a rebuild on macOS | The image is written to a temporary file in the output directory and renamed; a darwin test rebuilds two different programs to one path 20 times with a 2 s pause after each run and every run exits with its expected status | S | P1 | — |
| N-15 | Per-compilation state in `nativegen` | F9, #576 | No package-level mutable map in `nativegen`; `go test -race` on two concurrent compilations passes; peak RSS on the stdlib build measured before and after | M | P2 | — |
| N-16 | Lowering coverage | 225 stdlib functions stay in C | HFA parameters/results, string locals, slice expressions, function values, records with span fields, frames > 4 KiB with stack probes; tracked by N-11's numbers | L | P2 | N-11 |
| N-17 | Issue hygiene | Stale tracking | #541 closed or restated; #576 reproduced in CI (a job that builds Lean then runs the seven tests) or closed with the cause | S | P2 | N-15 |

## 11. Open questions for the maintainer

1. **Is any native flag inside the 1.0 compatibility promise?** Recommended: no, beyond "behaves as the C build or fails to build".
2. **What ships when a body is not proven?** Recommended default: C backend for that body; plain native lowering only on request.
3. **What is `proven` relative to?** Recommended: a single executable semantics of Oak that defines traps, with the verifier's lowering tested against it; say so in the user documentation.
4. **Is the verdict cache a supported, shareable artifact** (CI already ships it between jobs)? Recommended: only once entries are certificates or are bound to a compiler content hash and integrity-checked.
5. **Does §16 rule 3 apply to bodies the verifier cannot judge?** Recommended: yes; gate every transform.
6. **macOS deployment target.** Oak-linked images say 12.0; the C path stamps the host's version (26.0 here). Recommended: one explicit target for both, set in the release build.
7. **Linux Oak-linked executables: static-PIE before the container is promised?** Recommended: yes.
8. **Is exit status 133 on trap part of the contract?** Recommended: specify abnormal termination, document 133, do not freeze it.
9. **Should `--debug` with `--native` refuse, warn, or drop to C until native line tables exist?** Recommended: drop to C with a note.

## 12. Outside my scope

- **Front end (parser/scanner).** A hex literal that is the next numeric literal after a float literal fails to parse. Reproduces at head.
  ```
  main: () -> i32 = {
    a: f64 = 1.5
    h: u64 = u64(0xff)
    h == u64(0) && a == 0.0 ? i32(1) | i32(0)
  }
  ```
  `parse failed: floating-point literal out of range: "16rff"; unexpected ')': nothing is open here`. With `u64(255)` it builds; with an integer literal between the two it builds.
- **C path, darwin.** `otool -l` on a default `oak build` output shows `LC_BUILD_VERSION minos 26.0`: executables target the build host's OS version. Release archives need an explicit deployment target.
- **C path, linux/arm64 through zig.** `file` reports a statically linked `ET_EXEC` (not PIE); it does have `GNU_STACK RW` and `GNU_RELRO`.
- **CLI.** `oak check file.oak` answers `unexpected arguments: file.oak` (the word `check` is taken as the legacy single-file argument) rather than "unknown command".
