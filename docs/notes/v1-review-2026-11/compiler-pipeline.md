# Compiler pipeline, robustness and build cache: v1.0.0 readiness review

Reviewer `compiler-pipeline`. Snapshot: `specification` @ `6152059b` (`$OAK`). Every
reproduction was re-run against `$OAK_HEAD` (`40d236d3`) and against a scratch build of
`af804353`, the tip of `origin/specification` when the review closed (it includes #826,
merged as `df791979`). **Every finding below reproduces at both**; "reproduces at head"
means both. Findings confirmed by reading were compared against `af804353`
(`git diff 6152059b af804353` over every cited file): only `compiler/compilation.go`
(+12 lines, C-stage export and section checks), `cbuild.go` (+4) and
`testrunner/native.go` (link inputs) differ, and none of the cited code changed. Line
numbers are the snapshot's. Host: darwin/arm64, Apple clang, zig 0.16. Probe programs and logs are under
`probes/compiler-pipeline/`
(`mangle/`, `prove/`, `mono/`, `ice/`, `scale/`, `det/`, `cache/`, `routes/`, `recheck/`).

## 1. Scope covered

**Read in full:** `compiler/compilation.go`, `stage.go`, `fluent.go`, `diagnostic_error.go`,
`verdict_cache.go`; `buildcache/buildcache.go`; `cbuild.go`, `build_cmd.go`, `run_cmd.go`,
`app.go`, `main.go`; `internal/pkgargs/pkgargs.go`; `repl/session.go`;
`serialize/pipeline.go`; `modules/mangle.go`; the five architecture documents; spec
`10-syntax.md` §3b, `20-types.md` §11.2, `115-tooling.md` §3.
**Read in part:** `evaluator/evaluator.go` (arithmetic, shifts, width wrapping, identifiers,
declarations), `evaluator/arithmetic.go`; `typechecker/mono.go`, `genericfn.go`
(instantiation), `hm.go:363`; `compiler/wasm.go`, `optir.go`, `optimize.go`,
`native_bodies.go`, `native_search.go` (entry points); `prove/witness.go`; `oaksolver.go`
(solver cache); `testrunner/native.go` (flags, cache); clix `app_main.go`; PRs #792 and
#793 (description, file list, checks).
**Ran:** about 90 hand-written probes through `oak build|run|vet|prove|repl` on every
route; 1,400 token-mutation fuzz cases plus a 1,400-case `vet` versus `--emit-c`
differential; scaling series of 500 to 10,000 functions; determinism (13 C emissions, 64
native builds, two directories, linux/arm64, wasip1); cache truncation, tampering, key
and concurrency tests; a `sample` CPU profile; `go vet` on the in-scope packages;
`cmd/oak-architecture`.

**Not covered:** `optir/`, `opt/`, C emitter and native backend internals (other
reviewers); `compiler/protocols.go`, `modules.go`, `codec_*.go`, `derive.go`, `inline.go`
beyond call sites; the language server beyond its entry points; behavior on a Linux host
(the temp-directory finding is from code); TLC and Lean runs (no JVM, Lean library not
built); no Go test suite was run. One `--native` build out of 64 failed once while its
output was discarded; the 52 runs after it succeeded, so it is unexplained and not a finding.

### 1a. The pipeline as wired

Three loaders feed one checker:

| Loader | Used by | Notes |
|---|---|---|
| `WithSource` (one file, no module loader) | legacy `oak file.oak`; `oak build/run/vet file.oak` when the file imports only `std`/`testing`; playground; prover synthesis | `import("host")` is "unsupported module"; the `__` reservation is not enforced (F17) |
| `WithSessionSources` (one in-memory file as a root package) | `oak build/run/vet file.oak` with package imports (`pkgargs.go:156`); REPL | |
| `WithPackageDir` (+`WithOverlay`, `WithTestFiles`) | directories, `oak test`, LSP, solver build | |

`Compilation.check` (`compilation.go:440-660`) then runs, in this order: scan → layout →
parse → prover syntax rewrites → `loadStandardLibrary` (spliced into the tree) →
`lowerProtocols` → `lowerLiterals` → `checkLayoutClaims` → `lowerDerived` →
`lowerLibrarySugar` → `lowerQualifiedVariants` → `lowerTry` →
`specializeCapturingLiterals` → asm-unit stitching → *(emit only)* source-level inlining →
type check with monomorphization → *(emit only)* post-specialization rewrite and a second
full type check of a clone → `rewriteOperatorCalls` → *(native)* `lowerNativeBodies`
including verification → borrow check → resource protocols → discipline → effects →
kernels. `Lower` then runs `lowering.LowerProgram`, and an `Emit*` stage runs a backend.
`Stage[T]` is eager and unmemoized: every `Emit*`, `LinkInputs` and `executableName` call
re-runs the front end.

Routes from source to a result (12):

1. Legacy `oak file.oak` → `EmitC` → `file.c` beside the source.
2. `oak build|run|install`, C path: `EmitNative` (C plus an Oak-assembled companion object for asm units; default on hosted arm64/rv64) or `EmitC` → C compiler → build cache.
3. `--native`: route 2 with reachable bodies lowered by `nativegen` or the OptIR selectors and verified.
4. `--link oak`, `--verified`, `oak-image`: `EmitExecutable`/`EmitNativeObject`, no C.
5. `--target core/wasm32`: `Check` → `compiler/optir.go` → `wasm` (skips `lowering` and the inliner).
6. `--target wasip1/wasm32`: route 2 through zig or clang.
7. `oak test`: `EmitC` plus a harness, its own flags and cache key (F14).
8. REPL: `Check` → `evaluator.Eval` over the checked tree.
9. `oak prove`: `Check` → evaluator (exhaustive rung), bit-blaster, Oak-written solver binary, external SAT with LRAT, or Lean projection; `--witness` adds route 2.
10. LSP: `SemanticModel` for diagnostics; symbols and hover re-parse with `parser.New(scanner.New(text))`, without layout normalization (`lsp/server/server.go:551,586,763,815,831,865`).
11. `oak vet|doc|list|fmt|mod api`: `Check` or `Parse` only.
12. Extraction: `EmitLean`, `EmitMetal`, protocol → TLA+, the `serialize` golden pipeline (its own scanner → layout → parser → checker → lowering → codegen chain with no standard library, borrow check or discipline), playground.

The meaning of an Oak expression is encoded independently at least nine times from the
checked AST: `lowering`+`codegen` (C), `nativegen` arm64, `nativegen` rv64,
`compiler/optir.go` (OptIR, then `machine` selectors and `wasm`), `evaluator`, the
assembler verifier's reading of Oak bodies, the prover's bit-blaster, `codegen/lean`,
`codegen/metal`. `semir/` is a side projection (type model, layouts, resource slice), not
an IR on any of these routes: `Compilation.TypeModel` and `ResourceSemIR` have no
production caller, and `compiler/semantic_types.go:16` says so ("intentionally narrower
than the eventual full SemanticIR stage"). `evaluator/` is an interpreter with its own
semantics (F2, F6).

## 2. What is solid

- **C emission is deterministic.** 13 emissions of a five-package program with nine generic instances were byte-identical; instance order comes from a slice (`functionInstantiationOrder`), verdict-key inputs are sorted. darwin/arm64 and wasip1 executables are byte-identical across builds and directories for the same output name.
- **Build cache mechanics.** Length-prefixed key parts; content digest re-checked on every lookup; a truncated binary or corrupt manifest is a miss and a rebuild; publication is temp-directory plus rename; 8 concurrent cold builds all succeeded with no partial entries; target, flags, `OAK_CFLAGS` and the C compiler's path and digest are in the key (verified: changing `OAK_CFLAGS` misses).
- **Explicit panics are rare.** 49 `panic(` in all non-test Go; none in `compiler`, `semir`, `lowering`, `serialize`, `buildcache`, `evaluator` (spec 12, experiments 10, tools 12, wasmtest 4, benchmarks 4, asm 4, codegen 2, optir 1). No Go panic in 1,400 mutants plus 1,400 differential cases plus the hand-written probes, apart from F16.
- **`vet` and code emission agree on acceptance** for 1,400 mutants (82 accepted by both, 1,318 rejected by both).
- **Interpreter and compiled code agree** on wrapping add/sub/mul, signed division and remainder, `MIN / -1`, and unsigned comparison, division, remainder and right shift above 2^63 through generic instances and match arms (eight theorems, 256 cases each, against the compiled program).
- **Fail-closed behavior:** polymorphic recursion is rejected (confusingly, but rejected); global initializers must be compile-time constants, so constant evaluation cannot loop; a global `1/0` is a diagnostic; `--verified` under `OAK_VERIFY_ONLY` refuses (`verified profile: 1 bodies are not proven … trusted (1): main`).
- **Package graph is acyclic** (`go run ./cmd/oak-architecture`: 0 cycles); `go vet` is clean on the in-scope packages. PRs #792 and #793 have all checks green (52 and 51).
- Module-level mangling (`pkg__name` with `_u` escapes, `modules/mangle.go`) is injective and `__` is reserved on the module routes.

## 3. Findings

### F1. Generic instance names are not injective: two different instantiations silently share one specialization (miscompile)

**Severity: critical. Status: CONFIRMED, reproduces at head.**

`Instantiation.MangledName` is `name + "_" + join(args, "_")` (`typechecker/mono.go:31-36`),
and `instantiateFunctionTemplate` returns an existing instance on a name hit before
anything else (`typechecker/genericfn.go:426`). User identifiers may contain `_`, so
`pick_u8[u16]` and `pick[u8, u16]`, or `f[A_B, C]` and `f[A, B_C]`, are one instance.

```oak
// mangle/m1v.oak
pick_u8[T]: (x: T): i32 = i32(11)
pick[T, U]: (x: U): i32 = i32(22)

main: (): i32 {
  a: i32 = pick_u8[u16](u16(1))
  b: i32 = pick[u8, u16](u16(1))
  a * i32(100) + b
}
```
```
$ oak build -o m1v.exe m1v.oak && ./m1v.exe; echo $?
Built m1v.oak -> m1v.exe
87            # 1111 mod 256: b is 11. Correct is 98 (1122 mod 256).
$ grep oak_pick m1v.c
    i32 a   = oak_pick_u8_u16( ((u16)( 1 )) )  ;
    i32 b   = oak_pick_u8_u16( ((u16)( 1 )) )  ;
```
```oak
// recheck/m2v.oak
A: type = struct { x: u8 }
A_B: type = struct { x: u64, y: u64 }
B_C: type = struct { x: u8 }
C: type = struct { x: u8 }

first_size[T, U]: (): u32 = size_of[T]()

main: (): i32 {
  r1: u32 = first_size[A_B, C]()
  r2: u32 = first_size[A, B_C]()
  i32_bits_u32(r1 * u32(10) + r2)
}
```
Exit status 176 (16 and 16); correct is 161 (16 and 1). Swapping the two calls gives 11
instead of 26. `oak vet` and `oak vet --profile strict` report "no recorded assumptions".

The same collision on a generic record rejects a valid program:
```oak
// mangle/m3.oak
A: type = struct { x: u8 }
A_B: type = struct { x: u64, y: u64 }
B_C: type = struct { x: u8 }
C: type = struct { x: u8 }
Wrap[T, U]: type = struct { first: T, second: U }

main: (): i32 {
  w1: Wrap[A_B, C]
  w1.first = A_B { x: u64(1), y: u64(2) }
  w1.second = C { x: u8(3) }
  w2: Wrap[A, B_C]
  w2.first = A { x: u8(4) }
  w2.second = B_C { x: u8(5) }
  w1.first.y == u64(2) && w2.second.x == u8(5) ? i32(0) | i32(1)
}
```
```
error[OAK-T0000]: 13:16: [type error] cannot assign A to field first of type A_B
```
A user type named `Option_u8` beside a use of `Option[u8]` is accepted and fails in the C
compiler (`recordADTInstantiation`, `mono.go:201-218`, has no "name is free" check; the
function path has one at `genericfn.go:432`).

**Why it matters:** wrong code from safe, valid source with no diagnostic. The names are
also C symbols, appear in diagnostics, Lean extraction and verdict-cache keys, so the
scheme is hard to change after a freeze.

### F2. `oak prove` reports `decided` for theorems whose body traps in the compiled program

**Severity: critical for the verification claim. Status: CONFIRMED, reproduces at head.**

Two defects compound.
(a) The interpreter holds integers as untyped `int64` and checks a shift count against 64,
not the operand width (`evaluator/evaluator.go:912-924`; the comment says "the compiled
backend traps at the operand width"). Spec `10-syntax.md` §3b: "a variable count that
reaches the width traps".
(b) `prove.ApplyWitness` treats only `0 < exit <= len(covered)` as a disagreement
(`prove/witness.go:220-229`); a witness killed by a signal has `ExitCode() == -1`, so the
theorem stays `decided` and the command exits 0.

```oak
// prove/shift_thm3.oak
sh: (x: u8, n: u8): u8 = x << (n & u8(63))

shift_never_traps: theorem (x: u8, n: u8) { sh(x, n) == sh(x, n) }
shift_big_is_zero: theorem (x: u8, n: u8) { (n & u8(63)) < u8(8) || sh(x, n) == u8(0) }

main: (): i32 {
  i32(sh(u8(1), u8(9)))
}
```
```
$ oak prove shift_thm3.oak; echo $?          # same with --solver go and with --witness
decided   shift_never_traps: all 65536 cases
decided   shift_big_is_zero: all 65536 cases
oak prove: 2 decided
0
$ oak build -o t.exe shift_thm3.oak && ./t.exe; echo $?
133                                           # SIGTRAP
```
The prover's own rule is that a trapping body refutes: with the count typed as a
refinement (`Small: type = u8 where value < u8(40)`) the other rung answers
`refuted … the body traps (a shift count at the width …) at n=8, x=0`.

Related, **medium, CONFIRMED:** the static check the spec promises ("`x << 32` on `u32`
is a compile error") only sees a bare literal. `u32(1) << u32(32)` compiles and traps at
run time (`p2/shiftc.oak`); `x << 32` is rejected with OAK-T1503.

**Why it matters:** with verification as the point of v1, a `decided` verdict must be
about the program that ships. Today the exhaustive rung decides in a second semantics and
the cross-check discards a crash.

### F3. A generic function cannot be instantiated at an instantiated generic type

**Severity: high. Status: CONFIRMED, reproduces at head.** Spec `20-types.md` §11.2 says
bare type-parameter positions bind directly and only unmangleable arguments fail closed;
`typeAtom` treats `GenericType` as mangleable.

```oak
// mono/c2.oak
Box[A]: type = struct { a: A }
f1[T]: (x: T): u32 = size_of[T]()
main: (): i32 {
  p: Box[u8]
  p.a = u8(1)
  r: u32 = f1(p)
  r == u32(1) ? i32(0) | i32(1)
}
```
```
error[OAK-T1101]: 6:15: [type error] argument 1: expected Box_u8, got Box_u8
```
The same for `Option[u8]` ("expected Option_u8, got Option[u8]"), `Result[u8, u32]`, and
the explicit form `f1[Box[u8]](p)`. `keep[Result[u8, u32]](o)` does not parse at all
("expected next token to be '(', received ]"). Cause: a type argument is substituted as an
identifier spelled with its mangled name (`ArgumentSpelling`, `mono.go:152-161`), which
then resolves through the unknown-type fallback (known decision (b)) to a different type.
**Why it matters:** `array_list.push[Option[u8]]` and any generic code over `Result` or
`Option` values cannot be written; F1 and F3 are the same design defect and need one fix.

### F4. User names collide with the C runtime namespace; the front end accepts and the C compiler fails

**Severity: high. Status: CONFIRMED, reproduces at head.**
```oak
// recheck/addcol.oak
add[T]: (a: T, b: T): T { a + b }

main: (): i32 {
  i32(add[u8](u8(1), u8(2))) - i32(3)
}
```
```
program.c:1638:15: error: redefinition of 'oak_add_u8'     (the runtime's wrapping-add helper)
oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
```
Also: a function named `store` meets the `oak_store` macro
(`ice/a21_fn_named_like_runtime.oak`); locals named `int`, `register`, `double`, `errno`,
`stdout` are emitted unescaped (`ice/a20_c_keywords.oak`). Any generic named `add`, `sub`,
`mul`, `div`, `rem`, `neg`, `shl`, `shr` instantiated at an integer type hits this. #826 (merged after the snapshot) does not
change it: at `af804353` the same C compiler errors are printed; its new check
(`compiler/export_names.go`) covers only `export("symbol")` against internal names.

### F5. Missing front-end checks surface as C compiler or linker errors

**Severity: high (each is a valid-looking or plainly invalid program with no Oak
diagnostic). Status: CONFIRMED, reproduces at head.**

| Program (`ice/`) | Front end | Result |
|---|---|---|
| `a17`: `f: (): u32 = u32(1)` declared twice | accepted | `error: redefinition of 'oak_f'` |
| `a08`: `T: type = { next: T }` | accepted | `OAK_UNSUPPORTED_RECORD_LAYOUT(oak_T)` C error (at `af804353` the C error names `oak_record_…_has_no_supported_C_layout`; still from the C compiler) |
| `a29`: no `main` | accepted | `Undefined symbols … "_main"` |
| `a28`: `main: (x: u32): i32` | accepted | same linker error |
| `a27`: `main: () { }` | accepted | `static void main = 0;` C error |
| `sz.oak`: record holding `[65536][65536][65536][65536]u8` | accepted | C error |

### F6. The REPL cannot call generic functions, prints large `u64` values as negative, and does not trap on wide shifts

**Severity: high for the REPL route. Status: CONFIRMED, reproduces at head.**
```
$ printf '%s\n' 'plus[T]: (a: T, b: T): T { a + b }' 'plus[u8](u8(255), u8(1))' \
    'import(std)' 'option_or[u8](.None, u8(9))' 'u64(18446744073709551615)' 'u32(1) << u32(32)' | oak repl
: fn(T, T) -> T
ERROR: identifier not found: plus_u8
ERROR: identifier not found: option_or_u8
-1
0
```
The checker rewrites the call to the instance name; the instance is appended after the
wrapper binding the evaluator runs. Values are `object.Integer{int64}` with no type
(`evaluator.go:712`: "for the REPL, returning the integer is sufficient"); widths come
from an oracle keyed by token position and "without a record, or without an oracle, the
value stays as computed" (`evaluator.go:797-809`). `evaluator/` has 4,770 lines and 554
lines of tests; the corpus differential compares exit statuses only
(`compiler/differential_corpus_test.go`).

### F7. Type checking is quadratic in the number of declarations, and no front-end work is cached

**Severity: high (performance is a stated v1 goal). Status: CONFIRMED, reproduces at head.**
Synthetic program of `n` five-line functions, each calling the previous one
(`scale/gen.py`), quiet machine:

| functions | lines | `oak vet` | `oak build --emit-c` | peak RSS |
|---:|---:|---:|---:|---:|
| 500 | 2,503 | 0.17 s | 0.26 s | 65 MB |
| 1,000 | 5,003 | 0.30 s | 0.51 s | 91 MB |
| 2,000 | 10,003 | 0.67 s | 1.24 s | 145 MB |
| 5,000 | 25,003 | 2.56 s | 5.14 s | 307 MB |
| 10,000 | 50,003 | 11.26 s | 18.48 s | 561 MB |

Doubling from 5,000 to 10,000 multiplies `vet` by 4.4. A `sample` profile of the 10,000
run has `maps.(*Iter).Next`, `typechecker.walkTypeVariables` and
`typechecker.freeTypeVarBinders` on top: `freeTypeVarBinders` (`typechecker/hm.go:363`)
walks every scheme of every enclosing environment at each generalization. Emission adds a
second full type check of a clone of the program whenever the post-specialization rewrite
changed anything (`compilation.go:563-584`). The build cache keys on the emitted C, so an unchanged
25,000-line program still spends the whole front-end time on a "(cached)" build (7.98 s
measured under load). There is no separate or incremental compilation; the front end is
single-threaded (user ≈ real). Hello world costs 0.25 s and 127 MB.

Also quadratic, **low:** one expression of 2,000 `+` terms takes 0.34 s to emit, 4,000
take 1.0 s, 50,000 did not finish in 60 s; 200,000 nested calls take 18.7 s and 1.2 GB.

### F8. The native route is super-polynomial in call-chain depth

**Severity: high. Status: CONFIRMED (n = 20, 40 at snapshot and head; 80 and 500 timed
out at snapshot).** Same generator, `OAK_VERIFY_CACHE=0 oak build --native`:

| chain length | time | peak RSS |
|---:|---:|---:|
| 20 | 0.88 s | 189 MB |
| 40 | 5.94 s (6.09 s at head) | 618 MB |
| 80 | killed at 240 s | |
| 500 | killed at 846 s | 1.7 GB |

Each function is `y = prev(x) + c; y > 100000 ? y - 100000 | y`. The verifier's call
summaries inline callee bodies (`compiler/verdict_cache.go:44-50` says so), so paths
double per level. The native backend's reviewer owns the fix; it is listed here because
this is the route `--verified` requires. Separately, **medium, CONFIRMED by reading:**
native lowering and verification run before the borrow checker, discipline and effects
gates (`compilation.go:598` versus `621-656`), so minutes of verification precede a
rejection those gates produce in milliseconds.

### F9. `oak build` does not stop on SIGINT or SIGTERM

**Severity: medium. Status: CONFIRMED, reproduces at head.**
```
$ oak build --emit-c -o sig.c fn_5000.oak & sleep 1.5; kill -INT $!; wait $!; echo $?
Built fn_5000.oak -> sig.c
130                    # 4.0 s after the signal, output written
```
clix cancels a context on the first signal; no oak command reads it. `gtimeout 600` did not
stop the 14-minute native build above; only a second signal did.

### F10. Builds are not reproducible on linux/arm64, and emitted C depends on the checkout path

**Severity: medium. Status: CONFIRMED, reproduces at head.**
(a) Three consecutive `OAKCACHE=off oak build --target linux/arm64 -o r.linux r.oak`
gave three digests. zig cc leaves debug info in the binary (893 KB for a 7-line program,
"with debug_info, not stripped") naming the random work directory:
`/var/folders/…/T/oak-build-1014636335/program.c`.
(b) For package and session builds the emitted C carries the absolute source directory in
`// @source:` comments (138 lines differ between two directories for `det/dirA/gen.oak`),
so `--emit-c` output differs per checkout and build-cache keys never match across
directories. The comment for a spliced standard-library function names the user's
directory with the library's line numbers (`@source: …/p2:17:4-22:0`, `@package: main`,
for `ring_check`).
(c) On darwin the binary embeds its output file name as the ad-hoc signing identifier, so
`-o a` and `-o b` differ, a cache hit returns a binary signed under another name
(`codesign -dv par.5` → `Identifier=par.1`), and each new output name leaves an orphaned
object in the cache (8 parallel builds left 6 objects for one key).
No document promises reproducibility; proofs that bind image bytes need it.

### F11. The build-cache key omits the C compiler's environment

**Severity: medium. Status: CONFIRMED, reproduces at head.**
```
$ MACOSX_DEPLOYMENT_TARGET=12.0 oak build -o h12 hello.oak
Built hello.oak -> h12
$ MACOSX_DEPLOYMENT_TARGET=15.0 oak build -o h15 hello.oak
Built hello.oak -> h15 (cached)
$ otool -l h15 | grep minos          →  minos 12.0     (a fresh build gives 15.0)
```
The same holds for `SDKROOT`, `DEVELOPER_DIR`, `CPATH`, `LIBRARY_PATH`. On macOS the
"compiler identity" is the digest of the `/usr/bin/cc` xcrun shim, which does not change
when the toolchain does. Files named by `OAK_CFLAGS` (`-include x.h`) are not hashed
(tested: editing the header still hits). Spec `115-tooling.md` §3.1 calls the key "the
declared build inputs", which is accurate but not what a user assumes.

### F12. Verification verdicts and executables are cached in the shared temporary directory with no ownership check

**Severity: medium (security). Status: code CONFIRMED; exploit SUSPECTED, to be confirmed
on a multi-user Linux host by pre-creating the paths as another user.**
- `compiler/verdict_cache.go:55-60`: verdicts live in `os.TempDir()/oak-verify-cache`
  (`/tmp` on Linux). `MkdirAll(dir, 0o700)` succeeds on a directory someone else created.
  An entry is unauthenticated JSON (`{"version":2,"kind":1,…}`); a planted `proven`
  verdict is accepted, including by `--verified`, which uses the cache unless
  `--verify-fresh` is given (`native_bodies.go:91-94`). The key takes the compiler's file
  size and mtime, not its contents (`verdict_cache.go:70-76`), and nothing at all if
  `os.Executable` fails, so two compiler builds can share verdicts.
- `oaksolver.go:722,795-812`: the solver binary is cached in `os.TempDir()/oak-solver-<key>`
  and executed after checking a digest stored beside it. The key is computable from public
  inputs.
- `prove_cmd.go:277`: the witness is built at `os.TempDir()/oak-witness-<pid>` and executed.
On macOS `TMPDIR` is per-user, so this is latent there. The verdict cache has no eviction
(19,181 files and 75 MB on this machine) and `oak clean` does not know about it.

### F13. The build cache has no eviction, and its integrity check is self-referential

**Severity: medium. Status: CONFIRMED.** Entries are kept until `oak clean --cache`
(`buildcache.go:146`: "Old content objects are retained until Clean"); `oak test` adds one
per changed test binary. Replacing a manifest and its binary together is accepted and
`oak run` executes the result (`cache/` test T3d printed `PWNED-from-cache`). That is the
right model for a private development cache; it is not stated in the spec, and restoring
`$OAKCACHE` across a CI trust boundary is a poisoning path.

### F14. `oak test` does not build what `oak build` builds

**Severity: medium. Status: CONFIRMED by reading.** `testrunner/native.go:196` compiles
`EmitC()` output (asm units as inline `__asm__`) with
`-std=c11 -O1 -g -ffp-contract=off -DOAK_CHECK_DISPATCH=1`; `cbuild.go:96,53` compiles
`EmitNative()` output (asm units encoded by the Oak assembler) with
`-std=c99 -ffp-contract=off -Wno-parentheses-equality -O$OAKOPT`. `--opt` does not reach
tests. A defect specific to the companion object, to `-O2`, or to C99 mode is invisible
to `oak test`.

### F15. The program that is checked differs between `vet`, LSP, REPL, prover and code emission

**Severity: medium. Status: CONFIRMED by reading; no observable divergence found in 1,400
differential cases.** `EmitC`, `EmitNative`, `EmitExecutable` and `EmitNativeObject` set
`InlineHelpers` (`compilation.go:776,823,876,910`), which inlines private leaf helpers at
source level before type, borrow and discipline checking (`:527`) and rewrites again after
specialization. `Check`, `EmitHeader`, `EmitAsmObject`, `EmitLean`, `EmitWasm` do not. The
borrow checker therefore judges different trees for `oak vet` and `oak build`. A test
that asserts identical diagnostics for both over the examples and standard library would
turn this from a risk into a property.

### F16. There is no internal-error boundary

**Severity: medium. Status: CONFIRMED, reproduces at head.** No `recover()` exists in
production code (only under `experiments/`), nor in clix `App.Main`. A Go runtime failure
prints a raw trace and exits 2, the status documented for usage errors:
```
$ python3 -c "print('main: (): i32 {\n  x: i32 = ' + '-'*400000 + 'i32(1)\n  i32(0)\n}')" > d2.oak
$ oak vet d2.oak; echo $?
runtime: goroutine stack exceeds 1000000000-byte limit
fatal error: stack overflow
… 538 lines, github.com/SCKelemen/oak/compiler.(*syntaxVisitor).walk …
2
```
Peak RSS 1.4 GB in 0.9 s. 150,000 levels pass, so only adversarial or generated input
reaches it, but the language server and the playground run the same code in a long-lived
process. Go cannot recover a stack overflow, so this needs a nesting limit in the parser
as well as a `recover` at the command boundary.

### F17. The legacy `oak file.oak` mode is a separate route and overwrites files

**Severity: medium. Status: CONFIRMED, reproduces at head.** It uses `WithSource` only
(`app.go:138-156`): a file with `import("host")` fails with `import: unsupported module
"host"` although `oak build` accepts it. It writes `file.c` beside the source and
replaced a hand-written `shim.c` without warning (`routes/legacy/`). The single-source
loader also accepts identifiers containing `__` (`a__b` builds), which the module routes
reject with OAK-M0108. The positional file shares the root namespace with subcommands.

### F18. Undocumented environment variables change verification and code generation in the release binary

**Severity: medium. Status: CONFIRMED by reading.** `oak help environment` lists 13
variables. The binary also reads `OAK_VERIFY_CACHE`, `OAK_VERIFY_BUDGET`,
`OAK_VERIFY_ONLY` (every other unit "trusted without a look", `asm/verify.go:10662`),
`OAK_VERIFY_OFF` (disables named verifier rules, `asm/loops.go:7326`), `OAK_NATIVE_ONLY`,
`OAK_NATIVE_UNROLL_SMALL`, `OAK_NATIVE_LOOP_RESULT_HOMES`, `OAK_OPT_BEAM`, `OAK_OPT_SKIP`,
`OAK_SOLVER_NATIVE`, `OAK_SAT_SOLVER`, `OAK_MEASURED_<NAME>`, `OAK_JAVA`,
`OAK_TLA2TOOLS_JAR`, and a dozen trace switches. Only `OAK_VERIFY_BUDGET` is in the
verdict-cache key. Whether each `OAK_VERIFY_OFF` rule is soundness-neutral is a question
for the native backend's reviewer.

### F19. Repository and package hygiene

**Severity: low. Status: CONFIRMED.**
- `k`, `main`, `repro`, `repro2`, `repro3`, `variants` at the repository root are tracked Mach-O arm64 executables (17 KB each), committed on 2026-09-12 in #249 and #269. `.gitignore` already carries a comment about one earlier stray binary. `util/` is live (imported by `scanner` and `parser`).
- `lowering.NormalizeSliceBounds` (`lowering/lowering.go:719-737`) is a stub with empty `if` bodies. `Compilation.TypeModel` and `ResourceSemIR` have no production caller.
- Package `compiler` is 58 production files, 26,553 lines, 590 test files, 105 exported functions and 37 exported types. By concern: protocols and TLA+ 4,911 lines; module loader, tidy, vendor, API snapshot 3,569; OptIR lowering 3,467; inliner, closures, canonicalization 2,548; codecs 2,353; native search and materialization 1,648; derive 1,014; the pipeline driver itself about 1,740. It uses reflection 278 times for tree walks, clones and rewrites.
- There are no `TODO`, `FIXME`, `HACK` or `XXX` markers in non-test Go. The caveats that exist are prose; the ones that matter: `evaluator/evaluator.go:458` "This is a workaround for the bug where type names are stored as empty records"; `:712` "For now, we just return the integer value … for the REPL, returning the integer is sufficient"; `:1367` `"method calls on records not yet fully supported"`; `:1443` "For now, unsafe blocks just evaluate normally"; `:1511` "Initialize to NULL for now (in a real implementation, this might be an error)"; `lowering/lowering.go:726` "For now, we'll leave negative indices to runtime handling".

### F20. Architecture documents describe a pipeline that is not the one wired

**Severity: low. Status: CONFIRMED.** `docs/SEMANTIC_ARCHITECTURE.md`: "The Semantic IR is
the semantic source of truth for all projections" (see §1a). `docs/COMPILER_API.md`
presents `compiler.New()…EmitC().Get()` as "the public path", states that the golden
workflow "remains red" and that `go test -v -race ./...` is the gate; `golden.yml` exists
and the last six `ci.yml` runs on `specification` were cancelled or pending, so neither
statement could be confirmed. `docs/architecture/a01-dependencies.json` (20 October) has
69 packages and 223 production edges; the tool now reports 85 and 269. PR #792's ledger
counts 25 workflows; there are 29.

### Outside my scope (evidence for the owning reviewers)

- **Parser:** `g[Pair[u8, u8]](x)` does not parse (`mono/nested2.oak`); a UTF-8 BOM yields `parse failed: ﻿`.
- **Type checker:** a function named `f16` or `f32` is accepted and every call resolves to the primitive; `A: type = B; B: type = A` is not reported as a cycle; a failed conversion cascades into `undefined variable: i32`; the rejection for a taken instance name reads "type arguments must be mangleable concrete types".
- **Modules:** OAK-M0108 prints the demangled name (`identifier "host.host_write_all" contains the reserved sequence .`).
- **C emitter:** hello world is 1,592 lines of C and includes unused library functions; `OAK_INLINE` redeclarations warn.
- **Discipline:** OAK-D0101 in the default profile cites "the strict profile requires".
- **CI:** consecutive pushes cancel each other's `ci.yml` runs on the default branch.

## 4. Freeze risks

| Surface | Why it is hard to change later | Decision and recommendation |
|---|---|---|
| Names of generic instances and emitted C symbols (`oak_<name>`, `oak_<pkg>__<name>`, `<name>_<arg>_<arg>`) | They are linker symbols, appear in `--header` output, diagnostics, Lean extraction, API snapshots and cache keys; F1, F3, F4 all come from the scheme | Define an injective encoding with a reserved separator for type-argument lists and a prefix the runtime does not use; key instances by type identity, not by name. Decide whether instance symbols are ABI: recommend no, only `pub` non-generic functions |
| The Go packages of module `github.com/SCKelemen/oak` | 62 public packages; tagging `v1.0.0` puts all of them under Go's import-compatibility expectation, and `COMPILER_API.md` calls `compiler` public | Move everything under `internal/` before the first `v1` tag, or state in STABILITY that no Go API is covered. Recommend `internal/` |
| Semantics of traps in constant evaluation, the REPL and the prover | A theorem decided today under interpreter semantics may flip when F2 is fixed | Fix before publishing any "decided" result as stable; state in the spec that a trap refutes |
| Legacy `oak file.oak`, writing beside the source | A second route with different import rules, and a root positional that competes with future subcommands | Remove before 1.0; `oak build --emit-c` covers it |
| Environment variables | Mixed spellings (`OAKCACHE`, `OAK_CC`), about 30 undocumented switches | Freeze a documented list; put diagnostics behind one `OAKDEBUG=` variable; refuse `--verified` when a switch that weakens verification is set |
| Cache locations and formats (`$OAKCACHE/build`, key prefixes `oak-exe-v2`, `oak-test-v1`, temp-directory verdict and solver caches) | Users and CI will script around them | Put every cache under `$OAKCACHE`, version the layout, document it as private and unauthenticated |
| Exit statuses | 2 means usage error and also an internal crash; 130/143 arrive after the work completes | Reserve a distinct status for internal errors; honor cancellation |
| `oak test` build configuration | Tests currently certify a different artifact (F14) | Decide that `oak test` builds with the build's flags and asm mode by default |
| `// @source`, `// @signature` metadata in emitted C | Tools may start parsing it | Make paths module-relative and declare the comments unstable |

## 5. Gaps against a 1.0 user's expectations

| Gap | Can it follow 1.0 compatibly? |
|---|---|
| Linear-time type checking and a cached or incremental front end (F7) | Yes technically; the maintainer's direction makes the quadratic fix a release gate |
| Verified native builds that scale with call depth (F8) | Yes; gates any claim that `--verified` is usable beyond small programs |
| Generic functions over `Option`, `Result` and generic records (F3) | No: the fix changes instance names and which programs type-check |
| Reproducible builds on every tier-1 target (F10) | Yes, unless image digests are published in proofs |
| Internal-error reporting ("this is a compiler bug, report it", distinct status), nesting limits (F16) | Yes |
| Cancellation (F9), cache eviction (F13), `oak clean` covering every cache | Yes |
| REPL parity with the compiler (F6) | Yes |
| Separate compilation of packages | Yes; whole-program today |

### Verification direction: what a native replacement needs in this area

- **One executable reference semantics.** Today the exhaustive rung is the AST interpreter, the bit-level rung is the assembler verifier's reading, and the shipped program is a third thing. Replacing Lean as the arbiter requires that the decider and the backends share one typed semantics (values carry their width and signedness; traps are values), with the interpreter either retired from proof duty or derived from that definition. The cheapest sound step is to decide exhaustive theorems by running the *compiled* body and to treat any abnormal exit as a failure; that is also much faster than tree walking.
- **TLC and TLA+** (`compiler/protocol_tla.go`, `protocol_conform.go`, `protocol_refine.go`; 4,911 lines with the protocol lowering). TLC is invoked through `OAK_JAVA` and `OAK_TLA2TOOLS_JAR` only for refinement of a hand-written module the normal-form reader cannot judge. A native replacement needs refinement checking between two protocol declarations (or a protocol and an implementation) on the explicit-state engine in `prove/liveness.go`, with a stated bound and the BDD backend of PR #827; the TLA+ projection then becomes an export, not a decision procedure. `semir.TemporalExpr` exists but nothing outside `semir/` consumes it.
- **Lean** (`EmitLean`, `EmitLeanRoots`, `:lean check`, `oak prove --lean --check`). Statements beyond finite domains and bit-blasting currently end as "proved by Lean" or "open". Dropping Lean needs native certificates for induction and quantified claims checked by a small kernel, in the manner the LRAT kernel already does for SAT (PR #793 narrows that kernel's inputs and is worth landing).
- **Performance.** F7 and F8 are the two super-linear stages found; both sit on the path every verified build takes.
- **Trust in caches.** A native prover that is "fast" through caching must not accept unauthenticated verdicts from a world-writable directory (F12).
- Apalache and Stateright are not referenced in the in-scope packages; Sail is used only by the native backend's ISA checks.

## 6. Debt and maintainability

- **Nine encodings of expression semantics** (§1a) with exact duplication already recorded in A01 (`statementConditional` in `asm/verify.go` and `nativegen`). The differential corpus compares exit statuses of programs with `main`; there is no value-level differential between the interpreter and compiled code for single operations (which would have caught F2a and the `u64` printing).
- **Tree rewriting by name and position.** Eight source-level rewrites run before type checking; later phases find facts by token position plus a "semantic context" stamp (`genericfn.go:456-460`), and the interpreter falls back silently when a fact is missing.
- **Three loaders** with different rules (F17), and **two test/build configurations** (F14).
- **`Stage[T]` gives no reuse:** `oak build` runs the loader up to three times and the checker once per `Emit*`.
- **Package `compiler` is a container, not a component** (F19): the driver is about 7% of it. A01.5 proposes splitting inside the package; the module loader, protocol projection and codecs are separable packages with no need for the driver.
- **Missing tests, by name:** a collision test for `MangledName` (two instantiations, one name); `TestInstantiateAtGenericType`; a witness test where the compiled program traps; a reproducibility test per tier-1 target (two builds, `cmp`); a test that a signal stops `oak build`; a 5,000-declaration benchmark with a time budget in CI (`BenchmarkControlFlowEmission` covers emission of small bodies only); a cache test with a changed `MACOSX_DEPLOYMENT_TARGET`.
- PRs #792 and #793 have been idle since 20 October with green checks; #792's 7,950-line ledger is stale against 29 workflows.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| CP-01 | Injective instance identity and names | F1, F3 | `m1v.oak` exits 98, `m2v.oak` exits 161, `m3.oak` and `c2.oak` build and exit 0; a property test instantiates random templates at random type lists and asserts distinct instances get distinct symbols; instances are keyed by (template, type-argument identities) | M | P0 | |
| CP-02 | Exhaustive decisions agree with the compiled program | F2 | `oak prove shift_thm3.oak` reports both theorems refuted and exits 1; a witness that dies by signal or exits outside `0..len(covered)` is an error; `u32(1) << u32(32)` is OAK-T1503; a generated value-level differential (every integer operator, every width, boundary operands) passes between interpreter, C and native | M | P0 | |
| CP-03 | Reserved names and C identifier escaping | F4 | `addcol.oak`, `a20`, `a21` build and exit 0; a test compiles a program declaring every C keyword and every runtime helper name as a local, a function and a generic | S | P0 | CP-01 |
| CP-04 | Front-end checks for duplicate declarations, unbounded record size, and the shape of `main` | F5 | each row of the F5 table produces an `OAK-` diagnostic and the C compiler is not invoked; a CI job asserts that no program in the negative corpus reaches the C compiler | M | P0 | |
| CP-05 | Linear generalization in the type checker | F7 | 10,000-function generator checks in under 3 s on the reference machine (11.3 s today) and time per function stays within 20% between 2,000 and 20,000 functions; benchmark recorded in CI | S | P0 | |
| CP-06 | Decide and enforce the Go API boundary | Freeze | every package is under `internal/` or listed in STABILITY as uncovered; `COMPILER_API.md` updated | S | P0 | maintainer |
| CP-07 | Remove the legacy single-file mode | F17 | `oak file.oak` is a usage error naming `oak build --emit-c`; one loader handles a file with or without package imports; `a__b` is rejected on every route | S | P0 | |
| CP-08 | Private, authenticated-or-untrusted verification caches | F12 | verdict, solver and witness files live under `$OAKCACHE` (0700, ownership checked); the verdict key uses the compiler's content digest; `--verified` ignores cached verdicts or verifies a MAC; test plants a `proven` verdict and the build still verifies | S | P0 | |
| CP-09 | Freeze the environment-variable surface | F18 | `oak help environment` lists every variable the binary reads (test greps the source); diagnostics move behind `OAKDEBUG`; `--verified` refuses when a weakening switch is set | S | P0 | native reviewer |
| CP-10 | Compositional call summaries in the native verifier | F8 | chain generator at 500 functions builds with `--native` in under 60 s and under 1 GB (today: not finished after 846 s) | L | P0 | native reviewer |
| CP-11 | Reproducible builds on tier-1 targets | F10 | two builds in two directories with two output names give identical bytes on darwin/arm64, linux/arm64, wasip1; emitted C contains no absolute path; cross binaries carry no debug info unless asked | S | P1 | |
| CP-12 | Internal-error boundary and limits | F16 | a forced panic prints one line with version and "internal compiler error", exits with a dedicated status; nesting beyond a documented limit is a diagnostic; the language server survives both | S | P1 | |
| CP-13 | Honor cancellation | F9 | SIGINT during type checking or verification exits within 200 ms with no output file written | S | P1 | |
| CP-14 | Cache key and lifecycle | F11, F13 | key includes the C-compiler-relevant environment and the real compiler's identity on macOS; entries unused for N days are trimmed; `oak clean` removes every cache; spec states the trust model | S | P1 | CP-08 |
| CP-15 | `oak test` builds the shipping configuration | F14 | default test build uses the build's flags and asm mode; `--opt` applies; a test runs one package both ways | S | P1 | |
| CP-16 | Run cheap gates before native lowering; check the same tree in `vet` and `build` | F8, F15 | a borrow error is reported before any verification starts; a CI test asserts identical diagnostics from `vet` and `build` across examples and the standard library | S | P1 | |
| CP-17 | REPL evaluates generic calls and prints unsigned values | F6 | the F6 transcript prints `0`, `9`, `18446744073709551615`, and a trap message | S | P1 | CP-02 |
| CP-18 | Cache or incrementalize the front end | F7 | an unchanged 25,000-line package rebuilds in under 0.5 s | L | P2 | CP-05 |
| CP-19 | Repository hygiene and document refresh | F19, F20 | the six binaries are removed and ignored; stubs deleted; the three architecture documents describe §1a; #792 regenerated or closed, #793 rebased | S | P1 | |
| CP-20 | Split package `compiler` | F19 | module loader, protocol projection and codecs are packages that do not import the driver; `oak-architecture` test enforces it | M | P2 | CP-06 |

## 8. Open questions for the maintainer

1. **Is any Go package part of the 1.0 promise?** Recommend no; move to `internal/` (CP-06).
2. **Are instance symbols and `oak_`-prefixed names ABI?** Recommend only `pub` non-generic functions, under a documented scheme; everything else unstable.
3. **Is the tree-walking interpreter a supported semantics?** Recommend no for proofs: decide exhaustive theorems on compiled code, keep the interpreter for the REPL and constant folding, and hold it to a value-level differential.
4. **Does a trap refute a theorem in every rung?** The bit-level rung says yes; recommend stating it in `125-verification.md` and enforcing it in the exhaustive rung and the witness.
5. **Is reproducibility promised?** Recommend yes for `--link oak` unconditionally and for the C path given the same C compiler.
6. **May `--verified` trust on-disk verdicts?** Recommend no by default; `--verify-fresh` semantics become the default for `--verified`.
7. **Keep `oak file.oak`?** Recommend removal before 1.0.
8. **Debug environment switches in release binaries?** Recommend one documented `OAKDEBUG` and a refusal under `--verified`.
9. **PRs #792 and #793:** recommend rebasing and merging #793 (it narrows the LRAT kernel's inputs), and merging #792's tool and CI check without the frozen 7,950-line ledger, or closing it.
