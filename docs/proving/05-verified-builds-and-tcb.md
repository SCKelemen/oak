# 05. Verified Builds, Native Validation, and the TCB

`oak prove` establishes properties about your Oak source semantics. To carry
verification down to machine instructions — without trusting a C compiler on
the code it covers — Oak provides native lowering, per-body translation
validation, and the `--verified` build profile.

## Native lowering and verified builds

Three build flags step progressively from C code generation to a fully validated
native executable:

```sh
# 1. Lower supported bodies to AArch64/RV64 and validate each against Oak;
#    unsupported bodies fall back to C.
oak build --native -o app app.oak

# 2. Link natively with the Oak assembler (no C compiler or system linker).
#    Refuses if any entry-reachable body still needs the C backend.
oak build --link oak -o app app.oak

# 3. Verified profile (implies --link oak): every entry-reachable body must
#    lower natively AND carry a `proven` verdict closed over callees.
oak build --verified -o app app.oak

# 4. Bypass the local verdict cache and re-verify every reachable body fresh.
oak build --verified --verify-fresh -o app app.oak
```

What `--verified` enforces:

- **Entry reachability**: executable builds lower and verify only the bodies
  reachable from `main` (or `--entry name`), including kernels, function values,
  and dispatch realizations. Unused library helpers neither slow the build nor
  block the profile.
- **No partial fallbacks**: any reachable body that is `witness-checked`,
  `trusted`, proven only as ordered system effects, or left to the C backend
  refuses the build and prints a burn-down list grouped by refusal reason.
- **Target gating**: `--verified` is available on native AArch64 and RV64
  targets (`darwin/arm64` ad-hoc signed Mach-O; `linux/arm64`, `linux/riscv64`,
  `freestanding/arm64`, `freestanding/riscv64` static ELF). Targets without a
  verified native lane (`amd64`, `wasip1/wasm32`, `core/wasm32`, 32-bit MCUs)
  fail closed and refuse `--verified`.

## Per-body native verdicts

Every natively lowered function (and every `.oakasm` unit) is checked by the
assembler verifier against its Oak body and assigned one of four verdicts:

| Verdict | Meaning | Accepted by `--verified`? |
| --- | --- | --- |
| `proven` | The emitted assembly and Oak body normalize to one linear/word-level form or are proved bit-for-bit equivalent (including traps, memory writes, and multi-chunk aggregate returns) | **Yes**, provided every summarized callee is also `proven` and no trusted system-effect clause is relied on |
| `witness-checked` | Fixed witness inputs matched, but symbolic proof did not close (e.g. node budget exceeded) | **No** |
| `trusted` | The body reaches outside the verifier's modeled subset (e.g. unmodeled vector/system instructions, indirect calls, path budget exceeded) | **No** |
| `mismatch` | A concrete input makes the machine code and Oak body disagree (a bug in lowering or assembly) | **Fails every native build** |

A `proven` verdict that fired an algebraic spelling rule notes it explicitly
(`[using spelling rules: ...]`), and a body whose system instructions were
checked only for order and operands reports that explicitly so `--verified`
holds it back.

## Compositional native validation

Validating large call graphs by inlining every callee into every caller causes
exponential blow-up on diamond DAGs. Oak's native validator uses **two-tier
compositional call summaries**:

1. **Tier 1 (abstract summary)**: for a pure callee, the validator treats the
   call as an uninterpreted function application on both sides (Oak and machine
   code), proves the caller's surrounding code and arguments match, and records
   the callee in `Verdict.Callees`. Deep call DAGs validate in linear time.
2. **Tier 2 (body-expansion fallback)**: if Tier 1 does not prove the caller —
   for example, because an optimization elided redundant work relying on the
   callee's internals, or to confirm a concrete `mismatch` — the validator
   expands the callee's Oak body and checks the combined semantics.

In `--verified` builds, `proven` verdicts are closed to a fixpoint over
`Verdict.Callees`: if `main` is `proven` relative to a helper `clamp_byte`,
`main` is accepted only if `clamp_byte` is also `proven` (otherwise `main` is
refused as `proven, resting on a callee that is not proven`).

```oak
// A clean, closed program in the verified native subset:
// `clamp_byte` is proven on its own and summarized compositionally for `main`.
clamp_byte: (x: u32): u32 = x > u32(255) ? u32(255) | x

combine: (a: u32, b: u32): u32 = clamp_byte(a) + clamp_byte(b)

main: (): i32 {
  combine(u32(300), u32(10)) == u32(265) ? i32(0) | i32(1)
}
```

## The proof cache (`$OAKPROOFCACHE`) and `--verify-fresh`

Two caches live under `$OAKPROOFCACHE` (defaulting to `$OAKCACHE/proof/`):

- `$OAKPROOFCACHE/verdict/`: per-body native validation verdicts (`<key>.verdict`).
- `$OAKPROOFCACHE/solver/`: the compiled Oak solver executable used by `oak prove`.

Each verdict key is a SHA-256 over the compiler executable's own bytes, the
lowered assembly, the inlined Oak body, all source-reachable and direct
machine-call (`bl`/`call`) callees, declarations, layouts, and target ABI.
Versioned verdict records store the exact `Callees`, `Rules`, and
`SystemEffects` metadata; legacy or malformed records are rejected.

**Ownership and permissions**: every directory from `$OAKPROOFCACHE` down to an
entry is created mode `0700`. Before reading a verdict or running the cached
solver, Oak checks that each path component is owned by the current user, not
group- or world-writable, and not a symlink. Any check failure logs a warning on
stderr and falls back to fresh verification without writing to the untrusted
directory.

**Important trust boundary**: the proof cache is a **local development cache**,
not a cryptographic proof certificate. Anyone who can write `$OAKPROOFCACHE` as
your user controls cached verdicts. For CI release gates and audits, always
bypass the cache:

```sh
oak build --verified --verify-fresh -o release-app app.oak
OAK_VERIFY_CACHE=0 oak build --verified -o release-app app.oak
OAKPROOFCACHE=off oak prove laws.oak
oak clean --cache
```

## Trusted Computing Base (TCB)

A proof about an Oak program is worth the weakest hop beneath it. The table
below states honestly what is mechanically proved or independently checked today,
and what remains trusted or assumed (summarized from
[126-verification-chain.md](../spec/126-verification-chain.md) and
[targets.md](../targets.md)):

| Layer | Proved or independently checked | Trusted or assumed |
| --- | --- | --- |
| **Frontend (parser, type/borrow/effect checker)** | Refined decision procedures in Lean (`Oak.TypeLatticeRefinement`, `Oak.PatternAnalysisRefinement`, `Oak.LiteralFitRefinement`, `Oak.AlignmentFactRefinement`, `Oak.ModulesRefinement`); proved models for typestate, protocol conformance, quorums, effects, and UTF-8 | Parser, syntax rewrites, module loader beyond the refined model, and Go checker code outside refined procedures |
| **Theorem prover (word-level, exhaustive, ROBDD)** | Default `--solver oak --cross go` independently cross-checks verdicts and BDD node counts between Oak and Go implementations; `Oak.LoweringRefinement` and `Oak.FloatLoweringRefinement` relate shared lowering subsets to extraction; `--witness` checks compiled execution on finite domains | Go and Oak term lowerers outside the refined subset; unproved Go/Oak implementation correspondence beyond pinned corpus tests |
| **SAT + LRAT certificate rung (`--solver sat`)** | Untrusted SAT solver; every UNSAT proof is formula-bound and checked by two independent kernels (Go + Oak); Oak's LRAT checker (`Oak.LRATRecordSoundness`, `Oak.LRATBoundRecord`) and SAT model checker (`Oak.SATModelSoundness`) are proved from extracted Oak; `Oak.TseitinCNF` covers raw gate clauses | Source-to-CNF lowering correspondence, DIMACS formatting, and compiled execution of the checking kernels (outside the proved ARM64/RV64 native guard slices) |
| **Native translation validator (`--native`, `--verified`)** | Per-body semantic equality against Oak source; compositional callee fixpoint closure; `Oak.AssemblerCalleeIdentity` and `Oak.OptIRMachineCallIdentity` pin static callee identity; audit-only native equality CNF certificates for closed scalar bodies | Verifier Go implementation itself; spelling-rule Go matchers (algebra proved in Lean, matchers unproved); bodies marked `witness-checked` or `trusted` (rejected by `--verified`) |
| **ISA semantics and encoding (AArch64, RV64)** | `Oak.ArmASL` proved against Arm's Sail ASL (and pinned to Sail-generated Lean); `Oak.SailRiscVBridge` bridges 53 RV64 semantics and 30 encoding theorems; encoding tables generated from Arm ISA XML / `riscv-opcodes` and differentially tested against `llvm-mc` / GNU `as` and host silicon (565 bodies × 60 inputs) | Unmodeled instructions (fail closed to `trusted`); system-level MMU, traps, exceptions, and full weak-memory hardware execution |
| **Object & executable linker (`--link oak`)** | AArch64 direct `B`/`BL` relocation patch proved; differential execution of linked ELF and Mach-O binaries against C-linked builds | ELF and Mach-O container writers, layout/linking logic outside proved patches; XNU/Linux loader, dyld, ad-hoc code signing, OS kernel, and silicon hardware |
| **Verdict cache (`$OAKPROOFCACHE`)** | Owner/mode `0700`/no-symlink checks; SHA-256 keying over compiler binary, assembly, source, and callees | Local filesystem integrity under the current user (bypass with `--verify-fresh` for auditable builds) |
| **C backend & non-native targets** | Refined C prelude helpers (`Oak.ArithmeticRefinement`, `Oak.ConversionRefinement`, memory-order maps) translation-validated through the assembler verifier on AArch64 and RV64; differential execution against the interpreter | C emitter outside refined helpers; external C compiler (`cc`/`clang`/`gcc`/`zig`), system libc/wasi-libc, and runtime host |
