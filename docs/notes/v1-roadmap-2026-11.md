# Oak v1: what remains

Opened 2026-11-28. This note sequences the work between the first 0.x release
and v1.0, and lists the decisions that only the project can make. It builds on
the [production plan](production-arm64-wasm-2026-11.md), whose gates G1–G9 it
reuses unchanged, and on [STABILITY](../spec/STABILITY.md) (what will stay),
[STATUS](../spec/STATUS.md) (what exists) and [RELEASING](../RELEASING.md).
Sizes are estimates: **S** is a few days, **M** one to two weeks, **L** several
weeks or more.

## What v1 promises

v1.0 is a compatibility promise, not a feature count.

- **Frozen means frozen.** After 1.0 a frozen surface changes only with a
  migration note, never within a minor version of a module that depends on it
  ([STABILITY](../spec/STABILITY.md) §"The three marks"), and a breaking change
  needs a new major version. Before 1.0 a breaking change bumps only the minor
  version ([82-package-semver](../spec/82-package-semver.md) §2).
- **The surfaces.** The language surfaces v1 includes, the command line
  (commands, flags, exit codes), the standard library API and the `oak.mod`
  format ([RELEASING](../RELEASING.md) §"Versions").
- **The targets.** darwin/arm64 and linux/arm64 executables, and WebAssembly
  through WASI preview 1, as in the production plan.
- **The gates.** Every production gate G1–G9 holds on the release commit.
- **The cut.** Every surface v1 includes is frozen. Every surface it leaves out
  is marked direction and named in the release notes.

Not part of the v1 promise unless a decision below says otherwise:

- the verified native profile, which the production plan deliberately keeps
  out of its gates;
- the type-system audit's proof items T4–T6;
- the self-hosted solver's own v1 (gates S01–S15);
- the Lean correspondence and proof-composition gates of the
  [architecture consolidation](architecture-consolidation-2026-10.md);
- amd64, RV64 and the freestanding boards;
- WASI preview 2 and the Component Model;
- a package registry. There is none by design: dependencies are archives
  pinned by sha256 ([83-modules](../spec/83-modules.md)), and a lock file is
  "direction (not part of v1)" (§11).

## Where v1 stands (2026-11-28)

| Gate | State | Left for v1 |
| --- | --- | --- |
| G1 Target CI | `arm64-hosts.yml` covers both ARM64 hosts, and the WASI job runs Wasmtime and Node. The darwin host job timed out until its tests were sharded (40d9417e) and the solver's peak memory dropped from 14.6 to 3.4 GB (#827). | Green on the newest commit and nightly, run after run. |
| G2 Agreement | CI checks the `c` and `wasip1` lanes. All eight lanes agree on the 82-program corpus locally (0 disagreements), and #830 runs every lane on both hosts. | #830. Also the direct `core/wasm32` emitter's refusals, 36 of 82, if core modules are in v1. |
| G3 Known failures | No known failures. One exclusion remains: the unrestricted native solver build, which exceeds its 45-minute limit. Validating `cnf_emit_binary` and `cnf_emit_mux` takes about 17 minutes each. | Fit that build inside its limit and empty the list. |
| G4 Releases | The draft-release workflow is in place (#813); v0.1.0 waits on CI. | A license before any release is published. |
| G5 Compatibility | 7 surfaces frozen, 22 stabilizing, 4 direction. No release notes exist yet. | Record promotions and breaking changes in each 0.x release, then freeze the v1 set. |
| G6 Hosted runtime | Arguments, environment, stdio, files, clocks, entropy and memory follow one deterministic pattern on all three targets (#817, #818). | Capability-scoped preopens in `oak run` for WASI, the test runner's run-twice determinism and allocation-failure helper, and checked UTF-8 views. |
| G7 Standard library | `bytes`, `bitset`, `endian`, `buffer` and `array_list` are qualified packages, marked stabilizing. The v1 cut is direction. | `Option` → `Optional`. The rest of the flat prelude cut into packages. 199 library loops are outside the strict profile. |
| G8 Diagnostics and tooling | 122 stable codes. DWARF through the C path (#828). Language server hover, definition, symbols and semantic tokens, plus completion (#829). | About 300 type-checker sites still use `OAK-T0000`, and eight categories have a fallback code. Misspelled type names in annotations go unreported. Natively lowered bodies carry no line information. |
| G9 Performance | The checkpoint example gates repeated WASI reads. BDD memory and throughput are benchmarked (#827). | Compiler, runtime and solver thresholds in CI. The [performance checklist](../checklists/performance.md) still calls benchmark CI "explicitly not a gate"; this needs reconciling with G9. |

## The releases

### v0.1.0: the first release (in flight)

| Item | Gate | Size | State |
| --- | --- | --- | --- |
| Merge the open pull requests (#822, #826–#830) | G1–G3, G8 | S | CI |
| Tag a commit where the host tests pass on both ARM64 hosts | G1, G4 | S | Waiting on #827 |
| Draft release notes that name the exclusion and state that there is no license yet; the draft stays unpublished | G4, G5 | S | |

**Exit:** the tag exists, both archives are qualified, and the draft release
carries the notes.

### v0.2: hardening

Every gate except G5 and G7 holds, and the known-failure list is empty.

| Item | Gate | Size | Notes |
| --- | --- | --- | --- |
| Fix the C backend: an integer match whose default arm binds a name (`n ? 0 => 10 \| other => other + 1`) emits an undeclared C identifier | G2 | S | Reproduced on `specification` 2026-11-28; first reported in the [Wasm roadmap](wasm-wasi-browser-2026-09.md) |
| Unrestricted native solver build within its per-run limit | G3 | L | Native candidate validation dominates the build |
| Stable codes for the remaining type, borrow and effect diagnostics | G8 | M | About 300 sites, starting with the most frequent |
| Report an unknown type name where the annotation spells it | G8 | M | Needs scope tracking: type parameters take the same path today |
| Standard library under the strict profile | G7 | M–L | 199 loops; `oak vet` shows them to users |
| Type-system audit T1–T3 | G3 | L | Separating identity from unification, binder-scoped generalization, and the typing and authority matrix ([audit](../type-system-v1-audit.md)) |
| Performance thresholds in CI | G9 | M | Gate on deterministic measures (allocations, peak memory, node counts). Report wall time with a wide tolerance |
| DWARF for natively lowered bodies, or leave them out of the v1 DWARF promise | G8 | M | |
| The G6 leftovers listed above | G6 | M | |
| Nightly fuzzing stays clean; add targets beyond the frontend | G3 | S–M | The four frontend targets run nightly (#822) |
| v0.2 release notes record promotions and breaking changes | G5 | S | First use of the policy |

### v0.3: the v1 cut

This release decides what v1 contains, implements that cut, and ships it to
the consumers whose use starts the freeze clock.

| Item | Gate | Size | Notes |
| --- | --- | --- | --- |
| Standard library steps 1–3: migrate `Option` to `Optional`, cut the flat bytes and collections into qualified packages, and generate package documentation with the public contract | G7 | L | [75-standard-library](../spec/75-standard-library.md) §17 |
| Steps 4–6 for the packages v1 includes: view and span algorithms, bounded storage, text and codecs, the constraint vocabulary, and allocator-backed conveniences | G7 | L | Each package meets §16's admission list |
| Assign every surface in STABILITY to v1 or to direction | G5 | S, then M | The four direction surfaces (parameterized effects, measured constants, `Launch` test targets, IO beyond the port) default to staying out |
| Settle the resource and ownership items that change source syntax, or defer them past v1 | G5 | L | Multi-region records, borrowed aggregates across calls, array-element provenance, partial moves, destructors ([resources roadmap](roadmap-authority-resources.md)) |
| Modules: reconcile the two visibility statements in 82-package-semver (only `pub` is projected, against "every declaration is public" from before `pub` existed), then freeze the `oak.mod` format | G5 | S–M | |
| Review the command line for freezing: commands, flags, exit codes | G5 | S–M | The clix migration (#808) already retired the single-dash flags |
| Wasm: linear memory in the direct emitter (W3), or keep `core/wasm32` out of v1 | G2 | L or S | 21 of the 34 refusals need memory. The `wasi/wasm32` interface version and ABI also need a decision |

**Exit:** STABILITY lists the v1 set, the library cut is implemented, and the
package documentation is generated.

### v1.0-rc: the freeze

STABILITY lets a surface go from stabilizing to frozen only after a second
project (Oak OS and the database count) has used it for a release without a
change to its shape. So at least one release, v0.3, must reach those consumers
before a release candidate.

| Item | Gate | Size |
| --- | --- | --- |
| Promote the v1 surfaces to frozen, each with its spec file's `## Changes` section | G5 | M |
| Add the license | G4 | S |
| Sign and notarize the macOS archives, if decided | G4 | S–M |
| Documentation: a language reference from the spec, a tutorial (`book/`), generated library API docs, and a migration guide from 0.x | G5, G7 | L |
| Security pass: fuzzing, the hostile-input tests §16 asks of parsers, codecs and storage, and release-artifact integrity | G3 | M |
| A release candidate used by Oak OS and the database for one cycle | G5 | M |

**Exit:** the release candidate passes every gate, and its consumers need no
change to a frozen surface's shape.

### v1.0

Tag it and publish it. From here on, a breaking change to a frozen surface
needs a major version.

## Parallel tracks

These continue alongside v1 and are not its gates unless decided otherwise.

| Track | Where | State |
| --- | --- | --- |
| Verified native profile | [production plan](production-arm64-wasm-2026-11.md) | Deliberately not a gate |
| Type-system proofs T4–T6 | [audit](../type-system-v1-audit.md) | The audit calls ARM64 and RV64 refinement release gates for its own v1 contract |
| Self-hosted solver v1 | [solver roadmap](selfhost-solver-v1-roadmap.md) | No gate complete. S10 must choose between Go-independent source admission and a named checked-input engine |
| Architecture consolidation A3–A7 | [consolidation](architecture-consolidation-2026-10.md) | LRAT kernel contract, type identity, native-generation separation, Go seed replacement, cross-target proof composition |
| Wasm W1, W2, W4, the browser playground and the Component Model | [Wasm roadmap](wasm-wasi-browser-2026-09.md) | W1 partial; the rest planned or research |
| amd64, RV64, the boards | [targets](../targets.md) | Status unchanged |

## Decisions

1. **License.** It blocks publishing any release, v0.1.0 included.
2. **What v1 proves.** Either v1 is the production bar (G1–G9) and the proofs
   stay a parallel track, or the audit's full contract (T4–T6, with ARM64 and
   RV64 refinement) gates v1. Recommended: the production bar, with the proof
   tracks' state stated in the release notes.
3. **Wasm in v1.** Recommended: WASI preview 1 through the C backend is v1's
   Wasm, and `core/wasm32` stays direction until W3 lands.
4. **Platforms.** ARM64 archives only, as today, or linux/amd64 too. CI
   already tests amd64.
5. **The four direction surfaces.** Recommended: they stay out of v1.
6. **Strict-profile library loops (199).** Recommended: refactor in v0.2.
7. **Unknown type names in annotations.** Recommended: report them in v0.2.
8. **Performance gating.** G9 asks for thresholds in CI; the checklist says
   benchmark CI is not a gate. Recommended: gate on deterministic measures and
   report wall time.
9. **macOS signing and notarization** of the release archives.
10. **The solver's S10 boundary**, only if the self-hosted solver ships as
    part of v1.

## Risks

- **macOS CI capacity.** The darwin host job takes one to two hours and pull
  requests queue behind it. Sharding and the memory bound help. Larger runners
  or fewer pull-request darwin runs would help more.
- **Specification velocity.** STABILITY describes about a hundred commits a
  day. Freezing needs change control: for example, a CI check that a change to
  a frozen surface adds a `## Changes` entry.
- **One production compiler.** The Go bootstrap is the only implementation
  that ships. Self-hosting is a parallel track.
- **Verification cost.** Native validation dominates some builds (the
  unrestricted solver build) and is sensitive to host memory, as the darwin
  runner showed.

Update this note as releases ship, citing the commit or pull request.
