# Replacing Lean with Oak-native proofs: v1.0.0 readiness review (`replace-lean`)

Snapshot `specification` @ `6152059b`; reproductions re-run with `$OAK_HEAD` (`40d236d3`).
Lean was not built or run (`lake build` is excluded by the brief); every number about the Lean
corpus is a static measurement, with the method and error bars in Appendix B.

Reading guide: sections 1 to 8 follow the brief. The assignment's seven questions are answered in
Appendices A to G (dependency map, census, native state, gap, design options, migration plan,
risks). The findings cite them.

## 1. Scope covered

Read:
- `spec/lean` in full by script (901 files), and by hand: `Borrowing`, `PatternAnalysisRefinement`,
  `Stdlib/VarintLaws`, `Stdlib/VarintExtracted`, samples of `ArmDecoderClassification`,
  `ArmDecoderPartition`, the two fixture files, the top-level drivers, and 80 randomly sampled
  theorems (signature and proof head).
- `prove/prove.go`, `prove/lean.go`, `prove_cmd.go` (flags), `asm/theorem.go` and `asm/loops.go`
  (headers), `repl/leancheck.go` (entry points), `spec/oak/*.oak` (`patterns`, `sums`,
  `extents_lean`, the three `stdlib_*` packages), `spec_laws_test.go`, `spec_solver_test.go`,
  `typechecker/lattice_refinement_test.go`.
- `docs/spec/125-verification.md` (sections 1 to 5, 6 tables, 7), `126-verification-chain.md`
  (labels), `85-discipline.md` (recursion, loops), `20-types.md` section 12 (refinement types),
  `STATUS.md`, `STABILITY.md`; notes `provers-2026-09`, `proof-chain-audit-2026-09`,
  `quint-lean-2026-11`, `formal-methods-performance-2026-09` (numbers only).
- The finished reviews `borrowing-ownership.md`, `adt-patterns-records.md`, `stdlib-core.md`
  (their verification sections), and the oak-80 digest.

Ran:
- A two-stage static census (`$WORK/census.py`, `$WORK/analyze.py`, `$WORK/extra.py`) over
  `spec/lean`, and the declaration counter over the five other Lean trees.
- `$OAK prove` over all 21 packages of `spec/oak` (timed), and 14 probe programs
  (`$WORK/probes/`); every reproduction quoted below was re-run with `$OAK_HEAD`.
- Read-only `gh run list` / `gh run view` for `formal.yml` (100 runs, one job breakdown).

Not done: no Lean elaboration (so no axiom lists, no per-file Lean timing); `kernel-checked-bitwise-bundle.md`
and `source-bitwise-proof.md` were not read; the Sail bridges (`spec/sail/lean`, `spec/lean-sail*`)
were only counted; `prove/solver/*.oak` was sized, not reviewed (that is `prove-engine`'s).

Corrections to numbers in the brief and the digest (all verified):
- `spec/lean` is **901 files, 139,497 lines**. The "1,020 files, 178k lines" figure is every
  `.lean` file in the repository: 1,079 files, 178,176 lines (`spec/sail/lean` 46 files, 830
  theorems; `spec/lean-sail*` 55 files, 527 theorems; `experiments/verification-poc/proof` 51
  files, 436 theorems; 6 other files).
- 11,261 theorems (digest: "about 11.2k"). Generated closed checks are **6,175**, not 4,756: the
  ArmDecoder batches (4,756) plus `NativeBitwiseImageFixtures.lean` and
  `NativeBitwiseObjectFixtures.lean` (1,419, rendered by `tools/native_*_fixtures/render_lean_fixtures.py`).
  Hand-written theorems: **5,086**.
- "130 test files call lake or lean": 130 `*_test.go` files read files under `spec/lean`; about 90
  invoke `lake` or `lean`; at least 51 only read Lean source text. 141 files touch Lean in either way.
- Confirmed as stated: Lean 4.33.1, 24 `*Refinement` modules, 61 `Stdlib/*Laws`, 22 + 11
  `*Extracted` modules, no Mathlib.

## 2. What is solid

- **The Lean corpus is self-contained and hole-free by text.** Imports are `Oak` (1,815), `Std`
  (42), `Lean` (5), `Init` (5); no Mathlib, Batteries or Aesop; no `sorry`, no `admit` tactic, no
  `axiom` declaration; 212 `#print axioms` audits in 10 files. A replacement therefore competes
  with Lean core and `Std`, not with Mathlib.
- **The native prover fails closed on everything I gave it.** A view parameter, a data-dependent
  loop, a generic theorem and 32/64-bit multiplication all come back `open` or with a diagnostic
  and an accurate reason, never as a wrong `decided` (probes p2, p3, p4a, p5; Appendix C).
- **The native law suite is green and fast.** 21 packages, 264 declared theorems, 277 result
  rows: 274 `decided`, 3 `open` (the three division/scale laws that are left to Lean on purpose).
  46 s wall for the whole suite on a machine with load average 24; 19 of 21 packages under 2.6 s.
  Every bit-level row reports that the Go and Oak engines agree.
- **Fixed arrays, records and sums are already first-class at the bit level** (`[8]u32` xor law
  decided in 1,153 nodes, probe p8).
- **A certificate kernel exists for one rung**: LRAT, in Go (`internal/lrat/lrat.go`, 617 lines)
  and Oak (`prove/solver/lrat.oak`, 298 lines), both required to accept.
- **An inductive loop argument already exists natively**, in the translation validator: loop
  events with fresh symbols, a continue condition and a one-iteration step (`asm/loops.go:3-24`,
  justified by the Lean theorem `Oak.AssemblerSemantics.whileFuel_coupled`). The native proof
  system can reuse it (Appendix E).
- **Refinement types are in the language** (`Name: type = Base where pred`, refined returns as
  postconditions, refined parameters as hypotheses; `20-types.md:881-975`). The recommended design
  grows from them.

## 3. Findings

### F1. The proof claims rest on Lean; the native corpus is small and entirely finite-domain
**high · CONFIRMED · head: unchanged**

- `docs/spec/STATUS.md`: 191 feature rows; 104 carry `P ✓`, and 96 of those (92%) cite Lean in
  their notes; 8 cite a native proof. Of 138 rows with any M, P or R mark, 117 cite Lean. Of 42
  rows with an R mark, 40 cite Lean.
- Lean: 11,261 theorems, 5,086 of them hand-written, in 424 hand-written files (about 99.6k
  lines); 33 more files (15.7k lines) are extracted from Oak and 444 are generated checks.
- Native: 264 theorems in 21 packages, 1,442 lines. Every one is over fixed-width scalars, fixed
  arrays, small records or sums.
- Overlap: 133 native theorems share a name with a Lean theorem (18 more by stem). That is 2.8% of
  the 4,821 distinct hand-written Lean theorem names.

Why it matters: the maintainer's v1 direction is that Oak's own types and proofs replace Lean.
Measured by statements, about 3% of the hand-written corpus has a native counterpart today, and
the counterpart is usually a bounded instance (F7).

### F2. Sixty percent of the hand-written Lean theorems are about a model, not the implementation
**high · CONFIRMED (static) · head: unchanged**

Classifying each hand-written theorem by what its file is about (`$WORK/extra.py`, import closure):

| Basis | Files | Theorems |
| --- | ---: | ---: |
| Over the Lean extraction of production Oak code (imports an `*Extracted` module; upper bound) | 172 | 2,026 |
| Hand-written model | 229 | 2,631 |
| Transliteration of a Go decider (`*Refinement`) | 23 | 429 |
| Generated closed checks (ArmDecoder, fixtures) | 444 | 6,175 |

The link from a model or transliteration to the Go implementation is a test that renders a few
sample points from the live Go function and requires the exact line to appear in the Lean file
(`typechecker/lattice_refinement_test.go:19-91`: 12 types and 14 orderings). The project's own
definition of "proved" says so (`126-verification-chain.md:12-14`: "a Lean theorem over the same
definitions the implementation transliterates, with the transliteration pinned by a test"). The
corpus holds 1,058 `example`s, 1,016 of them closed checks; the pins are among them.

The two finished reviews show the consequence: five memory-safety holes in the borrow walker that
the twelve borrowing models do not describe, and three match miscompiles that neither
`PatternAnalysisRefinement` nor `spec/oak/patterns.oak` could see.

Why it matters: porting these 3,060 theorems to a native prover as they stand would reproduce the
same blind spot at a large cost. The plan has to change what the theorems are about (Appendix E,
"Binding proofs to the implementation"), not only what checks them.

### F3. The native prover has no way to state or prove anything unbounded
**high · CONFIRMED · head: reproduces**

76% of the hand-written Lean theorems (3,882 of 5,086: classes R, A, I, H in Appendix B) quantify
over unbounded data. Natively:

```oak
// p3_view_param.oak
count_zero: (xs: []u8): u32 {
  n: u32 = 0
  i: u32 = 0
  while i < len(xs) {
    n = xs[i] == u8(0) ? { n + u32(1) } | { n }
    i = i + u32(1)
  }
  n
}
count_le_len: theorem (xs: []u8) { count_zero(xs) <= len(xs) }
main: (): i32 = 0

// p4a_loop_u32.oak
sum_to: (n: u32): u32 {
  s: u32 = 0
  i: u32 = 0
  while i < n {
    s = s + i
    i = i + u32(1)
  }
  s
}
gauss: theorem (n: u32) { n > u32(60000) || n == u32(0) || sum_to(n) * u32(2) == n * (n - u32(1)) }
main: (): i32 = 0

// p5_generic.oak
id[T]: (x: T): T = x
id_law[T]: theorem (x: T) { id[T](x) == x }
main: (): i32 = 0

// p9_rec.oak
fact: (n: u32): u32 = n == u32(0) ? u32(1) | n * fact(n - u32(1))
fact5: theorem () { fact(u32(5)) == u32(120) }
main: (): i32 = 0
```

```text
$ oak prove p3_view_param.oak
open      count_le_len: parameter xs: []u8 is not a finite scalar, enum, or record type; stated for Lean
          (bit-level: parameter xs: []u8 is not a fixed-width scalar, record, or sum type)
$ oak prove p4a_loop_u32.oak
open      gauss: parameter n: u32 is not a finite scalar, enum, or record type; stated for Lean
          (bit-level: the body has a data-dependent loop)
$ oak prove p5_generic.oak
error[OAK-V0001]: 2:1: theorem id_law: a theorem is monomorphic; state it at the types it is about
$ oak prove p9_rec.oak
error[OAK-D0101]: 1:54: recursion through [fact] consumes stack frames without a static bound
```

- Quantifiers inside a body range over `Bool`, 8- and 16-bit integers and payload-free sums only
  (`125-verification.md:52-54`).
- Non-tail recursion is an error in every profile, and `oak prove` enforces it, so a recursive
  specification function cannot be written even for proof purposes.
- Recursive data does not exist as a working feature (adt-patterns-records F7; F4 below).
- The spec says the same: "then an inductive prover, which is what the unbounded laws ... need"
  (`125-verification.md:1367-1369`).

Why it matters: this is the gap between "decides bit-level facts" and "replaces Lean". Its parts
are listed in Appendix D.

### F4. `oak prove` overflows the Go stack on a theorem over a recursive sum type
**medium · CONFIRMED · head: reproduces**

```oak
Nat: type = Z | S: Nat
is_zero: (n: Nat): Bool = n ? | .Z => true | .S(m) => false
plus: (a: Nat, b: Nat): Nat = a ? | .Z => b | .S(m) => Nat.S(plus(m, b))
plus_zero: theorem (n: Nat) { plus(n, Nat.Z) == n }
main: (): i32 = 0
```

```text
$ oak prove p1_recursive_adt.oak
runtime: goroutine stack exceeds 1000000000-byte limit
fatal error: stack overflow
... typechecker.(*TypeChecker).ADTVariants(...)   typechecker/equality.go:152
    prove.domainSize(...)                         prove/prove.go:288
    prove.domainSize(...)                         prove/prove.go:296   (repeats)
exit 2, 520 lines of trace
```

`domainSize` recurses into a variant's payload type with no visited set (`prove/prove.go:288-303`).
`oak build` accepts the same file and emits C that does not compile (`field has incomplete type
'struct oak_Nat'`), which is adt-patterns-records F7 with a second crash site. The discipline
check also accepts `plus`, a non-tail recursion (effects-discipline-memory F12).

Why it matters: a crash with a Go trace on a program the front end accepted, in the tool that is
meant to carry v1's verification story; and the direct evidence that inductive data is absent.

### F5. Linear arithmetic with division, and multiplication, are out of reach of both native engines
**medium · CONFIRMED · head: reproduces**

```text
$ oak prove spec/oak/extents_lean.oak
open      midpoint_under_bound_3: ... (bit-level: the Oak solver's path falsifies only the abstraction
          of an uninterpreted operation; the claim holds at it)
open      div_bound_scaled_512: ... (bit-level: the Oak solver exceeded its node budget)
decided   div_bound_under_length_512: at the bit level (1268708 BDD nodes ...)
open      scaled_under_bound_512: ... (bit-level: the Oak solver exceeded its node budget)

$ oak prove --solver sat p2_wide_mul.oak          # 4 min 22 s wall, 185 s CPU
open      mul_comm32: ... the certificate rung gave no verdict (the solver gave up (s UNKNOWN 3 1802901))
open      mul_comm64: ... the certificate rung gave no verdict (the solver gave up (s UNKNOWN 7))
decided   add_assoc64: at the bit level (183931 BDD nodes); the certificate rung agrees (an LRAT certificate of 165040 steps ...)
open      distrib16: ... the certificate rung gave no verdict (the solver gave up (s UNKNOWN 3 752801))
```

```oak
// p2_wide_mul.oak
mul_comm32: theorem (x: u32, y: u32) { x * y == y * x }
mul_comm64: theorem (x: u64, y: u64) { x * y == y * x }
add_assoc64: theorem (x: u64, y: u64, z: u64) { (x + y) + z == x + (y + z) }
distrib16: theorem (x: u16, y: u16, z: u16) { x * (y + z) == x * y + x * z }
main: (): i32 = 0
```

With the default solver the same three rows are `open` after 4.5 s ("the Oak solver exceeded its
node budget").
No linear-arithmetic procedure exists in the tree: no non-test file under `asm`, `prove`,
`prove/solver`, `typechecker`, `opt` or `optir` matches `Fourier`, `omega test`, `Presburger`,
`simplex` or `linear arithmetic`. In Lean, 1,148 hand-written theorems (22.6%) call `omega`.

Why it matters: 14.4% of the hand-written corpus has linear arithmetic as its hardest
requirement, and the three `open` rows of the native suite are the only reason `spec/oak` needs
Lean today. Both gaps have small, certificate-friendly fixes (Appendix E: `lia`, `ring`).

### F6. No lemma reuse, no persisted certificate, no proof cache
**medium · CONFIRMED · head: reproduces**

```oak
low_bit_small: theorem (x: u64) { (x & u64(1)) <= u64(1) }
uses_lemma: theorem (x: u64, y: u64) { !low_bit_small(x) || ((x & u64(1)) + (y & u64(1))) <= u64(2) }
```

Both rows are `decided` independently; the call to `low_bit_small` is inlined and decided again.
A proved statement cannot be assumed at a term, so nothing proved once makes a later, larger
statement cheaper. `oak prove` persists nothing but the compiled solver binary
(`oaksolver.go:695-763`); LRAT certificates are produced and checked in-process and discarded;
every run re-decides every row. In Lean, 1,427 hand-written theorems contain `have` steps and
1,522 rewrite with earlier facts (`rw`).

Why it matters: lemma reuse is what makes a 5,000-theorem corpus tractable, and a certificate
cache is what makes it fast. Neither can be retrofitted into the status vocabulary after 1.0
without care (section 4).

### F7. Agreement between a Lean law and its native restatement is a naming convention
**medium · CONFIRMED · head: unchanged**

- `TestSelfHostedLaws` (`spec_laws_test.go:16-43`) checks that each `spec/oak` file decides.
  Nothing compares a native statement with the Lean statement of the same name. The mapping lives
  in doc tables (`125-verification.md:1047-1075`).
- Eight Lean files are fully paired by name (`TypeLattice` 22, `Effects` 10, `RecordShape` 9,
  `GeneralizationSafety` 9, `PatternAnalysis` 8, `ADTSemantics` 6, `Exhaustiveness` 5,
  `EffectRows` 2). In each the native statement is over a bounded universe (for patterns, 8-case
  bitsets: `spec/oak/patterns.oak:1-12`) while the Lean one is over arbitrary types and lists. I
  found no written cutoff argument (why eight cases suffice) in the law files or in
  `125-verification.md` section 6.
- The library laws are bounded more severely: `sort` is stated natively for pairs of `u8`
  (`spec/oak/stdlib_sort/main.oak`), in Lean for every array below 2^31 elements.

Why it matters: "delete the Lean file when a native theorem of the same name is green" would
silently weaken the claim. The deletion rule in Appendix F requires either statement identity or a
recorded cutoff or use-site argument.

### F8. The stable CLI and the status vocabulary name Lean
**high (freeze) · CONFIRMED · head: unchanged**

- `prove_cmd.go:33`: "discharge the package's theorems: decided, proved by Lean, refuted, or open".
- `prove_cmd.go:48-50`: `--lean`, `--check`, `--lean-binary`. `build_cmd.go:53`: `oak build --lean`.
- `prove/prove.go:487-499`: every undecided row ends "; stated for Lean", including runs that never
  touch Lean (see the outputs in F3).
- `125-verification.md:248-249`: `proved` means "Lean checked the statement"; `open` means "awaits
  its Lean proof". Exit status 0 requires every row `decided` or `proved`.
- `internal/envcmd/envcmd.go:54`: `OAK_LEAN_DIR`. REPL: `:lean`, `:lean check` (`repl/repl.go:507`).
- `STABILITY.md` has no row for `theorem`, `oak prove`, its statuses or the Lean projection.

Why it matters: v1 freezes the CLI. If these names freeze, removing Lean in 1.x breaks the
promise; if `proved` freezes with the meaning "Lean accepted", the native kernel has no word left.

### F9. The spec's stated direction keeps Lean as the proof host of the native kernel
**medium · CONFIRMED · head: unchanged**

`125-verification.md:1365-1366`: "proof certificates — a small checking kernel (clausal steps and
equational rewrites) proved once in Lean"; `:1441`: "checker proved once in Lean validates it".
Today that is real: the Oak LRAT checker's soundness is a Lean theorem over its extraction
(`Oak.LRATRUP.production_rup_entails`, `125-verification.md:283-290`), and the solver/CNF/LRAT
area is 739 hand-written theorems in 76 files.

Why it matters: under the new direction the kernel's soundness argument needs a new home. That is
the bootstrapping decision in section 8 (question 2) and Appendix G.

### F10. The Lean gate does not keep pace with the commit rate, and the Lean estate is still growing
**medium · CONFIRMED (CI data, read-only `gh`)**

- Last 100 `formal.yml` runs (2026-11-28, 12:45 to 23:48 UTC): 74 cancelled, 18 succeeded, 1
  failed, 7 in progress. On `specification`: 47 cancelled, 6 succeeded. Pushes arrive 2 to 9
  minutes apart; a completed run took 44 to 154 minutes wall.
- Run 46186445200: the `Lean 4` job took 42.0 min, of which `lake build` 6.6 min; "Native
  executable images (fixtures)" took 18.6 min.
- Between the snapshot and the current `origin/specification` (18 commits) `spec/lean` gained
  three new modules (`GlobalBorrowEffects`, `MatchLookahead`, `ReturnedMatchBorrow`); 10 files
  changed, 472 lines added, 36 removed.

Why it matters: "fast" has a concrete baseline to beat (Appendix F, speed targets), and without a
rule that new laws are stated natively first, the porting target moves away faster than it is
approached. CI health itself belongs to `formal-estate`.

### F11. `oak prove <file>` rejects qualified imports
**low · CONFIRMED · head: reproduces · already reported as stdlib-core F6**

```text
$ oak prove qimp/main.oak     # a copy of spec/oak/stdlib_varint/main.oak
oak prove: import: unsupported module "varint"
$ oak prove qimp
oak prove: 4 decided
```

Why it matters here: the migration order puts a `laws.oak` beside every v1 library package; that
needs the file form to work.

### F12. The `proved` rung is described more strongly than it is implemented
**medium · SUSPECTED (the axiom set needs one Lean run to confirm)**

`125-verification.md:1027-1029` says a checked statement's axioms are "the standard three at
most". `CheckWithLean` (`prove/lean.go:89-130`) runs `lean <file>`, maps `error` diagnostics to
statements by line range and upgrades the rest; it audits no axioms (the digest has this). The
projection's script tries `bv_decide`, which the project's own note says is "admitted through
`ofReduceBool`, which adds the Lean compiler to the trusted base" (`provers-2026-09.md:140-141`).
In `spec/lean`, 345 hand-written theorems use `bv_decide` and 44 use `native_decide`.

Confirm with: `#print axioms` on one projected theorem closed by `bv_decide`.

Why it matters for the replacement: for those 389 theorems Lean's trust already includes a
compiled certificate checker, so moving them to native LRAT checking is not a step down in kind.

### Outside my scope
- At head, the first `oak prove` run after a solver rebuild prints C compiler warnings into the
  user's output (`program.c:2184:10: warning: returning 'const void *' from a function with result
  type 'void *'`, `program.c:42880:1: warning: expression result unused`). Owner: `prove-engine` or `cli-dx`.
- `plus` in F4 and a `wrap` function with the self-call inside `Maybe.Just(...)` in a match arm
  pass `--profile strict`. This is effects-discipline-memory F12; no new evidence.

## 4. Freeze risks

| # | Surface | Risk if frozen as is | Decision and recommendation |
| --- | --- | --- | --- |
| R1 | Status words `decided`, `proved`, `refuted`, `open`; exit codes; detail text "stated for Lean" | `proved` means "Lean accepted"; the native kernel has no status; scripts will match on "Lean" | Freeze four tool-neutral statuses: `decided` (a decision procedure settled it and the kernel checked its certificate), `proved` (a kernel-checked proof that uses lemmas, invariants or induction), `refuted`, `open`. Freeze exit codes. Do not freeze detail text; remove "Lean" from it |
| R2 | `oak prove --lean/--check/--lean-binary`, `oak build --lean`, REPL `:lean`, `OAK_LEAN_DIR` | Removing Lean later breaks the CLI promise | Move under an explicitly unstable export surface, listed in `STABILITY.md` as "direction", outside the 1.x promise |
| R3 | Theorem semantics (`125-verification.md` section 2) | Unmarked in `STABILITY.md`; later proof features could conflict | Freeze: body is `Bool`; parameters are universally quantified over their types; a trap on any input refutes; refined parameters are hypotheses. Mark OAK-V0001 (monomorphic only) as a restriction that may be lifted |
| R4 | Clause and kind words for proofs | `requires`, `ensures`, `invariant`, `decreases`, `lemma`, `spec`/`ghost`, `use` are ordinary identifiers today | Reserve them contextually now (a dedicated diagnostic in clause or kind position), so the later proof language adds no breaking keyword. Coordinate with `types-as-proofs` |
| R5 | OAK-D0101 "no non-tail recursion" as a property of all Oak code | Proof-only recursive functions become impossible without an exception | State before the freeze that the rule applies to compiled code; erased specification code will be exempt and termination-checked instead |
| R6 | The Lean projection format (`name_holds`, the `fuel` parameter) | Hand-written Lean proofs "in a module that imports the projection" depend on it | Declare it unstable and say so in `95-extraction.md` |
| R7 | Certificate and proof-cache formats | None exist yet; a first version would be frozen by accident | Version them from the first byte; keep them out of the promise |

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Evidence | Addable compatibly after 1.0? |
| --- | --- | --- |
| Prove a property of a function with a loop over a view or a data-dependent bound | F3 (p3, p4a) | Yes, if R4 reserves the clause words |
| Use one proved theorem inside another | F6 | Yes, with R1 and R4 |
| Recursive data and recursive specification functions | F3, F4 | Yes for erased specification code, if R5 is decided now |
| Generic theorems | F3 (p5) | Yes (lifting a restriction) |
| Arithmetic with `/`, `%` by non-powers of two, and `*` | F5 | Yes (new decision procedures; statuses unchanged) |
| Re-check proofs without re-searching; proofs of dependencies | F6 | Yes |
| Laws beside library packages (`stdlib/*.oak` has no `theorem`) | stdlib-core F6; F11 | Yes |
| A `proved` status that needs no external tool | F8 | No: the meaning of `proved` must be settled before the freeze |
| A crash-free prover on recursive types | F4 | It is a bug; fix before 1.0 |

## 6. Debt and maintainability

- **Three copies of each language-level law**: the Go implementation, a Lean model or
  transliteration, and a bounded Oak restatement (`typechecker/pattern_analysis.go`,
  `Oak.PatternAnalysis*`, `spec/oak/patterns.oak`). Agreement is by pins and names (F2, F7).
- **Two Lean emitters**: `codegen/lean` (4,731 lines of Go) and `prove/solver/lean.oak` (4,317
  lines, 19% of the 23.0k-line self-hosted prover), kept byte-identical by `TestOakLeanAgrees`.
- **444 generated Lean files (49% of files, 55% of theorems)** are closed `rfl`/`decide` checks.
  Lean is used there as a certified evaluator; the fixtures job is the slowest in `formal.yml`.
- **Proof glue dominates the arithmetic proofs**: the most-cited library facts in hand-written
  proofs are word-to-`Nat` bridges (`Nat.mod_eq_of_lt` 409 references, `UInt32.lt_iff_toNat_lt`
  244, `UInt32.le_iff_toNat_le` 175, `UInt32.toNat_add` 174). Class A proofs have a median of 8
  lines and 10,152 lines in total, most of it this glue. A bit-precise native procedure does not
  need it.
- **Library surface inherited from Lean**: 826 distinct core/`Std` names, 9,885 references (`Nat`
  210 names, `List` 200, `BitVec` 116, `Int` 55, `UInt32` 51). A native system needs decision
  procedures that make them unnecessary, or its own proved counterparts.
- **80 `t.Skip` sites mention Lean or lake**: tests that need the toolchain skip without it, so a
  local run can be green without having checked any Lean (183 test functions have "Lean" in
  their name).
- **`prove.domainSize` and `valuesOf`** walk types without a cycle guard (F4).

## 7. Recommended work items

Sizes: S ≤ 2 days, M ≤ 2 weeks, L ≤ 2 months, XL more. Priority assumes the recommended answer
to question 1 in section 8 (v1.0 gates on stages 0 to 2 and the language-guarantee part of 3 and 4).

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| RL-1 | Tool-neutral statuses and an unstable Lean export surface | F8, R1, R2 | `oak help prove` shows no Lean flag outside a group marked unstable; a golden test over `oak prove spec/oak` output contains no "Lean"; `STABILITY.md` has rows for theorem syntax, statuses and exit codes (frozen) and the Lean export (direction) | S | P0 | |
| RL-2 | Reserve proof clause and kind words; state the scope of OAK-D0101 | R4, R5 | A parser test: each reserved word in clause or kind position yields one "reserved for proofs" diagnostic; `85-discipline.md` says erased specification code is exempt | S | P0 | `types-as-proofs` |
| RL-3 | Cycle guard in `domainSize`/`valuesOf` | F4 | `p1_recursive_adt.oak` gives one Oak diagnostic or an `open` row naming the recursive type; no Go trace; exit 1 or 2 | S | P0 | APR-8 |
| RL-4 | Porting ledger with a CI check | F1, F7; makes the program measurable | A checked-in script emits `spec/PORTING.json`: every Lean theorem with class (F/R/A/I/H), basis (generated, extraction, model, transliteration), native counterpart, agreement level, status. `TestLeanPortingLedger` fails on an unlisted Lean theorem and on a listed native name that is not `decided`/`proved`. Starts at 11,261 rows, 133 paired | M | P0 | |
| RL-5 | "No new Lean without a native twin" rule | F10 | CI fails a PR that adds a theorem under `spec/lean` whose ledger row has neither a native counterpart nor a reviewed exemption | S | P0 | RL-4 |
| RL-6 | Qualified imports in `oak prove <file>`; `laws.oak` beside each v1 package | F11; stdlib-core F6 | `oak prove stdlib/varint/laws.oak` decides; CI runs every `laws.oak` | S | P0 | |
| RL-7 | Certificates for every native verdict, and a proof cache | F6; digest trust gap | Every `decided` row has a certificate the Oak kernel re-checks; `oak prove --check-only spec/oak` runs no search and finishes in ≤ 10 s; flipping any byte of any stored certificate is rejected (mutation test over the suite) | L | P0 | `prove-engine` |
| RL-8 | Bit-precise linear arithmetic with certificates (`lia`) | F5 | `spec/oak/extents_lean.oak`: 4 `decided` with no `--lean`; the file is renamed; ledger class A ≥ 80% paired | M–L | P0 | RL-7 |
| RL-9 | Word-polynomial normalizer (`ring`) | F5 | `mul_comm32`, `mul_comm64`, `distrib16` decided in < 100 ms each with a normal-form certificate | M | P1 | RL-7 |
| RL-10 | Lemmas: a proved theorem usable as a hypothesis at explicit terms | F6 | `scaled_under_bound_512` decides with a stated lemma; the certificate lists the instances; a cyclic use is rejected; the row reads `proved` | M | P0 | RL-1, RL-7 |
| RL-11 | Finite closure: port class F (1,204 theorems) | Stage 1 | Ledger class F ≥ 90% paired at agreement level L1 or better; the suite stays inside the speed gate | L | P0 | RL-4, RL-6 |
| RL-12 | Bounded unrolling with a proved trip bound; `Result`/`Option` locals at the bit level | Stage 1; stdlib-core table | `varint` round trip decided for every `u64` over a `[10]u8` buffer; `endian` `u32`/`u64` round trips decided | M | P0 | |
| RL-13 | Retarget the generated closed checks (6,175) to native evaluation | Stage 1; 49% of Lean files | `Oak/ArmDecoder*` and both `*Fixtures.lean` deleted; the same tables checked by Oak code on two lanes in < 10 s; the 18.6-minute fixtures job is gone | M | P1 | Sail replacement decision |
| RL-14 | Erased specification code: recursive data, `int`, sequences and maps, recursive functions with `decreases` | F3; Stage 3 | The `Nat`/`plus_zero` probe is accepted in specification context and proved by a recursive lemma; nothing of it reaches the C output; OAK-D0101 does not fire there; non-terminating definitions are rejected | L | P1 | RL-2 |
| RL-15 | Loop `invariant` and `decreases` clauses with native obligations | F3; Stage 3; effects W20/W21 | `gauss` (p4a) is `proved` with the invariant `s*2 == i*(i-1)`; each of the 199 strict-profile loop obligations in the library reports `decided`, `proved` or `open` | L | P1 | RL-2, RL-10 |
| RL-16 | Generic lemmas (type parameters as uninterpreted sorts) | F3; class H | `id_law[T]` is `proved` once and usable at every instance | M | P1 | RL-10 |
| RL-17 | Bind patterns and borrow admission to proofs by certificate | F2; APR and BO items | The checker emits a coverage certificate per match and a loan certificate per function; an Oak checker validates each; the theorem "accepted certificate implies the semantic property" is native. The three match miscompiles and borrow finding F5 become certificate rejections | L each | P0 for patterns, P1 for borrows | RL-14, APR items, BO-19 |
| RL-18 | Single-source deciders for the 24 `*Refinement` modules | F2; Stage 4 | For each module: an Oak procedure used by the compiler (or run as a twin on every CI compile) with native laws over its source; the Lean file and its text-pin test deleted. Start with `TypeLattice`, `Extents`, `AlignmentFact`, `RecordLayout` | XL | P1 | RL-14, `selfhost-strategy` |
| RL-19 | Deletion rule enforced by CI | F7 | A PR deleting a Lean file passes only if every theorem in it is `ported` (agreement L2 or a recorded L3 decision) or `retired` with a reason, no test reads the file, and no remaining Lean file imports it | S | P0 | RL-4 |
| RL-20 | Speed gate | F10 | `TestNativeLawSuiteBudget`: whole suite ≤ 60 s cold and ≤ 10 s check-only on the CI runner; 95th-percentile obligation ≤ 1 s; any obligation over 10 s is `open`. Numbers printed in CI | S | P0 | RL-7 |
| RL-21 | Soundness regression corpus | Appendix G | A corpus of false statements (must be `refuted` or `open`, never `decided`/`proved`) and of corrupted certificates (must be rejected), run against both kernel twins on every CI | M | P0 | RL-7 |
| RL-22 | Native soundness proof of the LRAT kernel and clause encoder | F9; Stage 5 | The statement of `production_rup_entails` is `proved` natively over `prove/solver/lrat.oak`; the frozen Lean proof is then deleted | XL | P2 | RL-14, RL-15 |
| RL-23 | Remove the Lean emitters and run-time Lean callers | End state | `codegen/lean`, `prove/solver/lean.oak`, `repl/leancheck.go`, `bitwisecheck` gone or outside the default build; no workflow installs elan | M | P2 | all above |

## 8. Open questions for the maintainer

1. **How much of "replace Lean" gates v1.0?** A complete replacement is about 99.6k hand-written
   Lean lines and several new prover capabilities (my estimate: 9 to 15 months; Appendix F).
   Recommended: v1.0 gates on (a) the frozen, tool-neutral proof surface (RL-1, RL-2); (b) stages 1
   and 2, so every `decided` and `proved` in v1 is native and kernel-checked and no user-visible
   feature needs Lean; (c) native, implementation-bound proofs for the guarantees v1 promises and
   where reviews found the models blind: match coverage, borrow admission, the type lattice, the
   extent laws. The rest of `spec/lean` stays as a non-authoritative legacy check with a published
   sunset in 1.x, under the "no new Lean" rule.
2. **What vouches for the native kernel once Lean is gone?** Options: twin kernels (Oak and Go)
   that must agree, plus the mutation corpus; a native self-proof; or a frozen external proof.
   Recommended: keep the existing Lean soundness proof of the LRAT checker frozen and out of the
   default CI until the native proof of the same statement exists (RL-22), then delete it. State in
   the spec that the obligation generator is trusted and differentially tested, not proved.
3. **Is erased specification code with recursion and unbounded data acceptable in Oak?** It is the
   only way to state 51% of the hand-written corpus (classes R and I). Recommended: yes, in a
   marked, erased context, termination-checked, never compiled.
4. **Quantifier policy.** Recommended: obligations stay quantifier-free; lemma instances and
   unfoldings are explicit and recorded in the certificate. Proofs are a little longer; checking
   time is predictable. Heuristic instantiation is allowed only in untrusted search.
5. **May a bounded native law replace an idealized Lean law over `Nat` or lists?** Recommended:
   yes when the ledger records either a cutoff argument or the implementation use sites at that
   width; otherwise the Lean law stays until the unbounded native form exists.
6. **Which model-only areas are retired rather than ported?** Candidates: the abstract-relation
   models: `HappensBefore`, `MemoryOrder`, `SequentialConsistency` (66 theorems, 35% in class H)
   and `AArch64Stage2Maintenance`. Recommended: re-express the ones that guard code as protocol theorems
   under the TLA+ replacement; keep the rest as documentation outside the gate.
7. **Do the Sail bridges (1,357 theorems outside `spec/lean`) and the ArmDecoder batches (4,756)
   follow the Sail decision?** Recommended: yes; they are not ported, they end with Sail.
8. **Speed targets** (Appendix F): 60 s cold, 10 s check-only, 2 s incremental, 5 min CI. Confirm
   or tighten.

---

## Appendix A. What Lean does for Oak today (question 1)

### A.1 User-visible features that need Lean at run time

| Surface | Needs a Lean toolchain | Evidence |
| --- | --- | --- |
| `oak prove --lean out.lean --check [--lean-binary]`: the `proved` status | yes (`lean` on PATH) | `prove/lean.go:89-130` |
| REPL `:lean check` | yes (`lake`, and a `spec/lean` checkout found above the working directory or through `OAK_LEAN_DIR`) | `repl/leancheck.go:70,129,151-170` |
| `compiler.EmitKernelCheckedBitwiseBundle` with `bitwisecheck` (Go API; runs a pinned `lean-4.33.1-linux`) | yes | `bitwisecheck/installation.go:126-166`, `compiler/checked_bitwise_bundle.go:25` |
| `oak prove --lean out.lean` (no `--check`), `oak build --lean`, REPL `:lean <file>` | no (they write Lean text) | `prove_cmd.go:48`, `build_cmd.go:53` |

Three CLI/REPL surfaces and one library API. Everything else, including the default `oak prove`,
runs without Lean.

### A.2 Tests and CI

- 141 `*_test.go` files touch Lean: 130 read files under `spec/lean`; about 90 invoke `lake` or
  `lean`; at least 51 only compare Lean source text. By directory (130 files): `asm` 61,
  `compiler` 36, repository root 19, `typechecker` 4, `repl` 3, others 7.
- 183 test functions have "Lean" in their name; 80 `t.Skip` sites mention Lean or lake.
- 10 of 29 workflow files mention lake, lean or elan; `formal.yml` has 8 `lake` invocations over 5
  job definitions (6 job runs with the matrix); `formal-sail.yml` has 6, with budgets up to 300
  minutes.
- Measured (F10): `lake build` of the whole project 6.6 min on the CI runner; the `Lean 4` job 42
  min; a completed `formal.yml` run 44 to 154 min wall; 74 of the last 100 runs cancelled.

### A.3 Claims in `STATUS.md`

191 rows. M ✓ 129 (8 partial); P ✓ 104 (10 partial); R ✓ 14 (28 partial). Of 138 rows with any M,
P or R mark, 117 cite Lean; of 104 P ✓ rows, 96 cite Lean and 8 a native proof; of 42 rows with an
R mark, 40 cite Lean; 20 rows cite `spec/oak` or `oak prove` at all, 16 of them together with Lean.

### A.4 The five jobs Lean does

| Job | Size | Native replacement |
| --- | --- | --- |
| J1. Certified evaluation of closed facts | 6,473 closed theorems (6,104 generated) and 1,016 closed `example`s | Evaluation on two lanes (interpreter and compiled code) |
| J2. Decision procedures | 1,869 hand-written theorems (36.7%) call `omega` (1,148), `bv_decide` (345), `decide` (579) or `native_decide` (44) | BDD and SAT with LRAT exist; `lia` and `ring` are missing (F5) |
| J3. Interactive proof by rewriting, cases and induction | `simp` family in 2,615 theorems, case analysis in 1,884, `induction` in 597 | Missing (F3) |
| J4. Host of the kernels' soundness proofs | 739 theorems in 76 files, plus 11 extracted modules | Open decision (F9) |
| J5. Bridge to Sail-generated models | 1,357 theorems outside `spec/lean` | Follows the Sail replacement |

## Appendix B. Census of `spec/lean` (question 2)

### B.1 Method

1. `census.py` strips comments and string contents, splits each file into declarations at keyword
   lines, and splits each declaration into signature and body at the first top-level `:=`, `|` or
   `where`. It finds 11,261 theorems; a raw `grep` finds 11,264 (three are inside comments). There
   is no `lemma`, `class`, `axiom` or `opaque` declaration.
2. `analyze.py` classifies each theorem on two axes.
   - **Statement shape**: binder types are resolved through a table of every inductive, structure
     and type alias in the corpus (292 data inductives, 64 inductive predicates, 7 indexed
     families, 360 structures), using the file's namespace, `open` lines and import closure,
     because short names such as `State`, `X`, `Reg` and `Bytes` are defined many times. A type is
     finite when it bottoms out in `Bool`, `UIntN`, `BitVec k`, `Fin k` or enums; a `Nat` bounded
     by a literal hypothesis counts as finite.
   - **Proof method**: tactic words in the body. Induction also covers self-reference,
     `termination_by` and named induction principles.
3. The **ladder** assigns each theorem its hardest requirement: H (statement is polymorphic,
   higher-order or dependent) over I (induction) over A (linear arithmetic) over R (rewriting and
   case analysis over unbounded data) over F (closed or finite-domain).

### B.2 Error bars

- Two random samples of 40 hand-written theorems (seeds 20261129 and 4242) were adjudicated by
  reading. Four of 80 were in the wrong class: two finite statements counted as unbounded (a `Nat`
  bounded by a hypothesis; a `BitVec w.bits` over a two-value enum), one Greek-letter binder read
  as a type variable, one `grind` counted as arithmetic. Three causes were fixed and the census
  re-run; the enum-indexed width is not fixed.
- Residual error: about 5% of theorems in the wrong class (for 4 of 80, a 95% interval of roughly
  2% to 12%). Read every class fraction as ± 5 points. The bias is known: F is a lower bound, H an
  upper bound.
- 288 theorems (5.7%) have a binder whose type did not resolve and 470 (9.2%) an untyped `∀ x,`;
  both count as unbounded. At most 58 more theorems (1.1%) would move to F if all were finite.
- Not measured: transitive dependence (a class R theorem that applies a lemma proved by induction
  stays R); whether a finite statement fits an engine budget (109 of 839 finite-domain statements
  contain `*`, `/` or `%`). The "over extraction" count in F2 is an upper bound.

### B.3 Results

Per area (hand-written unless marked):

| Area | Files | Lines | Theorems | `example` | F | R | A | I | H |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| ArmDecoder batches (generated) | 442 | 22,271 | 4,756 | 0 | 4,733 | 5 | 0 | 6 | 12 |
| Native object/image fixtures (generated) | 2 | 1,912 | 1,419 | 0 | 1,375 | 43 | 0 | 0 | 1 |
| Stdlib extracted from Oak (generated) | 22 | 13,941 | 0 | 0 | | | | | |
| Stdlib laws | 67 | 27,577 | 994 | 0 | 233 | 358 | 232 | 159 | 12 |
| Solver/kernel extracted from Oak (generated) | 11 | 1,795 | 0 | 0 | | | | | |
| Solver, CNF, LRAT kernel | 76 | 14,641 | 739 | 57 | 111 | 385 | 99 | 99 | 45 |
| Bitwise source-to-image chain | 47 | 7,923 | 467 | 106 | 159 | 204 | 77 | 16 | 11 |
| AArch64 and assembler models | 32 | 7,913 | 536 | 65 | 203 | 206 | 63 | 6 | 58 |
| RISC-V models | 14 | 3,664 | 259 | 193 | 118 | 74 | 36 | 17 | 14 |
| Wasm models | 21 | 4,955 | 222 | 6 | 29 | 125 | 25 | 36 | 7 |
| Checker refinements (`*Refinement`) | 23 | 9,376 | 429 | 202 | 117 | 175 | 40 | 50 | 47 |
| Language semantics and type-system models | 87 | 14,145 | 972 | 161 | 114 | 380 | 113 | 107 | 258 |
| Memory-order and concurrency models | 4 | 729 | 66 | 0 | 31 | 12 | 0 | 0 | 23 |
| Text and byte kernels | 16 | 2,912 | 174 | 0 | 55 | 54 | 20 | 22 | 23 |
| Optimizer and lowering | 21 | 3,174 | 144 | 63 | 26 | 59 | 9 | 12 | 38 |
| Layout, object, linker | 10 | 1,701 | 80 | 103 | 8 | 24 | 17 | 21 | 10 |
| Top-level drivers and controls | 6 | 869 | 4 | 102 | 0 | 2 | 1 | 1 | 0 |
| **Total** | **901** | **139,498** | **11,261** | **1,058** | | | | | |

The four fractions asked for, as the hardest requirement of each theorem:

| Class | All theorems (11,261) | Hand-written (5,086) | Median proof lines | Total proof lines |
| --- | ---: | ---: | ---: | ---: |
| F. Finite or bit-level: closed, or every quantified type finite, no induction | 7,312 (64.9%) | 1,204 (23.7%) | 2 | 3,199 |
| R. First-order rewriting and case analysis over unbounded data | 2,106 (18.7%) | 2,058 (40.5%) | 3 | 9,616 |
| A. Adds linear arithmetic (`omega`), no induction | 732 (6.5%) | 732 (14.4%) | 8 | 10,152 |
| I. Induction over data or derivations | 552 (4.9%) | 546 (10.7%) | 13 | 12,247 |
| H. Polymorphic, higher-order or dependent statement | 559 (5.0%) | 546 (10.7%) | 4 | 4,648 |

Statement shape by proof method, hand-written theorems:

| Shape | Compute only | Cases, rewriting | Linear arithmetic | Induction | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Closed | 318 | 40 | 7 | 4 | 369 (7.3%) |
| Finite-domain | 195 | 547 | 97 | 0 | 839 (16.5%) |
| First-order, unbounded data | 254 | 1,172 | 659 | 432 | 2,517 (49.5%) |
| The same with function-as-map state (`Nat → Bool`, `Reg → BitVec 64`) | 63 | 425 | 51 | 102 | 641 (12.6%) |
| Width- or length-indexed (`BitVec w`, `Fin n`) | 24 | 120 | 22 | 8 | 174 (3.4%) |
| Polymorphic, higher-order parameter, or predicate parameter | 48 | 212 | 20 | 71 | 351 (6.9%) |
| Indexed family, proof-carrying data, or classical axiom | 20 | 127 | 15 | 33 | 195 (3.8%) |
| Total | 922 (18.1%) | 2,643 (52.0%) | 871 (17.1%) | 650 (12.8%) | 5,086 |

Reading the H class: 351 of its 546 theorems are rank-1 polymorphism or a function or relation
passed as a parameter, which a first-order system handles with uninterpreted sorts and functions.
The part that needs restating is the last row: 195 theorems (3.8%), of which 35 mention an indexed
inductive family, 102 proof-carrying data, 61 use `funext`, `propext` or `Classical`.

Tactic use in hand-written proofs (theorems that use it, share of 5,086): `simp` 2,388 (47.0%);
`exact` 1,685 (33.1%); `rw` 1,522 (29.9%); `have` 1,427 (28.1%); `rfl` 1,364 (26.8%); `unfold`
1,179 (23.2%); `omega` 1,148 (22.6%); `intro` 894 (17.6%); `cases` 875 (17.2%); `obtain` 631
(12.4%); `induction` 596 (11.7%); `decide` 579 (11.4%); `simpa` 529 (10.4%); `by_cases` 446
(8.8%); `split` 424 (8.3%); `bv_decide` 345 (6.8%); `native_decide` 44; `funext` 43;
`termination_by` 21; `Classical` 17; `grind` 10; `aesop` 0. In the generated files almost every
proof is `rfl` or `decide`.

Finite-domain statements, by how Lean closes them: `bv_decide` 293; cases with `simp`/`rw` 305;
`rfl` only 96; with `omega` 96; `decide` only 49.

Definitions: 3,005 hand-written (309 self-recursive, 10 with `termination_by`, 6 with
`decreasing_by`, 1 `partial`, 1 `noncomputable`, 333 `Prop`-valued); 1,406 extracted from Oak, 778
of which carry a `fuel` parameter (loops as fuel-indexed recursion). 113 hand-written theorems
take a derivation of an inductive predicate as a hypothesis; 51 of those use induction.

## Appendix C. What `oak prove` states and discharges natively (question 3)

**Statement language.** A theorem is a monomorphic `Bool`-valued function; its parameters are
universally quantified; `forall`/`exists` in the body range over `Bool`, 8- and 16-bit integers
and payload-free sums; a trap on any input refutes; a refined parameter contributes its predicate
as a hypothesis (`125-verification.md:25-85`).

**Rungs** (`125-verification.md:240-251`): exhaustive evaluation up to 65,536 cases by the
interpreter (`--witness` repeats it in the compiled program); bit-level BDD in three variable
orders, Oak engine and Go twin; CNF to CDCL to LRAT, checked by two kernels (`--solver sat`).
Protocol invariants become base and step obligations with a reachable-state fallback.

**Measured on `spec/oak`** (default solver, load average 24):

| | |
| --- | --- |
| Packages / declared theorems / result rows | 21 / 264 / 277 |
| `decided` / `open` | 274 / 3 |
| Rows at the bit level | 198; the rest by enumeration, reachable-state exploration or structure |
| Wall time, whole suite | 45.9 s |
| Slowest packages | `quantifiers.oak` 20.9 s, `protocols.oak` 7.0 s; the other 19 total 18.0 s |

**Probes** (all reproduce at head):

| Probe | Result |
| --- | --- |
| `[4]u8` and `[8]u32` parameters with counted loops (p8) | `decided`, 4,455 and 1,153 nodes |
| `add_assoc64` over three `u64` (p2) | `decided`, 183,931 nodes; LRAT certificate of 165,040 steps under `--solver sat` |
| Loop to a `u8` bound (p4b) | `decided`, all 256 cases |
| A theorem called as a hypothesis (p6) | both rows `decided` separately (F6) |
| `x*y == y*x` at 32 and 64 bits, 16-bit distributivity (p2) | `open`; SAT gives up after 4 min 22 s (F5) |
| View parameter (p3), `u32`-bounded loop (p4a) | `open` (F3) |
| Generic theorem (p5), non-tail recursion (p9) | OAK-V0001, OAK-D0101 (F3) |
| Recursive sum type (p1) | Go stack overflow (F4) |

**Native counterparts of Lean theorems.** 133 of 264 native theorems have a same-named Lean
theorem and 18 more match by stem (`extents_lean` 4, `intrinsics` 12, 2 others). By Lean file:
`Extents` 23 of 37, `TypeLattice` 22 of 22, `FloatBits` 22 of 23, `Discharge` 11 of 12, `Effects`
10 of 10, `GeneralizationSafety` 9 of 9, `RecordShape` 9 of 9, `PatternAnalysis` 8 of 8,
`ADTSemantics` 6 of 6, `Exhaustiveness` 5 of 5, `Monomorphization` 4 of 6. The 113 native
theorems without a Lean namesake are native-only (floats 35, witnesses 11, sums 10, intrinsics 9,
the three library packages 9, and quantifiers, protocols, machines, layout, lattice).

**How agreement is checked.** Oak engine against Go engine, node for node
(`TestOakSolverAgrees`); the Oak-written Lean emitter against the Go extractor, byte for byte
(`TestOakLeanAgrees`); Go deciders against Lean transliterations by sample-point pins (F2).
Between a Lean law and its native restatement: nothing mechanical (F7).

## Appendix D. The gap (question 4)

| Capability | State | Evidence |
| --- | --- | --- |
| Specification language for inductive data | **absent** | Recursive types crash the compiler or emit invalid C (adt F7) and crash `oak prove` (F4). No sequence, map or unbounded integer type for specifications |
| Recursive functions for specification | **absent** | OAK-D0101 rejects non-tail recursion in every profile and under `oak prove` (p9); the bit-level decider excludes recursion (`125-verification.md:246`) |
| Structural induction | **absent** | `125-verification.md:1367-1369` |
| Induction over loops | **partial** | Present in the translation validator for Oak-body-against-machine-code coupling (`asm/loops.go:3-24`), not for theorems (p4a). Protocol invariants have base and step obligations (`prove/protocols.go`); Houdini strengthening exists for scalar protocol data (`prove/synthesis.go`) |
| Induction over derivations | **absent** | No inductive predicates; 113 Lean theorems take one as a hypothesis |
| Unbounded quantifiers | **absent** | Parameters must be fixed-width; body quantifiers ≤ 16 bits; views refused (p3) |
| Generic statements | **absent** | OAK-V0001 (p5) |
| Lemmas and reuse | **absent** | F6. Hypotheses come only from refinement types and aggregate tags (`asm/theorem.go:43-57`) |
| Rewriting or simplification | **partial** | Constant and known-bits folds in the blaster; normal forms for linear straight-line bodies in `asm/verify.go`; congruence for uninterpreted operations (`asm/application.go`). No user-directed rewriting, no equational certificates |
| Linear arithmetic | **absent** | F5 |
| Small trusted kernel with certificates | **partial** | LRAT kernel in Go (617 lines) and Oak (298 lines) for the SAT rung. BDD and enumeration verdicts carry no certificate; the default solver decides by BDD. Nothing is persisted (F6) |
| Termination checking | **partial** | Canonical counted loops are recognized (`85-discipline.md` section 3); other loops are an OAK-D0103 obligation with no native discharge (199 open in the library); ranking arguments live in Lean (`Oak.Loops.ranking_terminates`); the recursion check has holes (effects F12) |
| Module story for proofs | **partial** | A theorem is an ordinary package member and a directory package can import the library (`spec/oak/stdlib_*`). The file form rejects qualified imports (F11); theorems in `*_test.oak` are checked by nobody (testing-infra F3); no proof interface between packages, no cache |
| Refinement types as the source of obligations | **present, narrow** | Integer bases only; discharged "by shape" from extent facts or left as a run-time guard (`20-types.md:881-975`) |

## Appendix E. Design options and a recommendation (question 5)

Constraints: derived from Oak's type system; fast; small trusted base; no external tools; covers
what the corpus needs (F 24%, R 40%, A 14%, I 11%, H 11% of hand-written theorems; 55% of all
theorems are closed evaluations).

| Option | Derived from the type system | Speed | Trusted base | Corpus coverage | Cost |
| --- | --- | --- | --- | --- | --- |
| (i) Refinement or liquid types with automated decision procedures and certificates | Best: Oak has refinements, refined returns, extent facts, const-generic refinements | Best: decidable obligations | Obligation generator, decision procedures behind a certificate checker | F and A; part of R. No inductive properties, no relational specifications such as "sorted permutation" | M–L |
| (ii) Verifier in the Dafny/Why3 style: contracts, erased specification code, lemma functions (induction by recursion), loop invariants, on native decision procedures | Good: contracts are refinements on parameters and returns; needs erased specification code | Good if obligations stay quantifier-free; poor with heuristic quantifier instantiation | As (i), plus the induction and loop rules of the obligation generator | F, A, R, I; H through uninterpreted sorts and functions; about 4% needs restating | L–XL |
| (iii) LCF or HOL-Light-sized kernel in Oak, with tactics | Poor: a second logic; Oak programs must be embedded in it, which recreates the extraction problem | Poor for the finite 65%: every bit-blast and arithmetic step replays through kernel rules | Smallest and best understood | Everything except dependent statements | XL: kernel 3–5k lines of iterative Oak (no closures over recursive terms, no garbage collector, no recursion), plus a tactic language and about 800 library lemmas |
| (iv) Dependently typed core | None: Oak's types are not dependent | Not faster than Lean (6.6 min for this corpus) for years | 5–10k-line kernel plus an elaborator | Near-mechanical port | XL several times over; rejected |

**Recommendation: (i) and (ii) as one system, with the kernel idea of (iii) realized as a
certificate checker rather than as tactic-driven inference.**

Layers:

0. **Formula language** (kernel object language): quantifier-free, many-sorted terms over `Bool`,
   bit-vectors, finite sums and records, erased recursive data, uninterpreted sorts and functions,
   maps with read and write, and a specification-only unbounded integer. Hash-consed words in an
   arena, as the solver's problem words already are.
1. **Certificate checker** (trusted; target ≤ 2,000 lines of Oak with a Go twin). A certificate
   for `hypotheses ⊢ goal` is a list of steps of fixed kinds, then one propositional refutation:
   - `clausal`: LRAT over the Tseitin encoding (exists);
   - `eval`: evaluation of a closed term (twin-checked);
   - `inst`: one instance of an admitted fact at explicit terms: a proved lemma (by name and
     statement hash), one unfolding of a specification function, a datatype fact (injectivity,
     distinctness, exhaustion, acyclicity), a read-over-write fact, a congruence fact;
   - `lia`: a linear-arithmetic lemma with its coefficients, or its bit-precise reduction;
   - `ring`: a word-polynomial identity with its normal form;
   - `split`: a case split.
   All search (which instances, which splits, which invariant) is untrusted and outside.
2. **Obligation generator** (trusted semantics; shared with the translation validator). It turns a
   function with refinements, `requires`/`ensures`, loop `invariant`/`decreases` and `assert`s
   into goals, by symbolic execution over the lowering that `asm/theorem.go` and
   `prove/solver/lower.oak` already implement. Induction enters only here:
   - loop rule: invariant at entry; preserved by one iteration from an arbitrary state; measure
     decreases; invariant and exit condition after the loop (the loop-event machinery of
     `asm/loops.go`);
   - recursion rule: inside lemma `L(x)` with `decreases m(x)`, a call `L(y)` is an admitted
     instance when the obligation `m(y) < m(x)` is discharged;
   - derivations are erased data, and induction over them is the recursion rule.
3. **Untrusted automation**: enumeration, BDD, CDCL, Houdini, lemma-instance search, a simplifier
   that emits `inst` steps. Its instability costs search time only; the certificate is cached and
   re-checked deterministically.
4. **Surface**: types as specifications (refinements on parameters, returns and fields; protocols;
   effects), `theorem` and `lemma`, erased specification code. Obligations are derived from the
   types (construction guards, bounds, exhaustiveness, termination, protocol base and step) or
   stated by the user.

Why this meets the constraints: obligations are derived from types and contracts, with no second
proposition language; obligations are decidable, so time is predictable; the kernel pass is
linear in certificate size; the trusted base is layers 1 and 2; nothing external runs.

What it does not do: quantification over predicates inside a formula, classical choice, and a
proof that the obligation generator agrees with an operational semantics of Oak. The last is a
CompCert-scale project and stays "trusted and differentially tested" in the trust statement.

### Binding proofs to the implementation

A native system proves properties of the implementation, not of a model, by construction:

1. **Proofs are over the function's own lowered terms.** There is no extraction step: the terms a
   theorem is decided over are the terms the native backend's per-body validation proves the
   machine code computes. The proof semantics must be the memory semantics of the lowering (a span
   is an alias, as `125-verification.md:246` already has it), not value semantics justified by the
   borrow checker. That removes the extractor and the borrow checker from the trusted base of
   every proof, which is exactly where borrowing finding F5 lives today.
2. **Per-compilation certificates for analyses that stay in Go.** The checker emits, per match, a
   decision tree with one witness per useful arm and the missing witnesses; per function, its
   loans and regions. A small Oak checker validates each certificate on every compilation, and the
   one native theorem is "an accepted certificate implies the semantic property". This is the
   pattern LRAT and per-body validation already follow, and what both finished reviews ask for.
3. **Single source where a decider is small.** The 24 transliterated deciders become Oak
   procedures that the compiler runs (or runs as a twin on every compile in CI, the way the solver
   twins do), with their laws proved over that source.
4. **A ledger column for the basis.** A theorem about a hand-written model cannot carry a P or R
   mark in `STATUS.md` unless one of 1 to 3 binds it.

## Appendix F. Staged migration plan (question 6)

Total size, my estimate: 9 to 15 months of focused work for a full replacement; stages 0 to 2
about 4 months. The estimate is uncertain; the ledger (RL-4) replaces it with a burn-down.

| Stage | Content | Lean it retires | Milestone (measurable) | Size |
| --- | --- | --- | --- | --- |
| 0. Decide and freeze the surface | RL-1 to RL-6, RL-19, RL-20: statuses, reserved words, crash fix, ledger, "no new Lean", qualified imports, speed gate | none | Ledger at 11,261 rows; `oak prove` output names no tool; the eight fully paired Lean files carry a recorded agreement decision | M |
| 1. Finite closure (no new logic) | RL-11 to RL-13: class F ported; bounded unrolling; `Result` locals; generated checks retargeted | 444 generated files (22k lines, 6,175 theorems); 1,204 hand-written theorems | Class F ≥ 90% paired; the fixtures job is gone; suite ≤ 60 s | L |
| 2. Certificates, arithmetic, lemmas | RL-7 to RL-10, RL-21: every verdict certified and cached; `lia`; `ring`; lemma instances | class A (732); the `proved`-by-Lean rung of `oak prove` | `spec/oak` has no `open` row and no `_lean.oak` file; `--check-only` ≤ 10 s; class A ≥ 80% paired | L |
| 3. Specification data and induction | RL-14 to RL-16: erased recursive data and functions, invariants, generic lemmas | classes R and I (2,604 theorems; 21.9k lines of Lean proof), library laws first | `varint`, `endian`, `bytes`, `sort` universal laws native; classes R and I ≥ 60% paired | XL |
| 4. Bind implementation to proofs | RL-17, RL-18 | 24 `*Refinement` modules (9.4k lines), their pins, the model files they refine | No `STATUS.md` P or R mark rests on a transliteration pin | XL |
| 5. Kernel self-proof and machine models | RL-22, RL-23; machine models after the Sail replacement | solver/CNF/LRAT (739 theorems), AArch64/RISC-V/Wasm models (1,017) | No workflow installs elan | XL |

**Order within stages 1 to 3.** First the areas that protect language-level guarantees and are
mostly finite or already paired: `Extents`, `TypeLattice`, `Effects`, `RecordShape`,
`PatternAnalysis`, `Exhaustiveness`, `ADTSemantics`, `GeneralizationSafety`, `Discharge`,
`FloatBits`, `Intrinsics`. Then the library, because its Lean laws are already over the
extraction of the real code (994 theorems: F 23%, R 36%, A 23%, I 16%) and agreement can be
mechanical:
- stage 0: `laws.oak` beside each v1 package (there is no `theorem` in `stdlib/*.oak` today), with
  the scalar laws the bit-level decider already closes (stdlib-core lists ZigZag over `i64`,
  `range_fits`, `storage_bytes`);
- stage 1: loops with a small proved bound over fixed buffers (`varint` round trip for every
  `u64`; `endian`; hex and base64 blocks), replacing the nine small-domain enumerations;
- stage 3: unbounded lengths (`sort`, hash absorption, copy frames, the 39 `Time*Laws` files).
Then the bitwise chain and the machine models (F 34% to 46%), and last the kernel proofs.

**Keeping Lean and native proofs in agreement during the transition.** Three levels, recorded per
theorem in the ledger:
- **L1** (mechanical, all theorems): the native counterpart exists, has the same name, and is
  `decided` or `proved` on both solver twins.
- **L2** (mechanical, where the Lean theorem is over the extraction at machine types): Lean checks
  the projection of the native theorem using the old Lean theorem (old implies new), and the
  projected statement's normalized digest equals the old statement's (the statement audit that
  `quint-lean-2026-11.md` plans as Q8). This is the level for the 2,026 extraction-based theorems.
- **L3** (reviewed, for idealized laws over `Nat`, lists or arbitrary types): a recorded
  restatement decision giving either a cutoff argument or the implementation use sites at the
  native width. Without it the Lean law stays.

**When a Lean file may be deleted.** All of: every theorem in it is `ported` at L2 or with an L3
decision, or `retired` with a reviewed reason; the native counterparts have been green on both
twins for 14 days of CI; no Go test reads the file; no remaining Lean file imports it (delete
leaves first); the `STATUS.md` rows that cite it cite the native law instead. RL-19 enforces this.

**End state of `spec/lean`.** Deleted, with the last commit tagged as an archive. No workflow
installs Lean; no test reads Lean text; `oak` has no Lean flag in its stable surface. The
emitters (`codegen/lean`, `prove/solver/lean.oak`) are removed one release after the last file,
because an export nobody checks decays. `spec/sail/lean` and `spec/lean-sail*` end with Sail.

**Speed targets and why.**

| Target | Number | Reason |
| --- | --- | --- |
| Whole native law suite, cold, on a laptop | ≤ 60 s | Lean's `lake build` of this corpus takes 6.6 min in CI; "fast" should mean several times better than the tool replaced. Today's 277 rows take 46 s under heavy load, so the target leaves room for a corpus about 20 times larger only with caching and parallel obligations |
| Check-only (certificates, no search) | ≤ 10 s | Certificate checking is linear; this is the number that lets the gate run before every push |
| Incremental, after editing one function | ≤ 2 s at the 95th percentile | Only obligations whose hash changed are re-searched |
| One obligation | ≤ 1 s at the 95th percentile; over 10 s is `open` with advice | No silent long runs: the multiplication probe ran 4 min 22 s before giving up, and `quantifiers.oak` takes 20.9 s today. (An enumerated row over a `u16` whose body loops up to 60,000 times per case ran more than 4 CPU-minutes before I stopped it; one run, by design, not a finding) |
| The required CI check, wall | ≤ 5 min | Pushes land 2 to 9 minutes apart and 74% of `formal.yml` runs are cancelled before finishing |

`prover-performance` owns the measurements; these are the acceptance numbers for RL-20.

## Appendix G. Risks and the honest trust statement (question 7)

**Soundness of a home-grown kernel.** The risk is a false `proved`. Controls: a kernel of fixed,
small step kinds; two implementations (Oak and Go) that must both accept; the regression corpus
of false statements and corrupted certificates (RL-21), extending what `TestLRATKernelRawWords`
does for LRAT; every `decided` theorem also evaluated on random and boundary inputs in the
compiled program (`--witness` generalized); the frozen Lean proof of the LRAT checker until its
native successor exists.

**The obligation generator is the larger risk**, because it is the semantics. A wrong weakest
precondition or an unsound induction rule proves false things with valid certificates. Controls:
it is the same lowering the translation validator uses, so a divergence from compiled behavior
shows as a validation failure; the Go and Oak lowerings are twins; the loop and recursion rules
are few and each gets must-fail tests (an invariant that is not inductive, a measure that does
not decrease, a lemma that calls itself at the same argument).

**Proof-engineering productivity.** Lean's proofs here are short (median 3 lines; 50.6% are at
most 3 lines; 222 exceed 30) because `simp`, `omega` and `bv_decide` do the work. A native system
without comparable automation would multiply the 39.9k proof lines. Controls: port in the order F,
A, R, I so that each class arrives with its automation; measure lines of native proof per ported
Lean theorem in the ledger and stop a stage whose ratio exceeds 1.5. The arithmetic class should
shrink, since its Lean proofs are mostly word-to-`Nat` glue (section 6).

**Bounded restatements that silently weaken claims.** Control: agreement levels L2 and L3 and the
deletion rule.

**A moving target.** Control: RL-5.

**Bootstrapping.** The checker is Oak or Go code compiled by an unverified Go compiler and C
toolchain. The honest trust statement at each stage:

| Stage | A `decided` or `proved` row trusts |
| --- | --- |
| Today, `decided` | Go front end; the lowering (Go and Oak twins); BDD engines (twins, no certificate) or the LRAT kernels (twins); the interpreter for enumeration; the compilers that built them. The Oak LRAT kernel is additionally proved in Lean over its extraction, which trusts the extractor and Lean |
| Today, `proved` | The extractor (`codegen/lean`); the borrow checker, since the extraction gives views value semantics (borrowing F5); Lean's kernel; for `bv_decide` and `native_decide` also Lean's compiler (F12); whatever binary `--lean-binary` names |
| After stage 2 | Front end; lowering twins; the certificate checker twins; the compilers that built them. No uncertified verdicts. Lean is no longer on the path of any `oak prove` result |
| After stage 4 | The same, and the language-level guarantees no longer rest on hand-pinned transliterations. Go analyses are checked per compilation |
| End state | Front end; obligation generator (trusted, twin-implemented, differentially tested, not proved); certificate checker (twin-implemented; its LRAT part proved natively, which is self-application and therefore a consistency check, not independent evidence); the Go and C toolchains. Removed: the extractor, Lean's kernel and compiler, the transliterations and their pins. Added: the meta-theory of the obligation rules, which no machine checks |

Two mitigations for the compiler in the base, neither a proof: build the kernel through two
independent lanes (the C backend and the native backend with per-body validation; `lrat.oak`
already has validated native entries) and require identical verdicts; and keep the Go twin, so a
miscompilation must hit two different programs the same way to produce a false result. The plan
does not remove the unverified bootstrap compiler from the trusted base, and the v1 trust
statement should say so in those words.
