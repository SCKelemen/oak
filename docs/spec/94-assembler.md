# The Oak Assembler: Typed Abstract Assembly Units

This chapter fixes the design of Oak's assembler. The baseline is Go's
assembler — one abstract assembly language over per-architecture
instruction sets, function-shaped, integrated with the normal build — with
the parts Go leaves untyped made typed, and with lower-level control
available where systems code needs it. The instruction-function layer
(`92-ffi.md` §3, `93-simd.md`) is already normative and implemented; this
chapter governs the next layer: **whole functions written as instruction
sequences**. **v1 is implemented** (§7 lists exactly what landed and what
is pending); the design sections remain normative for the rest.

## 1. Position

- Assembly lives in **`asm` translation units** (`name.arm64.oakasm`),
  never inline in Oak function bodies — the same rule as C
  (`92-ffi.md` §1). An Oak file declares the typed interface; the asm unit
  provides the body for a named architecture. The build system selects the
  unit matching the target, or the Oak fallback body if one is declared.
- An asm function is **function-shaped**: it has exactly the declared Oak
  signature, receives arguments per the Oak calling contract, and must
  return through it. There is no open-coded fall-through between asm
  functions.
- The assembler is an **abstract assembler** in Go's sense: mnemonics and
  operand order are the architecture's own (what the ARM ARM documents),
  but frame layout, symbol references, and calling-contract plumbing go
  through typed pseudo-operands rather than raw offsets.

## 2. Surface: the same declaration form

An asm function is declared and defined with Oak's ordinary declaration
form — the interface is a function type, the definition is an instruction
block. The Oak side declares the interface (definition-less, legal exactly
when an asm unit or an Oak fallback provides the body; a declaration with
neither is `OAK-C0401`, reported at the declaration):

```oak
add_asm: (left, right: u32) -> u32
```

The architecture unit (`add.arm64.oakasm`) repeats the **identical**
signature and supplies the instruction sequence as its definition:

```oakasm
add_asm: (left, right: u32) -> u32 = {
  push left
  push right
  add
}
```

Rules:

- **Signature identity**: the asm unit's signature must match the Oak
  declaration token-for-token after normalization; a mismatch is a
  compile-time error naming both sites. The signature is the contract — the
  caller never knows or cares that the body is assembly.
- **Named operands**: parameters and asm-local names are first-class
  operands. The assembler performs register binding for named values; the
  operand-stack shorthand above (`push`/`add` popping two, pushing one) is
  sugar over the same bound values, for bodies where explicit register
  choice adds nothing. The final stack value (or the named result) is the
  return value, checked against the declared return type.
- **Explicit registers when it matters**: a body may pin names to
  registers with the register types of §3 (`bind x0 = left`), and from that
  point the width and clobber discipline of §3 applies. Mixed bodies are
  legal; the assembler refuses ambiguous bindings rather than guessing.
- **One function, one unit**: each asm function body lives in exactly one
  unit per architecture. The build selects `name.arm64.oakasm` for an
  AArch64 target, another architecture's unit for its target, or the Oak
  fallback body; a target with neither is a build error, not a silent stub.

## 3. Register types

Registers are values of **register types**: nominal, zero-cost types known
to the assembler's checker. They exist so that an asm unit is checked, not
trusted, at its seams. v1 register classes for AArch64:

| Type | Class | Members |
| --- | --- | --- |
| `arm64.X` | 64-bit general register | `x0`–`x30` |
| `arm64.W` | 32-bit view of a general register | `w0`–`w30` |
| `arm64.V` | 128-bit vector register | `v0`–`v31` |
| `arm64.SP` | stack pointer (singleton) | `sp` |
| `arm64.Flags` | condition flags (singleton) | `nzcv` |
| `arm64.Z` | scalable vector register (streaming SVE; `zN` extends `vN`) | `z0`–`z31`, with an element size `z0.b/h/s/d/q`, a bare `z0`, or an element `z2.s[1]` |
| `arm64.P` | scalable predicate register | `p0`–`p15`, with an element size (`p0.s`) or a qualifier (`p0/m` merging, `p0/z` zeroing) |
| `arm64.PN` | predicate-as-counter register (SME2) | `pn8`–`pn15` (`pn8/z`, `pn8[0]`) |
| `arm64.ZA` | the ZA array and its tiles (SME) | `za`, tiles `za0.s`–`za3.s`, `za0.d`–`za7.d`, …; slices `za0h.s[w12, 0]`, `za1v.b[w13, 0:3]`, vectors `za.s[w8, 0, vgx4]`, `za[w12, 0]` |
| `arm64.ZT` | the lookup-table register (SME2) | `zt0` |

Rules the checker enforces inside an asm unit (whether names were bound explicitly or by the assembler):

- **Binding**: each parameter of the Oak signature is bound to its
  contract register with its class type (`a: i64` arrives in an `arm64.X`;
  a `simd.U8x16` arrives in an `arm64.V`). The result must be produced in
  the contract result register. Bindings are written, not inferred, so the
  unit is readable without knowing the contract by heart — and checked, so
  it cannot be wrong.
- **Width discipline**: an instruction taking `arm64.W` operands cannot be
  handed an `arm64.X` binding, and vice versa; `wN`/`xN` aliasing of the
  same physical register is tracked (writing `w5` clobbers the `x5`
  binding's upper half — the checker knows).
- **Clobber declarations**: every register the body writes beyond its
  bindings is declared. Writing an undeclared register is an error;
  declaring callee-saved registers adds the save/restore obligation to the
  frame contract.
- **Flags are a register**: instructions that set or read `nzcv` say so in
  their instruction-table entries, and a conditional consuming flags must
  be dominated by a producer with no intervening clobber — checked, the
  way value dataflow is.
- **No hidden memory**: memory operands go through declared frame slots or
  through pointer parameters that arrived typed. Stray absolute addresses
  are not expressible.
- **Streaming mode and ZA are state**: `smstart`/`smstop` switch PSTATE.SM
  and PSTATE.ZA along the block; each SVE/SME instruction needs the mode
  Arm's pseudocode checks for it (streaming SVE needs SM, the ZA
  instructions need ZA, most Advanced SIMD is illegal under SM); a change
  of SM zeroes `z0`–`z31` and `p0`–`p15`, so a value bound or written before
  it is gone after it; `bl` inside either mode and `ret` before leaving
  both are refused (Oak callers have no streaming interface). Predicates
  need `clobber pN`; `zN` is `vN`'s clobber. The predicated SVE/SME loads
  and stores read their base and index registers and are otherwise trusted
  (§5): their extent is the predicate's and the vector length's.

The register types also appear (read-only) in Oak's diagnostics and
tooling, but they are **not** first-class in ordinary Oak code: an Oak
function cannot declare an `arm64.X` local. They exist at the asm boundary
only, which is what keeps them zero-cost.

## 4. Lower-level than Go

Where Go's assembler stops, Oak's continues, in declared and checked form:

- **Explicit register binding** (`bind x0 = a`) instead of frame-symbol
  indirection for arguments.
- **Flags dataflow** as in §3 — Go treats flags as invisible; Oak checks
  them.
- **Barriers and ordering**: `dmb`/`dsb`/`isb` and load-acquire /
  store-release instruction forms are first-class table entries whose
  memory-order effects tie into the machine-memory model
  (`spec/lean` machine-memory foundation).
- **System registers**: reads of counter/ID registers (`mrs`) are table
  entries with declared effects; writes are behind a per-unit `system`
  capability declaration.
- **Prefetch and cache maintenance** as effect-annotated instructions.

Everything remains within the abstract-assembler frame: no raw encodings,
no undeclared side effects, no self-modifying code.

## 5. Trust and verification

An asm unit is a **declared trust boundary** narrower than `c.extern`: the
signature is enforced by the checker at the seams (bindings, clobbers,
frame), the instruction semantics come from the per-architecture table, and
what remains trusted is the author's algorithm, exactly as with any
verified-boundary component. The roadmap for shrinking that trust:
instruction-table entries carry semantic definitions compatible with
`Oak.Intrinsics`/`Oak.Simd`, so straight-line asm bodies can eventually be
checked against a stated postcondition. Until the checker exists, the
`arm64.*` instruction functions are the supported way to reach specific
instructions — they need no trust beyond the compiler itself.

For system instructions the checker now exists in one form: a body's
system-register writes, barriers, maintenance instructions, and exception
return are proven to be the Oak body's, in its order, with its operand
values (§8, "System effects"). What those instructions do stays trusted.

## 6. Relation to the instruction-function layer

The instruction functions of `92-ffi.md` §3 and `93-simd.md` are the
assembler's semantic anchor: each asm instruction-table entry that has an
instruction-function counterpart must cite the same semantics. A kernel
should be written with instruction functions first; an asm unit is the
escalation for register-allocation-critical or flags-critical inner loops,
not the default.

## 7. v1 implementation scope

Landed (`asm/` package; `Compilation.WithAsmUnit`; executed natively on an
AArch64 host — `compiler/e2e_asm_test.go`; laws in `Oak.Assembler`):

- **Units and stitching.** `.oakasm` units hold `name: (params) -> Ret = {
  ... }` blocks whose header is parsed by the Oak parser; each pairs with a
  definition-less Oak declaration of identical signature (structural
  comparison; mismatch, missing declaration, missing unit, and duplicate
  definitions are `asm`-phase errors). Body-less declarations are legal
  syntax only for this purpose. A missing unit is `OAK-C0401`; the other
  reports of the stitcher have no code of their own yet and carry the
  fallback `OAK-C0000` (`15-diagnostics.md` §2.1).
- **Directives.** `bind <reg> = <param>` (written, never inferred; must be
  the AAPCS64 contract register at the parameter's width class — `w0` for
  `u32`, `x0` for `u64`, `v0` for `simd.*`), `clobber <regs>`, `frame N`
  (multiple of 16), `system` (capability for `mrs`/`msr`/`eret`), and
  `align N` (a power of two; the first sets the entry alignment).
- **Instruction table (AArch64).** `mov add sub adds subs and orr eor lsl
  lsr cmp ldr str ldp stp b b.<cond> bl ret eret mrs msr dmb dsb isb nop`,
  each with its legal operand forms, flag effects, memory effect, branch
  kind, and privilege requirement. Nothing outside the table is
  expressible.
- **The seam checker.** Width discipline with `wN`/`xN` aliasing; no read
  of a register that is not bound, written, `sp`, or a zero register (no
  uninitialized reads); no write outside bound registers, the result
  register, and declared clobbers; callee-saved `x19–x29` refused as
  clobbers (save/restore obligations pending); flags consumers dominated by
  a producer with labels and calls invalidating; memory only through the
  declared `sp` frame, with the static sp displacement tracked through
  pre/post-index and `add/sub sp` and every access bounds-checked against
  `[-frame, 0)`; displacement agreement at every label, 0 at every `ret`
  and at every branch to another function; `bl` requires `clobber x30` and
  invalidates caller-saved state; `align` regions whose instruction bytes
  exceed their stride are refused, and an aligned region is an **entry
  point** (fresh state, displacement 0 — the vector-table shape); no
  unreachable instructions, no fall-through past the end, no `ret` from a
  `never` function, `eret` only from `never`/unit results.
- **Emission.** The Oak declaration emits an ordinary C prototype; the
  block emits a top-level `__asm__` under the prototype's C symbol
  (`OAK_ASM_SYMBOL` applies the target's user-label prefix, so Mach-O and
  ELF both link), numeric local labels (`1:`/`1b`/`1f`, assembler-local on
  both object formats), `.balign` for entry and region alignment. A
  non-AArch64 target fails closed with `#error`.
- **Executed:** `add_asm`, a trap-frame save/restore of `x0–x17` as pairs
  under `frame 160`, a flags/label loop, and a 2 KiB-aligned sixteen-entry
  `eret` vector table (assembled, its extents checked statically).

- **Units beside the sources.** A package build (`oak build`, `oak run`,
  `Compilation.WithPackageDir`) picks up every `*.oakasm` in the root
  package's directory; each unit function pairs with the package's
  definition-less declaration of the same name, or with a defined function
  as its fallback body. Verification verdicts (§8) are informational
  diagnostics the CLI prints as `asm: …` lines; a mismatch is an error.
  `examples/asm` is the reference: four kernels, all proven, run both ways.
  A file given alone takes no unit: it is the root package of one file
  (`115-tooling.md` §1), and a unit beside it may realize a declaration of
  a file that is not part of it. Whether it should take the units that
  pair with its own declarations is not settled.
  **Library units.** A standard library package may carry units too
  (`stdlib/hash.arm64.oakasm`, embedded as `stdlib.AsmUnits`): the module
  loader attaches them when the package is imported, rewriting each unit
  function's header to the package's internal name
  (`83-modules.md` §7), so the pairing rule is the root package's; the
  emitted block adds `.arch_extension crc`/`sha2` when a unit uses the
  CRC-32 or SHA-256 mnemonics, for host assemblers whose default
  architecture lacks them. The `hash` units keep their Oak bodies as
  fallbacks, so the interpreter, the Lean extraction, and non-AArch64
  builds see the portable definition and the differential tests compare it
  with the hardware path.
- **Typed pointer memory.** A span (`[*]T`) or view (`[]T`) parameter of
  fixed-width elements crosses as its `{base, u32 len}` pair and binds
  both registers explicitly — `bind x0, w1 = frame` (the base pointer,
  then the 32-bit length; the upper half of `x1` is padding the contract
  never defines, so only `w1` is ever consulted). Memory through the base
  (`ldr x9, [x0, #8]`) is admitted only under a **dominating bounds
  guard**: `cmp w1, #N` immediately followed by `b.lo <fail>` proves
  `len >= N` on the fall-through path, and the checker then proves each
  access `[off, off+size)` lies within `N * elem` bytes
  (`Oak.Assembler.span_access`). Guards die at calls and on any write to
  the base or length register, and at a label they survive only when every
  predecessor carries them (below); a span base is never moved
  (no pre/post-index); stores through a view are refused; a comparison
  of `x1` is not a guard. **Walking a span by index** uses the scaled
  register-offset form `ldr w11, [x0, w9, uxtw #2]` — element `w9`, the
  shift the element size's log2 and the register the element's width —
  admitted only under a **dominating index guard**: `cmp w9, w1` then
  `b.hs <exit>` proves `w9 < len` on the fall-through path (or `cmp w9,
  #K` then `b.hs` with `len >= K` already established), so the access lies
  inside the span (`Oak.Assembler.index_access`). A second span walked in
  step under `cmp wLa, wLb` then `b.ne <exit>` needs no guard of its own:
  the fall-through path knows the two lengths equal, so an index guarded
  below one is below the other (`Oak.Assembler.index_under_equal_len`;
  the fact dies with a write to either register, at labels, and at
  calls). **Bounds through arithmetic** (`asm/bounds_arith.go`): the
  checker follows a bound through the arithmetic between the guard and
  the access. `sub wT, wHi, wLo` under `wLo < wHi`, `lsr wT, wT, #1`, and
  `add wMid, wLo, wT` prove `wMid < wHi` (`Oak.Assembler.midpoint_below`);
  a narrowing copy `mov wHi, wMid` under `wMid < wHi` keeps the new `hi`
  at most the register the old one was at most — the span's length, or a
  length divided by `lsr wP, wL, #s` or by `udiv wP, wL, wK` with `wK`
  holding a constant (an upper fact `reg <= ref / div`,
  `Oak.Assembler.narrowed_upper`, `upper_chain_div`, `divided_upper`); and
  an index scaled back by that divisor — `lsl wD, wI, #k` under `wI < wB`
  with `wB <= wL >> s` and `k <= s`, or `mul wD, wI, wK` under `wB <= wL /
  d` with the constant `k <= d` — proves the slack fact `wD + k <= len`
  (`Oak.Assembler.shifted_index_slack`, `scaled_index_slack`), which `add
  wJ, wD, #j` carries down to the element `wD + j` for `j < k`
  (`scaled_index_element`) — the binary search reads its midpoint, and the
  page probe its page's keys, with no guard of their own. The divisor is
  carried rather than a shift count because the tables the search walks
  are not powers of two wide: `entries = len(table) / 3` over a
  three-word table, the index `mid * 3 + j`, which is what the
  typechecker discharges by `Oak.Extents.div_bound_scaled` (2026-09-16). At a label the index facts meet (`meetIdx`): a fact
  both paths state survives, and so does a register bound one path states
  (`wI < wB`) when the other states the index below a constant that `wB`
  holds at least on that path (`wI < K`, `wB = K' >= K`) — the entry of a
  bottom-tested probe loop compares the index against a bound register
  still holding its initial constant, which the compare records as an
  immediate, while the back edge compares it against the narrowed
  register; the register form holds on both (2026-09-16, the page
  probe's inner loop rotates with its key read unguarded). The exact
  per-register decision is transliterated by
  `Oak.CheckerMeetRefinement.meetFact`; `meetFact_sound` proves that every
  retained fact holds on both predecessor register states, and
  `asm/check_meet_test.go` pins the production branches and results to the
  executable Lean examples. An access admits an index guarded below a register
  whose upper chain ends at a register holding the span's length, proven
  equal to one, or holding a constant no larger than one such holds
  (`Oak.Assembler.index_under_upper`). A label's state is the whole
  register state — the span each base addresses and the registers holding
  its length, regions, globals, constants, and every guard fact — met
  across its predecessors, so a length register rewritten inside a loop
  or a base advanced on the back edge is not assumed at the header. The guard `len(v) >= i + K` as the generator spells it — `add
  wS, wI, #K` then `cmp wL, wS` then `b.lo <exit>` (or `cmp wS, wL` then
  `b.hi`) — proves `wI + K <= len` on the fall-through, the slack fact
  under which `wI`'s element and the `K - 1` after it (`add wJ, wI, #k`,
  `k < K`) need no guard of their own (`Oak.Assembler.sum_guard_slack`).
  Index facts die like
  length guards: at calls, and on any write to the index or the register
  it was compared against. **At a label a fact survives exactly when every
  predecessor carries it** — fall-through and every branch targeting the
  label, forward or backward — computed as a fixpoint over checker passes
  (assume everything, record the meet of what arrives, repeat until
  stable; proven minimum lengths meet at the smaller value,
  `Oak.Assembler.meet_sound`). So the loop idiom is one length guard
  before the loop, then guard the index, load, advance, branch back: the
  outer `len >= N` holds at the header because both the fall-through and
  the back edge carry it, and a back edge that wrote the length register
  drops it. This is the bounds-check doctrine made explicit
  in assembly: the runtime check is written by the author, its dominance
  is verified by the checker, and the offsets under it are proven.
- **Callee-saved obligations.** `x19`–`x30` carry the caller's values on
  entry (readable without a write), may be written only after being
  **saved** into the declared frame (a `str`/`stp` from the still-untouched
  register records its absolute slot), and every `ret` requires each
  written callee-saved register **restored** from that same slot (`ldr`/
  `ldp`, matched by absolute address relative to entry sp, not by textual
  offset) with no write after the restore. `bl` in a returning function
  requires the link register saved first (`stp x29, x30, [sp, #-16]!`) —
  the call clobbers it, so the same restore obligation covers it before
  `ret`; never-returning functions keep the clobber-only rule.
- **Oak fallback bodies.** A declaration may carry both an Oak body and an
  asm unit of identical signature: the asm block emits under
  `__aarch64__` (and not `OAK_PORTABLE_INTRINSICS`), the compiled Oak body
  under the complementary condition, so programs with asm units build on
  non-AArch64 hosts and the Oak body is the portable semantics the asm
  must agree with — the differential-witness convention of `93-simd.md`
  extended to hand-written assembly. Without a fallback, a non-AArch64
  target still fails closed with `#error`. If the body or one of its callees constructs
  a declared refinement with a native primitive name, the compiler keeps
  the Oak body on both native lanes to preserve the predicate and carrier
  width. Primitive type annotations retain their ordinary ABI.
- **`address_of(f)`** yields the `u64` code address of an asm-backed
  function and nothing else — the `VBAR_EL2` install path
  (`arm64.write_vbar_el2(address_of(vectors))`). Ordinary Oak functions
  have no exposed address.

**Vector accesses (2026-09-13).** A `q` load or store over a byte span at
element index `wI` touches sixteen elements; the checker admits it under
the *slack* guard the native backend emits: `cmp wL, #16; b.lo trap`
establishes `len ≥ 16`, `sub wT, wL, #16` records `wT = len − 16` for
the span whose length register is `wL` (`slackFacts`), and `cmp wI, wT;
b.hi trap` leaves the fall-through path knowing `wI + 16 ≤ len`
(`idxFacts` with `slack`), which admits an access of `16 / elem` elements
at `wI` with `uxtw #log2(elem)` (`Oak.Assembler.index_access_lanes`,
`slack_guard`). The constant may sit in a register a `movz` just filled
(`constFacts`), as the generator spells converted literals; a slack fact
follows a copy (`mov wJ, wI`) and an added constant (`add wJ, wI, #k`
leaves `wJ + (K - k) <= len`), so the loads at `off + 16`, `off + 32`,
`off + 48` of a sixty-four-byte step are admitted by the loop condition's
own compares — the native backend emits no guard where its loop condition
`len(v) >= u32(N) && i <= len(v) - u32(N)` already proves the access
(`nativegen` loop facts, dead once `i` is assigned). The facts die as
index facts do: a write to `wI`, `wT`, or `wL` forgets them. A span's
proven minimum length is a fact about the span, not about a register: it
survives the overwrite of a copy of the length and lapses only when no
register holds the length.

- **The operand-stack shorthand** (§2) is implemented as desugaring
  (`asm/stack.go`): `push <param>` writes the parameter's contract binding
  for the author, `push #imm` pushes an immediate, an operand-less
  data-processing mnemonic (`add sub and orr eor lsl lsr`) pops two values
  and pushes its result in a compiler-chosen scratch register (`x9`–`x15`,
  declared as clobbers for the author), and the single value left at the
  end moves into the result register before `ret`. The desugared body is
  then checked exactly like a handwritten one. Refused: underflow, a
  leftover value, mixing explicit operands or explicit `bind` lines into a
  shorthand body, vector parameters. Executed: the spec's own
  `add_asm` example and a chained `push a / push #2 / add / push #3 / lsl`.

Pending: the semantic
verification of straight-line bodies against `Oak.Intrinsics`.

## 8. Semantic verification of asm bodies (seven increments implemented)

**Fixed bitwise normalization (2026-09-17).** Before structural comparison,
`asm/canonical_bitwise.go` gives fixed 32/64-bit rotates the Oak shift-and-OR
spelling, folds same-width shifts whose evaluator-normalized count is zero,
and removes repeated identical constant masks at the same width. It also
normalizes `((lo | (hi << k)) >> k)` (either OR order) to
`hi & mask(w-k)` only when all operation/operand widths agree, both constant
counts are exactly the same, `0 < k < w`, and the conservative significant-bit
bound proves that `lo` fits below bit `k`. The final mask is omitted only when
`hi` also fits; a declared-wide input retains it. Shared subterms remain shared.
These exact identities let the native standard-library BLAKE3 compressor prove
all eight result chunks structurally, without changing its selected assembly
or increasing decision budgets. A legal but wrong rotate is still refuted.
`Oak.BitwiseCanonical` proves the underlying bitvector algebra, including the
explicit distinction between evaluator-modulo counts and Lean's raw shifts;
it does not refine the Go implementation or establish an end-to-end ASL path.
No checker, memory-effect, ordering, or authority admission is widened.

**The by-parts high word and the lane-summed count (2026-11-29).** Two more
value identities are spelled before comparison (§9.as).
`asm/high_product.go` gives the high word of a 64-bit product computed over
32-bit halves the `umulh` spelling, under the commutations of its sums,
products, and masks and either grouping of its three addends, exact in its
constants; `Oak.Stdlib.Bits.mul_wide_u64_high_is_umulh` proves the algebra
over the naturals. The executor spells the population count of a
general-register word, which the machine forms as `fmov`, `cnt`, `addv`,
`umov`, as the word's `cnt` term (`asm/verify_vector.go`,
`popcountOfWord`); the equality with the lane-by-lane sum is decided at the
bit level at both widths in `TestPopcountOfWordIsTheLaneSum`. As above,
neither proof refines the Go implementation: a near miss of the product and
a count of the wrong word or lane are each tested to stay refuted.

**Spelling rules: what a proven verdict may rest on (2026-11-29).** The
verifier decides equality by a linear normal form, by structural identity,
or by diagrams, and before it compares it rewrites some terms to one
spelling. Each rewrite below is a value identity. Its algebra is
machine-checked; its Go implementation is not. What is unproved is the same
for every row: that the matcher fires only on terms of the stated shape,
with the stated side conditions, and builds the stated right-hand side.
The catalog is `asm.Rules` (`asm/rules.go`), and
`TestSpellingRulesAreDocumented` holds this table to it.

| Rule | Identity, for all values of its operands | Algebra checked by | Decider confirms an instance |
| --- | --- | --- | --- |
| `mask_view` | a parameter read at a narrower width, under a low-ones mask covering its significant bits, is that view zero-extended | `Oak.BitwiseCanonical.and_lowMask_eq_zeroExtend_truncate` | yes |
| `mask_idempotent` | `(x & m) & m = x & m` | `Oak.BitwiseCanonical.and_same_mask_idempotent` | yes |
| `mask_cover` | `x & (2^k - 1) = x` when `x < 2^k` | `Oak.BitwiseCanonical.and_lowMask_eq_self_of_high_zero` | yes |
| `packed_low` | `(lo \| (hi << k)) & (2^k - 1) = lo` when `lo < 2^k` | no Lean theorem states this form; its mask step is `and_lowMask_eq_self_of_high_zero` | yes |
| `shift_modulo` | a shift by a multiple of the width, counts taken modulo the width, is the operand | `Oak.BitwiseCanonical.shiftLeft_normalized_zero`, `shiftRight_normalized_zero`, `arithShiftRight_normalized_zero` | yes |
| `rotate_spelling` | `x ror k = (x >> k) \| (x << (w - k))` for `0 < k < w`, `w` 32 or 64 | `Oak.BitwiseCanonical.rotateRight32_eq_shift_or`, `rotateRight64_eq_shift_or` | yes |
| `packed_high` | `(lo \| (hi << k)) >> k = hi & (2^(w-k) - 1)` when `lo < 2^k` | `Oak.BitwiseCanonical.packed_shiftRight_eq_masked_hi`, `packed_shiftRight_commuted_eq_masked_hi` | yes |
| `popcount_of_word` | the 8-bit sum of the population counts of the eight bytes of a zero-extended 32- or 64-bit word is the word's population count | the bit-level decider, at both widths, in `asm.TestPopcountOfWordIsTheLaneSum`; no Lean theorem | yes |
| `high_product` | `aH*bH + (middle >> 32) + (cross >> 32) = floor(a*b / 2^64)`, `middle = aH*bL + ((aL*bL) >> 32)`, `cross = (middle & (2^32 - 1)) + aL*bH`, over the 32-bit halves of two 64-bit words | `Oak.Stdlib.Bits.by_parts_high_is_umulh` (Lean's standard axioms) | **no**: a 64-bit multiplier is beyond the diagrams |

A verdict says which of them it used. `asm.Verdict.Rules` names every rule
that fired while the verdict was decided, and every rule a callee's
realization was proved under (§9.as); a proven verdict's message ends
`[using spelling rules: …]`, the verdict cache stores the list (since
format 3; it refuses an entry naming a rule the compiler does not have), and the
optimization report carries one line per rule. The pass's totals count a
proof under a rule within the proven and say how many there are:
`verdicts: 14 proven (7 of them using a spelling rule, 2 of those a rule
the verifier does not decide), 0 witness-checked, 0 trusted`. It is a
sub-class of proven, not a class beside it: the verified profile accepts
such a body, and its message shows what the acceptance rests on.

The last column is the distinction that matters. For the first eight rows
a diagram of the two sides would agree, so a wrong match would have to
coincide with a wrong diagram to yield a false proof at the bit level, and
would still be caught by the witness inputs, which run after the rewrite
on the machine side's real semantics. `high_product` has no such second
opinion: `umulh` has no diagram, so the rule's matcher is all that stands
between the Lean theorem and the word "proven". That gap is narrowed three
ways, none of which is a proof of the matcher:

- The matcher is written over the word width and production calls it at
  64 bits. The tests run the same code at 8 bits, where every one of the
  64 spellings it accepts is compared with the product's high half on all
  65,536 operand pairs (`TestHighProductMatcherExhaustiveAtEightBits`),
  and where 22,528 mutated sums — every split from 1 to 7, ten low masks,
  five cross masks, a wrong half, a third word, each in all 64 spellings —
  are run through it: it accepts the 64 spellings of the exact sum and
  nothing else, and every sum it refuses differs from the high half
  somewhere (`TestHighProductMatcherSoundOverMutationsAtEightBits`). At
  16 bits all 64 spellings are compared on the boundaries and 200,000
  pseudo-random pairs (`…AtSixteenBits`; the exhaustive comparison there is
  2^32 pairs a spelling).
- Each use is validated before the rule fires (`highProductAgrees`): the
  matched sum is evaluated, with the two matched words as free values, on
  169 boundary and 64 pseudo-random operand pairs and compared with
  `math/bits.Mul64`. A disagreement, or anything between the sum and the
  two words but constants and `add`, `mul`, `and`, `shr`, leaves the term
  as written, and the body then gets the verdict it would have had without
  the rule. This is evidence about the instance, not proof.
- The witness inputs of the comparison itself then run the machine's
  `umulh` against the rewritten term.

What was not done: generating the matcher's accepted shapes from the Lean
statement, and a refinement proof of the Go code. The constant-rotation
rule and the other `Oak.BitwiseCanonical` rules, which predate this work,
have the same status as `popcount_of_word` — algebra checked, matcher not —
and are now named in the verdicts that use them; `packed_low` has no Lean
theorem of its exact form. The verifier's other rewrites (the term
constructors' folds, a product by a power of two as a shift, the Boolean
algebra of path conditions) are not in the catalog and are, as before,
part of the verifier a verdict trusts whole.

**Implemented** (`asm/verify.go`, `Oak.AssemblerSemantics`): for a function
with both an asm unit and an Oak fallback body, the asm gate runs the
verifier and labels its verdict — **proven** when both sides normalize to
the same linear form modulo the result width (sums of parameters and
constants; `lsl` by a constant as multiplication; the `wN` write/read masks
are transparent modulo 32), **mismatch** when any witness input disagrees
(a hard error naming the input and both values — a wrong body never
compiles), **proven at the bit level** when, beyond the linear form, both sides
bit-blast (`asm/blast.go`, a small ROBDD with complement edges — negation a bit flip, a function and its negation one node, every high edge positive so equal functions are one edge (`Oak.BddComplement`) — under an interleaved variable order, run beside a per-parameter blocked order and a control-first order, the first within the node budget deciding)
to the same canonical decision diagram for every result bit — the complete
decision for the term language (`and`/`orr`/`eor`, shifts by constants and
by registers as a mux barrel, `add`/`sub` as a ripple-carry chain), with a
differing bit reported as a **mismatch** carrying a concrete counterexample
(`Oak.AssemblerSemantics.eq_of_bits` is the justification; the ripple-carry
chain is now **Lean-refined**: `rippleCarry`/`rippleSum` are the blaster's
recurrences verbatim, `rippleCarry_eq_carry` identifies the chain's carry
with `BitVec.carry`, `rippleSum_eq_add` gives bit i of `a + b`, and
`rippleSum_eq_sub` gives bit i of `a - b` through the complement chain with
carry-in 1), **witness-checked** only when at least one in-domain input
completed and agreed and the bit-level decision exceeds its node budget (evidence, labeled so — a build that opts in with
`OAK_VERIFY_BUDGET=high`, or a node count, retries a small equality of a
few hundred term nodes once under that budget with the orders racing as
before: the OS pilot's `translate` and `unmap_page`, 64-bit descriptor
arithmetic over three memory reads, close at eleven million nodes where
two million left them evidence; the default retries nothing, since a
corpus of evidence verdicts would pay the retry at every decision, and a
large term is never retried), and **trusted** when the body or the
Oak expression is outside the executable subset (labels, calls, memory,
system instructions, non-constant shift counts on the Oak side — Oak traps
where the machine wraps the count).

**Audit-only native equality certificates.** `asm.ExportNativeEqualityCNF`
independently reruns the machine executor and Oak lowering for a deliberately
closed slice: AArch64 or RV64, one fixed-integer/Bool result, fixed-scalar
parameters, local acyclic control flow, and private stack spills. It refuses
calls, loops, externally visible memory or effects, restricted input domains,
machine or Oak trap obligations, aggregates, result-relevant or
register-file-marked float/SIMD semantics, system capability, undeclared or
unmodeled inputs, and every term operation outside the clause engine. Modeled
executor-generated fresh bits are universally quantified. The declaration is
the checked declaration paired with the native unit, and their names must
match exactly. The reference is the exact body the verifier
judges—`Function.Body` for a materialized rewrite candidate, otherwise that
checked declaration's body.

The exporter feeds the same deterministic Tseitin authority as `oak prove`,
but roots it at result disequality. `prove.CheckNativeEqualityCertificate`
regenerates that formula on every check and passes the complete DIMACS text to
the LRAT checker. The Go acceptance kernel now lives in the standard-library-
only `internal/lrat` leaf package; `prove` retains compatibility wrappers and
the producer-side word codec. Neither a stored formula, clause counts, a
digest, a cached verdict, nor a word record carrying its own formula is proof
authority. The integration test obtains a certificate from the solver written in Oak and
requires both the Go and Oak LRAT checkers to accept it for nontrivial
distributivity on AArch64 and RV64. Replaying the same certificate after a
source or machine-operation change is refused.

The narrower `asm.ExportNativeBitwiseEqualityAudit` result now has an equally
bounded consumer: `prove.CheckNativeBitwiseEqualityCertificate` regenerates
the strict parameter/constant/width-adaptation/AND/OR/XOR audit from the exact
function and checked declaration, refuses constant-settled obligations, and
passes only its regenerated DIMACS to the LRAT leaf checker. The integration
test obtains a fresh certificate from the solver written in Oak and requires
both LRAT checkers to accept it on AArch64 and RV64; changed source, changed
machine code, truncated proofs, and malformed proofs refuse. This remains an
audit API. It has no conversion to `VerdictProven`, compiler consumer, cache
authority, or stored-formula input.

`Oak.TseitinCNF` connects a formal raw-gate clause representation to the
abstract RUP database semantics. The exact signed-literal lists for raw AND,
OR, XOR, and ITE gate records
(three, three, four, and six clauses) characterize their Boolean outputs.
For any supplied gate list and non-settled final clause, their concatenation
is modeled exactly when every gate equation and that final clause hold;
`databaseOfClauses` proves the same characterization after assigning initial
RUP IDs 1 through N, with ID 0 absent. `Oak.CNFBuilderTrace` checks a supplied
production-shaped allocation-event list: input and gate outputs occupy one
contiguous one-based namespace, input keys and outputs are unique, complement
edges decode with the production polarity, operation tags and binary operand
order are exact, and gate operands refer strictly backward. Acceptance implies
`WellFormedSequence`, so left-to-right evaluation models every decoded gate
clause. Adding the final clause remains conditional on that evaluated
assignment satisfying it.

`Oak.CNFDenseAllocation` closes the next bounded snapshot seam. Its executable
checker models the production validator's nonnegative `cnfBuilder` projection:
the shared input/gate namespace is exactly dense and injective, gate outputs
are ordered and backward-referencing, folded gate shapes are absent, and every
gate has its exact unique-table key and output. Acceptance proves every
in-range DIMACS variable has exactly one input-or-gate owner, the decoded gate
sequence is well formed, and the existing Tseitin database theorem applies.
`TestValidateCNFAllocationMatchesLean` renders real production snapshots and
their Go decisions as kernel-checked Lean examples. This remains bounded
correspondence, not a universal Go-memory/map refinement or a proof of signed
projection, mutation history, clause emission, DIMACS, solving, LRAT, or
compiler verdict authority.

`Oak.CNFClauseTrace` extends the accepted allocation snapshot to the actual
signed builder and emitted clause lists. Its checker requires exact gate,
clause, and literal order, applies the builder-clause budget, rejects signed
zero, and preserves repeated or complementary final edges. Acceptance proves
that decoding the emitted list gives precisely the existing gate clauses plus
the supplied final obligation, including their exact initial RUP database.
`TestValidateCNFTraceMatchesLean` checks 72 fixed production decisions and
replays 71 nonnegative-edge snapshots in the Lean kernel; the remaining
negative-edge case must refuse projection. Shared builder/export corruptions
are included, so agreement between those two lists alone cannot pass.
These small fixtures do not exercise the 50-million-clause budget boundary.

`Oak.CNFClauseCertificate` composes that checked emitted database with RUP
acceptance. It proves the supplied final obligation is false under every
evaluation of the checked gate trace and discharges `DirectEncoding`'s
`cnf_complete` field. Word equality follows **conditional on an explicit
result-to-root equality premise**. Universal Go/projection refinement, that
source/root connection, DIMACS bytes, LRAT implementation refinement, and
compiler verdict authority remain separate obligations.

`Oak.CNFMemoWitness` proves the converse of the accepted gate-to-memo walk:
every memo hit names an actual decoded gate with that exact key and output.
`Oak.CNFReplayApply` models the native AND/OR/XOR replay's sorting, fold
precedence, complement edges, memo lookup, and integer guards.
`Oak.CNFReplayMemo` derives its Boolean memo-soundness condition from checked
allocation and gate consistency. Standalone folds deliberately retain the
production behavior of not rechecking edge allocation; their theorem proves
Boolean meaning, not input provenance.

`Oak.CNFReplayTerm` separately requires designated inputs to be actual input
slots and proves gate evaluation preserves them even under interleaved
allocation. Recursive replay therefore connects constants and pointwise
AND/OR/XOR expressions to their original-input semantics, including folds and
memo hits. `Oak.CNFReplayCertificate.replayed_words_equal` composes this with
the exact singleton final clause and accepted RUP: the words packed from the
supplied paired Boolean expressions are equal, without an assumed
result-to-root equality or CNF-completeness premise.

The production apply decisions and the original one-bit term/difference corpus
are kernel-pinned by `TestNativeCNFReplayApplyMatchesLean` and
`TestNativeCNFReplayTermMatchesLean`. `TestNativeCNFReplayWordPairsMatchesLean` adds
twelve word fixtures: 1/8/16/32/64-bit roots, parameter and operand truncation
and zero extension (including truncation followed by extension), shared
subterms, and interleaved input/gate allocation. Every bit root and the exact
direct-disequality root are checked against Lean. Concrete source input/output
values also pin designated input mapping and least-significant-bit-first
`resultWord` packing, including unequal words and bit 63. The shared test-only
syntax projector reads no producer term-memo roots; malformed tables/terms,
missing input bits, cycles, excessive depth, and excessive tree expansion
refuse. This does not universally refine Go source names/bit bindings, word
widths/adaptation, term-pointer memoization, reachable coverage, or the complete
native admission policy. In particular,
the model permits the empty mathematical difference, whereas the native
audit rejects empty result widths. Source lowering, symbolic execution,
DIMACS bytes, LRAT implementation refinement, and verdict authority remain
separate seams.

The next layer, `Oak.CNFWordInput`, checks named parameter bits using the
actual interleaving stride `parameters.length + 8`. It derives the inverse
DIMACS-output/source-key mapping from checked allocation and constructs the
initial assignment, rather than assuming input-slot meanings.
`Oak.CNFWordProjection` checks the supplied 1..64-bit word grammar: normalized
constants, named parameters with raw declared-width override/fallback, and
AND/OR/XOR. Projection preserves an independently defined bit semantics,
including truncation and zero extension at every node. Input carriers are
interpreted at their declared widths; this does not claim equality with Go's
witness evaluator on an unnormalized, out-of-domain `uint64` environment.

`Oak.CNFWordCertificate.projected_words_equal` checks complete nonempty result
pairing, derives equal widths, and composes word projection with root replay,
the exact singleton final clause, and accepted RUP. The independently
interpreted model words then have equal values without assumed input-binding,
word-to-bit, root-equality, or CNF-completeness premises.

`TestNativeCNFReplayWordMatchesLean` projects actual Go word syntax and
parameter/allocation tables, then kernel-checks complete replayed root vectors
and sampled word values. The bounded corpus spans 1/8/16/32/64-bit terms,
declared-width override/fallback, adaptation, high-bit constants, and
interleaved allocation including nonzero bit positions. Go witness values
are normalized to the named declared widths before comparison.

This covers the nonconstant certificate path, not settled roots or complete
Go replay admission. Whole children are syntax-checked, but discarded high
intermediate roots need not be replayed by the projected final bits. The input model's
extra safe-subtraction check can refuse earlier for artificial `maxInt` values
smaller than a parameter position. Universal Go graph/table/signed-field
projection, pointer memoization, reachable coverage, machine representation,
source lowering, symbolic execution, DIMACS/LRAT implementation refinement,
and compiler verdict authority remain separate obligations.

`Oak.CNFWordSettled.checkEqual` separately covers constant-false disequality.
It checks dense allocation even when the result folds to a constant, projects
both complete nonempty words, and replays their exact difference to zero.
`checkEqual_sound` proves equal widths and values at every typed model input
without a singleton clause, DIMACS, RUP, or an assumed word/root equality.
The certificate and settled paths share the word-projection proof. True and
nonconstant roots refuse this equality-only checker; a semantically equal
distributivity case can still need a certificate, so refusal is not inequality.
`TestNativeCNFReplaySettledMatchesLean` pins sixteen production outcomes to the
kernel, including identity, commuted gates, width adaptation, high-bit
constants, true/pending roots, malformed widths/constants, and allocator/memo
corruption behind false roots. `Oak.CNFMetadataSettled.check` additionally gates
this path with the complete header check, including unused metadata for
constant-only words. `check_sound` derives valid parameters, exact ordered
names, and equal word widths/values using the same checked parameters.
Twenty-four production fixtures kernel-pin the combined decisions, including
malformed tables, unsupported modes, changed used widths, and refusal despite
valid metadata when allocation or settled equality fails. The native audit's
pointer/intermediate-root coverage policy, arbitrary Go-to-model refinement,
source/ISA closure, and compiler verdict authority remain separate obligations.
In particular, the checked recording trace is not yet bound to the same
semantic allocation and word roots by this composition.

`Oak.CNFReplayHeader` now models the constructor's metadata check separately
from gate/memo validation. It checks disabled abstraction modes, unique
nonempty ordered parameter names, exact table counts, explicitly present
indices at their required positions, and widths in 1..64. Acceptance proves
valid ordered parameters and excludes extra index/width keys. The production
constructor now rejects a missing first index even when an unrelated key
preserves the table size: a missing Go map entry must not count as index zero.
`Oak.CNFMetadataCertificate.projectWords` runs this header check before word
projection, including for constant-only words whose unused parameter tables
would otherwise escape leaf checks. `metadata_words_equal` composes those
exact returned parameters with the existing projection/replay/clause/RUP
theorem; it adds no assumed input or root semantics.

`Oak.CNFReplayCoverage` models the three replay-map counts and all nine saved
scalar shape fields checked by `finish`. Its `finish_exact` theorem derives
exact term keys/root vectors and input/gate key domains only for states
reached from empty by admitted recordings against a fixed producer. Repeated
cache hits/writes preserve that state. Numeric completion alone is not content
validation: same-size foreign keys or changed roots can pass it, and equal
scalar shapes do not prove producer immutability. `TestNativeCNFReplayHeaderMatchesLean`
and `TestNativeCNFReplayFinishMatchesLean` kernel-pin bounded actual Go decisions,
including that limitation. Faithful map/pointer/key projection, a proof that
the actual Go recording trace is admitted against unchanged producer contents,
full graph traversal/intermediate-root coverage, and settled admission remain
open. These bookkeeping laws are distinct from the final-root semantic theorem.

The three production recording sites now live in private checked helpers:
`recordTerm` compares exact producer roots before updating the replay memo,
and `inputEdge`/`gateEdge` require present, in-range, safely doubled outputs
before recording their keys. The recursive walker and binary replay use these
helpers; the refactor adds no trace storage or extra whole-graph pass.
`Oak.CNFReplayRecording` models those guarded updates, including repeated
keys, and proves that every accepted step preserves admitted coverage against
a fixed producer. Its executable event run starts from empty and establishes
the invariant. `Oak.CNFReplayRecordedCoverage.check_exact` composes that run
with the actual projected counts and numeric completion check to derive exact
domains/root lookups without a caller-supplied reachability premise.

`TestNativeCNFReplayRecordingMatchesLean` kernel-pins bounded sequences of
actual helper calls, their returned edges and projected map contents, including
repeated writes and refused steps. Refusing a step leaves its input state
unchanged; it does not roll back earlier successful writes. A separate source
structure regression keeps replay-map writes at the checked helper sites.
Neither test is a universal Go control-flow or aliasing proof. Faithful
pointer/key/signed-field projection, the whole walker's trace correspondence,
producer immutability and all semantic/serialization/verdict seams above
remain separate. In particular, these helpers do not authorize arbitrary
producer roots merely because their bookkeeping agrees.

`Oak.CNFFinalObligation` separately models already-decoded trap and claim roots.
It proves the exact four-way decision—true-trap refutation takes precedence
over false-claim refutation, an all-constant safe obligation is proven, and
otherwise a nonempty clause retains symbolic traps in supplied order followed
by the negated symbolic claim. For a pending outcome, satisfying that clause is
equivalent to some trap firing or the claim being false; the theorem composes
with the gate/database characterization above.

`Oak.CNFTermRoot` closes a bounded semantic bridge for a supplied normalized
one-bit Boolean shell: constants, designated inputs, complement, and
gate-emitting AND, OR, XOR, and ITE. If its `Encodes` relation connects those
terms to decoded roots in a gate-consistent raw-gate list, root evaluation is
the term evaluation. The theorem carries that equality through the ordered
trap/claim counterexample condition and the pending builder database, and an
accepted `CNFBuilderTrace` supplies the needed gate-consistent assignment.
This is conditional term/root evidence, not a proof that the Go blaster
constructs `Encodes`.

The narrower `asm.ExportNativeBitwiseEqualityAudit` now checks that connection
for one closed word grammar: scalar parameters, constants, width adaptation,
and pointwise AND/OR/XOR only. It independently walks the actual machine and
Oak term DAGs without calling `blaster.blast`, reconstructs interleaved input
indices and every constant/identity/complement fold, looks up each non-folded
gate through the already-audited exact memo, and requires complete reachable
term/input/gate coverage. It then reconstructs the final root as the
low-to-high OR of corresponding-result-bit XORs. Any fresh executor symbol,
unsupported term, malformed width, missing or extra memo/input/gate, changed
root, or polarity mismatch refuses the audit. `Oak.CNFBitwiseWordRoot` proves
that this direct root is true exactly when the two fixed-width results differ
and composes that fact with the existing accepted-RUP contract.

At the concrete export boundary, `validateCNFObligation` independently replays
the supplied trap terms in slice order and the claim term through the
completed blaster's memo. It requires exactly one bit per root and no change to
the builder/blaster count snapshot, then streams those roots against the
producer's filtered edge sequence and four-way outcome. This check runs before
every successful return, including settled paths. On a pending path,
`validateCNFTrace` additionally audits the actual `cnfBuilder` snapshot before
counts or DIMACS text become authoritative. It checks shared-allocation
coverage and disjointness, ordered outputs and backward operands, and an exact
bijection from every recorded gate to its production-shaped unique-table memo
key and output. It rejects binary/ITE shapes the production builder should
have folded, reconstructs and streams the exact 3/3/4/6 raw clauses against
both the builder and emitted lists without sorting or deduplication, and
independently converts the checked obligation edges into the one final clause.
Settled outcomes run the same dense, injective, input/gate-disjoint allocation
and exact gate-memo audit without requiring an emitted clause. Violations or
mismatches within those representations refuse export.
The pending check adds no gate pass for the memo audit; its success-path
workspace is one byte per allocated variable plus fixed-size gate-clause
storage. The standalone gate/memo scan allocates no auxiliary storage; root
replay is memo-only and linear in the number of roots.

This still is not a universal Go-to-Lean refinement. The new direct replay
checks operation, fold, term-memo, input, and final-root selection only for its
closed AND/OR/XOR word grammar. Comparisons, arithmetic, shifts, ITE/selects,
fresh symbols, traps, calls, loops, domains, memory/effects, aggregates,
floating point, and SIMD remain on the broader audited path, where actual Go
satisfaction of `CNFTermRoot.Encodes` is still open. The general obligation
audit establishes assembly from memo-replayed roots, not the correctness of
all term-to-root blasting.
Settled paths run the root and allocator/gate-memo audits but have no emitted formula
for the clause-trace audit. Bit-blaster semantics, trap/claim term-list
provenance and source ordering, DIMACS serialization and parsing, and formal
implementation correspondence remain separate obligations.

This is an **additional audit**, not a compiler admission path: it cannot
create or promote `VerdictProven`, and the verifier cache cannot stand in for
regeneration. `Oak.NativeEqualityCertificate.accepted_implies_equal` states
the abstract composition from an accepted RUP derivation and a complete exact
disequality encoding to pointwise `BitVec` equality. The concrete term-to-CNF
encoder, DIMACS and checker implementation correspondence, machine symbolic
execution, Oak lowering, rewrite-body authority, and later ISA/object/link
links remain in the TCB. The leaf placement is complete; requiring freshly
regenerated certificate evidence during selection remains a later milestone.

**Conditional bodies (second increment).** `csel` and `cset` join the
instruction table (`csel wD, wN, wM, cond` / `cset wD, cond`; a condition
code is an operand; both consume flags under the same dominance rule as
`b.cond`). The executor tracks the flags as *the operands that produced
them*: `cmp l, r` and `subs` leave NZCV as the flags of `l - r` at the
operands' width; `adds` leaves flags no comparison describes (a select
after it is trusted, never falsely proven). A select lowers to `cond ? a :
b` over a comparison term; on the Oak side a two-armed Bool conditional
`x < y ? a | b` whose scrutinee compares parameters lowers to the same
shape, with the condition code chosen from the operator *and the parameter
type's signedness* (`<` on `u32` is `lo`, on `i32` it is `lt`). Deciding
the comparison is the flag computation itself: the blaster runs the
complement chain, takes C as its carry-out, Z from the difference, N its
sign, V the subtraction's signed overflow, and applies ARM's condition table
(`asm/blast.go`'s `condition`); the witness evaluator computes the
comparison directly. `Oak.AssemblerSemantics` ties the two readings:
`flagsOf`, `Cond.holds`, and `condHolds` are the table; `c_eq_carry` proves
C is the chain's carry-out; `eq_holds_iff`, `hs_holds_iff`, `lo_holds_iff`,
`hi_holds_iff` prove the unsigned codes are the comparisons Oak lowers to;
the four signed codes are checked exhaustively at width 4 against
`BitVec.slt`; `csel_lo_max` is the unsigned maximum on the semantics. `mi`,
`pl`, `vs`, `vc` (single-flag reads) and conditions composed with `&&`/`||`
remain outside the subset (trusted). Executed: `max32` via `cmp`/`csel lo`
proven and run both ways; `csel hi` for `a < b` refuted at the gate with a
concrete counterexample; `lo` for a signed comparison refuted at
`a = -1, b = 0`.

**Acyclic branches (third increment).** The executor unfolds a body into
its paths: `b.cond L` forks the symbolic state — the taken path continues
at `L` under the branch's condition (read off the flags exactly as `csel`
does), the fall-through under its negation — and the two results meet as a
select (`Oak.AssemblerSemantics.branch_as_select`; `branch_map` is the law
that lets paths rejoin at a shared tail through an unconditional `b`).
Every branch target must lie ahead of the branch: a backward target is a
loop, outside the subset, and the body is trusted, as is a body exceeding
the path budget. On the Oak side, nested conditionals lower to nested
selects, comparisons joined by `&&`/`||` lower to the strict and/or of their
0/1 terms (over pure comparisons of parameters, short-circuiting is
unobservable), Bool literals are `1`/`0`, and a Bool-typed body is its C
representation — so a range test `lo <= v && v < hi` is the specification
of a two-branch chain. The signed condition codes are now theorems at the
contract widths: `lt_holds_eq_slt_w32`/`_w64` (and `ge`/`gt`/`le`) prove
the N ≠ V reading against `BitVec.slt` for every 32- and 64-bit operand pair
by `bv_decide` (a SAT certificate the kernel checks). Executed: a clamp
with two branches and three paths proven and run both ways; `b.hs` for a
`<` branch refuted; an inclusive bound for an exclusive one refuted; a loop
trusted. **Register-offset span addressing** (`[x0, w9, uxtw #2]`, §7)
reaches the verifier as an element load whose index is the index register's
term: along an unrolled counted loop that term is a constant, so the load
is `v[k]` exactly as a constant offset would be; a data-dependent index
names no single element and is trusted. Executed: a four-element sum loop
walking a view by index proven against its Oak `while` (and against the
flat `v[0] + … + v[3]`), run both ways; three iterations refuted with
`v[3]` named; the data-dependent `while i < len(v)` walk checked but
trusted.

**Span memory (fourth increment).** A span or view parameter enters the
executor as its `{base, len}` pair: the base register holds an opaque
address term (no Oak spelling — a result depending on it can never match),
the length register the 32-bit parameter `len(v)`. A load `ldr rD, [xB,
#off]` whose base term is a span base reads the element parameter `v[k]`
with `k = off / elem`, admitted only when the offset is a whole element and
the register width is the element width; the seam checker has already
placed the load under a dominating `cmp wL, #N; b.lo` guard, so the
verifier asks only *which* element is read (`Oak.AssemblerSemantics.Span`,
`loadElem_at`, `guarded_index_in_bounds`). The Oak side lowers `len(v)` and
constant-index `v[k]` to the same parameters, with the element type's width
and signedness (`[]i32` elements compare signed). Stores through a span,
frame memory, moving bases, and loads whose width differs from the element
(`ldr w` over `[]u8`) stay outside the subset (trusted). Executed: a
guarded `pair_sum` over `[]u32` proven and run both ways; reading element 0
twice refuted with the elements named in the counterexample; a guard
constant of 3 for Oak's 2 refuted at `len(v) = 2`; a 64-bit first-or-default
and a signed head max proven.

**Counted loops (fifth increment).** The term constructors fold constants,
so a comparison of a counter that is a constant on every iteration decides
itself. The asm executor follows a backward branch whose condition folds
(and an unconditional `b`) instead of refusing it, bounded by a global
instruction-step budget; a backward branch whose condition is not constant
is a loop with a data-dependent trip count — trusted (so is an unconditional
`b` closing a loop in which the path forked on the inputs: the exit is the
fork). A counted loop whose body forks on the inputs still unrolls — its
closing branch is decided on every path — into up to 2^K paths, bounded by
the path budget (beyond it, trusted). On the Oak side the fallback
body may now be a statement block: typed locals with initializers,
assignments (at the local's declared width), and `while` loops whose
condition folds to a constant before every iteration (unrolled under a
budget; a data-dependent condition is trusted), ending in the result
expression. `Oak.AssemblerSemantics.counted_loop_unrolls` is the law: a
counter from 0 to N under fuel N + 1 runs exactly N times, so the loop is
the N-fold iterate of its body — the term both sides compute. Executed:
`3*a` by a three-iteration accumulate proven (linear form); four iterations
refuted; an eight-step popcount of the low byte proven at the bit level
against its Oak `while`, and run both ways; seven steps refuted with a
concrete input; data-dependent trip counts on either side trusted; a
three-iteration loop that branches on the input inside proven against its
conditional accumulate (eight paths) and refuted against the unconditional
one; nine such iterations exceed the path budget and are trusted. **Data-dependent loops (sixth increment).** A loop whose trip count depends
on the inputs is summarized rather than unrolled: on meeting a `while`
whose condition does not fold (Oak) or a recognized loop — header label,
`cmp` + `b.cond` exit, straight-line body, unconditional back edge — whose
exit does not fold (asm), the executor records a **loop event**: the
loop-carried variables' values at the header, fresh symbols standing for
them on an arbitrary iteration, the continue condition over those symbols,
and their values after one iteration; it then continues past the loop on
the fresh symbols (the exit sees the header values of the exiting
iteration; asm scratch registers are unbound after the loop). Element reads
at a symbolic index become **select** terms — evaluated through a fixed
element-content function, and bit-blasted as uninterpreted values shared by
selects with identical index bits (sound for equality: equal under
independent element values means equal under every memory). Verification
then has two layers. **Witnesses**: both sides are re-executed on small
concrete inputs, under which the loops become counted and unroll; a
disagreement is a mismatch with a concrete input (a stride-2 walk, summing
indices instead of elements, returning the counter — all refuted). **The
coupling proof** (`Oak.AssemblerSemantics.whileFuel_coupled`): each Oak
loop variable is paired with a register of the same width whose header
value is bit-level equal — a small search, since two zeroed counters start
alike — and the pairing is accepted when the continue conditions are
proven equal and one iteration provably preserves every pair; the results
after the loops are then compared as usual over the fresh symbols. The sum
over a view of any length, and an n-fold 64-bit accumulate, are **proven**;
the commuted body is the same loop; a count-down asm loop against a
count-up Oak loop cannot be coupled and is **witness-checked** (evidence,
never a false mismatch); a loop on one side only is trusted. Executed:
`sum` over views of length 5, 2, and 0, both ways. **Forks inside the
body**: a recognized loop body may branch forward within itself; one
iteration is then executed along every path (a body-path budget bounds
them) and the paths merge register by register into selects on their path
conditions at the back edge. On the Oak side a statement-level conditional
`c ? { x = e } | { }` runs each arm on a snapshot of the locals and merges
the locals either arm assigns as selects — so the branchy asm, the
`cset`-based asm, the value-position Oak spelling, and the statement-level
Oak spelling of "count the elements above a threshold" are all one loop,
and a running maximum by conditional move is proven; the wrong branch sense
is refuted on a concrete input. **Affine couplings with invariants**: a
pairing may relate a register to an Oak variable by `r = x + b` or
`r = b - x` with `b` read off the header values and required to be
loop-invariant (equality is `b = 0`); the Oak symbols are substituted by
the inverse expressions. The Oak guard weakened to its closure (`i < n`
gives `i ≤ n`) is a candidate invariant — admitted when it holds at the
header and one iteration preserves it under the guard — and every check
(condition agreement, body preservation, and the exit comparison under the
negated guard) is a bit-level implication from the invariant, so R in
`whileFuel_coupled` is the affine relations conjoined with the invariant.
The exit comparison in loop mode never reports a symbolic disagreement as a
mismatch (the state may be unreachable); only the concrete layer refutes.
A count-down asm loop (`w1 = n - i`, under `i ≤ n`) and an inclusive
1-based counter (`w9 = i + 1`) are now proven against the count-up Oak
loop. **Nested loops**: the events form a tree in creation order with
parent links on both sides — an inner loop met while executing the outer
body is summarized in place, with fresh symbols namespaced per event
(`loop2.j`), and the body continues at its exit; the asm shape admits
recognized inner loops inside a body, and Oak loop bodies admit local
declarations (a body-local counter is the body's own, not an outer
loop-carried variable — declared at the body's top level, in a nested
loop, or in the arm of a conditional, as the Teddy verifier's inner
literal loop declares its counter). The coupling pairs every event's variables in one
search (an inner header mentions the outer symbols, so candidates are read
under the substitution so far) and checks each event under its premise:
its invariant and guard, its ancestors' invariants and guards, and its
children's exit premises — an outer body's successors mention the inner
loops' exit symbols. The nested `n × m` counter and row sums over a view
are proven; an inner stride of two is refuted on a concrete input; loops
that nest differently on the two sides are trusted. **Flags from additions
and compare-and-branch.** `adds` leaves NZCV as the flags of `left + right`
(`Oak.AssemblerSemantics.addFlagsOf`; `add_carry_iff`: the carry is the
unsigned overflow, `a + b < a`), so the idiomatic saturating add
`adds; csel cs` is proven against `a + b < a ? max | a + b`; every code is
read through one NZCV table for both flag kinds, which brings `mi`/`pl`/
`vs`/`vc` into the verified subset (`mi` after `cmp` is the difference's
sign bit, `vs` after `adds` the signed overflow). `cbz`/`cbnz` and
`tbz`/`tbnz` join the instruction table as conditional branches without
flags (the checker reads the register and bounds the bit index); the
executor, the loop-body executor, and loop recognition treat them like
`b.cond`, so a count-down loop exiting through `cbz` is proven by the
affine coupling and a `tbz` bit test verifies. A `u16` or `u8` (`i16`,
`i8`) loop counter lives in a 32-bit general register, zero- or
sign-extended after each step (`and #0xFFFF`, `uxth`, `sxth`); the
coupling pairs the narrow Oak variable with the register through a
widening image, each extension a candidate one iteration must preserve
(the OS pilot's `i: u16` over `max_pages` in `reset`, which had "no
register as an affine image"; `compiler/e2e_native_narrow_counter_test.go`).
Byte-offset pointer walks
(`[xB, xO]`) remain deliberately outside the subset: the scaled-index form
is the idiom and costs nothing on AArch64, and a byte offset would need
value tracking the seam checker fails closed on. **Instruction breadth.**
`ldrb`/`ldrh`/`strb`/`strh` access one- and two-byte elements (the span
element size must match; the indexed form takes `uxtw #0`/`uxtw #1` and
bytes emit as `[x0, w9, uxtw]`), and a narrower load zero-extends the
element into its `w` register — so packet-buffer kernels over `[]u8` verify
(a byte checksum by coupling, a big-endian 16-bit field). `mul` is a term
operation (a constant factor keeps the linear form: `a * 10` is proven
linearly; two symbolic operands blast as a shift-and-add product within the
budget or stay evidence), `neg` and `mvn` are subtraction from zero and
exclusive-or with all ones, `asr` is the arithmetic shift, and `tst` sets
the flags of the AND (a third flags kind; C and V clear), so `tst; cset ne`
is a bit test. Note Oak's shift and bitwise operators take unsigned
operands only (`20-types.md`: bitwise on signed values is refused), so
`asr` never implements an Oak body; should a signed shift ever be spelled,
the verifier refutes the arithmetic reading at a negative input rather than
assuming it. **Frame memory.** The executor carries sp's displacement
(exactly the checker's number, through `sub`/`add sp` and pre/post-index)
and a map from entry-relative slot addresses to the stored terms
(`Oak.AssemblerSemantics.storeSlot`, `loadSlot_storeSlot`): `str`/`stp`
record, `ldr`/`ldp` read back a slot stored with the same width, and a load
of a slot never stored on the path, a width mismatch, or a narrow reload is
outside the subset (trusted — never a fresh value that could match by
accident). Callee-saved registers read before any write are the caller's
opaque values, so a save/use/restore body round-trips them and is proven;
spills and reloads are proven; reloading the wrong slot is refuted. Frame
memory inside a loop body stays outside the subset. **Bit fields,
conditional compare, conditional increment/negate, multiply-add.**
`ubfx`/`ubfiz`/`sbfx`/`bfi` (the checker bounds the field inside the
register) lower to shift/mask/or terms — `ubfx` is the extractor spelled
directly, `bfi` keeps the destination's other bits, `sbfx` shifts the field
to the top and arithmetic-shifts it down. `ccmp` reads and sets flags: the
new flags are the comparison's when the prior condition holds and the
immediate NZCV otherwise (`Oak.AssemblerSemantics.ccmpFlags`), so the
range-check chain `cmp v, lo; ccmp v, hi, #2, hs; cset lo` is proven
against `lo <= v && v < hi` and the wrong immediate (`#0`, which leaves
`lo` true on the failing path) is refuted. `cinc`/`cneg` are selects
(`cinc_eq_csel`), `madd`/`msub` multiply-add terms (a constant factor stays
linear). The Oak side gained the prefix `^` (bitwise not).

**General-purpose ISA coverage.** The table now spans the A64
general-purpose instruction set; `asm/isa_test.go` is the coverage
witness (every mnemonic parses, matches a form, passes the checker, and
renders). Operands: shifted registers (`x2, lsl #3`, also `lsr`/`asr`/`ror`)
on the arithmetic and logical group, extended registers (`w2, uxtw #2`,
`sxtw`) on `add`/`sub`/`cmp`/`cmn`, and shifted immediates (`#imm, lsl #16`)
on the wide moves. By group, with the verifier's status:

| Group | Instructions | Verifier |
| --- | --- | --- |
| arithmetic, carry | `add sub adds subs adc sbc adcs sbcs neg negs ngc ngcs cmp cmn madd msub mneg` | modeled (`adcs`/`sbcs` flags unknown) |
| logical | `and ands orr eor bic bics orn eon tst mvn` | modeled |
| shifts, rotates, fields | `lsl lsr asr ror extr ubfx ubfiz sbfx sbfiz bfi bfxil bfc`, and `lslv lsrv asrv rorv bfm sbfm ubfm` under their own names | modeled (the raw names checked only) |
| bit manipulation, extends | `rev rev16 rev32 rbit clz cls sxtb sxth sxtw uxtb uxth` | modeled (`clz` as a priority encoder) |
| wide moves | `movz movn movk` | modeled |
| conditional | `csel cset csetm csinc csinv csneg cinc cinv cneg ccmp ccmn` | modeled |
| multiply, divide | `mul smull umull smaddl umaddl smsubl umsubl smnegl umnegl smulh umulh udiv sdiv` | modeled; two symbolic operands, high products, and division exceed the bit-level budget (evidence), except that a high word computed by 32-bit halves is spelled `umulh` in the comparison's canonical form and so meets the instruction term for term (§9.as); Oak's `/` and `%` trap and stay unlowered |
| memory | `ldr str ldp stp ldnp stnp ldrb ldrh strb strh ldrsb ldrsh ldrsw ldpsw ldur stur ldurb ldurh sturb sturh ldursb ldursh ldursw`, the unprivileged `ldtr sttr ldtrb ldtrh sttrb sttrh ldtrsb ldtrsh ldtrsw`, `adr adrp`, `prfm prfum rprfm` | loads through spans and the frame modeled (sign-extending loads sign-extend the element); the unprivileged forms, `adr`/`adrp`, and the prefetches checked only |
| ordered, exclusive, atomic | `ldar ldxr ldaxr ldapr stlr stxr stlxr ldlar stllr` (+`b`/`h`), the pairs `ldxp ldaxp stxp stlxp`, the LSE set `ldadd ldclr ldeor ldset ldsmax ldsmin ldumax ldumin swp cas` × {`-`,`a`,`l`,`al`} × {`-`,`b`,`h`}, `casp` × {`-`,`a`,`l`,`al`}, the store-only `stadd stclr steor stset stsmax stsmin stumax stumin` × {`-`,`l`} × {`-`,`b`,`h`}, `clrex` | checked: a guarded writable span, one element or pair sized by the value registers, roles per operation (`stxr`/`stxp` write their status register, `cas`/`casp` read every register, the store-only forms write none); trusted by the verifier |
| branches | `b b.cond cbz cbnz tbz tbnz bl blr br ret ret-xN` | `br`/`blr` checked as an indirect transfer/call; trusted |
| hints, traps, exceptions | `nop wfe wfi sev sevl yield csdb esb ssbb pssbb hint brk svc hvc smc` | `wfi`/`wfe`/`sev` are system effects (below); the other hints have no value semantics and are passed over; `brk` ends control; `svc`/`hvc`/`smc` need `system` and clobber the caller-saved state; trusted |
| system, barriers, maintenance | `mrs msr eret eretaa eretab dmb dsb isb dc ic tlbi at cfp cpp dvp` | checked under `system`. `msr`, `dsb`, `dmb`, `isb`, `tlbi`, `eret` (with `wfi`/`wfe`/`sev`) are proven as **ordered system effects** — which instruction, with which operand value, in which order, at which place among the stores — and nothing is proven of what they do ("System effects" below). `mrs`, `eretaa`/`eretab`, `dc`, `ic`, `at`, `cfp`/`cpp`/`dvp`: trusted |
| CRC, flags | `crc32{b,h,w,x} crc32c{b,h,w,x} cfinv` | checked; trusted |
| scalar floating point | `fmov fadd fsub fmul fdiv fnmul fmax fmin fmaxnm fminnm fneg fabs fsqrt frint{a,i,m,n,p,x,z} fmadd fmsub fnmadd fnmsub fcmp fcmpe fccmp fccmpe fcsel fcvt fcvt{z,a,m,n,p}{s,u} scvtf ucvtf frecpe frecps frecpx frsqrte frsqrts facge facgt fcvtxn` on the `h`/`s`/`d` views; `f32`/`f64` parameters bind to `s`/`d` registers, results return in `v0` | checked (forms, view widths, `fcmp` flags feed `b.cond`/`csel`/`fcsel`); trusted |
| NEON integer | arithmetic, logical, bitwise selects (`bsl bit bif`), saturating, halving and rounding-halving forms (`shsub uhsub srhadd urhadd sqabs sqneg suqadd usqadd`), absolute differences with accumulate (`saba uaba sabal uabal sabdl uabdl`), pairwise, compares (register and against zero), min/max and reductions (`addv smaxv … uaddlv`), shifts, rounding shifts, and shift-inserts (`srshr urshr srsra ursra sqshlu sqrshl uqrshl`), saturating doubling multiplies (`sqdmulh sqrdmulh sqrdmlah sqrdmlsh sqdmull sqdmlal sqdmlsl`), widening and narrowing (`ushll xtn sqxtn sqxtun uaddl umull uaddw addhn raddhn subhn rsubhn shrn sqshrun sqrshrun …` and their `2` halves), integer reciprocal estimates (`urecpe ursqrte`), `dup ins umov smov mov ext tbl tbx zip uzp trn rev16/32/64 cnt movi mvni` | checked: arranged operands agree unless the instruction widens, narrows, or reduces; lanes bounded at parse; trusted |
| NEON float | `fadd fsub fmul fdiv fmla fmls fmulx fabd fmax fmin faddp fmaxp fminp fmaxnmp fminnmp` (and their scalar pairwise forms) `fneg fabs fsqrt frint* fcmeq fcmgt fcmge fcmlt fcmle facge facgt frecpe frecps frsqrte frsqrts fcvtn fcvtl fcvtn2 fcvtl2 fcvtxn fcvtxn2` and the vector conversions | checked; trusted |
| vector memory | `ldr str ldp stp ldur stur` of `h`/`s`/`d`/`q`; `ld1 st1 ld2 st2 ld3 st3 ld4 st4 ld1r ld2r ld3r ld4r` with register lists | checked: sizes from the register view (a `q` load moves 16 bytes; `ld2 {v0.2d, v1.2d}` 32), through guarded spans or the frame; trusted (the verifier never keys vector state with the general registers) |

| Apple M-series extensions (ARMv8.4–8.6, arm64e) | pointer authentication (`pac*`/`aut*` register, zero-modifier, and `sp`/`lr` forms, `xpac*`, `pacga`, `retaa`/`retab`, `eretaa`/`eretab`, `braa`/`brab`/`blraa`/`blrab` and z forms, `ldraa`/`ldrab`), `bti`, `sb`, `dgh`, `wfet`/`wfit`, FlagM/FlagM2 (`setf8 setf16 rmif axflag xaflag`), RCpc2 (`ldapur*`/`stlur*`), FP16 scalar arithmetic on the `h` view, DotProd (`sdot udot`), I8MM (`smmla ummla usmmla usdot sudot`), BF16 (`bfdot bfmmla bfmlalb bfmlalt bfcvt bfcvtn bfcvtn2`), FHM (`fmlal fmlsl` and `2` forms), FCMA (`fcadd fcmla`, rotations validated), JSCVT (`fjcvtzs`), FRINTTS (`frint32z/x frint64z/x`), crypto (`aes* sha1* sha256* sha512* eor3 rax1 xar bcax pmull pmull2` with the `1q` arrangement), scalar NEON integer forms on `b`/`h`/`s`/`d` | checked (`paciasp`-style link-register signing is transparent to the callee-saved discipline; authenticated returns and indirect transfers follow the `ret`/`br`/`blr` rules); trusted |

| SVE and SME (streaming SVE, SME, SME2, SME_F64F64, SME_I16I64 — the M4's set; `asm/isa_sme.go`) | every mnemonic of the generated encoding table on those features — the streaming-legal SVE data processing, predicates and compares, `whilelt`/`ptrue`/`cntp`, the SVE loads and stores (`ld1w {z0.s}, p0/z, [x0, x1, lsl #2]`, `[x0, #1, mul vl]`, multi-vector groups under `pn8/z`), `smstart`/`smstop`, `zero`, the outer products (`fmopa fmops bfmopa smopa umopa sumopa usmopa addha addva`), tile slices and array vectors (`mova`, `ld1w {za0h.s[w12, 0]}`, `fmla za.s[w8, 0, vgx4]`, `ldr za[w12, 0]`), `luti2`/`luti4` over `zt0` | checked: the legal operand forms are exactly the readings of Arm's templates (the encoder's structural match decides — no hand-written form list); mode, zeroing, and authority per §3 | trusted |

The bitvector verifier does not model floating-point or vector values: any
body touching a vector, scalable, or ZA register is trusted per §5 and says
so. What the table does not cover, by design: non-streaming SVE (the M4
has SVE only inside streaming mode), the SME features beyond the M4's
(SME2p1 and later, the FP8 and B16B16 products), strided multi-vector
lists and `psel`, and the system-register namespace beyond `mrs`/`msr`
(any register name is accepted under `system`; the system-effect
comparison reads only the names in Arm's table).

**System effects: order and operands proven, meaning trusted
(2026-11-30).** A system-register write, a barrier, a TLB invalidation, a
wait, and an exception return have no value the bit-vector model can
state: what they do is the processor's. The verifier therefore models
none of it. It proves that the machine body performs **the same ordered
sequence of them as the Oak body**, and stops there
(`asm/system_effects.go`).

Each such instruction is one uninterpreted *event*:

| Part of an event | What it is |
| --- | --- |
| identity | the mnemonic with its register name, option, and immediate: `msr hcr_el2`, `msr daifset, #2`, `dsb ish`, `tlbi vmalls12e1is`, `isb`, `wfi`, `eret`. A system register is identified by its encoding in Arm's table (`op0, op1, CRn, CRm, op2`), so two names of one register are one identity |
| operand values | the 64-bit value of each general-register operand: what `msr` writes, the operand of a `tlbi` that takes one; for `eret`, the registers the Oak body hands over (`arm64.eret_x0(v)`: `x0`) |
| condition | the inputs on which the event runs: those on which no trap precedes it |
| place | the stores made before it, span by span, in order, and the loads made before it, in order |

The machine side's events are the system instructions the executor meets,
in program order. The Oak side's are the instruction functions in
statement position — `arm64.write_X`, the barrier, maintenance,
event-control, and control-transfer functions, each the instruction its
catalog names (`semir`), and an atomic fence, which is its `dmb`
(`65-machine-memory.md`) — in evaluation order. Two bodies agree when the
two lists have one length and, pair by pair in order:

- the identities are the same;
- the conditions are equivalent **on every well-typed input**, not only
  where the machine does not trap. The events that precede a trap are
  therefore the same events on both sides: an event hoisted above a guard
  or sunk below one is never proven;
- the operand values are equal wherever the event runs;
- the stores before the event are the same ordered stores to each span:
  the same number, and pairwise equal indices and values. A store never
  crosses an event, in either direction, even when the final memory would
  be the same (the break of a break-before-make moved below its
  invalidation leaves the same final descriptor and is refused);
- the loads before the event are the same ordered loads: the same number,
  and pairwise the same cell (the same span at a provably equal index). A
  load never crosses an event in either direction: a system instruction
  may change what a load observes (a translation change, an invalidation,
  another processor's store behind a barrier), so a read the Oak body
  makes before an `isb`, an `msr` or a `tlbi` and the machine body makes
  after it is not the same read, whatever the sequential memory model
  says of its value. A load is every read a side makes through a span —
  a parameter's, a constant table's, a frame array's. The rule is
  conservative: a forwarded load (no instruction), a repeated one, and a
  dead one dropped all change the count and leave the body trusted. A
  body with events that reads a package cell is trusted (the cell read's
  place is not recorded).

Nothing in the comparison reorders, merges, drops, or duplicates an event.
The result, the package state, the final span memory, and the trap domain
are proven as for every other body, before the events are compared.

The verdict is `proven`, and says which kind: its message ends *"its N
system instructions proven as an ordered sequence of system effects (…),
in order with its stores — what each instruction does, its encoding, and
its register name are trusted"*, `asm.Verdict.SystemEffects` lists the
events in order, the verdict cache stores the list (format 4; an entry
that does not state it is not read), and the pass's totals count such
proofs within the proven and apart: `…; 1 of the proven as ordered system
effects (what the instructions do is trusted)`. It is proof enough for the
candidate search (`opt.Search.RequireProven`: the cleaned-up body of a
cold-entry routine is selected on it). It is **not** enough for the
verified profile, which admits no trusted part: such a body is held back
as *"trusted: what its system instructions do (proven only as an ordered
sequence of system effects)"*.

What is proven, and what is not:

| | |
| --- | --- |
| Proven | the machine body issues exactly the Oak body's system instructions, each with the Oak body's operand value, in the Oak body's order, each on the inputs the Oak body issues it on, each after exactly the stores and the span loads the Oak body made before it |
| Trusted: meaning | what any of these instructions does — that `msr hcr_el2` changes the hypervisor configuration, that `dsb` waits, that `tlbi` invalidates, that an `isb` is where a register write takes effect, that the sequence is a correct protocol. Two bodies with the same events in the same order are equal under any meaning; no meaning is claimed |
| Trusted: encoding | that the assembler encodes each instruction as Arm specifies (§9; the cold-entry and barrier words are pinned through Arm's decoder below) |
| Trusted: the names | that the register an Oak function names, and the instruction the catalog gives a function, are the ones the programmer meant; and the registers an `eret` leaves to its target beyond those the Oak body hands over |
| Trusted: the Oak traps | the event conditions are compared against the Oak traps the lowering collects (the bounds checks, asserts, and operations of §8); a trapping construct outside that collection is outside this comparison as it is outside the trap-domain obligation. The comparison of event conditions is in both directions on every well-typed input, as the trap-domain obligation itself is since 2026-11-30 (§8, "Two-way trap-domain admission"): a body with events is proven only when both are |
| Not claimed | the stores that precede a trap, on an input that traps (as for every body, §8); the relative order of stores to two different spans between two events |
| Not claimed: frame loads | the place of a load from the body's own frame (a spill reloaded, a saved register restored). The frame is the body's private memory under the seam checker's stack discipline, and the Oak body has no load to compare it with: a local is a value, not memory. A body that changes the translation of its own stack is outside what either side describes |

What stays outside the model leaves the body **trusted**, with the
reason, never proven:

- `mrs`: the value a read delivers depends on the events before it, and
  an unknown that depends on a trace is not a term of this model. A body
  with a register read is trusted (`instruction mrs`).
- A system instruction in a body with a conditional branch, a loop, or a
  call. The paths could perform different sequences; the model reads one
  straight path with its trap guards. (A branch to the trap block is not a
  fork: it is the event's condition.)
- An instruction function anywhere but among the top-level statements of
  the verified function's own body: reached through a call, under a
  conditional, in a loop, or in a function with a result. A caller of a
  function that holds an `arm64.*` instruction function is trusted: its
  summary does not carry the callee's events.
- **An atomic fence off the top level.** A fence the Oak lowering passes
  over — under a conditional, in a loop, in a value, through an inlined
  call — is compared against no barrier, so a proof may not stand on it
  (`asm/ordering.go`, `verifyOrdering`, for every body, with or without
  other system instructions). One case is accounted for: the machine
  reaches the fence by a real `bl` to the same callee. Each summary of a
  call records the fences the callee's Oak body holds; the Oak lowering
  records, for each outermost inlined call, the fences met inside it; the
  two must agree as multisets of (callee, barriers). The caller is then
  proven relative to the callee (`Verdict.Callees`) and claims no system
  effect of its own; the fence is the callee's, whose own verdict carries
  it as a system effect when it is a top-level statement there, and is
  trusted otherwise. Any other passed-over fence — no barrier on the
  machine at all, the callee inlined by the machine, a call made another
  number of times, a fence inside a loop or a conditional of the body
  itself — leaves the body trusted. (`atomic_fence_relaxed` is not in the
  catalog: a call to it is an unknown statement, and the body trusted.)
- A body that also writes package state.
- A spelling the model does not read: a barrier by its number or with an
  alias operand (`dsb #11`, `isb sy`), a register by its encoding
  (`s3_4_c1_c1_0`). Only canonical spellings are read, so that two
  identities are two instructions.
- A difference between the stores before an event, or between the loads
  before it: the body is trusted, not refuted. The comparison does not
  tell a store moved across a barrier from a dead store the memory model
  would allow, nor a moved load from a forwarded or repeated one, so it
  calls none of them a bug and proves none.

A definite difference is a **mismatch**, as for a value: another
instruction, another count, another order, another operand value, an event
the Oak body performs on inputs where the machine has already trapped. A
hand-written unit with such a body is rejected. The opposite difference —
the machine performs an event on inputs where the Oak lowering collected a
trap before it — is what an elided guard looks like; the facts that would
justify one are the seam checker's and are not premises here, so that body
is trusted: not proven, and not called a bug.

Before this increment the `wfi`/`wfe`/`sev` hints were passed over as
having no value, so a unit with a stray `wfi` was proven equal to an Oak
body without one; they are events now, and that unit is a mismatch.
`sevl`, `yield`, `csdb`, and `esb` are still passed over.

A last gate keeps the claim closed: a verdict of proof for a body that
holds any of these instructions, on either side, stands only if this
comparison named its events; and one for a body that reaches an atomic
fence or an ordered atomic access (65 §7a), itself or through its
callees, only if `verifyOrdering` decided them. A proof reached another way (a vector
result, a tail step, a record result in two chunks) decided nothing about
them and is reported trusted (`asm.Verify`).

`Oak.SystemEffects` (Lean) states the comparison and proves what it is
worth: two event lists that agree at an input perform the same steps in
the same order there (`performed_eq_of_agree`), hence leave the same
processor state from the same start **for every state type and every step
function** (`same_state_under_any_meaning`) — the sense in which no
meaning is claimed and none is needed. It also proves the comparison
refuses another count (`length_eq_of_agree`), two different instructions
changing places (`swap_refused`), a store crossing an event
(`store_across_refused`), a load crossing an event
(`load_across_refused`), and an event moving across a trap
(`condition_refused`). What Lean does not cover is the Go around it: that
the executor and the lowering extract each side's events faithfully (every
system instruction, once, in order, with its stores before it), and the
decision procedure that discharges each pair. Pinned:
`asm/ordering_test.go` (a load moved across a barrier, a translation
change or an invalidation in either direction, repeated, or of another
cell; a fence under a conditional, in a loop, in a value, through an
inlined call, through a call made once of twice; the controls),
`asm/system_effects_test.go` (each way two bodies can differ — order,
register, value, immediate, option, a dropped, duplicated, or merged
event, a store moved across a barrier or an invalidation in either
direction, an event moved across a guard — is not proven) and
`compiler/e2e_native_system_effects_test.go` (the hypervisor examples'
verdicts, the verified profile's refusal, and the bodies beyond the
model).

**Grounding the model in the hardware and in Arm's specification.** The
verifier's semantics are a reading of the Arm manual, transliterated into
Lean (`Oak.AssemblerSemantics`) and Go. The **silicon differential**
(`asm/silicon_test.go`) executes every modeled register-level instruction
body natively on the host's AArch64 core — pinned-register inline asm over a
deterministic operand set of boundary values and a generator — and requires
bit-for-bit agreement with the executor's term semantics: 181 bodies (every
data-processing form, every condition code after `cmp`/`adds`/`subs`/`tst`,
`ccmp`/`ccmn` chains, carry chains, multiplies, division, bit fields, bit
manipulation, extends, wide moves, shifted and extended operands) × 60
inputs agree. **Arm's ASL primitives, transliterated and proved
(`Oak.ArmASL`).** The shared pseudocode functions the semantics rest on are
transliterated into Lean from the Sail model of Armv8.5-A that Arm and the
REMS group generated from Arm's own ASL (`sail-arm`, BSD-3-Clause-Clear),
with the Sail text quoted beside each definition, and our definitions are
proved equal to them: `AddWithCarry` — the `cmp`/`subs` form is `l - r`
and the `adds` form `l + r` (`AddWithCarry_sub_result`/`_add_result`); its
N, Z, and C flags are our `flagsOf`/`addFlagsOf` at every width
(`subFlags_n/z/c`, `addFlags_n/z/c` — C is the "no borrow" reading, `r ≤
l`), and V — Arm's `SInt` overflow against our sign-bit formula — is
proved at every nonempty width for subtraction and every width for addition
(`subFlags_v`/`addFlags_v`): the proof identifies Arm's untruncated signed
sum mismatch with Lean's signed-overflow predicates and then with the operand
and result sign bits. The width-5 exhaustive check remains as an executable
cross-check, and 32-/64-bit corollaries name the AArch64 register views;
`ConditionHolds` on the A64 condition-code
encodings is our `Cond.holds` for every code and every flag pattern
(`holds_eq_ConditionHolds`); the conditional-select family is Arm's
`integer_conditional_select` with its `else_inv`/`else_inc` switches
(`csel_asl`, `csinc_asl`, `csinv_asl`, `csneg_asl`); the complete NZCV
record produced by `ccmp` is Arm's `integer_conditional_compare`
(`ccmp_asl`, with component theorems for N, Z, C and architectural-width
V); `tst`'s flags are the
logical-result flags (`tst_asl`); `HighestSetBit`/`CountLeadingZeroBits`
are stated with `clz_zero`, and `udiv` by zero is zero as Arm specifies.
The chain is now: Arm's ASL ≡ `Oak.ArmASL` ≡ `Oak.AssemblerSemantics`
(proved) ≡ the Go executor (transliteration, checked against the silicon).
**Barrier words through Arm's decoder.** `Oak.AArch64Encoding` pins the
generated table's mask, value, and CRm field for DMB, DSB, and ISB. The pure
barrier clause in `spec/sail/arm_primitives.sail` is regenerated into Lean from
Sail, and `spec/sail/lean/Bridge.lean` proves the exact words for DMB
ISHLD/ISH/SY, DSB ISH/SY, and ISB reach the intended operation, shareability
domain, and access type (`dmb ishld` is inner-shareable reads). The Go drift
test ties those constants back to `asm/encodings_gen.go` and the real text
encoder. A separate native-object gate compiles six Oak source functions and
requires each complete body to be exactly the corresponding word followed by
`RET`; the actual cold prepare/entry sources are likewise pinned from DAIFSet
through their eight context-register writes to the exact ISB word and
`RET`/`ERET`. This is an executable regression witness that pins the observed
source-to-object bytes,
while the encoder-to-Arm-decoder equality is the kernel proof. The same gate
found and removed an unused 80-byte frame from register-only AArch64 leaf
functions. The generated Sail bridge kernel-proves that the source-checked
local projection sends the exact ISB word to the named
`InstructionSynchronizationBarrier` call target. A Go source-drift gate audits
all six projection arms against the pinned official barrier dispatch and
confirms that `InstructionSynchronizationBarrier` and
`SynchronizeContext` are still unit-returning stubs in this model; call-target
identity therefore does not masquerade as a context-synchronization state
proof.

The separate occurrence-indexed cold-entry obligation now identifies each of
the eight write actions by exact register, word, and Rt and requires their
total HCR/X0-through-SPSR/X7 program order before that ISB. The generated
unified decoder agrees with every such witnessed word/Rt/target. These stronger
fields constrain an externally supplied Arm trace; neither the object witness
nor decoder theorem constructs a dynamic occurrence, order edge, or execution.

The same encoding/dispatch seam now covers the exact nullary Inner Shareable
variant, `TLBI VMALLS12E1IS`, word `0xd50c83df`. Lean computes it from the
generated SYS field layout and proves that Sail's pure projection selects the
named `TLBI_VMALLS12E1IS` target. Go independently pins the committed
XML-generated table row, encoder word, generic SYS decode path, official nested
dispatch, and the target's syntactic delegation to `_TLB_Invalidate`. This
proves word and call-target identity only; access checks, VMID/scope suitability,
broadcast effects, invalidation, and completion remain outside the projection.
The plain `VMALLS12E1` word is independently pinned as `0xd50c87df`; Lean proves
that it does not select this IS-only projection target.
The closed `arm64.tlbi_vmalls12e1is()` operation lowers through fixed catalog
text. Its direct-native object witness is exactly this word followed by `RET`,
with no prologue, dispatch, or hidden barrier. That is source-to-object
occurrence evidence, not an execution-effects proof. A conditional stage-2
wrapper retains an externally supplied exact-word/action witness for the same
event through BBM projection, and the Sail bridge decorates it with this named
dispatch fact. It cannot create the external occurrence/action witness. This
remains distinct from plain `TLBI VMALLS12E1`, whose architectural spelling is
local to the executing PE; no positive execution-effects or stage-2 refinement
proof in this section applies to that word or to the downstream OS sequence
that currently uses it. The general instruction table remains audited rather
than proved.

The explicit Oak context-sync slice is pinned independently as the complete
object body `DSB ISH; VMALLS12E1IS; DSB ISH; ISB; RET`, and the bootstrap C
lane preserves the same four system-instruction occurrences and order. A Sail
decorator conjoins the generated DSB, TLBI, and ISB decode/call-target facts
with the external occurrence witness. It returns that witness unchanged and
therefore proves neither DSB completion nor ISB context synchronization.

The adjacent `stage2_bbm_ordering_slice` adds exact break and make stores
around the first three operations, deliberately omitting ISB. `[* align
8]u64` plus `assert(len(slot) >= 1)` supplies only an aligned, nonempty Oak
span. `Oak.Forwarding.unsigned_lt_one_is_zero` licenses the direct assertion
branch and `zero_index_store` the exact zero-index store cleanup. The
direct-native complete freestanding ELF/AAPCS64 symbol is eight words—`CBZ w1`, `STR
XZR,[X0]`, `DSB ISH`, `TLBI VMALLS12E1IS`, `DSB ISH`, `STR X2,[X0]`, `RET`,
`BRK`—and Clang independently retains the same fall-through store/system
order. Generated XML metadata, Oak's encoder, the text assembler, and Lean
agree on `0xf900001f` and `0xf9000002`. The occurrence wrapper keeps those
words and abstract descriptor actions as independent fields. Generated Sail
Lean additionally proves the exact STR64 field decodes and the selected store
arm's pre-`Mem` arguments `(X0, 0)` and `(X0, X2)` from explicit register inputs. A
source gate pins SEE 1277, the official decoder's normal eight-byte store
parameters, X31-as-zero, and the instruction body's final `Mem` call. The
decorated occurrence retains the external action premise unchanged.

For the conditional ordinary aligned path after that call, generated Sail Lean
also proves the selected pre-`__WriteMemory` address/data arguments from an
externally supplied translated 52-bit PA: the call address is its 56-bit zero
extension; break data remains zero in either endian; make data is X2 in little
endian and its exact eight-byte reversal in big endian. A further pure
projection selects the pinned no-device external `write_ram` arguments
`(56, 8, defaultRAM, ZeroExtend(PA), data)` and keeps `defaultRAM` explicit.
The official-source gate pins complete bodies for endian/alignment selection,
translation/fault, exclusive and MTE checks, trickbox/counter routing, the
direct size-eight call, `__defaultRAM`'s width, and both no-device forwarding
steps. This pure projection does not prove that this route or either call is
reached or returns.

`spec/sail/lean/MemoryBridge.lean` adds a separate effectful boundary: the exact
no-device wrapper is mechanically generated and its normal return is proved
against the pinned Sail Lean runtime's actual `write_ram`. It updates eight
consecutive bytes in the sequential byte map, preserves all other memory and
non-memory state, and composes with the selected break/make arguments under
both endian choices. The 52-bit PA footprint cannot wrap the 56-bit call
address. A generic runtime theorem includes arbitrary register/choice types;
the generated fragment contains a RAM selector, the general-register bank,
`PSTATE`, and the load/store syndrome register. This runtime
ignores `defaultRAM`, so the proof establishes no RAM namespace or custody.
Mutation gates check the external binding and wrapper, and separately pin the
Lem backend's plain-write requests without claiming a Lean-to-Lem/CAT bridge.

The generated `__WriteMemory` wrapper now retains its real `__defaultRAM` read
and the selected no-device trace helper. A checked case split proves the same
eight-byte footprint and state preservation when the register is initialized,
and Sail's `Unreachable` error with unchanged state when it is missing. Normal
return is equivalent to an initialized register entry; ignoring the selector
in the lower runtime does not allow skipping this read. Break/make projections
compose with the new effectful wrapper under both endian choices, retaining
the actual register-lookup premise. No full architectural register state or
initialization proof is implied, and this runtime error is not an Arm Data
Abort. Exact-source/mutation gates pin the register, write/trace/return order,
and the complete no-op trace expression, including continuation lines.

`RegisterBridge.lean` separately proves the copied, mechanically generated
`aget_X` against the actual `_R` bank: direct exported-vector slot selection,
low-bit reads at the four supported widths, unchanged full state, missing-bank
failure, and XZR zero without any bank read. The source width/index domain is
retained explicitly in the theorems. Its non-SP STR operand adapter composes
these reads and matches the existing pure request, deriving the X0/XZR and
X0/X2 pairs from the bank. It is not the original instruction body and makes
no `Mem` call: SP, PostDecode, the instruction's syndrome call, translation, faults, register
provenance and architectural events remain open. A checked wrapping-address
example records the 64-bit arithmetic; it supplies no physical-address
translation by truncation. Upstream/local source-mutation gates pin the exact
bank, getter, and overload, and the existing Sail CI builds the proof (§126).

`SyndromeBridge.lean` retains and proves the original syndrome maker/setter,
with the complete Arm `ProcState` record and actual `PSTATE`/`__LSISyndrome`
register entries. It proves the six encoded fields for supported sizes and
registers, EL0/EL1's exact syndrome-only update, EL2/EL3's unchanged full state,
and missing-PSTATE failure. Original assertions and the undefined initializer
remain; the proof uses the generated trivial choice source. A dependency-only
adapter composes the register reads and setter, including the EL2 no-op; it is
not generated STR execution and makes no `Mem` call. Exception/ESR construction,
PostDecode, SP/MTE handling, translation/faults, architectural events and
ordering remain open. Required upstream/local source-mutation gates and
standard-axiom checks cover the new module. Sail regeneration uses a relative
temporary input filename to keep assertion locations reproducible (§126).

`STRExecutionBridge.lean` additionally proves a callee-parametric execution
theorem for the complete original STR body, with its real register reads and
syndrome update. For non-SP, no-writeback STR64, arbitrary feature callbacks
precede those reads, and the arbitrary memory callback retains its exact
success/failure state. This separate reduced-state export does not instantiate
the real callees or prove their full-state refinement. Decoder/PostDecode,
translation/faults, events, and ordering remain open. Whole-source and
raw-generated-output gates protect this conditional boundary; see §126 and
the [slice notes](../../spec/sail/STR_EXECUTION.md).

`STRMemoryBridge.lean` further connects this STR entry to the complete original
`aset_Mem` body, with a checked 64-bit/eight-byte binding. Its aligned normal
path preserves the feature, endian, alignment, and MemSingle sequence and all
callback effects/failures. A discovered Sail-to-Lean Boolean-lifting mismatch
is repaired at exactly three pinned generated expressions: normal access now
correctly skips SCTLR_EL2, and the NV2 endian branch can skip BigEndian.
The concrete HasArchVersion query also preserves its guarded flag reads.
The independent raw-output gate admits only these explicit repairs and framing.
Unaligned first-byte partial failure is retained without transactional stores.
`STRMemSingleBridge.lean` extends the conditional execution boundary through
the original MemSingle body, preserving full translation/fault descriptors,
exclusive clearing, tag actions and the final arbitrary `_Mem` result.
Returning abort/tag-failure callbacks do not silently halt execution. Actual
deeper callees, translation, full-state/event refinement, and ordering remain
open (§126); source retention plus a finite exporter repair is not general
Sail compiler verification. `STRConcreteHelpers.lean` binds actual NV2-query
and zero-extension bodies: the exported query requires only the selected
configuration register at its call state, and 64-to-64 extension preserves
the full VA and state. Exported configuration registers are not assertions
about hardware features; real translation/MTE/RAM and ordering remain open.

The `SpanRefinement` section of the same bridge now relates that generated
eight-byte effect to `Oak.SpanArguments.storeBytes`, the existing byte model
for owned-array/span write-back. It preserves byte presence separately from
the total value view and proves that the two together determine the original
partial map. A checked absent-byte/zero-byte counterexample prevents treating
the arbitrary fallback as initialized storage. The initialized wrapper and
pre-call endian selection compose with this model correspondence, and Oak's
disjoint-element law transports to Sail's sequential map. A second negative
example shows overlapping stores one byte apart are order-sensitive. The
last-write-wins equation also records why final RAM state alone cannot justify
eliminating an intermediate BBM break. These width-eight model proofs do not
establish Go executor/call-summary refinement, actual array placement, storage
authority, or safe concurrent reordering.

`SpanStateBridge.lean` adds a relation to independently supplied Oak bytes:
the actual selector register must be initialized and every byte in a bounded,
aligned physical span must be present and equal. Actual generated wrapper
calls preserve this relation, individually and across any finite list of
in-range element stores in source-list order. The proof preserves all other
runtime fields and exact byte presence outside the span, with no address
truncation. Kernel examples cover repeated stores, empty and upper-bound
spans, and failed byte/selector premises. These are supplied physical-region
and in-range-index premises, not derived source guards or storage authority;
a negative example shows the bare wrapper can write outside an empty span.
The relation concerns Lean's runtime, not Lem's tags or undefined bits, and
does not prove dynamic STR execution, architectural events, or BBM (§126).

Descriptor/PA/default-RAM provenance, translation correctness, dynamic route
reachability, architectural memory effects, atomicity/non-tearing, unique
architectural writes, tags/device behavior, CAT membership, completion,
invalidation, publication, and context synchronization remain open. Sequential
byte-map updates are not architectural events, and this does not verify the C
runtime.

The separate `TestSailLemRAMTraces` executable oracle translates the pinned
official Lem wrapper and runs it against Sail 0.20.2's prompt runtime. It checks
the exact plain address-then-data request trace, byte layout, and rejection of
wrong or reordered events; source mutations must compile before failing trace
assertions. It also pins distinctions needed by any later event bridge:
`hasTrace` includes failures/exceptions; a false write acknowledgement still
returns normally; malformed values can fail after the address request; and
the external interface can preserve undefined data bits or a size/payload
mismatch. Two calls retain both request pairs. This is a required, separately
pinned CI oracle, not a kernel proof or an architectural event interpretation.
Neither normal return nor these two requests establish committed writes,
atomicity, CAT membership, or page-table publication (§126 records its scope).

The adjacent `TestSailLemWriteMemoryTraces` generates the audited memory
declarations through Sail's prompt Lem backend and executes the actual
`__WriteMemory` wrapper: selector read, plain address request, plain data
request. The standalone input copies the contiguous declarations unchanged;
the complete fragment's unrelated `FPAdd` external cannot be translated by
Lem, and no replacement FP or memory stubs are introduced. Wrong register
names and wrong register-value constructors are tested separately, as are
pending reads and failed traces. The generated selector conversion checks
its value constructor but not its bit-list length. Two calls retain both
selector reads and both request pairs, including with different responses.
Prompt matching alone supplies no register-state interpretation, Lean/Lem
proof, or architectural event interpretation; it cannot establish selector
initialization/provenance or justify BBM optimization (§126).

`TestSailLemStateReplay` separately executes the original Sail trace-state
replayer with the generated register accessors. Its test predicate requires
both a normally returning prompt trace and successful state replay: the
former alone accepts inconsistent selector replies, while the latter alone
forgets address-request order and write kind. The oracle checks exact byte
contents/presence, frame preservation, register consistency, false-acknowledgement
rejection, and generic runtime tags. Compiled runtime mutations must pass the
prompt harness and fail state assertions. This uses an exact source extraction
of `emitEventS`/`runTraceS`, not the general `liftState` interpreter, whose
unbounded choice cannot be translated to OCaml. It also pins a state-model
gap: Lem plain writes clear a bit-valued tag map, whereas Lean's pinned `tags`
field is only `Unit`. No full-state refinement, Arm MTE semantics, well-formed
initialization, architectural provenance, or BBM publication follows (§126).

A Darwin/ARM64 Mach-O regression oracle now checks
the complete instruction sections of the six barrier leaves, TLBI leaf,
context-sync and BBM slices, and both cold-entry examples. Each is emitted as a
single-leaf object with no text relocations; no function extent is guessed from
Mach-O symbols or `RET`. Mutants cover metadata, relocations, and instruction
order/content, including the BBM guard and trailing trap. The strict verified
profile still rejects the BBM object on both ELF and Mach-O: its body is now
proven as an ordered sequence of system effects (§8, "System effects"), which
selects the pinned eight-word form, and what its instructions do remains
trusted, which the profile does not admit. This is static
source-to-object evidence, not a linked-image proof or privileged Apple EL2
execution gate (`compiler/e2e_native_macho_ordering_test.go`).

The adjacent **offset-form STP64 slice is formal evidence only**. The
XML-generated row `STP_64_ldstpair_off` has base `0xa9000000`, mask
`0xffc00000`, and the signed, eight-byte-scaled `imm7` field. Lean's
`encodeStp64Offset` computes `STP XZR, XZR, [X0]` as `0xa9007c1f` and the
`#16` form as `0xa9017c1f`; the table/source gate also pins the default offset,
range, scale, field order, and nearby W-register, load, register, and offset
mutations. A source-audited pure projection of Arm's official Sail model
selects the 64-bit, no-writeback, non-post-index, normal-store arm and exposes
its two pre-`Mem` request argument pairs: zero at the effective address and
zero at that address plus eight. The generated Sail Lean definition is proved
equal to `Oak.ArmASL`'s projection. Returning the two argument pairs records
neither request occurrence nor an ordering relation between them.

This increment does **not** enable blocked-fill STP code generation or teach
the semantic verifier any new pair stores through spans or record fields. It
proves no atomicity, single-copy atomicity, non-tearing, memory ordering,
translation, fault-free access, architectural or external memory effect, CAT
event or edge, visibility, completion, or page-table publication. Ordinary
`STP` is neither a store-release operation nor a barrier. In particular, live
PTE break/make publication remains on the existing scalar `STR` path.
Production native candidate search may instead block an exact checked `u64(0)`
fill four ways while keeping four ordered scalar `STR` instructions and the
original less-than-four-word tail. The matcher requires a checked `u32`
unit-stride induction, a pure affine unit-stride address, and a `u64` zero
store. A direct span uses the emitted `len >= 4; i <= len - 4` slack guard to
derive one 32-byte region; the assembler checker independently validates the
four scalar offsets. A span over a record array field retains an individual
field-bound guard on every store. Folded bounds are checked `u32` compiler
constants, are keyed into rewrite-cache identity, and are ignored when a
parameter or local shadows the global. The semantic verifier judges the
blocked body, and candidate search ships it only after a proved verdict.
`Oak.BlockedFill.blocked_fill_eq` discharges one source-level algebraic
prerequisite: in the total word-memory model, `k` four-word blocks expressed as
two `storePair` operations each, followed by the `n % 4` scalar tail, have the
same final memory as `n` scalar stores; `blocked_fill_tail_lt_four` proves that
tail has at most three words. This is final-state equality only, not bounds,
trap/partial-write preservation, alias or observer exclusion, or authority to
use STP. `Oak.CheckerRefinement.span_element_then_pair64_store` separately
proves the existing slack-region decision's narrow arithmetic fact: when an
admitted writable 16-byte access starts `d` u64 cells into the derived region,
cells `i+d` and `i+d+1` are inside the span. The Go-to-Lean decision gate pins
the intended non-overlapping offsets 0 and 16 of a four-cell region and refuses
the overflowing and read-only cases. This still supplies no memory-type or
custody fact: a writable span may name published page tables, device memory,
or externally observed storage. The verifier therefore continues to refuse
pair stores through spans and record spans. The checker now preserves one
narrow part of the future provenance obligation: an exact record-span element
retains its compiler-derived nominal record identity, and nonnegative field
offsets retain the exact record-relative byte position. Same-sized nominal
types do not meet, widened multi-record regions lose the identity, and signed
offset overflow clears it. This metadata grants no access and is not accepted
from assembly alone: the checked Oak signature and compiler-supplied composite
layout must agree. Exact direct-`u64` array selection now uses that nominal
identity and record-relative offset to narrow indexed accesses to the declared
field, excluding later sibling bytes. Selection checks the declaration's
shape, unique name/start, alignment, lengths, and nonoverlap; unsupported
layouts retain the original generic checker behavior and supply no field
proof. `Oak.RecordArrayRegion.valid_quad_sound` proves the selected geometry
and a four-cell loop bound keep all four words in the field and below the
32-bit index modulus. Its `quad_writes_eq_fillWords_four` composes that bound
with the staged pair-write final-state law. The declaration lookup itself is
not formalized, and neither predicate grants instruction admission or custody.
A future **pair-store** lowering still needs trap preservation, verifier
support, and explicit
ordinary private-memory authority proving the storage has not yet been
published—never a live descriptor-update protocol.

`Oak.PairStoreEffects` now models the verifier-side final-state expansion
separately: one pair is exactly two append-order logical word writes, applying
that log equals `storePair`, and two adjacent zero pairs equal the four scalar
stores in one blocked-fill iteration, under explicit one-pair/four-word
no-wrap premises. The synchronized Go helper constructs the same exact 32-bit
modular entries—including the wrap boundary—and is deliberately unreachable
from instruction execution. An AST source gate fails on any production
identifier reference to the helper, while direct verifier tests pin both
pair-store refusals. Thus this closes only the conditional write-log algebra,
not any admission, occurrence, component/observer order, atomicity,
non-tearing, byte-address wrap, fault, translation, memory-type, CAT, ASL
`Mem`, visibility, completion, or publication obligation.

The event-control seam also computes `arm64.daifset_irq()` as
`0xd50342df`. The generated local Sail bridge selects DAIFSet with operand
`#2` and proves its pure D/A/I/F body sets I while preserving D/A/F. A Go
drift gate pins the decoder, access-check boundary, dispatch, and four
assignments to the pinned official Sail source. The occurrence-indexed
cold-entry theorem now retains one exact DAIFSet/#2 action and requires it
before all eight register writes, the exact ISB, and the exact ERET; the
generated decoder agrees with that externally supplied occurrence. The
state-body theorem remains separate and conditional. Neither theorem extracts
a dynamic trace from object bytes or proves access/trap admission, execution,
a runtime PSTATE transition, maskable-IRQ delivery exclusion over an interval,
memory ordering, or synchronization.

The general system-register seam computes cold-entry `MSR HCR_EL2, X0` as
`0xd51c1100`. Generated Lean selects HCR_EL2/X0 and proves the component-only
body directly installs the supplied value at EL2. The official-source audit
pins the generic MSR chain, the exact nested register route, and the five old
HCR/SCR predicate-bit aliases. Its distinct EL1 branch assigns NVMem(120);
Lean records only a redirect flag and unchanged HCR_EL2, not NVMem state or
consistency between the old-bit inputs and the old 64-bit HCR component.

The adjacent `MSR VTTBR_EL2, X1` is `0xd51c2101`. Generated Lean proves the
local pure decoder selects VTTBR_EL2/X1 and that its component-only state projection
matches the pinned official direct assignment at EL2. The official-source
audit keeps the EL1 nested-virtualization assignment to NVMem explicit. Lean's
component projection records only the redirect flag and unchanged VTTBR_EL2;
it erases NVMem contents and effects. The source gate pins the generic
MSR access-check/decode route, X-register handoff, architectural register
declaration, and direct/redirect branch.

The following `MSR VTCR_EL2, X2` is `0xd51c2142`. Its route differs at
`op2 = 010`; the official register is 32-bit. Generated Lean proves the exact
VTCR_EL2/X2 target and that the direct EL2 body stores X2 bits 31:0. The source
gate pins that truncating assignment and the identically truncated NVMem(64)
redirect. The projection preserves old VTCR_EL2 on redirect and erases NVMem.

`MSR CNTHCTL_EL2, X3` is `0xd51ce103`. The official exact tuple's admitted body
unconditionally writes X3 bits 31:0 to its 32-bit component. Generated Lean
proves that decoder target and truncating body. The source audit follows the
immediate op1=100 branch and distinguishes the model's separate op1=000
`CNTKCTL_EL1` VHE route, which can also mention CNTHCTL_EL2 but is not Oak's
instruction.

`MSR CNTVOFF_EL2, X4` is `0xd51ce064`. Generated Lean proves the exact decoder
target and full-width component body: direct at EL2, or unchanged CNTVOFF plus
a redirect flag under the projected EL1 nested-virtualization condition. The
source audit pins the longer op2=011 route, old HCR/SCR aliases, full-width
NVMem(96) alternative, and official 64-bit register declaration.

`MSR SP_EL1, X5` is `0xd51c4105`. Generated Lean proves the exact bank/operand
target and full-width direct/redirect component body. The official-source gate
pins its nested route, five old HCR/SCR aliases, NVMem(576) alternative, and
64-bit declaration; negative theorems distinguish SP_EL0 and SP_EL2.

`MSR ELR_EL2, X6` is `0xd51c4026`. Generated Lean proves the exact target,
preserves the five-bit Rt field, and equates the official admitted body with a
full-width direct component update. The source gate follows the complete
op2=001/op1=100 route and counts the model's second ELR_EL2 assignment without
merging the distinct ELR_EL1/VHE path into this theorem.

`MSR SPSR_EL2, X7` is `0xd51c4007`. Generated Lean selects the exact target and
proves that the official 32-bit component receives X7 bits 31:0. The source
gate pins the direct S3_4 route and keeps the separate SPSR_EL1/VHE/NV path,
including NVMem(352), outside the projected theorem.

The composed cold-entry theorem now places those eight seams in the exact
HCR/X0 through SPSR/X7 source order. One unified generated Sail decoder proves
the target and Rt of every word. A projected EL2 fold derives HCR predicate
bits from its current HCR component, applies the eight component bodies, and
returns both the final state and an ordered log. The final state is the eight
input values with VTCR, CNTHCTL, and SPSR truncated to 32 bits. A Go drift gate
requires the Lean numeric list to equal the native object's register prefix.
This is static/projected composition, not a full Arm-state execution trace.

The terminal plain `ERET` seam is now exact as well. Lean pins the generated
encoding-table row and word `0xd69f03e0`; generated Sail Lean passes that word
under an explicit non-EL0 input to its pre-`__PostDecode` checks as the non-PAC
ERET target with the exact decoded fields, and rejects an EL0 input, ERETAA,
ERETAB, and a corrupted word. After the composed prefix,
the EL2 selector projection returns the installed ELR_EL2 and low SPSR_EL2 as
the inputs to `AArch64_ExceptionReturn`. Its dedicated nested-virtualization
trap predicate is false at EL2 because the pinned official predicate requires
EL1. A fail-closed Go gate pins the official decode clause, decoder body,
non-PAC call route, predicate, EL2 selectors, and the source ordering of
`SynchronizeContext` before PSTATE restoration and the eventual ERET branch.
This proves exact static decode and selected inputs only: it does not execute
`__PostDecode` or `AArch64_ExceptionReturn`, establish global trap freedom or
SPSR legality, give `SynchronizeContext` a formal effect, or prove the branch
occurs or is observed.

The ordinary epilogue `RET` has an equally narrow encoding/decoder seam.
`Oak.AArch64ReturnEncoding` proves the generated `RET_64R_branch_reg` fixed
bits, the `Rn[9:5]` round-trip, and the operandless default `RET X30` word
`0xd65f03c0`. The generated Sail projection accepts that word as ordinary
non-PAC RET with `Rn = 30` and `BranchType_RET`, and rejects a corrupted fixed
bit. Go gates pin the generated encoding-table row, encoder bytes, official
decode class and dispatch, and the local projection. This does not prove the
value or provenance of X30, frame/ABI restoration, target alignment or mapping, PAC,
dynamic `BranchTo`, linking, or an observed return.

Ordinary local `B <label>` is the next exact class.
`Oak.AArch64DirectBranchEncoding` pins the generated `B_only_branch_imm` row,
proves fixed-mask preservation and exact `imm26` extraction, and composes its
packing with the proved Branch26 relocation model. The admitted byte delta is
four-byte aligned in `[-2^27, 2^27)`; the exact `B +12` word is `0x14000003`,
and the signed endpoints decode and reach their modeled targets. Generated
Sail Lean selects the ordinary `BranchType_DIR` class and recovers the exact
signed, scaled offset; the BL opcode is rejected. Production local-label
encoding now checks signed-subtraction overflow and individual place/target
alignment before writing the field, with endpoint and near-`uint64` mutation
tests. This is static encoding, relocation arithmetic, and decode/dispatch
identity—not an architectural `PC`, `BranchTo`, target mapping/executability,
source-CFG label correctness, BL/X30, conditional branches, or observation.

Ordinary local `BL <label>` now has the matching call-class seam.
`Oak.AArch64CallBranchEncoding` pins `BL_only_branch_imm`, proves its fixed
bits and exact `imm26`, composes its packer with the Branch26 call relocation,
and proves the decoded displacement reaches the modeled target throughout the
aligned signed range. Generated Sail Lean selects `BranchType_DIRCALL`,
recovers the exact sign-extended scaled offset, and rejects `B`; production
tests pin the generated row, exact bytes, signed endpoints, overflow-safe
local-label arithmetic, individual alignment, and the pinned official decoder
route. This is static encoding, relocation arithmetic, and decode/dispatch
identity only. It does not read architectural PC, write X30, execute
`PostDecode`/`BranchTo`, establish target or source-label validity, prove
object/link correctness, or observe a call.

The `CBZ W` compare-branch slice is also connected to generated Sail Lean.
`Oak.AArch64CompareBranchEncoding` pins `CBZ_32_compbranch` and proves the
fixed bits, exact Rt/imm19 fields, signed endpoint words, and BBM guard
`0x340000e1`. The Sail bridge proves the signed byte offset and equality of
the generated zero predicate with `Oak.AssemblerSemantics.cbz`, including
WZR behavior and independence from the upper 32 register bits. The BBM guard
selects a supplied length's zero case and offset 28. Go gates check all 32 Rt
values at six displacements, range/alignment rejection, and Arm's complete
SEE-1176 decode, compare-branch, register-read, and zero-test source routes.
The restricted decoder rejects CBNZ and 64-bit CBZ. Register/PC provenance,
dynamic `PostDecode`/`BranchTo`, fall-through and trap execution remain open;
no control-flow occurrence, memory-ordering effect, or proof-admission upgrade
is inferred from these pure results.

The ordinary conditional-branch arithmetic now covers `B.cond`, `CBZ W/X`,
and `CBNZ W/X` in `Oak.AArch64ConditionalBranch`. Its five rows are pinned to
the generated Arm table. Universal Lean theorems establish fixed-bit and
register/condition preservation, exact signed `imm19` extraction, little-endian
word reconstruction, and target reconstruction for the aligned displacement
range `[-2^20, 2^20)`. Local encoding and relocation agree for every old
immediate. The CBZ W packer is proved equal to the existing Sail-connected
packer above; the other forms do not gain a Sail execution claim from this.

The executable writer's `condbr19` patch validates the ordinary conditional
opcode, each address's four-byte alignment, and the unsigned address distance
before replacing the immediate. It independently decodes the candidate target
before mutation. Address addition and subtraction cannot wrap into acceptance;
near-`uint64` targets and crossings of the signed-address boundary are tested.
`BC.cond`, literal loads, unrelated opcodes, and invalid ranges fail closed.
External literal loads are refused at encoding rather than mislabeled as
`R_AARCH64_CONDBR19`; their distinct `R_AARCH64_LD_PREL_LO19` support remains
open. Local literal-load encoding is unchanged.

The dedicated ARM64 conditional-branch CI job requires Lean and checks actual
production accept/refuse decisions and function bytes against the model, all
register numbers and condition fields, dirty-immediate replacement, rejected
relocations preserving their bytes, and forward/backward references in emitted
ELF images. This is bounded implementation correspondence, not universal
refinement of Go or Oak. Rejection preserves the current relocation's bytes;
the whole relocation batch is not transactional.

`Oak.AArch64BranchExecution` adds a no-fault PC/register/NZCV transition
projection for those five forms. An independent fixed-mask decoder recovers
the instruction kind, condition/register field, and signed immediate from
the word. Universal Lean theorems establish encode/decode agreement,
condition selection, taken PC plus signed offset, sequential fall-through
PC+4, and preservation of all register and flag values. `relocated_step`
composes the relocation proof with this transition: every accepted patch
of a modeled instruction selects the same event and complete projected state
as the operand-level branch to the resolved target. PC arithmetic uses 64-bit
bitvectors, including addresses above the signed boundary. Taken versus
fall-through is recorded explicitly even when the next addresses coincide.

Flag evaluation uses the existing Sail-connected ArmASL `ConditionHolds`;
the fourteen ordinary assembler predicates agree with it. Conditions AL and
NV both select the taken path without reading flags. The assembler checker
and verifier now accept `b.al` and `b.nv` with missing or unknown NZCV and
treat them as unconditional transfers. CBZ/CBNZ read register 31 as zero;
W forms discard the upper 32 bits, and zero/nonzero predicates complement
one another. The production path executor's two continuations are compared
against Lean on 1,408 actual encoded-word cases: every condition and NZCV
pattern, and all W/X register numbers at width-sensitive values. Symbolic
Go tests additionally check all four CBZ/CBNZ forms and reject a false
always-taken branch contract. The CI lane requires the Lean oracle.

This execution projection assumes a supplied PC, register file, and NZCV,
and explicitly adopts sequential PC+4 fall-through. It does not execute the
full Arm `PostDecode`/`BranchTo` machinery, fetch or alignment faults, address
translation, instrumentation, interrupts, or an architectural fetch loop.
The Go correspondence checks remain finite evidence, not a universal proof
of the production verifier. General source-CFG correctness, state provenance,
complete file-format/linker correctness, and end-to-end architectural
execution remain separate obligations.

The register-resident OptIR Boolean terminator with empty edge copies now has
a narrower CFG-to-bytes result in `Oak.AArch64ControlFlow`: all five layout
choices reach the selected successor address while preserving registers and
flags. A checked certificate ties actual emitted words to that plan and its
physical fall-through layout. The machine CFG also treats AL/NV as having
only their target edge. See [ARM64 control-flow proofs](94-arm64-control-flow-proofs.md)
for the production witnesses and remaining assumptions.

The BBM trap word `BRK #1` has the corresponding software-breakpoint seam.
`Oak.AArch64BreakpointEncoding` proves its field packing and `0xd4200020`;
generated Sail Lean recovers the immediate and proves the selected exception-
argument components from supplied EL, EL2-enabled, HCR/MDCR and instruction-
address values. The 25-bit syndrome is the zero-extended immediate, the
preferred-return argument is the supplied instruction address (not PC+4), and
the vector-offset argument is zero. The pure target-EL rule retains EL2/EL3
and conditionally routes EL0/EL1 to EL2. Whole official source functions and
their signatures, the exception-record shape, all 65,536 immediate encodings,
and negative source mutations are checked. This does not reconstruct the
complete exception record, pack/write ESR, execute BTI/PostDecode or exception
entry, prove register provenance, or establish non-resumption by a handler.
The verifier's non-resuming runtime trap contract is not discharged by this
argument projection.

These seams prove neither access admission nor runtime
X0/X1/X2/X3/X4/X5/X6/X7 value provenance,
HCR/VTTBR/VTCR/CNTHCTL/CNTVOFF/SP/ELR/SPSR field validity, desired virtualization
or exception-routing configuration, publication, BBM, TLBI effects,
predicate-state consistency, NVMem contents/effects, stack validity or use,
target-address alignment/canonicality/mapping/executability/PAC, relation
between ELR and SPSR, legal exception return or ERET observation, timer
behavior, completion, context synchronization, or a CAT edge.

**The table audited against Arm's decoder (`asm/sail_coverage_test.go`).**
The same Sail model carries Arm's A64 decode tree as one clause per
encoding class — a 32-bit pattern of fixed bits and fields, and the decode
function it dispatches to. The audit walks every clause, draws encodings
from its pattern (the free bits clear, set, and pseudo-randomly filled from
a fixed seed), and asks the host LLVM disassembler, configured for the
Apple M4, which mnemonic each defined encoding spells; the disassembler is
the encoding-to-text oracle only, the classes come from Arm's tree. Every
mnemonic Arm's decoder reaches must be in the table or on the audit's
exclusion list, each entry with its reason — so an instruction class the
table silently lacks fails the test by name. On landing the audit reached
720 mnemonics from 917 classes and found 185 missing; all but seven are now
in the table (non-temporal and exclusive pairs, pair compare-and-swap, the
store-only atomics, unprivileged and limited-ordering accesses,
authenticated loads and exception returns, `adr`/`adrp`, the bit-field
aliases `bfc`/`bfxil`/`sbfiz` — modeled by the verifier and checked on
the silicon — the negated widening multiplies, the speculation barriers,
the prefetch forms, and the NEON/FP families the first pass left out:
bitwise selects, narrowing high halves, second-half widening forms,
saturating doubling multiplies, rounding shifts, absolute compares,
reciprocal estimates and steps, FP conditional compares, the inexact
narrowing conversion, replicating structure loads). Excluded by design:
the debug-state instructions (`dcps1–3`, `drps`, `hlt`) and the raw `sys`/
`sysl`, whose aliases (`dc`, `ic`, `tlbi`, `at`) are the table's spelling.
The audit skips when the model or the disassembler is absent.

**Operand forms audited against Arm's A64 ISA XML
(`asm/isa_xml_test.go`).** Arm's machine-readable release (one XML file per
instruction: encodings, assembler templates such as `ADD <Wd>, <Wn>,
<Wm>{, <shift> #<amount>}`, feature requirements, and the operand
explanations with the size tables behind `<V>`) is read from
`external/isa-a64` beside the checkout — Arm's notice forbids
redistribution, so nothing from it is committed and the test skips without
it. Every template of a mnemonic the table carries, on features the
M-series has (Armv8.7-A plus the extensions LLVM enables for apple-m4; the
optional features it lacks are listed with reasons), is expanded — optional
groups present and absent, alternatives, the correlated scalar sizes
`<V>`/`<Va>`/`<Vb>` taken from the encoding's own tables so `<Va><d>,
<Vb><n>` yields exactly the pairings the encoding expresses — and
translated to our operand-form vocabulary; the table must admit every
derived form, and every table form must be spelled by some template. On
landing the audit found 214 forms Arm spells that the table refused and
94 table forms no template spells. The refusals are closed: the
extended-register `add x, x, w` family, scalar and by-element FP/NEON forms
(compares against `#0.0`, fixed-point conversions with a fraction-bit count,
`fmla`/`fmul`/`fmulx` and the long multiplies by element, saturating scalar
shifts and narrowing shifts, `sqshl`/`uqshl` register forms), byte-view
loads and stores, vector pairs for `ldnp`/`stnp`, `mov` of a scalar from an
element, `msr` of a PSTATE field from an immediate, prefetch operations by
number, `rev64`, `sxtb`/`sxth` widening into an X register, `sxtl`/`uxtl`,
`bfm`/`sbfm`/`ubfm` and `lslv`/`lsrv`/`asrv`/`rorv` under their own names,
`dmb`/`dsb`/`isb` by number, `bic`/`orr` vector immediates, `dup` and the
integer reductions into `b`, PAC with an `sp` modifier, `fmov` between `h`
and `x`. The suspect table forms were real errors, now removed: integer
compares against a float immediate and float compares against an integer
one, zero-compare forms for `cmhi`/`cmhs`/`cmtst` that Arm does not define,
a vector `fnmul`, a scalar `mvni`, 64-bit `uxtb`/`uxth`, `sxtb x, x`, scalar
`sshl`/`ushl`/`srshl`/`urshl` beyond `d`, reductions into `q`. The audit
also exposed an initialization-order bug: the M-series file's FP16
extensions ran before the FP file replaced those entries, so every `h`
form it added was silently lost — the table files are now ordered
(`isa.go`, `isa_fp.go`, `isa_m_series.go`) and the audit guards it. Left
out by design and reported, not required: literal loads (`ldr x0, label` —
an asm unit has no data section), forms through `sp` beyond `add/sub sp,
sp, #imm` (the frame discipline), post-index by register, and structure
lane lists (`ld1 { v0.b }[3]`). The same release also audits mnemonic
coverage, feature-gated for the M-series, on top of the Sail-decoder audit
above (the XML is Armv9.7 current where the Sail model stops at v8.5).

**Sail-to-Lean: the hand transliteration proved against mechanically
generated Lean (`spec/sail/`).** `spec/sail/arm_primitives.sail` carries
Arm's Sail text for the primitives the semantics rest on — `AddWithCarry`,
`ConditionHolds`, `integer_conditional_select`,
`integer_conditional_compare_register`, `HighestSetBit`,
`CountLeadingZeroBits`, with `IsZero`/`UInt`/`SInt` from Arm's prelude —
copied from the Armv8.5-A model with the adaptations listed in the file's
header (register reads and writes become parameters and results; Arm's
prelude names are restated over the Sail standard library; none changes a
computed value). Sail's Lean backend (Sail 0.20.2, `regen.sh`) generates
`spec/sail/lean/Out.lean` from it, against the Sail Lean support library
(rems-project/lean-sail, `setup.sh`); the generated files are committed and
`asm/sail_lean_test.go` requires them to equal a fresh generation. Then
`spec/sail/lean/Bridge.lean` proves `Oak.ArmASL` equal to the generated
code: `AddWithCarry_bridge` (result and all four flags, every width ≥ 1),
`ConditionHolds_bridge` (every code and flag pattern), `conditionalSelect_bridge`,
`conditionalCompare_bridge`, and `HighestSetBit_bridge`/
`CountLeadingZeroBits_bridge` (the generated early-return `foreach` loop,
through the support library's integer-range loop, is our list search at
every width). With the theorems of `Oak.ArmASL`, the chain is closed
mechanically: Arm's ASL → Sail (Arm's tooling) → Lean (Sail's backend) ≡
`Oak.ArmASL` ≡ `Oak.AssemblerSemantics` (proved) ≡ the Go executor
(checked on the silicon). The bridge is a separate Lake package so the
main specification builds without the Sail toolchain.

**Vectors (seventh increment, 2026-09-13; `asm/verify_vector.go`,
`asm/verify_simd.go`).** The verifier follows the vector file. A NEON
register is a 128-bit value held as lanes of one width, each lane a term
of the scalar language, repacked through its two 64-bit halves when read
at another width; the instructions the native backend emits
(`nativegen/simd.go`) are lane functions over those terms — `and`/`orr`/
`eor`/`bic` bitwise, `add`/`sub`/`umin`/`umax`/`uqsub`/`uqadd`/`cmeq`/
`cmhi`/`cmhs` per lane at the arrangement's width (`cmeq #0` included),
`ushr`/`sshr`/`shl #n`, `dup` from a general register or a lane, `movi`,
`tbl` with one table register as a sixteen-way select per lane (an index
at or beyond sixteen selects zero), `ext #n` as the bytes of the
concatenation from position n, `umaxv`/`uminv`/`addv` into a scalar view
(the rest of the register zeroed), `cnt`, `umov`/`smov` of a lane into a
general register, and `fmov` between the files. A `q` store or load of the
frame is two 8-byte slots (the low half at the lower address), a `d` or
`s` view its low bits; `stp`/`ldp` of `d` views save and restore the
callee-saved low halves, which enter as opaque symbols. A `ldr q` through
a span base under the slack guard (§7) reads sixteen element terms from
the index. A `simd.<Name>` parameter is its lanes `p[k]`, bound whole to
its `v` register; a vector result is read from `v0` one 64-bit half at a
time and each half decided as a scalar equality (the verdict names both
halves). On the Oak side a `simd.<Name>` type is an owned array of lanes
and each `simd.<op>_<shape>` call is the lane function `Oak.Simd` gives
it — `splat`, `load` (the span elements from the index, or an owned
array's elements at a literal offset), `add`/`sub`/`and`/`or`/`xor`/`min`/
`max`/`eq`/`subs`, `shr` and `prev` by a literal, `tbl`, `movemask`,
`any`/`all`, `ctz`/`popcount` — built with the same constructors the
machine side applies to the instructions, so the equality the decider
settles is between the instruction sequence and the operation sequence.
Two variable orders join the bit-level decision for this: each leaf's
bits in a block of its own (a lane-wise computation resolves a lane's
contribution as its bits are read; the mask sum of `shuffle` is 5,045
nodes there where the interleaved order exceeds the budget) and control
bits first (a table lookup at a symbolic index is a selection); the orders
run together and the first to decide stops the others, as the theorem
decider does. The asm unit now carries the program's functions, so a call
the native lowering expanded into its caller (§9.y) is inlined on the Oak
side as well. Verdicts on the SIMD corpus (`compiler/e2e_native_simd_test.go`):
`lanes_mask`, `logic`, `shuffle`, `words`, `bits`, `doubled_mask` proven,
`double_it_neon_abi` proven on both halves; on the UTF-8 kernel
(`benchmarks/native/utf8_valid.oak`): `special_cases` and `check_block`
proven on both halves of their vector results, `check_blocks` proven
(the same term on both sides), and the loop kernel `valid_with` and the
validator's entry `valid` **proven** since the increments below: their
three data-dependent loops coupled inductively, every obligation the same
term on both sides once the machine's branch is settled by a case split.
The lane functions are stated in Lean as
`Oak.NeonSemantics` (`spec/lean/Oak/NeonSemantics.lean`) and each is
proved to be the `Oak.Simd` operation the lowering uses it for:
`uqsub_eq_subSat`, `cmeq_eq_eqMask`, `add_eq_addWrap`, `ushr_eq_shr`,
`tbl_eq_tbl`, `ext_eq_prev` (`ext #(16-n)` is `prev n`),
`umaxv_ne_zero_iff` (`any`), `umaxv_cmeq_zero_iff` (`all`), and
`movemaskBytes_eq_movemask` (the `sshr #7`/`and`/`addv`/`orr` sequence is
`movemask 8`). The silicon differential (`asm/silicon_test.go`) runs the
vector instructions too — 160 bodies over `v0 = {a, a}`, `v1 = {b, a}`
built by `dup` and `ext`, each half of the result read back with `umov` —
and it found the first modeling bug before it shipped: a lane narrowed
from a wider register must be masked explicitly (`narrowLane`), where the
scalar `truncate` takes a parameter to be bounded by its declared width.
Arm's own text is in place for the grounding: `spec/sail/arm_primitives.sail`
carries the execute bodies of every vector instruction the backend emits
(`aarch64_vector.sail`, with the register operands as parameters and the
adaptations listed in the file), Sail generates their Lean, and
`spec/sail/lean/Bridge.lean` proves the lane-level identities against the
generated code — `Elem[]` reads the lane of the verifier's decomposition,
`Ones` is the all-ones lane, `UnsignedSatQ` of a lane difference is
`uqsub`, the `cmeq` test is `cmeq`, and the bitwise forms are the
operators — and the register-level theorems over the generated per-lane
loops: the loop `for e in [0:elements-1]` is a fold over the lane indices
(`forIn_laneRange_fold`), a lane written by `Elem[]` reads its write and
leaves the others (`aget_aset_same`, `aget_aset_other`), so `dup`, `add`,
`sub`, `cmeq` (register and zero forms), `umin`, `umax`, `uqsub`, `tbl`,
and `umaxv` compute the verifier's lane functions over the lanes of their
operands (`dup_lanes`, `add_lanes`, `cmeq_lanes`, `tbl_lanes`,
`umaxv_lane`, …); `ext #(8p)` reads lane for lane as `Oak.Neon.ext p`
(`ext_lanes`), `ushr #n` is the lane shift (`ushr_lanes`, through the
support library's iterated halving), `sshr #7` on a byte is the sign fill
of `movemask` (`sshr7_lane`, decided over the 256 bytes), and Arm's
recursive `Reduce` — stated by hand as `reduceAdd`, since Sail's Lean
backend cannot discharge its termination — sums eight bytes as `addv`'s
fold (`reduceAdd_eight_bytes`), and `cnt` is the population count of each
lane — Arm's `BitCount` loop as `Oak.Intrinsics.popcount` (`cnt_lanes`).
Every vector instruction the backend emits is bridged to Arm's text.

**Loops over the vector file (the loop increment, 2026-09-14).** The
loop kernel `valid_with` is three data-dependent loops in one body — a
sixty-four-byte step, a sixteen-byte step, and a byte copy into a
sixteen-byte frame array — and the sixth increment's loop machinery
refused it four ways in turn, each now admitted. The **recognized loop
shape** allows setup instructions between the header label and the first
exit test (the `sub wT, wL, #K` the conjunction `len(v) >= K && i <= len(v)
- K` lowers to) and several exit tests to one exit label: the continue
condition is that none is taken (`TestVerifyConjunctiveExitLoop`; the
wrong stride is still refuted on a concrete input). **Loop-carried state**
is now the vector file and the frame as well as the scalar registers: a
vector register written in the body gets fresh 64-bit symbols per half
(`loopK.vN.lo`, `.hi`), a frame slot written in the body a fresh symbol
per eight-byte slot (`loopK.s<addr>`), both with header values and
one-iteration values like the scalars (a narrow slot written in a loop
body stays outside the subset). The **body executor** runs frame spills
and reloads, frame-array element accesses through an address register,
vector `ldr q` loads and every vector instruction. A **frame store at a
data-dependent index** (`strb w9, [x11, w10, uxtw]`, the tail copy) names
no single slot: the store forgets every slot from the array's base up and
marks the region unknown, so a later load there — the `ldr q` of the tail
— reads an opaque symbol `frame#addr` (a load at a data-dependent index
stays outside the subset). On the Oak side the loop-carried locals may be
**aggregates** (the `simd.U8x16` locals, the `[16]u8` tail): they are
carried leaf by leaf with a fresh symbol per lane, and an index assignment
`tail[i] = ...` marks its root as assigned. The witness inputs gained the
span lengths 63, 64, 65, 80, 81: under the small ones alone every input of
a body that reads sixty-four bytes of tables before its loops traps at the
table loads and no witness decides anything. **Lane coupling.** The
coupling proof pairs the lanes of an aggregate local as a group: the
lanes `acc[0]`..`acc[n-1]` of one width w dividing 64 form slots of 64/w
consecutive lanes (`acc[0..7]`, `acc[8..15]`), and a slot is paired with a
64-bit machine symbol — a vector register half or a frame slot — through
`r = pack(x) + b`, lane k at bits k·w (`packLanes`), so that the
substitution carries the register half as the pack of the lanes' symbols
and one iteration must preserve the pack. The obligations are decided as
before, with two additions: **valuations first** — a valuation of the
symbols satisfying the premise under which the two sides differ refutes an
obligation before any diagram is built (span elements read the fixed
memory, as the witness layer does), and the same refutation prunes the
search as soon as a chosen pairing's register value mentions only coupled
symbols; slots are ordered by how many of the event's own variables their
one-iteration value mentions, so accumulators that fold the others in are
paired last and a wrong pairing is refuted at once — and the **variable
orders of `equalityBlasters`** (interleaved, per parameter, each leaf's
bits in a block, control bits first) race for every implication as they do
for a straight-line equality. A slot none of whose candidates survives its
own obligation fails the coupling before any search, and the search
itself is bounded (4,096 pairings). `TestVerifyVectorLoopCoupling`: a
vector accumulator `acc = or(acc, load(v, i))` over a data-dependent loop
is **proven** with `acc[0..7]↔v16.lo`, `acc[8..15]↔v16.hi`, `i↔r9`; `and`
for `orr` is refuted on a concrete input. **The reductions against zero.**
`any` lowers to `umaxv`, a sixteen-deep chain of `ite(l hi r, l, r)`,
whose diagram over sixteen free byte lanes exceeds the node budget even in
a straight-line body; the term constructor now applies
`Oak.NeonSemantics.umaxv_ne_zero_iff` and its dual: a max or min chain
compared with zero (`cmp #0` then `cset eq/ne`) distributes into per-lane
zero tests — `max(l, r) ≠ 0 ⇔ l ≠ 0 ∨ r ≠ 0`, `min(l, r) ≠ 0 ⇔ l ≠ 0 ∧ r
≠ 0` — looking through the masks that keep every significant bit (a
zero-extension, the lane's extraction). `any` over free lanes is proven
(`TestVerifyVectorAnyFreeLanes`; `uminv` for `umaxv` refuted). Result on
the kernel: `valid_with` agrees with its Oak body on 76 concrete inputs
and is **evidence**, now for a stated reason — the tail array `tail[0..7]`
has no machine image, since the byte copy into it stores at a
data-dependent index and the frame region is opaque after it (a frame
array as a loop-carried memory is the next step), and the `error`
accumulator's one-iteration obligation is the `check_blocks` composition,
beyond the node budget.

**The frame array as a loop-carried memory (2026-09-14).** The tail copy
stores at a data-dependent index (`strb wV, [xB, wI, uxtw]`), and the
checker admits it only under a dominating guard `cmp wI, #K; b.hs <trap>`
(§9). The executor now keeps that bound: the path falling through the
guard records `wI < K` (`symbolicState.bounds`, cleared when the register
is written), and a store at the register's index then names the K
possible slots, each taking `ite(index = e, value, old)` in place — a
byte inside a wider slot as a bit-field replace, so the slot keeps its
width and the frame keeps its shape. The loop summary finds the slots
such a store reaches by running the body once on the fresh register
state before the slots' symbols exist (a body with inner loops or calls
is not probed), and carries each changed slot at its width; the coupling
pairs the array's lanes singly with byte slots, or packed when the
machine holds the array as words (`TestVerifyFrameArrayLoop`: a
sixteen-byte tail copy proven under both layouts, the store at a fixed
index refuted). Slots a body writes at two widths — a record zeroed by
8-byte stores whose one element is then written as a word, the prover's
`pop_count` — are carried at the finer, 4-byte granularity
(`noteWrittenSlot`, 2026-09-23): the frame model splits and assembles
slots either way and the summary reads a carried slot through
`loadSlot`, so only an unaligned overlap is still refused as "frame
slots written at overlapping addresses"; five bodies were. **The search, conflict-directed.** With sixteen tail
slots between an accumulator and the register it was wrongly paired
with, chronological backtracking re-enumerated the tail on every
failure; the search now returns the depths a refutation depended on —
the slots owning the symbols the obligation mentions, and the slots
holding the symbols a level could not choose — and a level not among
them passes the failure up untried. An obligation the bit level cannot
decide within its budget ends the search: no other pairing shrinks it.
The valuations try, for every comparison of a symbol with a constant in
an obligation, the symbol at that constant and its neighbors (an index
selecting a lane), then the small, boundary, and random values. On the
kernel every loop variable of the three loops is now coupled — `off`,
`error`, `prev_input`, `prev_incomplete` to their registers, `i` and the
sixteen `tail` bytes to theirs — in seventeen seconds, and the one
obligation left is `error`'s: one iteration of the sixty-four-byte loop
is the `check_blocks` composition, whose decision exceeds the node budget
as it does straight-line. That was the state before the increment that
follows.

**The kernel proven (2026-09-14).** Measuring rather than guessing at the
budget settled what the diagrams can and cannot do. Every "bit-level"
proof of the kernel's straight-line helpers — `special_cases`,
`check_block`, the four-block `check_blocks` — was in fact **structural**:
the two sides lower to the same term (`equalTerms`, "the same term on
both sides"), and no diagram was ever built for them; the diagram of one
`check_block` lane over symbolic tables is already near the budget and the
composition's is beyond it at 16M nodes as at 2M. So the route to the
loop kernel is to make the two sides *spell* one term wherever they mean
one, and to decide the rest by algebra rather than by diagram. Four
spellings were unified. A **w view reads back the 32-bit term its write
zero-extended**, not a mask over the extension, so the machine's element
index `off + 16 + k` is the Oak side's and the two reads of an element
share one abstraction — with independent abstractions the equality had
to go through the quadratic consistency constraint, which is what put
`check_blocks` through span loads over the budget. A **lane read out of a
recognizable pack** — a vector spilled and reloaded, a frame word
assembled from byte slots, a loop-carried register the substitution made
the pack of its Oak lanes — is the lane term itself (`unpackLane`,
`extractedLane`, applied at extraction and at substitution), not a mask
over a shift over the pack. As of 2026-09-17, this includes record parameters
widened into a 64-bit pack without explicit masks: their declared widths must
fit the lane, and every placement must be distinct and aligned. The word's
operations must be 64-bit; a bare scalar adapter remains outside this
recognition. Overlapping or unbounded placements are refused. The regression
in `asm/packed_declared_lanes_test.go` checks byte, halfword and word reloads
against their original leaves and concrete values, plus those refusals.
**Bitwise vector operations** run at the
finer of their operands' lane widths, and byte by byte over two words
that are packs of nothing recognizable (two loop symbols), since bitwise
operations distribute over lanes: the machine then spells `error |
check_blocks` lane by lane as the Oak side does, where a word-level or
over two packs spelled a different term. And a coupling whose header
values are one term is an **equality** (b = 0) rather than `b = P − P`.
Two decisions were added beside the diagrams. A **case split** on the
condition of the largest branch (`splitDecide`, nested at most twice):
each case is decided under its condition as a premise, and under a
premise the terms are **pruned** first (`pruneUnder`: a branch whose
condition the premise implies or refutes, decided on a small diagram of
the premise and the condition, becomes the arm the premise selects — the
steps of a table lookup, `index = k`, excepted) and the diagrams, when
still needed, prune the same branches as they blast (`blaster.assume`).
The kernel's `any(step & 0x80) ? … | …` is one machine branch over the
merged path values against sixteen Oak lane branches on the same
condition; settled by the split, the arms are the same term on both
sides. Second, a result that is a **reduction over lanes** — `!any(error
| prev_incomplete)`, the Oak `or` of `lane ≠ 0` tests against the
machine's `umaxv`, `cmp #0`, `cset`, `eor #1` — is decided by its lane
tests (`equalReductions`): the same negation and the same lanes, each the
same term on both sides, whatever order or width the reduction was
spelled in. With these, `valid_with` is **proven**: three data-dependent
loops coupled inductively (`off`, `error`, `prev_input`,
`prev_incomplete`, `i`, the sixteen `tail` bytes to their registers and
slots), every continue condition, one-iteration obligation, and the
result after the loops decided — in eight seconds, no diagram of a
`check_block` lane among them. The RV64 `fact` loop's 64-bit product,
witnessed before, is proven the same way (the same term once the w view
reads back what it wrote). And the validator's entry `valid`, which reads
its four tables from package globals (`view(&table_high1)`, …) rather
than a span parameter, is proven the same way in four seconds: a vector
load from `view(&T)` over a constant table reads the span the table is
declared as (§9, `declareTables`), the elements `T[k]` the machine's
`adrl` then `ldr q` gives — so the UTF-8 validator is verified from its
entry to its kernel. `TestE2ENativeSimdKernelVerdicts` asserts both
proofs; the trace (`OAK_VERIFY_TRACE`) prints each case split, the pruned
sizes, and whether the sides became one term.

**The literal scanner's kernel (2026-09-15).** `verify_first` of
`stdlib/literals.oak` — a frame array of the candidate lanes read at the
outer loop's index, an inner loop over the literals of a bucket calling
`literal_at`, whose own loop compares bytes — was evidence: the coupling
search exhausted its budget with the right pairing first in line. Five
things, found in order by tracing where the diagrams went. **The proof's
node budget is charged.** Each implication had been bounded by what the
proof had left, but nothing spent it; every undecided obligation ran
its full 2M nodes under four orders, and the search went on to refute
the wrong pairings one diagram at a time. The largest diagram a decision
built is now taken from the budget, so a search that keeps failing near
the per-decision budget ends as evidence in a few tries. **Select slots
interleave with the last block.** Under the grouped orders the element
reads' variables sat past every parameter's, so `k < starts[j+1] −
starts[j]` in the inner loop's exit premise had to remember `k` whole
before it read either element: exponential. The first eight slots now
interleave with the last block (the data parameters, under the
control-first orders), and the comparison is linear again. **Selectors
first.** In `l == 0 ? cand[0] : l == 1 ? cand[1] : … ≠ 0` — the frame
array read — the index and the lanes are both control parameters to
`controlParams`; a fifth order (`selectorParams`: what a condition reads
directly, through nested conditions but never through an arm) interleaves
the index's bits before the lanes' at every level, so the diagram narrows
the arms as it reads and stays linear in the lanes, where reading the
lanes first must remember which is which. **Widths narrowed under the
premise.** A conjunct `p < 16` over a parameter leaves its bits from the
fourth up zero wherever the premise holds; the decision reads `p` at four
bits (`narrowByPremise`) — the implication is unchanged, and an adder over
the index is copied sixteen times rather than once per value of a word.
**Conditionals proven by their parts.** The inner loop's `found` after one
iteration is `literal occurs here ? base + l : found` on both sides, the
test spelled over the same inputs as the arm; a diagram of the whole
repeats the test's diagram in every result bit — 250K nodes, thirty-two
times over. `impliesEqualByArms` proves the conditions equal under the
premise, then each pair of arms under the premise and the condition (or
its negation): the parts cost the test once, and the arms are one term.
The rule proves and never refutes — conditionals on different conditions
may agree where their arms do — so a part that fails leaves the decision
to the whole; a mask over a conditional is pushed into its arms first
(`pushMask`), which is how a narrower side's zero-extension meets the
wider side arm for arm. Last, a body's **invariant registers** — written
but left at their header value after one iteration, a spill reloaded —
are not loop-carried, and their symbols stand for the header value in
every term of the body: this event's, and those of the loops and calls
summarized inside it (`substituteAll`), where `loop2.r17` in the callee's
byte comparison otherwise had no Oak counterpart. With these,
`verify_first` is **proven** — three nested data-dependent loops coupled
inductively (`l↔r17`, `found↔r16`, `j↔r14`, the inner `found↔r16`, and
the callee's `k`, `same` as themselves) in three seconds — alongside
`longest`; `TestE2ENativeLiteralsVerdicts` asserts both. Left to C in the
same module at that point: the functions with more than eight vector
parameters (`classify` and its callers — taken the same day, §9.ap) and,
as evidence or trusted, `groups_of` (budget), `build` (an expression
statement in a loop body), `verify_count` (an inner loop summarized per
path past the event budget) — the last two proven below.
The trace (`OAK_VERIFY_TRACE`) now also prints, for an undecided
implication, each order's node count and the stage it exceeded at, and
under `OAK_VERIFY_DIAGNOSE`, walks the largest subterm's diagram sizes (`diagnoseBlast`), a diagram per subterm.

**The literal scanner's kernel, whole (2026-09-15).** The same day,
`verify_count` and `build` followed, and the module's witnesses came
back. `verify_count` had more loops than the event budget: its outer
loop counts to sixteen, so both sides unrolled it — sixteen copies of a
body that summarizes an inner loop and a call to `literal_at`, thirty-two
events. **A counted loop over a loop is summarized**, not unrolled, on
both sides alike once its trip count passes four (`countedUnrollLimit`):
the executor at a decided exit of a recognized loop whose body holds a
loop's exit or a call to a function whose body has a loop (`loopsInside`;
a call to a loop-free callee does not count, so the sides agree whether
the backend expanded it or called it), the flags comparing the counter
with its bound, both constant; and `lowerWhile` at `i < c` or `i <= c`
over constants, the body `bodyHasLoop` — the induction is one body, not
sixteen. Below the limit the loop unrolls as before: the copies are few,
and a two-sided body (`side == 0 ? a : b` before an inner loop, the
prover's `sat_resolve`) keeps an inner event per side on the machine,
whose paths fork before the inner loop, where the Oak side merges the
sides into one select before it — summarized, the two would not match.
A fork over a register's zero test now binds the register on each side
(below), and with the register exact the loop under `ok ? {…}` is
reached on one path only — where before a contradictory second path
(the register zero yet tested nonzero again) reached it too and, merged,
happened to spell the header value as the Oak side's `a && b`. The
machine's summary therefore records **the path condition at the loop's
entry** (`loopEvent.reached`, the disjunction when a loop is reached on
several paths), and the coupling proof's body premise assumes it: the
counter's register couples on the inputs where `ok` holds, where its
header value is what the path made it (the prover's
`sr_bool_conditional`). A call in an **assert's condition** that reaches
a loop is lowered on this side for its loop events and stores, the
condition's truth dropped as before: the machine side executes the call and summarizes its loops,
and a `main` asserting on `fields(view(&buf))` had those events on one
side only. `build` asserts inside its loop body: **an assert in a loop
body** is the no-op it is elsewhere on this side (the machine's trap arm
leaves the body's path). Its `assert(a && b)`
then showed three things about forks in the executor. A `cset` tested
twice — `cbz` to skip the second test, `cbz` to the trap — forked at the
first test without learning the register was zero on the taken side, and
the contradictory path summarized every later loop a second time: **a
fork over a register's zero test binds the register** on each side
(`bindZeroTest`: zero where the test says so, one where a one-bit value
is nonzero). A loop body path that **jumps out of the body to the trap
block is dropped** (`runBody` had recorded it as an end, holding the
counter at its header value — a spurious arm in the counter's next). And
a fork whose taken side **reaches the trap through branches the taking
decides** (`trapAhead`) is a guard like a branch to the trap itself:
forked, the first test stayed in the path condition and so in the
iteration's store guards, which the Oak side, its assert a no-op, does
not carry. With these `build` is **proven** — two loops coupled, and the
memory of `tables` after one iteration equal at a fresh index — and
`verify_count` like `verify_first`. **The witnesses**: every concrete
input of the module had trapped or forked past its budget, for two
reasons. A vector parameter was one name in the witness environment
while the lowering reads its lanes (`cand[k]`), so the lanes were
symbolic and every loop over them undecided: a vector parameter's
witnesses are its lanes, all zero but one (`loopWitnessInputs`), so a
body over the set lanes runs one inner loop. And a body that indexes its
spans by its scalars (`starts[j + 1]`, `bytes[base + l]`) trapped when
lengths and scalars came from one small set: a second family holds every
span long (forty) and varies the scalars alone, and a wide element of
the fixed memory — an index or a count into another span, in the bodies
that read it — stays below twenty-three (`elementValue`; bytes keep the
whole mix). A witness run is bounded on its own — 256 iterations of a
loop, 8K instructions — since a body chasing the fixed memory's small
elements around a cycle (the prover's unique-table chains) would
otherwise run the whole unrolling budget on each of its hundreds of
inputs. And the coupling search's bound no longer depends on the
witnesses: it was eight times larger for a body with them, when only the
bodies whose inputs never trapped had any, and once the witnesses reached
the bodies indexing their spans by their scalars, the ones whose coupling
has no solution spent minutes under the larger bound (the prover's
`tuple_type_acc`, 5 s to 165 s). The bound is 1024 nodes for every body,
measured: the deepest proof on the prover and the kernels needs 291
(`valid_with`), and the seven prover bodies past 512 all end as
evidence. `verify_first` and `verify_count` now agree on 106 inputs each,
`literal_at` on 90, `which_at` on 116. The module stands: every
scalar and vector body the backend takes is proven (`bucket_bit`,
`groups_of`, `build`, `literal_at`, `which_at`, `verify_count`,
`verify_first`, `longest`); `carry` (a record result returned through
memory), `joined_at` and `feed` (record parameters holding vectors) are
trusted; `classify` and its callers stay with C for their vector
parameters beyond eight. `TestE2ENativeLiteralsVerdicts` asserts the
proofs and the witnesses.

**The scanner's step functions (2026-09-15).** `step_count` and
`step_first` — a loop over groups calling `classify` four times and
`verify_count` or `verify_first` under four conditions — were trusted
for "more paths than the verifier's budget", and behind that message
stood six obstacles, taken in order. The loop finder refused a body
calling a **vector-contract entry** (`classify_neon_abi`: the Oak name
under the lane's suffix, which `summarizable` now strips as
`summarizeCall` does). The body's stores into the **outgoing argument
area** — a call's arguments, read by the `bl` that follows on the same
path — were read as loop-carried frame slots, and two callees' layouts
overlap there (`outgoingArea`, sized as the backend sizes it, marks
them call scratch). On the Oak side a **vector store in a loop body**
and a **conditional store into a local array** were refused: the first
is the iteration's store like an indexed assignment, the second an arm's
on the snapshot the statement conditional merges leaf by leaf. The
body's **forks now merge at their joins** (`runBody`, the executor's
`joinPoints` and `mergeTwo`): each side runs to the fork's immediate
post-dominator inside the body and parks, the parked states merge into
one continuation — the fall-through side the select's first arm, the
shape `c ? then : else` the backend lays out and the Oak side spells — and
a select nested in a select's arm with the other arm shared,
`c1 ? (c2 ? x : y) : y` from a fork inside a fork's side, flattens to
`c1 ∧ c2 ? x : y` (`flattenSelects`), the one condition the arm rule
compares. The arm rule itself takes conditions that are each other's
**negation** with the arms swapped (`x == 0 ? p : q` against
`x != 0 ? q : p`, a branch taken on the other side). And three
economies of the decision: **small sides are decided without the
premise first** (`g < n` against `¬(g ≥ n)` under a conjunction of four
inner loops' exit facts over their element reads, which cost every order
its budget for nothing; up to four hundred term nodes since 2026-09-22,
where sixty-four left out `verify_first`'s `m & bucket_bit(j)`, a
sixteen-lane select whose sides agree on their own and whose premise —
grown by the callee reach conditions and children's postconditions of
2026-09-16 — ran every order out at a million nodes); a **valuation
refutes no obligation with one term on both sides** (the viability pass
walked an outer loop's premise of thirty-one postconditions for `g + 1`
against `g + 1`); the premise's **conjuncts sharing no symbol**
with the sides, even through other conjuncts, are dropped for a first
attempt (`relevantPremise`, a weaker premise so a proof under it is a
proof); a coupling's **offset that normalizes to a constant**
(`linearAt`: `16 * g` against `g * 16`) is that constant, an equality
when zero; and the decision's canonical spelling puts a **product's
constant first and a sum's last**, drops an or or xor with zero and an
and with a full mask (`canonical`, upstream's shift rule beside them).
The loop event budget is thirty-two. With these the step functions'
loops couple and their witnesses agree, and `verify_first` and
`verify_count` stay proven through the joins. Their `found` obligation
then fell to three more rules. **Congruence** (`impliesEqualCongruent`):
two terms of one shape — the same operation, comparison, or span read —
are proven by their operands pairwise (a commutative operation also
crossed), a proof-only rule like the arm rule, so `found + hits` against
the machine's sum is two small decisions where the diagram of the sum,
four `classify` results inside it, is beyond any budget. The canonical
spelling **pushes a mask over a conditional into its arms** and reads a
full mask at a narrower width over a wider operand as the truncation:
the machine's `w17` read of a merged 64-bit select is
`add32(and32(ite64, mask), hits)` where the Oak body spells
`add32(ite32, hits)`, and after the push both are one conditional of
masked arms. And **an element parameter keeps its declared width**
through a zero-extension or truncation (`term.declared`): the fixed
memory's value of a byte element read at a word's width was the hash at
32 bits where the Oak body's read at 8 bits saw the byte — the valuation
refuter then refuted two equal terms, which the pushed masks first made
visible (`TestElementParameterKeepsItsDeclaredWidth`). With these
`step_count` is **proven** — thirteen nested loops coupled inductively:
the group loop and, four times, `verify_count`'s two loops and
`literal_at`'s — in under eight seconds. `step_first` followed once the
**1/0 values** the two sides compute were one spelling. Its
`here < found ? here | found` over four conditional results was a
select under a case split whose sides ran past a million nodes, and the
mismatch was in the conditions, not the arms: the Oak body's `here <
found` against the machine's `not (here ≥ found)` from a branch taken
the other way; its `any(cb)` (an or of lane tests) against the
machine's reduction, `cset`, and `cmp #0`; its `here == n` against a
join's `here == n ∧ (here ≠ n ∨ here == n)`, the path condition and
its complement the two merged paths carried. The canonical spelling now
reads **the negation of a comparison as the opposite comparison**
(`xor1(x ≥ y, 1)` is `x < y`, and `notTerm` spells it so), **a
condition joined with its complement** as the tautology or
contradiction it is (`complementary`), a conditional with **one value
on both arms** as that value, and the machine's `cset` of a 1/0
condition (`c ? 1 : 0`) as the condition, its zero test (`v ≠ 0`, `v
== 0`) as the value or its negation — a **1/0 value** being a
comparison, a one-bit term, or a bitwise combination or conditional of
such (`booleanValued`); `laneTests` reads `(c ? 1 : 0) ≠ 0` as `c` so
the reductions meet as before; and a truncation through a mask that
covers the width is the truncation (`(x and 0xFFFFFFFF)` at 32 bits is
`x` at 32 bits) — except over a parameter, since a parameter at a width
extends back as the parameter (the Oak lowering's convention, its own
masks beside it: `u32(a)` for a `u8` parameter is `(a and 255)`), so
stripping the mask there would forget it (the twelve-diamond join test
refuted the first attempt). With these `step_first` is **proven**,
thirteen loops coupled like `step_count`'s.

**count and find_from (2026-09-15).** The scanner's entry points — a
fork over the group count whose two sides each run a step loop (one
with the tables loaded once, one with a group loop inside), then the
tail loop both sides reach — were trusted for loops that "nest
differently" or whose "carried variables differ between two paths".
Behind the messages stood four things. The **executor ran a fork's
taken side first**, and on its first run (joins are for the rerun past
the path budget) the first side ran on through the shared tail and
summarized it before the other side's loop: the machine's events came
A, tail, B where the Oak body lowers A, B, tail, and the coupling pairs
the k-th event of each side. Now the fall-through side runs first at a
forward fork (the layout's order, the Oak body's: `c ? then | else`
lays the then block after the branch; a loop body's worklist already
did), each event records **its place in the layout** (`loopEvent.at`,
the header's index or the call's), and a run whose sibling events are
out of that order **runs again merging at the joins**
(`loopsInLayoutOrder`; the merged state then selects `then : else`
under the Oak body's own condition). For the joins to exist, a **guard's
trap path no longer counts**: `joinPoints` reads a conditional branch to
a trap block as falling through (`isGuardBranch`), since a side that
can trap has no post-dominator otherwise. A **register carried on one
path and scratch on the other** — bound at one path's header, nothing
at the other's, its header value never read by the body
(`mentionsElsewhere`) — is scratch on both before the summaries merge.
A **register reloaded from its own spill slot** (`str x14, [sp, #576]`
… `ldr x14`) is no 64-bit write of it: a register the body otherwise
writes as w stays a 32-bit variable on every path. The same holds in the
loop header (2026-09-24): a call in the condition (`while k < n &&
!f(…)`) spills a live home before it and reloads it after, and the
reload counted as a header write, so the header's temporaries took the
loop's counter out of the carried set while the condition read it
("the loop's entry condition could not be reconstructed", the prover's
`ts_array` and five more). With the loops
paired, both functions reached the coupling and ended undecided, for
one reason: `found` and `off` both start at zero, so either register
fits either variable at the header, and the wrong pairing could not be
refuted — no random valuation satisfied a premise of a dozen inner
loops' exit facts (`g = (total + 15) >> 4`, …), so the obligation went
to a diagram past its budget. **Valuations settle through the premise's
own bindings** (`premiseBindings`: a conjunct comparing a symbol with a
term, its negation folded, is satisfied by the symbol taking the term's
value or its neighbor), and the wrong pairing falls in a step; the
**candidates prefer a register read past the loop when the Oak variable
is** (`exitReadSymbols`: an accumulator's spill slot reloaded after the
loop over the register that held it inside), and a coupling's **offset
takes its canonical spelling** (`start > n ? n : start` read at 32 bits
through a 64-bit mask, against the Oak body's own conditional, is one
term once the mask is pushed and the comparison is at one bit — a
conditional's comparison canonicalizes to one bit, a wide unsigned
comparison of zero-extended values to their width,
`narrowComparison`). Pruning under the premise rebuilds branches, so
the sides take the canonical spelling again after it; and the low bit
of a bitwise combination of 1/0 values is the combination of the bits
(`eor w, w, #1` then the bit is the negation of the bit). With these
`count` and `find_from` are **proven**, thirty-two nested loops each
(the two step loops with `step_count`'s or `step_first`'s thirteen
inside, the group loop, and the tail's three), in under seven seconds;
the coupling's term budget is 250,000 nodes (their terms hold 168,000).
The optimization search's other forms of the two (hoisted, rotated,
reallocated) stay evidence or trusted, and are not the form emitted. A
diagnostic switch, `OAK_VERIFY_ONLY=<function>`, verifies one function
and trusts the rest without a look (its verdicts are never cached), so
a module's one function is a fifteen-second probe under the trace. The
switch takes a unit's internal name or the spelling its verdict line
prints (since 2026-12-02; `asm.TestVerifyOnlyTakesTheSpelling`): the
spelling selects every unit that prints it.

**The floating-point forms (2026-09-14).** `spec/sail/arm_primitives.sail`
gains Arm's execute bodies for `fadd`/`faddp`, `fsub`, `fmul`, `fmla`/
`fmls`, `fmin`/`fmax` (the 1985 forms), `fminnm`/`fmaxnm` (2008),
`fsqrt`, and `fneg`/`fabs`, with the register operands and `FPCR` as
parameters, and Arm's `FPNeg`/`FPAbs` as written. The IEEE operations
themselves — `FPAdd`, `FPSub`, `FPMul`, `FPMulAdd`, `FPMin`, `FPMax`,
`FPMinNum`, `FPMaxNum`, `FPSqrt`, defined in Arm's text over reals — are
declared without bodies and mapped by Sail's `lean` extern binding to
uninterpreted constants of the same names in the support library
(`spec/sail/lean-sail-4.33.patch` carries them): exactly the standing the
verifier gives them (`asm/floats_ops.go`, `Oak.Uninterpreted`). The
bridge then proves, against the generated code, that each instruction
applies its operation lane for lane — `fadd_lanes`, `fsub_lanes`,
`fmul_lanes`, `fmla_lanes` (`FPMulAdd` of the accumulator's lane and the
multiplicands', the verifier's `fma`), `fmls_lanes` (the first
multiplicand negated), `fmin_lanes`/`fmax_lanes`, `fminnm_lanes`/
`fmaxnm_lanes`, `fsqrt_lanes`, `fneg_lanes`/`fabs_lanes`, and
`faddp_lanes` (lane `j` is `FPAdd` of lanes `2j` and `2j+1` of the
concatenation `operand2 @ operand1`, the adjacent-pair shape the
verifier's `faddp` builds and the `reduce_add` tree is made of) — and
that `FPNeg` flips the sign bit and `FPAbs` clears it at both widths
(`FPNeg_32`, `FPNeg_64`, `FPAbs_32`, `FPAbs_64`, decided). So the chain
for a float unit is: the verifier proves the unit equal to its Oak body
up to the operation terms; the bridge proves Arm's instruction text
applies the same operations to the same lanes; and the identification of
`Sail.FPAdd` with the verifier's `fadd` — IEEE addition under Arm's NaN
rules — is what the silicon differential checks on the host core and
`Oak.FloatOps` models at the bit level. The loop increment's remainder
above was closed by the kernel's proof.

**Floating point as uninterpreted operations (eighth increment,
2026-09-14; `asm/floats_ops.go`, `asm/verify_float.go`).** Until this
increment a unit touching the floating-point file was *trusted*: IEEE
addition is not a bit operation the decider can blast. It need not be.
The unit and its body must apply the *same* operations to the *same*
operands in the *same* order to agree bit for bit on every input, and that
is a property the bit level can decide with the operations left
uninterpreted. Each of `fadd`/`fsub`/`fmul`/`fdiv`, `fsqrt`, `fma`, the
number-preferring `fminnm`/`fmaxnm`, the conversions (`fcvt` between the
widths, `scvtf`/`ucvtf` from an integer of its width, `fcvtzs`/`fcvtzu`
to one), and the NaN a `min`/`max` yields on a NaN operand (`fnan`, some
NaN whose payload the platform chooses — one function of the operands on
both sides, since no law may rely on it) is a term of its own kind at its
width, built by the same constructor on both sides: on the Oak side from
`a + b`, `fma(a, b, c)`, `sqrt(x)`, `min_num`, `f64(x)`, `u32(x)`, and the
simd float operations (`add_f32x4` … `fma_f64x2`, `sqrt`/`neg`/`abs`,
`insert`/`extract` at a literal lane, `reduce_add` as the pairwise tree
`(l0 + l1) + (l2 + l3)` whose grouping is the semantics); on the machine
side from the scalar instructions over `s`/`d` views (`fmadd`/`fmsub`/
`fnmadd`/`fnmsub` as one `fma` over sign-adjusted operands, `fmov` with a
float immediate as the literal's bits, `fcmp` leaving the IEEE comparison
as the flags and every condition code reading them as the predicate the
compilers use it for — `mi` is `<`, `ls` is `<=`, `gt`, `ge`, `eq`, `ne`,
`hi`/`lt`/`le`/`hs` the unordered-inclusive forms — `fcsel` as the
select) and the lane instructions over `2s`/`4s`/`2d` (`fmla`/`fmls` as
`fma` into the accumulator lane, `faddp` as the adjacent-pair sums of both
sources, `dup`/`mov` of a lane, `mov vD.s[i], …` as one lane replaced).
The sign operations, `min`/`max` (754-2019 minimum/maximum, `fmin`/`fmax`),
the comparisons, and the classifiers stay bit operations as before. The
witness evaluator computes each operation as IEEE arithmetic (Go's
float32/float64, an exactly rounded 32-bit fma with subnormals at their
own grid, and NaN operands under Arm's `FPProcessNaNs`: a signaling NaN
wins over a quiet one, earlier operands over later, the addend of a fused
multiply-add first, the result quieted — written out rather than left to
Go's `+`, whose operand order the compiler may swap), so a disagreement
on a witness is a definite mismatch under the real semantics; the silicon
differential (`asm/silicon_test.go`) now runs the float instructions too
— the scalar and lane arithmetic, the fused forms, `fmin`/`fmax`/
`fminnm`/`fmaxnm`, `faddp`, the conversions, `fcmp`/`fcsel` under every
condition code — over the same NaN-, denormal-, and boundary-laden
inputs as the integer ones, and the model agrees with the core bit for
bit (it found two modeling errors before they shipped: the NaN operand
order and the subnormal rounding of the 32-bit fma); the bit-level
decision abstracts each application as a fresh block shared by every
application of the same operation to the same operand bits, under
Ackermann's functional consistency (`asm/blast.go`, the select
machinery). A proof therefore says *equal up to the IEEE operations
themselves* — `Oak.Uninterpreted.ackermann_sound`: terms equal under
every consistent table of application values are equal under any
interpretation, IEEE's included — whose bit-level model is
`Oak.FloatOps` and whose agreement with the hardware the differentials
check. No algebraic law is assumed (`no_commutativity_assumed`): `a - x`
against `fsub d0, d1, d0` is a mismatch, `a * x + y` against `fmadd` is a
mismatch (the backends never contract), the left-fold reduction against
`reduce_add` is a mismatch, `min` against `fminnm` is a mismatch (a NaN
operand suppressed rather than propagated); `fma` against `fmadd`, the
two-instruction `fmul`/`fadd` against `a * x + y`, `f32(n)` against
`ucvtf`, `sqrt(abs(-x))`, `a < b ? a | b` through `fcmp`/`fcsel`, the
pairwise dot product `reduce_add(mul(a, b))` against `fmul`/`faddp`/
`faddp`, and `fma_f32x4` against `fmla` are proven
(`asm/verify_float_test.go`). A call to a program function with `f32`/
`f64` parameters or result is summarized like an integer one (the
twenty-ninth increment's call summary): the arguments are read from the
low lanes of `v0`–`v7` (`fa0`–`fa7` on RV64) in declaration order, the
callee's parameters are floats of the callee's lowering, its body lowers
at its return width, and the result lands in the low lane of `v0`
(`fa0`) with the upper bits of the half fresh — AAPCS64 leaves them
unspecified; `Oak.Uninterpreted.float_result_low_lane`: the `s` view
reads the result whatever they are. Every summarized call, a unit
callee's included, forgets the caller-saved vector and float registers
(`v0`–`v7`, `v16`–`v31`; `ft0`–`ft11`, `fa0`–`fa7`), which the summary
had left standing. On the Oak side a call returning a float is a float
of the callee's return width in both lowerings — `-diff(a, b)` flips the
sign bit, `sum(a, b) < 0.0` compares at the callee's width — and a
prefix operand carries its contract (`f64_round_i64(-n)` converts a
signed 64-bit source); `-diff(a, b)` against `bl diff`/`fneg` is proven
naming the callee, `-diff(b, a)` and the un-negated call are mismatches,
on both lanes (`asm/float_call_test.go`; `spec/oak/floats.oak`
`neg_of_call`, `call_is_its_body`, `from_signed_of_neg` — the first two
up to the NaN, since a theorem's two calls are two evaluations and each
operation yields a NaN of its own, `125-verification.md` §3). Floats in loop
bodies: an f32 span's element loads through the `s` view (`ldr sN, [xB,
wI, uxtw #2]`, the element into the low lane, the rest of the register
zero as every scalar write leaves it) and an f32/f64 element through
`flw`/`fld` at a span element address on RV64 (`fsw`/`fsd` store one,
outside a loop body; inside, a store keeps the loop trusted like every
storing loop); the RV64 lane's floating-point registers the body writes
are loop-carried variables (`f8`, one symbol at the pattern's width, as
the `v8.lo`/`v8.hi` halves are), and the coupling pairs a 32-bit float
local with a 64-bit `v` half or `f` register zero-extended
(`Oak.RiscV.zext_coupling_preserved`: a body reading the register at 32
bits and writing back zero-extended preserves `r = zext x`). With it the
native `total` — the accumulator in `d8`/`fs0`, the counter in
`w2`/`s4` — is proven on both lanes; `acc - v[i]` against `fadd` is a
mismatch and the swapped `v[i] + acc` evidence only (another
application of `fadd`, which the witnesses cannot tell apart:
`asm/float_loop_test.go`). What stays trusted: the rounding intrinsics
(`floor`, `ceil`, `trunc`, `round`, `round_even`) and a loop body that
stores (`fill_f64`). A float converted to a narrow integer was trusted
until 2026-12-03 (below).

**A float converted to a narrow integer (2026-12-03;
`asm/floats_lowering.go`).** `fcvtzs` and `fcvtzu` saturate at the width
of their result, 32 or 64 bits, so a conversion to `u8`, `i8`, `u16` or
`i16` is the 32-bit conversion, in which every value of the target's
range is exact, and then one more step. The saturating rows and the
constructor clamp the 32-bit result to the target's range. The `trunc`
rows trap on NaN and outside the target's open interval and keep the low
bits. The Oak side stated both (`floatToInteger`, `truncRangeTrap`) for
the theorem decider and declined them for the verifier, with the reason
`the narrow saturation is not modeled`, from the day floats came to the
lane, when the machine side had no reading of the clamp. It has had one
since: the clamp is `cmp` and `csel` over the conversion's term and the
narrowing is `and` or a sign extension, each an instruction the verifier
reads everywhere else. So the sixteen bodies (two operations, four
targets, two sources) were trusted although no instruction in them is
without a model. The Oak side lowers them now.

On the AArch64 lane all sixteen are proven: the saturating rows by the
same term on both sides or at the bit level, the `trunc` rows with their
trap domain. On the RV64 lane the `trunc` rows are proven and the
saturating rows agree on every witness and are labeled evidence (the
bit-level decision passes its node budget), where they were trusted. A
body that clamps at another bound, clamps with the other signedness,
converts with the other signedness, leaves a clamp out or narrows to
another width is a mismatch with the input that shows it. A `trunc` body
without its range check is not proven and its verdict says the trap
domain is not, as for the 32-bit conversion
(`asm/narrow_float_conversion_test.go`). The verdict cache's namespace
moved (29): a stored verdict for such a body is the trusted one.

**Mixed-width float operands (2026-12-01; `asm/floats_lowering.go`
`lowerFloatOperands`, `nativegen` `floatWidens`).** An operator or a float
intrinsic over one `f32` and one `f64` operand is computed at `f64`, the
`f32` widened exactly first (`20-types.md` §11.3.4). The Oak side takes
each operand at its *own* width — the checker's recorded type where there
is one, the declared width otherwise, never the other operand's — and
applies `fcvt` to the narrower one; a nested operation is at its wider
operand's width whichever side that operand is on. The native lowering
emits the `fcvt` (`fcvt.d.s` on RV64) where an operand's type is narrower
than the operation's. Until this date both sides lowered the two operands
at the left operand's width: the lowering read an `f32`'s bits through the
`d` view, the Oak side built the same term, and `a - b` over `(f64, f32)`
was `proven` and wrong on `--native` and `--verified` (all four arithmetic
operators and six comparisons, both orders; `max(a, b)` was refused as a
mismatch because only the Oak side was wrong there). The two sides now
derive the widening separately — the lowering from the operation type the
checker recorded, the Oak side from each operand's type — and
`TestVerifyMixedWidthFloatOperators` holds that machine code without the
`fcvt` is not proven for each of the twenty forms, while
`TestE2ENativeMixedWidthFloatOperators` runs each on the native lane
against values computed outside the compiler. *Not claimed:* that no other
operator shares a width inference between the two sides; the integer
operand contract (`operandContract`) is still read by both.

**The model differential (2026-12-01; `asm/model_differential_test.go`,
roadmap N-03).** `proven` says machine code equals the Oak side's term;
`TestModelDifferential` holds that term to the interpreter. It writes
scalar bodies, keeps the ones the checker admits, runs each on the
interpreter, and evaluates the Oak side on the same input in each way a
verdict reads it: the witness run (`lo.concrete`, the trap noted by
`addTrap`), the symbolic term `asm.Verify` compares with the machine's
together with the trap-domain lowering's traps, and the theorem decider's
lowering with its trap obligations — each without the checker's types,
which is how `asm.Verify` reads a body on the native lane and in an asm
unit (AArch64 and RV64), and with them, which is how the theorem decider
reads one. The interpreter traps exactly where the Oak side traps;
otherwise the two results are bit-equal at the result type, a float NaN
compared as a NaN (`20-types.md` §11.3.3). A body the Oak side does not
lower is counted by reason and is no disagreement: the verifier leaves it
trusted. *Bodies.* A systematic section: the identity and every binary
operator (`+ - * / % << >> & | ^`, the six comparisons, `&&`, `||`) over
every ordered pair of the eleven scalar types (`u8`..`u64`, `i8`..`i64`,
`f32`, `f64`, `Bool`) into every result type, so every mixed-width pair
the checker admits is there in both orders and in every wider result; the
unary operators; a narrower `+ - *` inside a wider operator or comparison
on either side, and a negation, complement, shift, or quotient inside one;
every constructor and every `{target}_{op}_{source}` for `trunc`,
`saturating`, `bits`, and `round`, alone and in a wider sum and
comparison; the saturating and trapping arithmetic family; the float
intrinsics at every width combination; conditionals with arms of two
types; `&&`, `||`, and `?` over a dividing operand that traps only where
it is evaluated; literal divisors (the powers of two the Oak side
rewrites, zero, negatives) and literal shift counts around the width. A
seeded random section: expressions to depth four over two to four
parameters, one body in four declaring typed or inferred locals first.
*Inputs.* The cross product of each parameter's boundary values (0, 1, 2,
width−1, width, width+1, the sign bit and the value below it, the maximum
and the value below it; for floats ±0, 1, −2.5, ±∞, a quiet and a signaling NaN,
the least subnormal, the greatest finite value, 2^31 or 2^63, and 0.1),
then seeded rows drawn from a longer boundary list (each side of every
integer range a conversion can leave, the f32 rounding ties, the 2^24 and
2^53 steps, NaN payloads) and from random bits. *Size.* By default 47,343
bodies, of which the checker admits 18,979, on 499,766 rows (the
interpreter traps on 26,265), in about twenty seconds;
`OAK_MODEL_DIFF_ROWS`, `OAK_MODEL_DIFF_SEED`, and `OAK_MODEL_DIFF_DEPTH`
enlarge it, and a sweep of 5,349,782 rows over 221,063 admitted bodies
(467,199 traps) agrees everywhere. *What it found.* Read without the
checker's types the Oak side guessed widths the language does not give.
(1) A conditional is typed by its context: the checker hands the expected
type down through negation, complement, and the left operand of an
arithmetic, bitwise, or shift operator, and a conditional under one has
that type, its arms widened one by one. `-(b ? a | a)` over `u8` in a
`u16` result is a 16-bit negation, and `(c ? d | d) + a` over `u8` and
`u32` in a `u64` result does not wrap at 32 bits; the Oak side took the
arms' type and computed 8-bit and 32-bit results. (2) The saturating and
trapping arithmetic forms had no type on the Oak side, so an operator
over one took its width from the other operand or from the context:
`i8_trunc_i16(a) * i16_trapping_add(a, a)` was an 8-bit product. (3) A
float intrinsic over literals alone is `f64` whatever its context, and a
conditional of float literals is typed by its context and `f64` without
one; the Oak side read both at the other operand's width, and
`is_normal(1.0e-40)` was false. With the checker's types attached three
readings were still wrong: a negation or complement of an
arithmetic-family call was computed at the context's width, the literal
intrinsic at the context's width, and the operand of a named conversion
at the target's width (`f32_round_f64(1.0e30 - (-0.0))` kept the low half
of an `f64`). The consequences differ by reader. The native lowering reads
the checker's record and computed every one of these bodies correctly, so
on the native lane the guess made the verifier call correct machine code a
mismatch and refuse the build; no wrong native program was proven. An asm
unit whose machine code made the Oak side's mistake was proven
(`TestVerifyConditionalTypedByItsContext`,
`TestVerifyArithmeticFamilyOperandWidth`,
`TestVerifyLiteralFloatIntrinsicIsF64`). The theorem decider proved two
false theorems and refuted two true ones
(`TestTheoremModelDifferentialFindings`). *What changed.* The
arithmetic family has its named type, a literal intrinsic is `f64`, a
named conversion's operand has the named type, and an operand of unknown
type no longer borrows its peer's width. The conditional is not modeled
without the checker's record: an operation over a context-typed
conditional that the Oak side would lower narrower than its context is
not lowered (`contextTyped`), and neither is a float operation over a
conditional of literals, so such a body is trusted, on the native lane
too, where it used to be refused (`TestE2ENativeModelDifferentialFindings`
runs each on both lanes). With the record attached the Oak side lowers
them and agrees. *Not claimed.* The differential covers typed scalar
bodies: no span, index, aggregate, record store, loop, call to a program
function, package cell, or vector, so the out-of-range indices and record
stores of the roadmap row are not in it. It compares the Oak side with the
interpreter and says nothing of machine code. The uninterpreted operation
terms (`fadd`, `fcvt`, `udiv`, …) are evaluated by `floatEval`, the
witness search's evaluation, so their structure and that evaluation are
held, not the instruction set's. Where the language leaves a result open
nothing is compared: which NaN an operation yields (its bits are read only
from copies), `min_num`/`max_num` beside a signaling NaN, and
`total_order` or `copysign`'s sign operand over a NaN that was widened
first. The forms the Oak side declines are outside it by construction: a
float converted to `u8`, `i8`, `u16`, or `i16`, the rounding intrinsics,
a 64-bit saturating or trapping product, an inferred local whose source
type is not unambiguous, a comparison of literals, and the two
conditional forms above. Attaching the checker's record to `asm.Verify`,
which would turn those two back into proofs, is not done.

**The checker's types in the verifier (2026-12-01;
`asm.Function.CheckedTypes`, `compiler/native_search.go`,
`compiler/verdict_cache.go`).** It is done
now, and this paragraph replaces the last sentence of the one above and
its statement that `asm.Verify` reads a native body without the checker's
types. *What the verifier reads.* The compiler hands `asm.Verify` the
type checker's record of the program (`CheckedExpressionType`) on every
natively lowered body — the candidate search's (`nativeDriver.Materialize`)
and the realization search's — and the Oak side (`prepareLowering`, the
call summaries, the never-traps probe, the tail-step proof) reads an
operand's type from it wherever the record has the node: `valueContract`,
`operandContract` for a conditional, match, or block, the float width of
an operand, and `contextTyped`, which declines nothing the record
answers. So `-(b ? a | a)` over `u8` in a `u16` result,
`(c ? d | d) + a`, `(c ? a | a) << 4`, and `(c ? 0.1 | 2.5) - b` beside
an `f32` are lowered at the checker's type and proven on the native lane
(`TestE2ENativeCheckedTypesProveContextTypedOperands`, which also runs
each), and machine code computing the arms' own width is not proven with
the same record attached
(`TestVerifyCheckedTypesDecideContextTypedOperands`). *What remains the
fallback.* The record is keyed by the identity of the syntax node, so it
answers only for the nodes the checker typed and cannot answer for
another. A hand-written unit has no record (`CheckedTypes` is nil): its
signature and body are parsed from the unit. On the native lane a node
without an entry is read from the declarations as before, and where the
declarations do not decide it the body is declined, never typed from a
neighbor (`TestVerifyCheckedTypesAreNotBorrowed`): a judged rewrite stage
(`asm.Function.Body`: unrolling, vectorization, strength reduction), which
is a deep copy of the body and has no entry under any node; an
instruction realization, which is parsed from its template; and the
invocation an operator definition was rewritten to. Three readings do not
consult the record at all: an inferred local's type
(`inferredLocalType`, from the initializer's syntax, so an inferred local
without an unambiguous source type is still declined), the width a
parameter or an annotated local is bound at (from its annotation), and
the width an arithmetic operator works at, which the Oak side derives
from its operands' types by the promotion rule (`operandContract`) rather
than taking the checker's word for the operator's own node. *The nodes
are the checker's.* Between the checker and the verifier the program is
transformed in five places, and in each the record stays right or has no
entry. Source inlining (`compiler/inline.go`) runs before
the check: the checker types the expanded tree, or, when nothing was
inlined, the clone the source check typed, which is then the tree the
backends read. Generic instances are copies the checker made and typed
itself, sharing no node with their template. The post-specialization
canonical rewrites (`compiler/canonical.go`, `canonical_integer.go`)
change the tree after the check, and only by putting an operand the
checker typed in the place of an operator whose checked type is the
operand's (`x + 0` becomes `x`, `b == true` becomes `b`); every node left
keeps the type the checker gave it. An integer operand is put there only
where it owns that type: one that has it from the zero or the one beside
it, as the literal of `u64(0) + 4294967295` has, stays under its
operator (`90-backend.md`, the table of source rules). The operator-definition rewrite
replaces an infix node with a new invocation, which has no entry, over
the operands, which keep theirs. The native lane's own rewrites copy
before they change anything. *Independence.* The lowering has always read
the checker (`nativegen`), so both sides of a native verdict now take
their types from one checker, and a type the checker got wrong would be
wrong on both. (They read two tables the checker writes side by side: the
lowering the one keyed by source position, the verifier the one keyed by
node, so a position that two nodes share is not a mistake the two sides
share.) That is acceptable only because the checker is the language's
definition of those types, not an implementation choice the verifier is
there to audit, and because the reading is itself held to the
interpreter: `TestModelDifferential` runs the witness and the symbolic
readings with the record attached through this same path
(`Function.CheckedTypes` into `prepareLowering`) on both lanes
(`witness/checked`, `witness/rv64/checked`, `symbolic/checked`,
`symbolic/rv64/checked`; 460,882 and 459,174 of the 499,766 rows
compared in each witness and each symbolic mode, the rest declined),
beside the readings without it, and the interpreter it compares with
takes its types from the checker too. The differential's bodies are
scalar, so the record's reading of a loop, a span, an aggregate, or a
call is held by it only through the scalar operands inside them. What
the verifier still checks independently of the lowering is everything
else: the operations, their order, the widening and wrapping at the types
given, the traps. *The verdict cache.* A verdict now depends on the
record, so the key covers what the Oak side reads of it
(`asm.CheckedTypeSpelling`): for the function as written, a rewritten
reference body, and every program function the body reaches, the reading
at each expression in a fixed walk of the syntax; two bodies of one text
that the checker typed differently do not share a verdict
(`TestVerdictCacheKeyCoversCheckedTypes`). The namespace is
`verdict-cache-17-checked-types`. *Census.* The stdlib prelude
(`examples/stdlib_builder.oak`, `--native --verify-fresh`, the cache off)
before and after: 474 proven, 47 witness-checked, 94 trusted, and 44
bodies left to the C backend, both times; of the 615 units none changes
its verdict kind in either direction. None could gain: no prelude body
was trusted for a type the Oak side could not read (no trusted unit names
a context-typed operand, an operand of unknown type, or an inferred
local; the largest class, 21 units and more through their callees, is a
condition that is a call, which is not a question of types). Ten proven
units word their proof differently between the two builds (BDD sizes, the
variable order, the spelling rules listed); two builds of the unchanged
compiler differ in the same way on the same units, so that is the
decider's own variation and not the record. The build took 2,199 s
before and 1,976 s after on a machine whose load average was between 50
and 280 throughout, which bounds nothing more than "no visible cost":
the key's walk of the syntax is taken once a function for the candidate
search, and the Oak side's lookups are map reads. The gain is where the declined forms occur, which
the differential and the tests above hold, not in the prelude.

**A pattern binder that shadows a local (2026-12-01; `asm/verify.go`,
`matchArms`, `selectMatch`).** A match arm's binder is in scope in its arm
only. Where it has the name of a local of the enclosing body, the arm
cannot read or write that local, so the local leaves the arm with the value
it entered with. The verifier's reading of the Oak body took the state at
the end of each arm with the binder still bound, and merged the payload
into the outer local where the arms join: after `x: u32 = 1` and
`o ? .Some(x) => x | .None => 0`, it read `x` as the payload on the `Some`
path. That misreading refused correct machine code on the native lane
("disagrees with its Oak body") and, through the same lowering, gave
`oak prove` a wrong verdict in both directions on a theorem over such a
body. The arm's outcome for the binder's name is now the outer local's
value at the arm's entry, or nothing when there is no outer local.
`compiler/e2e_native_binder_shadow_test.go` holds four bodies: a value
match, a match whose other arm writes the local, a binder of another kind
than the local, and two matches reusing the binder. The serializer for the
Oak-side solver (`asm/syntax.go`, `bind`) binds by its own table and is not
changed here.

**A zero test binds one-bit values only (2026-12-02; `asm/verify.go`,
`bindZeroTest`).** A fork over a register's zero test bound the register
on each side whatever it held: zero on the zero edge of any value. For a
`cset` that is the rule's purpose (above, "a fork over a register's zero
test binds the register"). For a wider value it made the register two
terms over the paths that follow — the value on one, the constant zero on
the other — and whatever read it after the paths met read a conditional
over them where the Oak body reads one name. The lowering's `cbz`/`cbnz`
for an unsigned order against zero (`Oak.AArch64ZeroBranch.checked_step`)
put `len(bytes) > 0` and `total > 0` of `stdlib/literals.oak`'s
`feed_prepared` behind such forks, every loop after them read the span's
length as that conditional, and the coupling search ran out of its
valuation work: the unit fell from proven to trusted, and the verified
profile refused the stream. The register is now bound only when its value
is one bit wide. Leaving a register unbound is the sound direction: the
value is the same value on that edge, and the path condition still holds
the test. What is given up is the constant on the zero edge of a wider
value; the library's census is unchanged by it.
`asm.TestZeroBranchBindsOneBitValuesOnly` holds the rule, and
`compiler.TestE2ENativeLiteralsVerdicts` and
`compiler.TestE2EVerifiedLiteralStream` the proofs it restores.

**Arrays the verifier does not count (2026-12-02; `asm/verify.go`,
`maxVerifiedArrayLength`).** The verifier counts an array's elements, and
compares an index with the count, in 32 bits. An array of more than
4,294,967,295 elements had its count read modulo 2^32: `[4294967297]u8`
as one element. A store to such a global at index 0 was proven through
that reading (0 is below 1), and a store at index 1, which the lowering
folds against the whole length, was judged a disagreement ("Oak traps
where the machine yields a value") and failed a build the C lane
completes. A global or a table of more elements is now not declared to
the Oak side, an array type of more elements is not a type it reads, and a
body that names one is not verified: "the array big of 4294967297 elements
(the verifier counts an array in 32 bits)". The verdict is trusted, never
proven and never a disagreement. This bounds the verifier and does not
widen it: the lane's own 32-bit index guard is the lowering's to decline
(§9), and reading 64-bit counts is not done here.
`compiler.TestE2ENativeLongArrayIsNotVerified` holds the three verdicts
and the longest array still read; the programs are judged and not run.

**Span read allowance and the trap walk's charge (2026-12-02;
`asm/effects.go`, `spanReadWorkLimit`; `asm/trap_domain.go`,
`verifyTrapDomain`, `oakTrapsCovered`, `sourceTrapProof.onPath`).** Two
costs of the verifier had no bound, and both are now allowances that fail
closed. A read of a span through a write log builds one conditional for
each store it cannot rule out, so a body that reads a span n times behind
n unresolved stores builds n^2 terms, each of which stays reachable: the
prover's `ap_cert_refused` shard held 1.6 GB of them before any decision
began and the process passed 6.5 GB. The span readers of one verification
(the Oak side's and the machine side's together) now build at most
2,097,152 conditionals; past that they return the entry memory and
`Verify` answers trusted — "the reads of span memory exceeded the
verifier's allowance" — whatever was concluded from the terms built after
the stop, a disagreement no more than a proof. The library's largest
verification builds 24,006 and its largest proof 304. The second cost:
the syntactic walk that proves a trapping end on its path was charged
outside loops not at all, and inside them only for its first reading of
the path, while it respells every fact of the path over a memo of its
own. `le_intern_consts` walked for more than twenty minutes there. The
walk outside loops now has the loop obligations' allowance
(`trapWorkLimit`, one per function and direction), and each fact's
respelling is charged to it. Past the allowance the walk does not prove
the end, which is then left to the decisions that follow it; it can lose a
proof and cannot make one. With both, the solver shards 19, 20 and 24
(killed above 6.5 GB) and 26 (thirty minutes without an answer) complete
in 248 s, 502 s, 625 s and 85 s, and the library's census is unchanged.
`asm.TestSpanReadAllowanceFailsClosed` holds the first.

**One body, one verdict text (2026-12-02; `asm/race.go`
`raceSmallest`, `asm/loops.go` `impliesEqualDepth`, `asm/verify.go`
`blastEqual`, `asm/bdd.go`).** The
verifier's verdict for a body, its kind and its text, is a function of
the body and the compiler, not of the scheduler. The bit level runs
several variable orders over the same terms at once, and two things
followed the order that happened to finish first.

**A library call is the checker's fact (2026-12-02;
`ast.InvocationExpression.LibraryMember`).** The native lane and its
verifier read a call as `arm64.<member>`, `simd.<member>` or a `c.`
wrapper in seven places: `instructionFunction`,
`binaryInstructionFunction` and the wrapper in `lowerExternArgument`
(`asm/verify.go`), `simdMember` (`asm/verify_simd.go`),
`systemEffectMember` (`asm/system_effects.go`), `libraryMember`
(`nativegen/nativegen.go`) and `simdCallee` (`nativegen/simd.go`). Each
read the callee's spelling. A library's name steps aside for a binding of
its spelling (`92-ffi.md` §2), so under a local `arm64` of a sum type
with a method `rev32`, `arm64.rev32(y)` is the method: the lane lowered
the instruction, the verifier read the Oak body the same way and proved
the two equal, and the program returned another value than the C lane's
under a proven verdict. The same reading refused, with a checker finding
on a vector register, a method named as a `simd` operation.

**A vector access through a view of an array (2026-12-03;
`nativegen/simd.go`, `vecArrayOperand`, `vecViewedArray` and
`vecOverArray`; `asm/verify_simd.go`, `vectorLoad`).** A `simd.load_*` or
`simd.store_*` through a local view or span of an owned array (`v: []u32
= view(&arr)`, or the span parameter of a function the lane expands at a
call that passes `view(&arr)`) is an access of the array. With a literal
index whose sixteen bytes lie inside the array the lane addresses the
array at the constant offset, as it does for `view(&arr)` written in the
call, and no guard runs. With any other index the lane has no form the
checker admits: the view's base is the array's address, a region and not
a span, and an element's address in a region stands for that element's
bytes alone, so sixteen bytes through it are refused. The lane then gives
the function up (a function expanded at the call is called instead; a
load written in the body leaves the body to the C backend), and the
build does not end in the checker's error. The lane used to lower every
such access the span's way and the build ended in "ldr touches record
bytes [0, 16) ... outside its 4 bytes" on programs the C lane runs. On
RV64 the constant offset is a frame slot, so it is taken for an array of
the frame alone; an array addressed through a register goes the span's
way. The verifier's Oak side reads a vector load through a derived span
at the root span's elements, start + i, as it reads one element: before,
it named the derived span itself, and a body the lane lowered through
the array disagreed with it without a real difference. A store through a
span local is not followed by the verifier, and its verdict is the
trusted one (§5).
`TestE2ENativeVectorAccessThroughAViewOfAnArray` and
`TestE2ENativeVectorLoadAtAComputedIndexOfAnArrayView`
(`compiler/e2e_native_vector_view_test.go`).

**A slack fact names a live length (2026-12-03; `asm/check.go`,
`lengthBeside`).** The slack idiom `sub wT, wL, #k` over a span whose
length wL holds records wT = len - k. Every length register of a span
holds the one length, and the fact was stated against the primary of
them. Over a `subslice` local the lane compares the count in a scratch
register, which the derivation makes the primary, copies it to the
span's home and then writes the difference to the freed scratch
register: the fact named the register its own instruction overwrote and
was dropped with it, so a vector load through the derived span was
refused ("memory operands go through the declared sp frame or a bound
span base"). The fact is now stated against the primary where the write
leaves it, and otherwise against the lowest of the other registers that
hold the length, the one the span's primary settles on after the write.
No access is admitted that a guard against the length does not cover,
because the registers of `lenRegs` hold one value. That is established
where a register joins the set: the bound pair's length at `bind`, a
`mov wD, wS` of a register that holds the length, and the derivation of
a subslice. The derivation did not establish it: every register proven
at most len - start became a length register, and two counts guarded
for one subslice may differ. A proof of four elements against the larger
and a slack difference of the smaller, which wraps, then admitted
sixteen bytes at any index: an out-of-bounds read in a body written by
hand (the lane guards one count). The derived span's length is now one
count, the lowest such register, and another register stays beside it
only where both hold one known constant. `TestSlackFactOverADerivedSpan`
(`asm/slack_length_test.go`) hands the checker seventeen bodies: five it
admits, twelve it refuses, the two-count bodies among them. `TestE2ENativeVectorLoadThroughASubsliceLocal`
(`compiler/e2e_native_vector_view_test.go`).

**A vector store through a derived span (2026-12-03;
`asm/verify_simd.go`, `simdStore`).** The verifier's Oak side logged the
lanes of `simd.store_*(part, i, x)` over a derived span in the root
span's write log at i. The store is at start + i of the root, as an
element assignment through the derived span is logged
(`spanIndex`). The model was wrong by the start: a body that stored at
the root's i would have agreed with it, and the lane's body, which
stores at start + i, disagreed, so the build failed once the checker
admitted the access. No unit of the standard library stores a vector
through a derived span (its verdicts did not move). The verdict cache
namespace moves (28). `TestE2ENativeVectorStoreThroughASubsliceLocal`
(`compiler/e2e_native_vector_view_test.go`).

**A part of a view of an array (2026-12-03; `nativegen/nativegen.go`,
`span.overArray`; `nativegen/simd.go`, `vecOverArray`).** A `subslice` of
a view or span of an owned array that is not a fixed subrange of the
frame has a base derived from the array's address: a region to the
checker, as the view's own base is. A vector access through it has no
form the checker admits, and the lane gives the function up as it does
for the view itself: a kernel expanded at a call that passes
`view(&arr)` and takes a part of it is called instead. The kernel's own
body, over its span parameter, is the derived span above and is lowered.

All seven now go through one function, which answers only for a call
that carries the checker's record (`ast.CallLibrary`). There is no
condition on whether the tree was checked: a call without the record is
not a library call, so a body no checker typed holds none, and what the
lane then does with the dotted call is what it does with any call
through a value. The lane's own rewrites set the record where they
write a `simd` call, and the realization search where it parses a
realization (`92-ffi.md` §2).

A test that hands the lane parsed, unchecked Oak stands in for the
checker and says so: `asmtest.MarkLibraryCalls` (`asm/asmtest`) sets the
record by spelling, and `TestOnlyTestsImportThisPackage` fails if a file
of the module that is not a test imports that package.
`compiler.TestE2ENativeLibraryNameUnderABinding` holds the behavior (a
method under a local and under a parameter, a `simd`-named method, and a
library helper expanded under a caller's binding of the library's name);
it fails on all four with the record not asked.

The first was the text of a proof: it named the winning order and the
size of its diagram. The proven text of the bit level now says the
width of the result and nothing of the order; the order and the node
count are a trace line under `OAK_VERIFY_TRACE` or `OAK_NATIVE_TIMING`.

The second was the kind. Inside a loop proof every implication is
charged to the proof's node budget, and a later implication is not tried
once the budget is spent. The charge was the largest diagram among the
orders at the moment the first one decided, which is as far as the
scheduler had let the others run: one implication left a proof 159
different budgets in 200 runs, so a body could be proven in one build
and witness-checked in the next, and the store it named as unproven
moved. The orders now share a ceiling in place of a stop flag. An order
that decides lowers the ceiling to its own node count; an order that
would decide in fewer nodes never reaches it and runs on; one that needs
more stops there. The implication's answer and its charge are those of
the smallest deciding diagram, the earlier order on a tie. Undecided, no
order lowers the ceiling, each runs to its own budget, and the charge is
the largest diagram, as before. The cost is that an order past the
winner's size is stopped at that size and not at once.

The three races of the verifier go through one function
(`asm/race.go`, `raceSmallest`): the implications of a loop proof, the
equality of a straight-line body, and that equality again under the
escalated budget, where an order waiting for a processor still runs, to
the size of the smallest diagram that has decided. So a mismatch names
one counterexample for one body, that of the smallest deciding diagram.

Not covered: the prover's own decisions (`asm/theorem.go`) keep their
race, their order and their node count.
`TestBitLevelVerdictTextIsOneText` and
`TestImplicationChargeDoesNotFollowTheScheduler` hold the two.

**Labels and call targets (2026-12-01; `nativegen/nativegen.go`,
`newLabel`; `asm/check.go` and `asm/rv64_check.go`, `enterLabel`).** A
body's labels and the symbols it calls or transfers to share one name
space in the object, and the encoder resolves a name to a label of the
body before a symbol (`asm/encode.go`). The seam checker and the verifier
read `bl head_1` as a call of the function `head_1`. With a program
function of that name and a generated label `head_1` in the caller, the
encoder emitted a jump into the caller's own body: the build succeeded,
every body was judged against the call, and the program did not return.
Two rules close it. The generator never spells a label as a function of
the program (it takes the next number). The seam checker refuses, on both
architectures, a body with a label that has the name of an Oak-visible
function other than the body itself, so a hand-written unit and any other
producer of labels fail closed. Symbols outside the program's functions
(the runtime's, data) are not covered by the first rule; the second covers
the ones the checker is given as Oak-visible, and no others.
`compiler/e2e_native_label_names_test.go` and the "label named as a
function" row of `asm.TestCheckerRejections` hold the two rules.

**The body's own name (2026-12-02; `asm/check.go`, `enterLabel` and
`call`).** The exception for the body itself had two faults. A function
that shares a builtin's spelling is `0fn_<name>` inside the compiler
(`ast.BuiltinShadowName`) while its unit's labels are spelled as the
program wrote them, so a unit named `offset_of` or `len` was refused a
label that a unit named `plain_of` was allowed: the exception now
compares the label with the function's own spelling too, on both
architectures. And with the exception taken, `bl f` in the body of `f`
beside a label `f` was admitted as the recursive call and read as one by
the verifier, while the encoder linked into the middle of the body. The
AArch64 checker now refuses a `bl` whose target is a label of the body,
whatever its name (the row "bl to a label with the function's name"). A
`b` to such a label is the jump on every reader. The RV64 checker admits
a call to a label as a call that releases every caller-saved register,
and RV64 units are checked and trusted, not proven, so no verdict rests
on the reading there. `asm.TestALabelMayCarryItsOwnFunctionsSpelling`
holds the first half.

**Vector stores as memories (2026-09-14; `asm/effects.go`,
`asm/verify_simd.go`).** The twenty-eighth increment's write log takes
vector stores: a `str qN` (or `dN`) through a span base — indexed,
through an element address, or at an offset — appends one write per lane
at consecutive indices, and so does `vse8.v`/`vse16.v`/`vse32.v`/
`vse64.v` through a span element address on RV64 under the fixed
configuration; on the Oak side `simd.store_<shape>(v, i, x)` in
statement position appends the lanes of `x` at `i .. i+lanes-1` under the
path condition (or writes an owned array local's elements at a literal
offset), and a vector load on either side consults the log first, so a
load after a vector store reads the stored lanes (`Oak.Simd.store_lane`:
element `off + k` of a store is lane `k`). Two logs that are the same
sequence of unconditional writes at the same indices decide as one
equality per write (`alignedWrites`) — a sixteen-lane store is sixteen
small decisions rather than one sixteen-way conditional at the fresh
index, which exceeded the budget — and otherwise the memories compare at
the fresh index as before. With it the `simd.store` units of the native
corpora are proven on both lanes (`combine_store`, `unary`), the AArch64
bridge's "`simd.store`" remainder has its verifier half, and the tally of
the native simd corpora is: every function proven (`asm/effects_vector_test.go`:
a byte increment stored back proven, the wrong increment refuted, a store
forwarded to a reload, a float negation stored through an element
address proven and `fabs` for `fneg` refuted, on both lanes). A scalar
float's store through a span (`str sN`, `str hN`, as `str dN` already)
is the one-lane case of the same rule — the register's low lane at the
element's width — so `ys[i] = ys[i] * k` over a `[*]f32` in a loop body
is proven up to the IEEE operations rather than trusted
(`asm/float_span_store_test.go`, `compiler/e2e_native_float_span_store_test.go`).

**The RV64 lane's floating-point and vector files (ninth increment,
2026-09-14; `asm/rv64_verify_float.go`, `asm/rv64_verify_vector.go`).**
The same terms through the RV64 mnemonics, so an RV64 unit and a NEON
unit of one Oak body decide against the same lane terms. The F/D
registers are a file of their own in the executor (`fregs`), each holding
a pattern at the width of the instruction that wrote it; f32/f64
parameters bind in `fa0`–`fa7` and an f32/f64 result is read from `fa0`
(LP64D), and a summarized callee's float arguments and result travel the
same way (`asm/float_call_test.go`). `fadd`/`fsub`/`fmul`/`fdiv`/`fsqrt .s/.d` under the dynamic
rounding mode (a static mode leaves the unit trusted), `fmadd`/`fmsub`/
`fnmsub`/`fnmadd` as one `fma` over sign-adjusted operands, `fmin`/`fmax`
as `fminnm`/`fmaxnm` — RISC-V's are IEEE minimumNumber/maximumNumber, so
they match Oak's `min_num`/`max_num` and mismatch its `min`/`max`, which
the NEON `fmin`/`fmax` match — the sign injections `fsgnj`/`fsgnjn`/
`fsgnjx` as the bit operations (`fneg`, `fabs`, `copysign`), `feq`/`flt`/
`fle` into the integer file as the IEEE predicates, `fmv.x.w` (sign-
extended) and the other bit moves, `fcvt` between the widths and from
the integer file at its width and signedness, and to the integer file
under `rtz` (the contract converts toward zero; without `rtz` the unit
stays trusted); `flw`/`fld`/`fsw`/`fsd` through the frame or, at a span
element address, the element at the access width. The vector
file is modeled under a *fixed configuration*: `vsetivli zero, K, eS, m1`
with `K·S ≤ 128`, under which `vl = K` on every VLEN ≥ 128
(`Oak.RiscV.fixed_config_vl`, `fixed_lanes_fit`) and the instructions are
the lane functions of the NEON model over `K` lanes of `S` bits —
`vle`/`vse` at the SEW through a span element address (the guarded-index
and slack idioms of §9) or a register-held frame address (`addi rD, sp,
imm`, two 8-byte slots, whole-register spills), `vadd`/`vsub`/`vand`/
`vor`/`vxor`/`vminu`/`vmaxu`/`vssubu .vv`, `vsrl.vx`, `vmv.v.x`, `vmv.x.s`
(sign-extended), the comparisons `vmseq.vv`/`vmsne.vx`/`vmslt.vx`/
`vmsltu.vx` into a mask register holding one bit per lane in its low
bits, `vmerge.vvm` by those bits, `vcpop.m` as the population count of
the low `K` bits, `vredsum.vs` as the sum and `vfredosum.vs` as the
ordered float sum from `vs1[0]`, `vrgather.vv` as the byte-table lookup
for an index below sixteen, `vslidedown.vi`/`vslideup.vi`, and the float
forms `vfadd`/`vfsub`/`vfmul .vv`, `vfmacc.vv` as `fma` into the
accumulator, `vfcvt.f.xu.v`, `vfmv.v.f`/`vfmv.f.s`. What the ISA leaves
unspecified is a fresh unknown of the verification: the lanes past `vl`
after a write under `K·S < 128`, a mask register's bits past `vl`, a
reduction's tail lanes, the elements a gather or a slide reads past `vl`
(they lie in the tail of a wider VLEN's register). So the native
lowering's `movemask`, which reads the mask through element 0 at `e32`
and then clears the bits above the lane count, is proven, and the same
read without the clearing is a mismatch naming the tail; the masked
gather of `tbl` is proven and the unmasked one a mismatch. A register
AVL (`vsetvli`), a configuration whose `vl` depends on VLEN, a masked
form (`v0.t`), and the widening forms keep the unit trusted. Verdicts
(`asm/rv64_verify_float_test.go`, `asm/rv64_verify_vector_test.go`):
`fma` against `fmadd.d` proven and `a*x + y` a mismatch; `min_num`
against `fmin.s` proven and `min` a mismatch; `sqrt(abs(-x))` through
the sign injections; `copysign` against `fsgnj.d`; `a < b` against
`flt.d`; `f32(n)` against `fcvt.s.wu` proven and `fcvt.s.w` a mismatch;
`u64(x)` against `fcvt.lu.d rtz`; a frame round trip; the zero mask
through the slack idiom, `any` through `vcpop.m`, the masked gather, the
slides for `prev`, a whole-register spill, and the ordered f32 dot product
`(((0 + a₀b₀) + a₁b₁) + a₂b₂) + a₃b₃` against `vfmul`/`vfredosum` proven,
with the pairwise grouping a mismatch. **The float vectors of the native
RV64 lane (2026-09-14).** The forms the eleventh native increment emits
join the model: `vfdiv.vv`, `vfsqrt.v`, `vfsgnjn.vv`/`vfsgnjx.vv` (the
sign injections as bit operations: `neg`/`abs`), `vmfne.vv` (the IEEE
`!=` into a mask), `vid.v` (lane `i` holds `i`), `vmseq.vx`,
`vfmerge.vfm` (`v0[i] ? fs1 : vs2[i]`), and `vfmin.vv`/`vfmax.vv`. Three
refinements make the lane's sequences decide. *The number-preferring
minimum and maximum* (`min_num`/`max_num`, Arm's `fminnm`/`fmaxnm`,
RISC-V's `fmin`/`fmax`, RVV's `vfmin`/`vfmax`) are one hybrid term on
every side (`floatMinMaxNum`): on numbers the same bit-level order chain
as `minimum`/`maximum` (they agree there, `-0.0` below `+0.0`), on a NaN
operand the `fminnm`/`fmaxnm` operation term — so the RVV lowering of
`min`, which is `vfmin` with the NaN operands merged back over the result
through `vmfne`/`vmerge`, is proven equal to Oak's `min` on numbers
exactly and on NaNs up to the next point. *A float result is decided up
to its NaN payload* (`floatCanonicalNaN`, applied to both sides of an
`f32`/`f64` result and to every lane of a float vector result): the
payload is the platform's (docs/spec/20-types.md §11.3.5, no law may
rely on it), so a unit that yields one operand's NaN where the body's
`min` yields the sum's NaN agrees; the NaN a `min`/`max` yields carries
its exponent bits forced and a nonzero fraction (`floatSomeNaN`) so the
decider knows it is a NaN and nothing else about it — not its sign, its
quiet bit, or its payload, which `20-types.md` §11.3.3 leaves open — and
the witness value is unchanged. This is the verifier's model: a unit and
its body apply the same operation terms, so one function on both sides
is what is compared, and a machine's NaN is one the language allows. A
theorem is a claim about every lane and has no second side, so its
lowering replaces the NaN of every operation application by a fresh
parameter instead (`asm/floats_nan.go`, `125-verification.md` §3): the
operation terms of this section are then functions of their operand bits
for the numbers only.
*An operation over operands whose every bit is known folds to its IEEE
value when the term is built* (`floatTerm`, by a known-bits analysis over
the term DAG — constants; and, or, xor; shifts by a constant; the width
masks; a conditional under a known selector bit; `Oak.KnownBits` proves
each transfer sound — so the mask bits the tail unknowns cannot reach
fold), as the constructor folds constant applications — without it a
folded constant on the Oak side met an abstracted application on the
machine side. The fold is syntactic rather than the diagram's, so the
theorem lowering written in Oak makes the same fold on the same terms and
the solver written in Oak blasts the same applications (kind 6 of the
problem table, `docs/spec/125-verification.md` §7); the blaster itself
folds nothing. The callee-saved float registers
`fs0`–`fs11` carry the caller's pattern on entry (`entry.fN`), so a
prologue's `fsd`/`fld` pair round-trips. With these, every function of
the native RV64 float and integer simd corpora that returns a value is
**proven** (`compiler/e2e_native_rv64_float_simd_test.go`,
`compiler/e2e_native_rv64_simd_test.go` assert it: `arith`, `dot`,
`pairwise`, `minmax`, `doubles`, `words_view`, and the integer
`lanes_mask`, `logic`, `shuffle`, `words`, …; the two units that store
through a span stay trusted), as every NEON float unit is
(`compiler/e2e_native_float_simd_test.go`). The lowering's shapes are
decided in `asm/rv64_verify_vector_test.go`: the min sequence proven and
bare `vfmin` a mismatch; div/sqrt/abs/neg with a slid extract; the
vid/vmseq/vfmerge insert; the pairwise reduce through slides proven and
`vfredosum`'s fold a mismatch.

## 9. Native encoding, and the architectures to come

**The encoder (`asm/encode.go`, table `asm/encodings_gen.go`).** Oak emits
C and lets the system toolchain assemble the `__asm__` text — that remains
the default path. Alongside it the assembler now encodes its own machine
words, so that a unit's bytes depend on nothing outside this repository and
Arm's specification. The encoding table is *generated* from Arm's A64 ISA
XML by `asm/internal/isagen` (run against the release under `external/`;
only the derived facts are written, never Arm's prose): for every encoding
on features the M-series has — 3046 of them, the base and SIMD&FP sets
and, since the SME lane, the streaming-legal SVE and SME sets — the fixed
bits (from the encoding diagram, the per-encoding bit settings, and the
decode-time `if size != '10' then UNDEFINED` and `if size IN {'0x'} then
UNDEFINED` constraints), the named bit fields, and
every assembler template reading with its operands mapped to the fields
Arm's operand explanations state: register operands to their register
field (with `sp` and the zero register admitted where the template spells
them), immediates with the range, scale ("a multiple of 8", "encoded as
<pimm>/8"), offset ("encoded as imm6 plus 1"), and special forms (bitmask
immediates, wide moves, the vector shift and fixed-point immediates whose
`immh:immb` carry the element size, the byte-mask and modified immediates,
the 8-bit floating-point constants), spelled words with their value tables
(shifts, extends, conditions, barrier and prefetch options, arrangements,
element sizes — including the correlated `<V>`/`<Va>`/`<Vb>` sizes and the
per-size element-index formulas), labels with their scale and range, field
slices (`op2[2:1]`), the defaults of omitted optional operands (`ret` →
Rn = 30, `clrex` → CRm = 15, `isb` → SY), and for every alias the
equivalence template Arm gives (`BFI … ≡ BFM <Wd>, <Wn>, #(-<lsb> MOD 32),
#(<width>-1)`) with its preference condition (`Rd == '11111' || Rn ==
'11111'`).

The encoder matches a checked instruction against the readings of its
mnemonic and writes the fields. Aliases encode directly when their own
fields determine the word and the preference condition holds; when an
operand is computed (`bfi`'s lsb and width) or the condition names a field
the alias's operands did not write (`cinc`'s `Rn == Rm`), the equivalence
template is evaluated — its expressions (`MOD`, `+`, `-`, register
re-spellings such as `<Xn>` for a bound `<Wn>`, `WZR`/`XZR` literals,
inverted conditions) — and the instruction it stands for is encoded
instead. `mov #imm` chooses among `movz`, `movn`, and a bitmask `orr` as
the three aliases prescribe; scaled loads fall back to their unscaled
spelling when the offset is not a multiple of the access size; the
extended-register forms are taken without an extend only when `sp` makes
them unambiguous, as Arm's text states. Labels within a function resolve
to PC-relative displacements (range- and alignment-checked); a symbol
outside it yields a relocation record (branch26, condbr19, tbz14, adr21,
adrp21) with a zero displacement. `EncodeFunction` produces the bytes of a
checked function with its relocations; nothing links or writes object
files yet.

**Trust.** The encoder is checked against the host LLVM assembler three
ways (`asm/encode_test.go`, `asm/sme_test.go`, skipped without `llvm-mc`): 672 hand-written
instructions across the general-purpose, system, FP, and NEON surface
agree word for word; a seeded fuzz instantiates every template reading of
the generated table with random operands and requires agreement wherever
both assemblers accept the text (on landing 5307 instantiations from 1319
encodings, 4219 agreeing, the rest rejected by LLVM as architecturally
invalid random operands, none we encode differently); and whole functions
of `examples/asm` encoded with labels resolved equal LLVM's object code.
The specification side is Arm's: the table is Arm's XML, so a disagreement
with LLVM is a bug in one of the two readings of the same document, and the
tests found several on the way (the wide-move and byte-mask immediates,
the element-index field orders, the omitted-operand defaults). Not yet
encoded: post-index by register, structure lane lists, `wsp`, literal
loads.

**System registers (`asm/sysregs_gen.go`, from Arm's SysReg XML by
`asm/internal/sysreggen`).** Every AArch64 register MRS or MSR can name —
1232 of them, register arrays expanded (`dbgbvr0_el1` … `dbgbvr15_el1`,
`icc_ap0r1_el1`, `pmevcntr30_el0`) from the index expressions of their
encodings — with its op0:op1:CRn:CRm:op2 and its access directions. The
checker holds `mrs`/`msr` to that table: an unknown name is an error
(implementation-defined registers keep the `S<op0>_<op1>_<Cn>_<Cm>_<op2>`
spelling), reading a write-only register or writing a read-only one is an
error. Checked against the host assembler on every access it knows: 1772
agree, none differ; the 417 it does not know are newer than the host
LLVM. `TestGeneratedTablesCurrent` regenerates both tables from the
releases under `external/` and requires the committed files to match.

**Object emission (`asm/object.go`).** The encoded functions of a
compilation's asm units are written as a relocatable object — Mach-O
(`MH_OBJECT`, `CPU_TYPE_ARM64`, one `__TEXT,__text` section,
`LC_SYMTAB`, `LC_BUILD_VERSION`, `MH_SUBSECTIONS_VIA_SYMBOLS`) or ELF64
(`ET_REL`, `EM_AARCH64`, `.text`/`.rela.text`/`.symtab`/`.strtab`) — under
the C symbols the emitted C declares, functions laid out at their entry
alignment, calls to other Oak functions as relocations
(`ARM64_RELOC_BRANCH26`; `R_AARCH64_CALL26`/`JUMP26`/`CONDBR19`/`TSTBR14`/
`ADR_PREL_LO21`/`ADR_PREL_PG_HI21`). Every offset and count is computed
from the encoded bytes and checked against the field that carries it; a
layout the format cannot express (a conditional branch to an external
symbol on Mach-O, an odd alignment) is an error, never a truncated file.
Relocation admission checks the complete instruction footprint: four bytes
for single-word forms and eight bytes for the AArch64 `adrl21` and RV64
`riscv_pcrel`/`riscv_call_plt` pairs. A missing target symbol or a pair whose
second word falls outside its defining function is refused before either
format writer runs. `Oak.ObjectLayout` proves that every admitted first word,
and both words of an admitted pair, lie inside the function; an exhaustive
Go-to-Lean decision-table gate pins every live relocation spelling and its
boundary cases. This closes only footprint admission, not relocation meaning,
record encoding, symbol resolution, or whole-object layout.
The compilation's `EmitNative` emits, in one pass, the C with asm units
as prototypes (`EmitCExtern`: no `__asm__` text; without an Oak fallback
body the C fails closed off AArch64) and the companion object; `oak run`
and `oak build` link the object beside the C. **On AArch64 hosts this is
the default (`--asm native`)**: the C toolchain compiles the C and links,
and never sees the assembly. `--asm c` keeps the inline `__asm__` path (the
portable lowering under `-DOAK_PORTABLE_INTRINSICS` still uses it, since
the C then defines the functions itself). Checked: `llvm-objdump`
disassembles our Mach-O and ELF objects to exactly the encoder's words
with the recorded relocations, `llvm-nm` lists the symbols, and
`examples/asm` builds, links, and runs to its expected exit through the
native path (`TestE2EExampleAsmPackageNative`).

**What self-hosting still needs.** (1) A native backend for Oak bodies —
a real compiler back end from the checked tree to machine code through
this encoder and object writer, with the C backend kept as the portable
realization and the differential oracle: its first increment has landed
(below). (2) The proof and solver stack in Oak itself, the long arc
(`95-extraction.md` is its current foothold).

**Native backend for Oak bodies (first increment landed; `nativegen`).**
The backend lowers a type-checked Oak function to an `asm.Function` — the
same object an `.oakasm` unit yields — so everything this chapter built
applies to the compiler's own output: the seam checker holds the generated
code to its bindings, clobbers, frame, flags, and callee-saved disciplines
(a finding is a backend bug and rejects the compilation), the §8 verifier
proves it equal to the Oak body where its subset reaches (a mismatch
rejects), the encoder and object writer realize it, and the Oak body stays
as the portable realization under `OAK_PORTABLE_INTRINSICS` — the
differential oracle. `Compilation.WithNativeBodies()` (CLI `--native`)
switches it on; a function outside the subset is left to the C backend
with the reason reported. So is a function with a `dispatch` clause
(`93-simd.md` §6), whatever its body: the function is the selection
between its realizations, made once from the processor's probed features,
and only the C backend emits that selection; lowering its Oak body would
define the symbol as the portable realization and leave the hardware unit
unreachable (measured on CRC-32C, 23× behind, `benchmarks/native/README.md`).
Its callers lower as usual and call the C backend's definition.

The subset: parameters, locals, and results of the fixed-width integers
and `Bool` (or a unit result); literals; wrapping `+ - * & | ^`; `/` and
`%` with the C helpers' edge cases (zero traps through `brk #1`; `MIN /
-1` and `MIN % -1` wrap as `sdiv`/`msub` give); shifts (a count at or
beyond the width traps; constant counts fold the check away);
comparisons as `cmp`/`cset` at the operands' signedness; short-circuit
`&&`/`||`; `!`, `-`, `^`; the widening constructors and the
`trunc`/`bits` conversions; the Bool conditional in value and statement
position; typed locals and assignment; `while`/`break`; `assert` (a
trap); and calls to program functions with scalar signatures, including
tail self-calls (as calls — the loop lowering is a follow-up). Values
live in 8-byte frame slots, one per parameter and local, stored and
loaded at their type's width; expressions evaluate into x9–x15 as a
small operand stack, spilled to their own slots around calls — the checker
would refuse a caller-saved register read after `bl`, so the discipline is
enforced, not assumed. A narrow value stays normalized in its register
(zero- or sign-extended), which is also how a narrow parameter enters:
AAPCS64 leaves the register bits above it unspecified.

That contract is now what the verifier models: a parameter of type `u8`
is an 8-bit unknown with a fresh unknown above it in the register
(`a#hi`), a `Bool` a 1-bit one, results compare at their type's width,
locals carry their declared width, and the `trunc`/`bits` conversions
lower — so `byte_sum: (a, b: u8) -> u8 = a + b` is proven for the
normalizing code and would be refuted for code that added the raw
registers, the ABI bug the old 32-bit model could not see. Executed
(`TestE2ENativeBodies`): a twelve-function program — wrapping and narrow
arithmetic, signed division, conditionals, a loop with `break`, calls with
live temporaries across them, tail recursion, conversions, and `main`
itself — lowered entirely by the backend, six functions proven at the bit
level and the rest trusted with the reason (`bl`, no integer result, the
conversion the verifier had not modeled before this increment), exit 42
natively, through the C backend alone, and as the portable realization.
**Second increment — spans, views, and the tail loop.** Span (`[*]T`) and
view (`[]T`) parameters of fixed-width elements bind as their `{base, u32
len}` pair and stay in those registers (the checker keys a span's facts on
its bound base, so a span kernel is a leaf: a call would clobber the pair
and a reload would drop the fact — such functions stay with the C
backend). `len(v)` reads the length register; `v[i]` and `v[i] = e` go
through the checker's own idiom — the index in a 32-bit scratch register,
`cmp wI, wL` then `b.hs <trap>` immediately before the access, then
`ldr`/`ldrb`/`ldrsh`/`str`/… `[xBase, wI, uxtw #log2(elem)]` — so every
element access is bounds-checked (out of range traps, as the C backend's
`oak_0index` does), stores need a writable span, and the checker's
index-fact rule admits the access rather than trusting it. A self-call in
result position lowers to a loop: the arguments into the parameter slots,
then a jump to the header after the prologue — constant stack depth, as
the discipline requires. The AArch64 backend also emits a direct sibling jump
for a result-position call to another member of a recursive group when its
arguments fit in up to eight integer registers and its integer or Boolean
result matches the caller's. The caller evaluates arguments in order, restores
its frame and transfers control with `b`. A function outside the group whose
entire result is a direct call to a member can enter the group the same way.
A function whose only calls are such jumps can keep its incoming register
homes and omit the frame. When all arguments live in integer registers, the
backend leaves matching arguments in place and captures values that an
earlier outgoing move could overwrite. An identity forwarding function
therefore consists of one branch. Both the system linker and the Oak linker accept the jump relocation. When the discipline
requires constant stack and a recursive call still needs a new frame, the
mixed native build uses the portable C trampoline.

For scalar AArch64 bodies, the native verifier can prove a transfer to a
named peer or a tree of Boolean choices whose leaves return a value or
transfer to a peer. Different leaves can enter the same peer with different
arguments. The supported signatures use Bool and 32- or 64-bit integers.
Guards, return values and arguments must be total scalar expressions. On every path
through the forward machine code the verifier proves the
choice of exit, the full ABI return word or every outgoing argument in order.
It models the upper 32 bits of incoming word registers as unspecified and
checks Boolean results and arguments across the entire low word. A body can
allocate one 16-byte-aligned frame and access its private slots at fixed
offsets. At each return and tail transfer the verifier checks the entry stack
pointer, the full values of x19–x29 and the caller's return address in x30.
An ordinary call inside the frame can invoke a scalar integer helper whose
Oak body is a single total expression over its parameters and constants.
The verdict records every peer and each summarized helper as dependencies.
Closing these dependencies in the verified profile proves each successive
transition, including in a cycle, without a termination assumption.

The verifier now drops a path that ends in `brk`
from the fork that reached it (the Oak body traps on the same inputs:
a failed bounds check, division by zero, an overflowing shift), so the
guarded element load `at: (v: []u32, i: u32) -> u32 = v[i]` is proven and
`byte_sum`/`clamp8` are proven at their 8-bit contracts. Variables now live in the callee-saved registers x19–x28 in declaration
order (saved in pairs in the prologue, restored before `ret` — the
checker's callee-saved discipline applies to the compiler's code), with
frame slots only past ten variables; a comparison of simple operands emits
directly as `cmp` then `b.cond`; and a result conditional with one
tail-call arm is laid out with the tail arm falling through to the back
edge. That is the loop shape the verifier recognizes, and its loop
recognizer now admits a guard's branch to the trap block inside a body —
so the compiled `sum` and `byte_total` loops are **proven** equal to their
Oak `while` bodies by inductive coupling (`acc↔x19, i↔x20` under the
invariant `i ≤ len(v)`), exactly as the hand-written checksum was.
Executed (`TestE2ENativeSpans`): a view sum, a byte total with
zero-extending loads, a fill through a span with halfword stores, an
element read, and a tail-recursive count as a loop — exit 42 natively and
through the C backend, and an index at the length traps in both
realizations. The verifier also reads a tail-recursive Oak body `c ? v | f(args)`
as the loop it denotes (the parameters as locals, `while !c { params =
args }`, then `v` — with fresh temporaries so the arguments read the old
parameters, as the compiler's own layout does), so the compiled
`count_down` is proven by coupling and the 64-bit `fact` agrees on every
witness (its product's continue-condition proof exceeds the budget).
**Third increment — floating point.** `f32`/`f64` parameters, locals,
results, and span elements: arguments and results in `s0`–`s7`/`d0`–`d7`
by their own AAPCS64 count, expression temporaries in `v16`–`v23`,
variables in the callee-saved `v8`–`v15` with their `d` views saved in
pairs and restored before `ret`; literals as their IEEE bit pattern through
an integer register and `fmov`; `+ - * /` and unary minus as
`fadd`/`fsub`/`fmul`/`fdiv`/`fneg` (nothing is contracted, as the C
backend's `FP_CONTRACT OFF` states); comparisons as `fcmp` with the codes
that read the flags as C does (`mi`, `ls`, `gt`, `ge`, `eq`, `ne`, so an
unordered pair is unequal and neither below nor above); widening `f64(x)`
and `f32_round_f64` through `fcvt`; `fN_round_iM` through `scvtf`/`ucvtf`;
`bits` through `fmov`; `iN_saturating_fM` through `fcvtzs`/`fcvtzu` (which
saturate at the register and send NaN to 0, the helper's semantics) with a
`cmp`/`csel` clamp to a narrower target's range; `iN_trunc_fM` with the C
backend's range check first (NaN or a value outside the target's open
interval traps) and the correctly rounded intrinsics that are one
instruction each (`sqrt abs floor ceil trunc round round_even min max
min_num max_num`, `fma` as `fmadd`). The checker now holds `d8`–`d15` to
the callee-saved obligation it held `x19`–`x30` to — readable on entry,
written only after a save, restored before every `ret`, with
`smstart`/`smstop` (which zero them) counting as writes — which found that
the shipped SME kernel had been clobbering the caller's `d8`–`d15`; it
saves them now. Executed (`TestE2ENativeFloats`): thirteen float
functions natively against the C backend and the portable realization,
including a float span reduction and a store loop, and an out-of-range
`trunc` trapping in both. Float bodies are trusted by the verifier (§5).
**Fourth increment — owned arrays in the frame.** A local `buf: [N]T`
occupies `N·sizeof(T)` bytes of the frame (whole 8-byte slots), zero-filled
by `stp`/`str` of a zero register as the C backend leaves no storage
uninitialized, or stored element by element from a literal `[e0, …]`.
`buf[i]` with a literal index inside the array addresses its slot through
`sp` directly; any other index goes through the array's frame address —
`add xB, sp, #off`, the constant guard `cmp wI, #N; b.hs trap`, then
`ldr/str … [xB, wI, uxtw #s]` — so an index at or past `N` traps exactly as
the C backend's guard does. `view(&buf)` and `span(&buf)` are admitted as
call arguments (the callee receives the `{frame address, N}` pair in two
consecutive argument registers; a `[]T` parameter takes either, a `[*]T`
one only `span`), and `len(buf)` is the constant `N`. The checker gained the
matching fact: `add xN, sp, #imm` (a new form of `add`) records that `xN`
holds an entry-relative frame address; memory through it is checked
against the declared frame like `[sp, #imm]` — a plain offset must lie
inside the frame, an indexed access needs a dominating constant index guard
(`cmp wI, #K` then `b.hs <exit>`) with all `K` elements inside the frame,
scaled by whole elements, and pre/post-indexing is refused. The fact dies
with a write to the register or a call — except in a callee-saved register
`x19`–`x28`, which the callee preserves, so a span bound over a frame
array (`span(&buf)`, parked in a callee-saved pair) stays addressable after
a `bl`; its element guard is the constant `cmp wI, #N` of this idiom, not a
compare against the length register — flows through the label fixpoint
with the span and index guards (the meet keeps it only where every
predecessor agrees on the address), and is exercised by
`TestCheckerFrameArrays` (an accepted body and eight refusals). A call's
result is now readable in `v0` as well as `x0` (the checker sees no callee
signature; the same latitude it always gave `x0`). Executed
(`TestE2ENativeArrays`): a byte histogram bucketed into four owned counters
by a computed index, a literal-initialized array passed to a leaf through
`view`, zero-filled storage filled through `span` and read back, signed
bytes with sign extension, float elements, and an index at the length
trapping in both realizations — the program's `main` is now itself lowered
natively. Bodies with owned arrays are trusted by the verifier (§5): it
models frame memory only through `sp`, not through a frame address in a
register.
**Fifth increment — spans in functions that call.** A span or view
parameter arrives in its argument pair, which a `bl` clobbers; the
lowering of a function that calls now parks each pair in two callee-saved
registers in the prologue (`mov x19, x0; mov w20, w1`, from the pool the
variables use, saved and restored with them) and walks the span from
there, and a span parameter passed on to a callee moves its parked pair
into consecutive argument registers. The checker follows the copies: `mov
xD, xB` over a span base makes `xD` a base of the same span, `mov wD, wL`
over a length register adds `wD` to that span's length registers (one set
shared by a base and its copies), guards accept any register in the set,
a write drops the register from it, and a call forgets every fact on
`x0`–`x17` (a span parked there does not survive the callee — which also
closes the latitude that had let a bound argument base be dereferenced
after a `bl`). `TestCheckerSpanAliases`: walking the parked pair after a
call is accepted; the original base after the call, an overwritten length
copy, and a guard against an unrelated register are refused; a length
guard through the copy holds. Executed (`TestE2ENativeSpanCalls`): a view
forwarded twice with `len` read after the calls, a store loop calling a
helper for every element, and two parked views with a leaf called before
and inside the loop — natively against the C backend and the portable
realization. Bodies that call remain trusted by the verifier (§5).
**Sixth increment — record locals.** A declared record type of scalar
fields (`Point: type = struct { x: i32, y: i32 }`) is placed by
`semir.RecordLayoutWithSpec` over the C backend's field representations
(`u8`…`u64`, `i8`…`i64`, `f32`, `f64`; `Bool` the 4-byte C enum; a declared
per-field alignment raising the natural one; packed layouts and non-scalar
fields left to the C backend) — the same numbers `codegen/records.go`
asserts against the C compiler, so a natively compiled body and a
C-compiled one agree on every offset. A local `p: Point = Point { x: e, y:
e }` occupies the layout's size in whole 8-byte frame slots with every
field value evaluated before the name is bound; `p: Point = q` and `p = q`
copy the record slot-wise (padding travels, as C's struct assignment copies
it); `p.f` loads the field at its own width and offset with the field
type's extension (`ldrb`/`ldrh`/`ldrsb`/`ldrsh`/`ldr`, a Bool field's
32-bit `ldr`), `p.f = e` stores it likewise — through `[sp, #imm]`, which
the checker bounds to the declared frame and requires naturally aligned. A
record local without an initializer is left to the C backend (which leaves
it uninitialized; no semantics are invented natively), and records as
parameters, results, or call arguments are not yet lowered (AAPCS64
composite passing is a later increment). Executed (`TestE2ENativeRecords`):
absolute-value updates through a `Point`, a five-field record of mixed
widths updated in a loop with a Bool field written from a comparison and
read as a condition, a copy diverging from its source, whole-record
assignment, and a float field — natively against the C backend and the
portable realization. Record bodies are trusted by the verifier (§5): its
Oak side has no record locals.
**Seventh increment — records across the call boundary.** AAPCS64's
composite rules, as the C compiler applies them on the host: a record of
up to 16 bytes travels as `ceil(size/8)` consecutive `x` registers, each
an 8-byte chunk of its memory image (so `Point {x: i32, y: i32}` is one
register, `Pair {lo, hi: u64}` two), and a larger record by reference to
a copy the caller owns; a result of up to 16 bytes comes back in `x0`
(and `x1`), a larger one is written into the area whose address the
caller passes in `x8`. The lowering stores a parameter's chunks into its
frame slots in the prologue (or copies the referenced record in, whole
words then a 4/2/1-byte tail, since the body may write its own copy),
loads a record argument's chunks from its local (or copies it into a
fresh temp and passes `add xN, sp, #off`), places a record result by
loading its chunks into `x0`/`x1` or copying into the `x8` area — `x8`
parked in a callee-saved register when the body calls — and receives a
call's record into a temp (chunks stored from `x0`/`x1`, or `add x8, sp,
#temp` before the `bl`). Record literals and record-returning calls are
admitted wherever a record value is needed (initializers, assignments,
arguments, results, conditional result arms). Homogeneous floating-point
aggregates (all fields one float type, at most four), which AAPCS64
passes in `v` registers, are left to the C backend. An owned array of
scalars `[N]T` travels under the same rules as the one-field composite
its C wrapper struct is (§9 "Arrays as values"). The checker learned
the same rules from a composites table the compiler builds from the
program's record declarations (`asm.Function.Composites`, never from the
unit text; hand-written units get it too): a record parameter binds `bind
x0 = p` or `bind x0, x1 = p` by its size, a larger one binds the address
as a read-only memory region of exactly the record's size (`[xN, #off]`
inside it, naturally aligned, no indexing or moving, dying with a write to
the register or a call, copied by `mov`), a two-chunk result must leave
`x1` written at `ret`, a larger result makes `x8` a writable region of the
size on entry, and a call's result may now occupy `x1` as well as `x0`
(`TestCheckerComposites`: five accepted shapes, nine refusals). Executed
(`TestE2ENativeRecordABI`): 8-, 16-, 4-, and 24-byte records in and out,
a by-reference chain of calls with scalars interleaved, a callee mutating
its copy without touching the caller's, and a record result chosen by a
condition — natively, through the C backend, and as the portable
realization; and (`TestE2ENativeRecordMixed`) natively lowered leaves
called from a C-compiled `main`, so the two compilers' composite passing
agrees on the host ABI. `OAK_NATIVE_DUMP=1` prints every lowered
function's assembly as the checker sees it. Record bodies remain trusted
by the verifier (§5).
**Eighth increment — nested records and array fields.** A record field
may itself be a declared record or an owned array of scalars, placed by
the same natural layout the C backend asserts (a nested record at its own
size and alignment, `[N]T` as `N·sizeof(T)` at the element's alignment; a
record containing itself is refused). An access chain resolves to a frame
place — a record (a local, a nested field, or a call's record result
landed in a temp), an array (a local or an array field), or a scalar field
— and each shape has one lowering: scalar fields load and store at their
offset and width, nested records copy by their exact size in the widest
naturally aligned units then a narrowing tail (never a neighbor's bytes;
`r.b = shift(r.b, d)` replaces a nested field in place), and array fields
go through the owned-array idiom (`add xB, sp, #off`, the constant guard,
`[xB, wI, uxtw #s]`; `len(h.counts)` is the constant, `view(&h.counts)` a
call argument). Record literals take record-valued and array-valued
fields (a record place, a typed literal, a call's result; an array literal
or an array place). A nested record at an offset that is not 8-aligned is
copied into an aligned temp before its chunks are loaded for a call or a
result. Arrays of records and records holding spans remain with the C
backend. Executed (`TestE2ENativeNestedRecords`): the corpus's
`Rect {a: Point, b: Point, tag}` sum, nested field stores and a nested
record passed on and copied out, a histogram record with a `[4]u32` field
walked by a loop index, and a field of a call's result — natively against
the C backend and the portable realization.
**Ninth increment — `subslice` and local spans.** `subslice(v, start, n)`
lowers to the C helper's exact check and derivation: `cmp wS, wL; b.hi
trap` (start > len traps), `sub wT, wL, wS`, `cmp wN, wT; b.hi trap`
(n > len − start traps), `add xD, xB, wS, uxtw #s`, `mov wD', wN` — the
derived pair {base + start·elem, n}, bounds typed `u32`. A local span or
view (`field: []u8 = subslice(v, start, n)`, `w: []u8 = v`) holds its pair
in two callee-saved registers, scoped like any local, so it survives calls
and is walked, stored through, forwarded, and re-sliced exactly like a
parameter; a `subslice` in argument position takes scratch registers. The
checker gained the derived-span idiom as three facts: `cmp wS, wL; b.hi
<trap>` proves wS ≤ wL for a span's length register, `sub wT, wL, wS` under
it makes wT = wL − wS, `cmp wN, wT; b.hi <trap>` proves wN ≤ wL − wS, and
`add xD, xB, wS, uxtw #s` over the span at xB (with s the element size's
log2) then creates the span fact at xD whose length registers are every
such wN — so every index below it stays below the original length. The
facts die with a write to any register involved, at labels, and at calls;
the original span, its writability, and every other rule are untouched
(`TestCheckerSubslice`: three accepted shapes, six refusals — a missing
start or count check, the wrong scale, a rewritten start, a store through
a derived view, a guard against an unrelated register). Lean lemmas for
the rules added since the frame-array idiom (frame arrays, record regions,
the derived span) are pending — Lean is not installed on the development
host — and are listed as proof debt in `docs/spec/STATUS.md`. Executed
(`TestE2ENativeSubslice`): a tokenizer-like walk splitting a byte view at
zero bytes into local views summed by a leaf, a span re-sliced twice and
written through, an empty subslice at the end, a local view copied from a
parameter, and a subslice past the end trapping in both realizations.
Array literals now store element by element (a long literal no longer
exhausts the scratch registers).

**A derived span's name (2026-12-02; `asm/rv64_check.go`, `deriveSpan`
and `retireRaw`).** The RV64 checker names a span by its length register,
and the name outlives the register's value: a derived span is named by
its count register. Two subslices that took their counts through one
register shared the name, so with `a = subslice(v, start, n)` and
`b = subslice(v, start, m)` both counted in `s2`, the guard `1 < m`
admitted a read of `a[1]`, whatever `n` was. Only a hand-written body is
known to reach it; the generator was not searched for one. When a count
register that named an earlier span and was written since is to name
another, the earlier span and every fact under the name (its normalized
copies, aliases, guards, scaled indices, remainders) are dropped first:
the read through `a` is refused and the read through `b` is admitted
(`asm.TestRV64CheckDerivedSpanNameIsNotReused`, which failed before the
change). RV64 units are checked and trusted, not proven, so this was an
unsound admission of the checker and no verdict.
**Tenth increment — tagged unions and `match`.** A monomorphic ADT
(`Shape: type = | Circle: i32 | Square: i32 | Empty`) is the synthetic
record `semir.TaggedUnionLayout` places: the `u32` tag at offset 0 (its
value the declaration index, or the declaration's `TagValues`) and one
field per payload-carrying variant, named after the variant, at the
payload union's offset — the numbers `codegen/records.go` asserts against
the C compiler — so an ADT is a record local, crosses calls under the
composite rules (`Shape` is 8 bytes, one chunk), and joins the composites
table. `.Circle(5)` / `Shape.Circle(5)` (the type from the written name,
the checker's resolution, or the expected type) stores the tag with a
32-bit `str` and the payload at its field (a scalar, a record place, a
call's result). A general `match` loads the tag once and compares it per
arm (`cmp wT, #tag; b.ne next`); a payload binding becomes a local of the
payload type (a scalar loaded at its width, a record copied into a fresh
local, as the C backend binds a copy), `_` or a bare binding ends the
chain, and a chain no arm closes falls to the trap block (the checker
proved exhaustiveness, so it never runs). Matches lower in statement
position (arm blocks, calls, asserts), value position (arms moved into one
register), result position (scalar and record results, each arm placed
directly), and as record values (arms copied into one temp); a scalar
scrutinee takes literal patterns. Generic ADTs, string or span payloads,
array payload bindings, and nested payload patterns stay with the C
backend. Executed (`TestE2ENativeADTs`): the corpus `Shape`/`area2`
program, a record payload bound and read in an arm, an ADT built by a
nested conditional and returned then matched by the caller with the call
as the scrutinee, a statement-position match updating a local, a literal
match over `u32`, and reassignment of an ADT local — natively against the
C backend and the portable realization. ADT bodies are trusted by the
verifier (§5).
**Eleventh increment — arrays of records.** `pool: [N]Rec` as a local
(zero-filled, or from a literal of record values) and as a record field,
with C's stride (`sizeof(Rec)`, the layout the C backend asserts). A
literal index is a static place; a computed `pool[i]` is a record place
addressed through a register, produced by the element idiom the checker
now admits: the array's frame address, the constant guard `cmp wI, #N;
b.hs trap`, then `add xE, xB, wI, uxtw #s` for a power-of-two stride up to
16 bytes (the extended-register form's limit) or `movz wK, #stride; umaddl
xE, wI, wK, xB` otherwise. The checker records `xE` as a writable region of
exactly one element — `add xE, xB, wI, uxtw #s` or `umaddl` over a frame
address with the index guarded below a constant `K` and `base + K·stride`
inside the declared frame (`movz`/`mov wK, #c` records the stride as a
constant fact, dying with a write, at labels, and at calls) — and narrows
it through `add xD, xE, #imm` to a field's tail; memory through a region
now also takes the indexed form `[xR, wJ, uxtw #t]` under a constant guard
whose `K'·2^t` fits the region (an array field inside the element). Every
place-taking path — field loads and stores, exact-size copies, chunk loads
for calls (a register-addressed element is copied into an aligned frame
temp first, so its last chunk never reads past the element), results,
match scrutinees, payload bindings — takes the base register into
account. Computed indexing into an array of records that itself lies
inside a computed element stays with the C backend
(`TestCheckerElementRegions`: three accepted shapes, six refusals).
Executed (`TestE2ENativeRecordArrays`): a link pool of 8-byte nodes walked
by index, a 12-byte record array updated in place through `umaddl` with an
element copied out and passed on, and a record array field inside a record
read and written by computed index — natively against the C backend and
the portable realization.
**Twelfth increment — spans and views of records.** `pool: []Node` and
`[*]Node` as parameters and locals, `view(&arr)`/`span(&arr)` over arrays
of records, and `subslice` over them (for power-of-two strides up to 16
bytes, the derived-span idiom's scale). An element `pool[i]` is a
register-addressed record place produced by the span element idiom: the
index guarded against the length register (`cmp wI, wL; b.hs trap`), then
`add xE, xB, wI, uxtw #s` or `movz wK, #stride; umaddl xE, wI, wK, xB` by
the record's stride; field reads, field stores, whole-element replacement,
and copies out follow, and a view's elements refuse stores. The checker
sizes a span of records from the composites table (the compiler adds
every span parameter's element record) and derives the element region
from a span base: `add`/`umaddl` over a span fact whose element size
equals the stride, with the index guarded below the span's length
register or below a constant the span's proven minimum length covers,
makes `xE` a one-element region writable iff the span is a `[*]T`
(`TestCheckerRecordSpans`: three accepted shapes, five refusals — a store
through a view, no guard, the wrong stride, a guard against an unrelated
register, a field past the element). The verifier never models a record
element as a scalar: spans of records leave a body trusted. Executed
(`TestE2ENativeRecordSpans`): a link pool passed as a view and walked by
index, a span of 12-byte records renumbered in place with an element
replaced whole and one copied out, and a subslice of a record view walked
by a leaf — natively against the C backend and the portable realization.
**Thirteenth increment — the verifier reaches aggregates.** On the
assembly side, frame slots tile: a store records its term at its width and
splits any older slot it partly covers into the untouched aligned pieces,
and a load reads back one slot, a sub-range of it (the low bytes of a
64-bit slot for a 32-bit reload, little-endian), or the exact concatenation
of adjacent pieces, zero- or sign-extending as its mnemonic says — so byte
and halfword element accesses over word-zeroed storage and word copies over
field stores resolve where they used to fail on a width mismatch (the
narrow-reload case in `TestVerifyFrameMemory` is now proven for the low
half and refuted for the high half). `add xN, sp, #imm` yields a frame
address term (`sp#A`), constant element and field offsets fold onto it, and
a load or store whose base resolves to a frame address reads or writes that
slot; a data-dependent index leaves the body trusted. A span base plus a
constant byte offset (a `subslice` with a constant start) is the element at
the shifted index. On the Oak side, locals may be aggregates — records and
tagged unions as field trees of leaf terms (the ADT's `u32` tag and one
payload per carrying variant), owned arrays as element lists — built from
typed literals, variants, array literals, copies, value-less arrays
(zero-filled, as both backends fill them), field and constant-index element
stores, and read through access chains; conditional arms merge aggregates
leaf-wise; a `match` over a tagged union whose tag is decided on the path
runs exactly its arm and binds the payload; a value-position `match` over a
scalar that does not fold becomes a chain of selects on equality ending in
its wildcard arm; unary minus wraps at the width. Aggregates across a
data-dependent loop, data-dependent indices, and matches over undecided
tags stay outside the subset (trusted), as do record and union parameters
and results, which the executor does not yet bind (their chunk terms and
leaf terms are the next increment's work). The declarations reach the
verifier through the function (`asm.Function.Records`/`ADTs`, set by the
compiler for native bodies and hand-written units alike). Proven now among
the executed suites: `manhattan` (a record local with conditional field
updates and unary minus), `copy_point` and `swap_in` (copies and
whole-record assignment), `name_len` (a literal match over a parameter),
beside the loop kernels proven before.
**Fourteenth increment — records and unions at the verifier's boundary.**
The composites table now carries the placed layout (`asm.Composite.Fields`:
scalar, nested, and array members with offsets; `Variants` with tag
values), filled by the native backend from the same layouts the C backend
asserts and passed to every function (nested types included). The executor
binds a record or union parameter's scalar leaves as parameters named by
access path (`p.x`, `r.a.y`, `h.buf[2]`, `s.tag`, `s.Circle`): a
chunk-passed argument's registers hold the chunks assembled from those
leaves at their byte offsets (a union payload selected by its tag — the
other variants' bytes are zero, which is also what constructed values now
hold, since `.Variant(…)` zero-fills its temp before storing tag and
payload), and a by-reference argument's loads assemble the leaves inside
the accessed bytes (padding zero; a load cutting through a leaf is outside
the subset). A one-chunk record or union result comes back in `x0` and is
compared over its fields (padding masked) against the Oak result aggregate
packed the same way; the Oak side binds those parameters as aggregates of
the same leaf terms, lowers aggregate results through blocks, Bool
conditionals (merged leaf-wise), and matches, and decides matches in value
and statement position as chains of selects on the tag or literal equality
(each arm on a copy of the locals, the wildcard — or, exhaustively, the
last arm — standing for the rest). A Bool parameter is the C enum, an int
holding 0 or 1 with every bit of the low word defined. For every AArch64
word-sized integer argument, Boolean, and register-passed span length, bits
63:32 of the incoming X register are independent of the Oak value. A W write
clears them. A W comparison leaves them intact. A register-only loop may
couple just the low word when the entire function, including its return,
observes only that word. Bool fields at the boundary, two-chunk and `x8`-area
results, and aggregates across data-dependent loops stay trusted. Proven now: `shift`,
`wide_sum` (a 24-byte record by reference), `pick` (a one-chunk result
chosen by a Bool), `small_total`, `sum_cell` (a 12-byte record in two
chunks), `classify` (a union built by nested conditionals and returned),
`tally` (a statement-position match over a union parameter); `area2` and
`score` agree on every witness (their products exceed the BDD budget).
Witness runs assign leaves like scalars.
**Fifteenth increment — generic instantiations.** A survey of the
examples under `--native` showed the dominant reason bodies stayed with the
C backend was generic instantiations (`Option[u32]`, `Result[u32, …]` — some
two hundred functions), so the compiler now specializes every instantiation
the type checker recorded (`ADTInstantiations`) into a monomorphic
declaration under its mangled name (`Option_u32`, `Result_u32_Bool`), the
template's variants with the type parameters substituted by the one
substitution authority (`typechecker.SubstituteTypeAST`), record templates
included (`Ring[u8, 4]`), and hands them to the native backend and the
verifier beside the declared types. A type application in a signature or a
local's type resolves to that name (`asm.TypeApplicationName`, the
typechecker's mangling: the base name and the argument atoms joined by
underscores), `.Some(v)` resolves through the checker's variant resolution,
and everything else — construction, matches, parameters, results, spans of
them — follows the tagged-union and record paths unchanged; the composites
table is keyed both by mangled name and by each signature type's own
spelling, which is what the checker and verifier look up. The verifier's
boundary model now takes Bool fields as 1-bit leaves whose zero-extension
is the field's whole word (the C enum holds 0 or 1), so `Result[u32, Bool]`
crosses. Element indices of type `u64` are admitted: the high word is
checked (`lsr x9, xI, #32; cbnz x9, trap` — an index of 2^32 or more is
past every span and array) and the low word walks the checker's 32-bit
index idiom. Hand-written `.oakasm` units see declared types only (they are
checked before type checking records instantiations). Executed
(`TestE2ENativeGenerics`): `Option[u32]` returned from a search over a byte
view and unwrapped, `Result[u32, Bool]` from a checked add and matched, a
wide index, and a wide index past 2^32 trapping in both realizations;
`unwrap_or`, `checked_add`, `value_of`, and `at_wide` proven.
**Sixteenth increment — constant globals, and the prover through the
backend.** The prover written in Oak (`prove/solver`, 125-verification.md
§7) is the first whole program held to this chapter's discipline: built
with `--native` (`OAK_SOLVER_NATIVE=1` for the binary `oak prove --solver
self` runs), every function the backend reaches is checked, verified
against its Oak body, and encoded by the Oak assembler, and the C build of
the same source is the oracle — the two binaries print identical rows over
the whole law corpus. The survey that started it: of the prover's 913
functions 595 stayed with the C backend, 409 of them because a constant
global (`T_PIPE: u32 = 17`) was not in the subset, and the build failed on
four functions the seam checker refused — real backend bugs the checker
found, exactly as §9 promised: a call spilled every live scratch register,
including ones allocated for an enclosing expression's result and not yet
written (`f(b) || (b >= 97 && …)`: a read of an uninitialized register;
and since 2026-09-23 the written set is a path's: it is recorded at every
branch and, at a label, is what every arriving path wrote — a
conditional's result register written in one arm was still counted
written in the other, whose call spilled it unwritten, the prover's
`operand` and four more bodies; a freshly allocated register holds
nothing; and an instruction built apart from the emitter records its
write like one built there; and an instruction retargeted onto a
variable's home — `mov w9, wzr` rewritten to `mov w16, wzr` for `depth:
u32 = 0`, the store folded into the value's last instruction — records
its write on the home, where the rewrite left the home unwritten in the
set and a later call's spill of it inconsistent, the prover's
`pattern_text`),
and a function whose one arm placed its result in `x0` — the base of a span
parameter — before its other arm walked the span (the checker's span facts
flow in text order, so the write ended the span). Now: a typed scalar
top-level binding under the C backend's constant rule (90-backend.md §8a:
a constant initializer, never assigned, index-assigned, borrowed, or
addressed, outside any placed section, not a `c.const`) is folded by the
compiler through the interpreter in declaration order — the semantics the
C backend's own file-scope fold uses, so both realizations agree on every
value — and handed to the backend and the verifier alike
(`asm.Function.Constants`): the backend materializes the identifier as an
immediate at its declared type, the verifier reads it as that constant
(sign-extended to the context when the type is signed), so `scale: (x: u32)
-> u32 = x * STEP + LIMIT` is proven in linear normal form and `narrow: (b:
u8) -> u8 = b + SMALL` at its 8-bit contract; a written global stays a
mutable static and its readers stay with the C backend. A call spills
exactly the live scratch registers an instruction has written; a span
parameter is parked in callee-saved registers when the function returns a
value as well as when it calls; a unit function may end in a conditional or
match in statement position; and the zero fill of an owned array uses two
`str` where the offset leaves `stp`'s scaled 7-bit field (the encoder had
refused `off: 512 is outside -512..504` rather than truncate — the object
level catching what the checker's model does not). Both lanes take the
changes. After it, of the 954 functions of the prover and the library it
imports, 712 lower natively — 123 proven equal to their Oak bodies, 589
trusted with the reason (339 call, 195 have no integer result, 22 return a
record beyond one chunk) — and 242 stay with the C backend, for reasons the
next increments name: arguments beyond the eight registers (144 functions,
callers and callees), frames beyond 4080 bytes and expressions deeper than
the scratch registers (100 together), `c.Ptr` parameters and locals (44),
signed element indices (34), and record locals without an initializer
(34). Executed (`TestE2ENativeConstants`): the constants, a mutable
global's writer and readers left to C, and the three shapes the checker had
refused — natively against the C backend and the portable realization; and
the prover itself (`TestOakShellAgreesNative`), built natively, agrees
with the Go ladder on every law file exactly as its C build does. Measured,
as the performance note requires of anything that lands: the natively
built prover is slower than the C build — `lattice.oak` 9.2 s against
2.7 s, `mono.oak` 19.5 s against 9.0 s, `protocols.oak` 24.0 s against
3.3 s, the small files within a factor of two — which is the backend as it
stands (every value through a frame slot or a callee-saved home, every
element access guarded, no register allocation across expressions) beside
the C compiler at `-O1`. That gap is the work the types and the proofs are
for: the checker's dominating guards and the verifier's loop invariants
(`i ≤ len(v)`) already state when an access needs no guard, and a proof of
equality against the Oak body is what licenses removing one.
**Seventeenth increment — the accessor chains inlined, and reads under
one memory.** The natively built prover was profiled (`sample` on the
lattice file): half of its time was in one-line accessors — `state`,
`term_at`, `tword`, `tkind` — that the C compiler inlines and the native
backend called, each call paying a prologue, a whole-record copy of its
by-reference parameter, and a guard. The source-level inliner
(90-backend.md §9) had not reached them: its candidates and callers were
block-bodied functions, and the accessors are expression-bodied and call
one another. It now takes an expression body as the one-statement block it
denotes and runs in rounds, so the chains flatten; the remaining calls are
the positions the pass refuses on purpose (loop conditions, short-circuit
operands, value-position arms). Measured on the binaries themselves — not
through `oak prove`, whose wall time includes the law file's own checking
and, on a first run, the prover's build — the native prover on
`lattice.oak` went from 8.1 s to 3.4 s, `protocols.oak` from 0.82 s to
0.29 s, `effects.oak` 2.45 s to 2.06 s, `floats.oak` 7.3 s to 6.7 s, the
exhaustive files (`mono.oak` 15.3 s to 14.7 s, `extents.oak` 10.9 s to
10.4 s) within noise; the C build is unchanged throughout (it inlined them
already). Proven functions rose from 123 to 190 (the spliced bodies are
self-contained), fallbacks fell from 242 to 220. The inlined bodies also
found three holes in the verification stack, each now closed: **(1)** the
bit-level decision abstracted every span read at a distinct index as an
independent value — sound for a proof, but a differing bit under
independent values is no counterexample, and two inlined bodies were
rejected as mismatches whose reported values were equal; a read now
carries functional consistency (Ackermann's reduction, built only once a
bit differs: reads of one span at equal indices hold equal values, a read
at an index equal to a constant holds that element parameter), and the
Oak side splits a read over a conditional in its index (`v[x + (c ? a :
b)]` is `c ? v[x + a] : v[x + b]`, the machine's own branches), so both
bodies are proven; **(2)** the loop verifier's concrete witnesses compared
values on inputs where the body traps (a read past a length the input set
to zero) — the asm side's trap path and the Oak side's out-of-range read
now both mark the input as decided by neither; **(3)** a local view of an
owned array indexed directly (`whole: []u32 = view(&buf); whole[2]`,
which inlining a helper produced) addressed the frame through the parked
pair, whose base register carries a frame-address fact the checker
forgets at the first call — the element now goes through the array's own
idiom. The prover binary cache (`oaksolver.go`) is keyed on the compiler
executable as well as the sources, since a compiler change yields a
different binary from the same files (a stale one was measured once).
**Eighteenth increment — by-reference record parameters read in place.**
The next profile put the BDD engine's own functions at the top — `apply`,
`cache_get`, `mk` — every one taking the 60-byte `Layout` by reference and
copying it into its frame at entry (eight loads and eight stores) for the
one or two fields it reads, and every call passing it on copying it again
into a fresh temp. A by-reference parameter the body never assigns,
never writes a path under, never borrows or addresses, and that carries
no array field, is now read where it lies: its address parks in a
callee-saved register in the prologue (`mov x19, x0`; the checker's
read-only region follows the `mov`), its fields load through
`[x19, #off]`, and a callee taking the same type by reference receives
the address itself (a callee that writes its parameter copies it at entry
as before, so the memory nothing writes stays the caller's for the whole
call; the referenced storage is always a caller's temp or local, never an
array element, since a register-addressed element is copied into a temp
before its address is taken). Measured on the binaries: `lattice.oak`
3.06 s to 2.77 s, `extents.oak` 10.6 s to 9.2 s, `floats.oak` 6.4 s to
5.8 s, `mono.oak` 14.8 s to 13.5 s, `effects.oak` 2.5 s to 2.1 s; the
frames shrink, and twelve more functions fit the limits (fallbacks 220
to 208, 746 of 954 lowered). Executed (`TestE2ENativeRecordInPlace`): a
leaf over the parameter's fields (proven), a caller passing it on twice,
a writer working on its own copy while the caller's record is unchanged,
and a field read after a call that passed the record on — natively
against the C backend and the portable realization. The native prover
now runs at 1.6–1.9 times the C build (`lattice.oak` 2.8 s against
1.5 s, `mono.oak` 13.5 s against 8.3 s, `extents.oak` 9.2 s against
5.4 s); what remains is the operand-stack lowering itself — a variable
moved into a scratch register before every operation and back after,
constants materialized instead of used as immediates, every element
access guarded — which the next increments take in that order.
**Nineteenth increment — operands where they lie.** The operand-stack
lowering moved every variable into a scratch register before an
operation and the result back after (`mov w9, w19; mov w10, w20; add w9,
w9, w10; mov w19, w9` for `a = a + b`), and materialized every constant
with `movz` before using it. Three rules take that out, each within the
same checker and verifier obligations: a binary operation or comparison
reads a variable that lives in a callee-saved register directly (`add
w9, w19, w20`), the result landing in the left operand's scratch when it
has one and a fresh one when the left is a variable, so the scratch
pressure never exceeds the moving form's; a constant right operand —
a literal, a widening of one, or a folded constant global — is the
instruction's immediate where its field admits it (a 12-bit unsigned,
optionally shifted left by 12 on AArch64, for `add`/`sub`/`cmp`; a bitmask
immediate, asked of the encoder's own
`LogicalImmediate`, for `and`/`orr`/`eor`; a constant left operand of a
commutative operation moves right); and a value assigned or declared into
a register variable is written there by the instruction that produced it
(`add w19, w19, #1`), the trailing move dropped, when that instruction is
the last one emitted and reads only its sources (`movk` and the
exclusives stay). Measured on the binaries: `lattice.oak` 2.86 s to
2.49 s, `mono.oak` 13.0 s to 12.0 s, `effects.oak` 1.98 s to 1.74 s,
`floats.oak` 5.5 s to 5.2 s, `extents.oak` 8.7 s to 8.4 s — the native
prover at 1.5–1.7 times the C build; the remaining gap is the guard on
every element access and the frame traffic of functions past ten
variables, the next increments.
**Twentieth increment — leaves live in the argument registers.** The
dumps of the hot leaves (`cache_get`, `mk`) showed their prologues and
epilogues outweighing their bodies: every scalar parameter moved into a
callee-saved register at entry, up to five register pairs saved and
restored around a five-line body, and locals past the tenth in frame
slots. A function that makes no call now keeps each scalar parameter in
the argument register it arrived in, places its locals in the argument
registers no parameter occupies (x2–x7; x0 and x1 stay the result's, written
at the end) before taking a callee-saved one, moves nothing in the
prologue, and lists those registers as clobbers — the checker's obligation
for a written argument register, the result register excepted when the
result is an integer. Spans and by-reference records keep their parking.
Alongside: a constant-count shift reads its operand in place, a bounds
guard whose index is a register variable compares that register and
indexes by it (one move less per element access), and the short-circuit
operators retarget the operand's producing instruction into the result
instead of moving it. `cache_get` went from sixteen prologue and epilogue
instructions to six. Measured on the binaries, interleaved runs:
`lattice.oak` 2.45 s to 2.3 s, `mono.oak` 13.0 s to 12.0 s, the rest
within the noise of a busy machine. Executed (`TestE2ENativeLeaves`):
parameters assigned in place, a loop counter in an argument register, an
arm staging the result while another reads a parameter, a float result
beside integer homes, and a leaf with more locals than free argument
registers — natively against the C backend and the portable realization,
the scalar leaves proven.
**Twenty-first increment — the limit of one home per variable.** With
the registers of ended scopes returning to their pools (the recycling
above), 194 functions prove, the rows are unchanged, and the prover's
time is unchanged within noise — because the function every profile puts
first, `apply`, gains nothing from it: its six parameters, its two
accumulators, and the three locals its loop body declares at the top all
live across the body's calls, so after the ten callee-saved registers the
rest go to frame slots, and the loop reads and writes the frame 296 times
per iteration's worth of code. That is the boundary of a lowering that
gives every variable one home for the whole function. What the C compiler
does here is liveness: a variable not live across a call may sit in a
caller-saved register (x9–x15 beside the temporaries, the free argument
registers) and only what is live across a `bl` needs a callee-saved
register or a slot around that call. The next increment is that
allocator — per-variable live ranges over the statement tree, homes
chosen by whether a range crosses a call, the seam checker unchanged
(every register it admits today) and the verifier unchanged (registers by
value) — measured on `apply` first.
**Twenty-second increment — caller-saved homes around calls, and the
store forwarded.** The first step of that allocator, without liveness:
once the ten callee-saved registers are taken, a variable of a function
that calls lives in a caller-saved home — x16, x17, then the argument
registers no parameter occupies (x2–x7) — saved to its spill slot before
each call's argument registers are written and restored after the `bl`,
so a variable costs one store and one load per call instead of one memory
access per read or write. Alongside, a read that directly follows the
store of a slot variable (`t: u32 = f(x); t != NONE`) takes the value
from the register that stored it, since nothing has written that
register since; the register is then a defined value for the call spill,
which a first version had missed and the checker caught as a read after
`bl`. `apply`'s loop went from 316 frame accesses to 234. Measured on the
binaries, interleaved: `mono.oak` 11.8 s to 11.4 s, `floats.oak` 5.0 s to
4.7 s, `extents.oak` 8.0 s to 7.5 s, `effects.oak` 1.66 s to 1.59 s;
196 functions proven. Executed (`TestE2ENativeCallerHomes`): a body with
more variables than callee-saved registers, all read after calls, one
call's argument holding a call. What remains in `apply` is the variables
that outnumber even the caller-saved homes, and the spills of homes dead
at the call — both the liveness step: live ranges over the statement
tree, a home spilled at a call only when its variable is read after it.
**Twenty-third increment — liveness for the homes.** A pre-pass
(`nativegen/homes.go`) numbers the body in the order the lowering emits it
and records, per variable, its declaration and its last read, and per
`while` loop the positions its body spans. A read counts at its own
position — a call's argument is copied to a scratch register before the
call — except an operand the lowering reads in place: a variable named
directly under a binary operation, a comparison, or an element index is
read by the instruction that runs after the operation's other operands,
calls included, so it counts at that expression's end; a call counts after
its arguments; an index assignment's value counts before its index, as
`elementStore` evaluates them. A variable declared outside a loop and read
anywhere inside it is live across every call in the loop. From that: a
call saves a caller-saved home only when its variable is read afterward,
and a declaration whose variable never crosses a call takes a caller-saved
home before a callee-saved register (the crossing ones keep the
callee-saved ones, which cost nothing at a call). Two versions of the
numbering were wrong on the way and the seam checker refused both as a
read after `bl` — a read numbered at the same position as the call it
followed, and an index assignment numbered target-first while the
lowering evaluates the value first — which is the checker doing what the
chapter promised for the compiler's own output. This pass complements
the last-use release within a statement list (`liveness.go`); the two
are conservative in the same direction. `apply`'s loop: 234 frame
accesses to 226; 196 functions proven, rows unchanged; the timed runs
fell within the noise of a machine shared with other sessions' test
suites, so the structural count is the measurement here. Executed (`TestE2ENativeCallLiveness`): an in-place operand after
a call, an argument read before its call, a loop-carried variable, an
index assignment whose value calls, and a variable dead before the calls
that follow — natively against the C backend and the portable
realization.
**Twenty-fourth increment — the scratch registers the expressions never
reach.** The generator reserved x9–x15 for expression temporaries whatever
the body needed, and the four caller-saved homes left `apply` with most
of its variables in slots. A body is now lowered twice when its first
pass had to give a scalar variable a caller-saved home or a slot: the
first pass measures the most integer temporaries any expression held at
once (an overflow into x16, x17 or a callee-saved register counts as all
of them), and the second withholds the scratch registers above that peak
from the temporary pool, from x15 down, and hands them to the variables
as caller-saved homes — saved around calls like the others, already among
the clobbers. A second pass the lowering refuses (a variable in a
register needs no temporary a slot did, so it should not) keeps the
first's code. `apply`'s loop went from 226 frame accesses to 132.
Measured with the machine still shared with other sessions' suites (a
load average near twenty, so the ratios of interleaved runs are the
measurement, not the seconds): against the previous build `mono.oak` ran
10 percent faster, `extents.oak` 7, `effects.oak` 9, `lattice.oak` and
`floats.oak` within noise; and against the C build in the same runs the
native prover stands at 1.25–1.4 times its time (`mono.oak` 12.6 s to
14.0 s against 9.7 s to 10.7 s, `extents.oak` 8.4 s against 6.3 s,
`effects.oak` 1.85 s against 1.5 s), down from 2–5 times when this track
began.
**Twenty-fifth increment — the braces that kept the helpers calls.**
With the BDD engine's own functions at the top of every profile, the
question was why `cache_get` — five lines, a leaf — was still a call
while the C compiler inlines it. The inliner refuses a helper whose tail
holds a block where the C form would need a block in an expression, and
the tail `(…) ? { mem[e + u32(2)] } | { NONE }` is such a tail by its
braces alone: each arm is a block holding one expression. The pass now
reads an arm of that shape as the expression it holds (`c ? a | b`), so
`cache_get`, `cache_put`, `push_frame`, `deliver`, `mask64`,
`witness_count`, and the one-line conditionals throughout the prover
inline. `apply`'s loop keeps two calls (`mk`, `terminal_case`, both past
the twelve-line rule) where it had six, and its frame accesses fall from
132 to 112. Measured over three interleaved rounds on a shared machine
(load average near thirteen, so the ratios are the measurement): against
the previous build `mono.oak` 13.6 s to 11.1–13.1 s, `extents.oak` 8.5 s
to 7.1–7.9 s, `floats.oak` 4.9 s to 4.5 s, `lattice.oak` 3.1 s to 2.9 s,
`effects.oak` within noise; against the C build in the same runs the
native prover stands at 1.1–1.35 times its time (`mono.oak` 11.1–13.1 s
against 8.3–10 s, `extents.oak` 7.1–7.9 s against 6.2–7.1 s, `floats.oak`
4.2–4.9 s against 3.7–4.6 s). The rows are identical throughout.
**Twenty-sixth increment — arguments beyond the registers.** Of the
prover's 206 remaining fallbacks, 139 were one reason in four spellings:
a ninth integer argument, on the caller's or the callee's side. AAPCS64
puts it in the caller's outgoing area at the bottom of the caller's
frame — the callee's sp at entry — and one shared rule now lays that area
out (`asm/abi.go`, `LayoutArguments`): registers while an argument fits,
then every integer-class argument after the first that does not on the
stack, at increasing offsets; under the standard convention each rounded
to an 8-byte slot, under Apple's arm64 convention a fundamental type at
its natural size and alignment (composites stay 8-aligned) — the
convention the target's C compiler follows, since a native caller reaches
C-compiled callees and C-compiled callers reach native ones across the
same area. The callee's prologue loads each stack parameter above its
frame (a scalar at its width, then normalized; a span's base and length
into the callee-saved pair it would have been parked in; a by-reference
record's address into its parked register or a copy; a small record's
chunks into its slots) and binds it as `bind [sp, #off] = p`; the caller
reserves the largest area its calls need below its saved registers
(`outgoingArea`, from the callees' signatures under the same rule),
stores each stack argument at its offset at the value's own width, and
fills the registers as before. The seam checker recomputes the layout
from the signature under the function's declared convention and admits a
load from the incoming area only where a parameter lies — a stack span's
base word makes the destination a span base and its length word joins the
span's length registers, a by-reference record's word a read-only region
— refusing a store there, a read past the area, or a word no parameter
covers; the verifier leaves a body with stack parameters trusted (the
incoming area is not in its model yet). Alongside, a call no longer holds
every argument in a scratch register until the moves: a constant is
materialized into its place at the move, a variable whose home is no
argument register can be read there at the move if later arguments
preserve its value, and a computed stack argument
can go straight to its ABI slot once later arguments no longer need the
outgoing area. Before a nested call that uses stack arguments, the caller
saves the value in its own frame and copies it to its ABI slot after
argument evaluation. Early release of the scratch registers took `main`'s calls with nine
arguments out of "an expression deeper than the scratch registers", and
which the checker corrected once on the way (a variable so deferred is
read after every call among the later arguments, so the liveness
numbering counts it past the call). Fallbacks fell from 206 to 90, 864
of 954 functions now lowered, 197 proven; the prover's rows are identical,
and its compiled witness — a native `witness_all` reaching the C-compiled
`witness_run` with ten arguments across the packed area — exercises the
mixed convention on every law file. Executed
(`TestE2ENativeStackArgs`): nine and twelve scalars of mixed widths, a
view whose pair lands on the stack and is walked in a loop, a small
record's chunk and a large record's reference on the stack, and a native
caller reaching a C-compiled callee with two stack arguments — natively
against the C backend and the portable realization.
**Twenty-seventh increment — value-less record locals.** A record local
declared without an initializer (`out: Bits`, then filled field by field
— the shape of every bit-vector helper in the BDD engine's blaster) was
left to the C backend so that no semantics would be invented natively.
None need be: 90-backend.md §6 has the C emitter initialize such storage
with `{0}` and the interpreter give it its zero value, so the native
lowering zero-fills the local's slots whole, as it does an owned array's.
Seventeen functions follow (fallbacks 90 to 75, 879 of 954 lowered);
`TestE2ENativeZeroRecord` reads a field of each width before any write
and after. **What the 75 that remain are.** Twenty-nine take or hold a
`c.Ptr` and three call foreign code: the prover's I/O shell — `read_file`
over `c_open`/`c_read`, the buffers `c.own`ed and `c.disown`ed inside
`unsafe`, the environment and spawn helpers of the witness — whose native
lowering would be a foreign-call and custody subset (extern symbols the
checker admits as call targets, `Buffer[T]` as a span with a custody
state, `c.cstr` and `c.span_of` as the address arithmetic they are) and
whose verification value is nil, since bodies that call foreign code are
trusted by construction. Fourteen exhaust the callee-saved registers with
spans (five or more span parameters and locals, each a parked pair, in
the exploration and LRAT functions): the checker's span facts live on
registers and die at a call, so a span cannot spill around calls the way
a variable does without a checker rule for reloading a fact from a known
slot. Sixteen are the deepest expressions (the `*_layout` functions'
record literals, `px_lex`): more temporaries live at once than x9–x15
and the overflow registers hold. The compute paths — the decider, the
lowering, the exploration, the projections — are native; what stays in C
is the shell around them.
**Twenty-eighth increment — memory effects through spans.** The largest
reason a lowered body stayed trusted was no longer a construct but a
shape: a function with no result — 246 of the prover's 879, the setters,
the emitters into the word arena, the arena pushes — was refused before
execution ("no integer result"), and a function that stored through a
span on the way to its result stopped at the store ("instruction str").
A store through a span parameter is now an effect the verdict compares,
as it compares a result and a package cell (asm/effects.go). Both sides
keep a write log per span parameter: the asm executor appends an entry
for every `str`/`strb`/`strh` whose base is a span's (`[xB, wI, uxtw #s]`,
an element offset, or the element address the atomics build) — the
32-bit index term and the stored register's value at the element width —
and a fork's two logs rejoin as a shared prefix plus each side's own
stores under the branch condition and its negation; the Oak lowering
appends `v[e] = x` under its path condition, the same statement-level
conditional and match arms the cells already lower under. A read on
either side consults its log newest-first before the entry memory — the
newest store at an equal index under a holding guard, else the entry
select or element parameter — so a read after a write sees the write
whether the machine forwards the value from the register or reloads it.
The final memories are compared at a fresh symbolic index per span
(`v[?]`, 32 bits, declared as a fresh unknown): the asm memory and the
Oak memory at that index are two terms at the element width, decided
exactly as a result is — witnesses, the linear form, the diagrams under
the reads' functional consistency — and equal at every index is equal
memories. The bounds stay the checker's: a store the verifier sees is
already under a dominating length guard, so its only question is which
element takes which value. Outside the subset, with the reason: a store
inside a data-dependent loop body (the loop summary has no memory), into
a by-reference record argument, of a register pair or a vector register,
and either side's memory written around a data-dependent loop. On the
prover: 58 unit functions are now proven in the span memory they write
(`set_lst`, `le_fail`, `cache_put`, `bind_scalar`, `ab_push`, the
`ap_*` emitters that write inline) and 11 more in their result and their
memory; proven functions 197 to 265 of 879, no disagreement, the rows
identical. The remaining unit functions are trusted for two reasons: 106
call a unit callee with a span in its signature (`ap_lits`, `write_lit`,
`sb_str`: the call summary threads a callee's cells since #384 but not
yet its span writes, and a span parameter keeps the call opaque) and 48
store inside a data-dependent loop. Pinned: `asm/effects_test.go` (a unit writer
proven, the wrong value and the wrong element refuted, a conditional
store proven and its unconditional lowering refuted, a result with a
forwarded write, a swap proven and its reordered lowering refuted at
`i == j`, a store the body does not make refuted) and
`compiler/e2e_native_span_effects_test.go` (the same shapes through the
backend, `fill`'s loop store trusted with the reason, the C backend the
oracle for the values).
**Twenty-ninth increment — a callee's effects through the call summary,
and shifts below the width.** Three things kept the arena emitters
(`ap_close` calling `ap_lits` calling `ab_push`) trusted after the
twenty-eighth. First, the call summary took only scalar arguments. It now
takes a span argument that is one of the caller's span parameters passed
whole — the `{base, len}` pair holding `&v` and `len(v)` — as an alias:
the callee's parameter is spelled in the caller's name wherever the
lowering names a span (its elements, its length, its write log,
`oakLowering.spanAlias`), so the callee's reads see the caller's stores so
far and its stores land in the caller's log; a by-reference record
argument (beyond 16 bytes) that is one of the caller's record parameters
binds the callee's parameter to the caller's leaves by name; the argument
registers follow the shared layout (a span two, a record one, a scalar
one). The Oak side inlines the same calls with the same alias
(`enterCall`), so both sides' logs agree in their spelling. Second, a
unit callee's loop whose count is a constant argument (`ap_lits(le, ew,
lo, hi, u32(1))`) unrolls inside the summary, since the summary lowers the
callee's body under the argument substitution. A callee's loop events
belong to their call site, one call instruction (2026-09-23): a second
path through the same instruction merges its events with the first's,
and two calls on one source line — `c ? f(…) | g(…)`, `f(…) || g(…)` —
are two sites, where keyed by the line they were one, the second's loops
merged into the first's or stood as an unrolled instance, and eight of
the prover's bodies were refused for a loop count that was not the Oak
side's. And a loop whose condition calls a function with a loop (`while
b > base && rname_less(…)`, the prover's insertion sorts) numbers that
callee's loops after its own event and nests them under the enclosing
loop, as the machine side does when it meets the call in the header: the
Oak side took the event's index before lowering the condition but
registered the event after it, so the callee's loop took the same index
and their fresh symbols collided ("the loop's entry condition could not
be reconstructed", seven bodies), and the while's entry test, which
lowers the condition once before the summary lowers it again, left the
callee's loops behind as events of their own (one loop more than the
machine). Both are gone (2026-09-23): `rname_less` and `str_less` prove
inside their callers, and the callers reach verdicts. Third, `ab_push` shifts by
`(at % 4) * 8` — a data-dependent count, which the verifier refused
because Oak traps at the width where the machine wraps. A syntactic range
bound (asm/range.go: constants, masks, products and sums by constants,
shifts, the wider arm of a conditional) shows such a count never reaches
the width, where the two agree; a count whose bound reaches the width
stays outside the subset. The bound is memoized over the term DAG — its
first form recomputed shared subterms and turned a two-minute build into
ten. And a write log's read no longer builds an index equality for every
write it meets: two indices in linear normal form over the same unknowns
(`le.state_at + 9` against `le.state_at + 16`) are equal or unequal by
their constants alone, so the arena's `base + k` addressing folds before
the diagrams see it. On the prover: proven 265 to 281 of 879; 35 bodies
that were trusted are now evidence (agreeing on every witness, the
bit-level decision over the node budget — the byte extractors and the
longer emitters, whose write-after-write chains through symbolic word
indices outgrow the diagrams); no disagreement, the rows identical. Found
on the way: `oak build` compiled the program twice — once through the C
emitter up front, once through `emitFor` in the chosen asm mode — so
every native build ran the backend and the verifier twice; the first
compile now happens only for `--emit-c`, halving the native build. What
keeps the rest trusted: 18 callers pass more than eight argument words
(`px_node`), which the summary does not yet read from the outgoing area;
17 call the byte writer that reaches foreign code; 17 call `sb_str`,
whose loop count is data (an aggregate across a data-dependent loop);
and the deeper syntax walkers whose callees have data-dependent loops.
Pinned: `asm/effects_test.go` (`TestVerifyCalleeEffects`: a unit caller
proven in its span through the summary, a read after the summarized
store, a callee storing another value refuted; `TestVerifyBoundedShift`)
and `compiler/e2e_native_callee_effects_test.go` (the arena shape: a
record and a span passed through two levels of unit callees, the constant
count unrolled, the bounded shift proven, a data count trusted).
**Thirtieth increment — stack arguments in the call summary.** A call
whose arguments exceed the eight registers (`px_node` with eleven, the
syntax-node constructors `mk_*` behind it) left the summary at "arguments
beyond the registers". The summary now lays the callee's parameters out
by the shared rule and reads the ones beyond the registers from the
caller's outgoing area, which is the path's frame at the call's sp: a
scalar its natural size at its offset, zero-extended as the callee's
load is; a span's base and, eight bytes on, its four-byte length; a
by-reference record's address. The classification is one function now
(`classifyArguments`, asm/abi.go): the checker's contract binding, the
backend's placement, and the summary's reading share it, so the three
cannot disagree on a slot. On the prover: proven 281 to 299 of 879 (the
`mk_*` constructors, `cnf_header`/`cnf_lit`, `add_fn`, `trailing_zeros`),
no disagreement, the rows identical. **Where the build's time went.** With
the summaries reaching the arena emitters, the verifier's share of a
native prover build rose to about four CPU-minutes, and sampling put it
not in the diagrams but in the witness pass of `decideEqual`: each of
the 324 boundary inputs evaluated the two memory terms through a map
memo, and a memory built by a chain of summarized stores is a DAG of
tens of thousands of nodes. The pass now numbers the terms once and
evaluates them through slices (`termEvaluator`, which the theorem
decider already used) and thins the inputs so that it visits a bounded
number of nodes (`witnessVisitBudget`; the witnesses are the early
refutation, the decision that follows is the proof), which took the
slowest evidence verdicts from twenty seconds to two; the range bound of
a shift count is memoized per lowering rather than per shift (a count
that reads memory written by earlier summarized calls is a large DAG),
and `significantBits`, which a zero test's flag reading consults, walks
that DAG once per call rather than once per path through it — an
emitter with fourteen string literals (`reason_text`) took the verifier
past thirty minutes there before the memo, and takes a second after.
Alongside, the functional consistency constraint skips a pair of reads
whose indices are provably at different elements by their linear forms
(the `base + 9` against `base + 16` of the arena), keeping it linear
rather than quadratic in such a body's reads. The cost that remains is
the reach itself, measured on one machine with the two compilers
interleaved: the native prover build took about 30 CPU-seconds per
compile before the twenty-eighth increment and takes about 220 after the
thirtieth (the verifier's share about 150: evidence verdicts running the
three orders to the node budget about 90, `emit_header` alone about 40
exhausting the path budget across its conditional pushes, the proofs
about 20). `TestOakShellAgreesNative` builds both provers and runs the
corpus on each in about seven minutes on a loaded machine — under CI's
45-minute package timeout, over `go test`'s ten-minute default when the
whole root package runs on a busy host. Pinned:
`compiler/e2e_native_stack_summary_test.go` (a callee with three
arguments on the stack of mixed widths — `u16`, `u32`, `u64`, a `Bool` —
summarized into a unit caller proven in its span and into a caller
proven in its result and its span; the C backend the oracle).

**The primary length register.** Each span fact names one of its length
registers as the primary: a slack guard `sub wT, wL, #K` is recorded
against it, and messages print it. The primary is always a register of
the span's set. When a write drops the primary from the set, every fact
of that span, the base's and each copy's, moves its primary to the lowest
register left, or to none. The set is shared by a base and its copies, so
the register is already gone from it when the second of those facts is
reached; the primary is settled for that fact all the same
(`spanFact.dropLen`). Before this rule the second fact kept the written
register as its primary, and which fact came second followed the order
of a map. Two faults followed. A slack guard read through the stale fact
was recorded against the written register, and where that register then
held another span's length the checker admitted that span's lanes under
a guard over the first span's length: an access outside the span,
admitted on about half the checks of one body. And the states arriving
at a label differed from pass to pass in the primary alone, so the label
fixpoint reached its cap on some checks of a body and not on others, and
the conservative pass then refused a body the fixpoint admits; the native
lane's search lowered a different set of candidates from one build to the
next. `TestCheckerSlackGuardNamesALengthRegister` checks one such body
400 times and requires the refusal every time.

**The linear normal form sees through a covering mask.** A mask of low
ones that covers every bit its operand can have set is the identity to
the normal form — a parameter's declared width, a constant's length, a
mask's ones are the bits a term can have set (`knownBits`), and an `or`,
`xor`, or shift by at least the mask's width strips what lies above it
(`stripAbove`) — so `u64(index)` over a `u16` parameter (`index and
0xFFFF` on the Oak side; the machine's read of the argument register,
`(index#hi shl 16) or index` under `and 65535`) is the parameter, and
`pool_base + u64(index) * page_size` (the OS pilot's `page_pa`) is proven
as `4096*index + pool_base` rather than left as evidence where the
64-bit sum of two unknowns exceeded the bit-level budget
(`asm/linear_form_test.go`, `compiler/e2e_native_linear_mask_test.go`).
A memory read at a symbolic index is an atom of the form named by its
memory and its index's own normal form (`s.pages[49152*dom + i + 2048*t]`), taken at the index's width: the
machine reads `s[dom].pages[cell(t, i)]` (the OS pilot's
`get_page_entry`) at `49152 * ((dom and 0xFFFFFFFF) and 0xFFFFFFFF) +
(((t#hi shl 16) or t) and 65535) shl 11 + i`, the Oak side at
`49152 * dom + (t and 65535) shl 11 + i`, and the two spellings are one
form, so the two reads are one unknown and the unit is proven where the
bit-level decision over the 49152-element memory exceeded its budget
(`compiler/e2e_native_select_index_linear_test.go`).

**Two span memories after the loops are decided by cases before any
diagram (`asm/span_cases.go`).** The OS pilot's `map_page` writes one leaf
descriptor whose bits depend on a two-bit permission: the Oak side writes
one value with the permission's two conditionals inside it, the machine
branches four ways on the permission and writes a constant per branch,
and the two spell the leaf's index under different masks (a 32-bit
register read wide then narrowed to `u16` against a `u16` narrowing then
widened). The exit premise settles most of both memories through its
facts (`pruneUnderFacts`), but its diagram is past every budget, so what
remains is settled without one: a case split over the small comparisons
on parameters alone that the facts leave open (`perm eq 1`, `perm eq 2`;
never an equality over a memory read, at most three, so eight cases), and
in each case both memories pruned under the case's facts and respelled
(`canonicalLinear`) — every linear subterm written out in its normal form
in one atom order, a memory read's index included; nested constant masks
across widths folded to one mask over the innermost operand, since each
node's value is masked to its own width; an equality of two terms with
one form its constant — until the two are one term. Every respelling is
an equality on all assignments, so the decision is a decision over the
originals; a case that does not close leaves the memories to the
bit-level implication as before. `map_page` in the pilot's `addr_space`
is proven by it (`compiler/e2e_native_map_page_cases_test.go`).

**Thirty-first increment — integer division as an uninterpreted
operation (2026-09-15; `asm/floats_ops.go`, `asm/verify.go`,
`asm/rv64_verify.go`, `Oak.IntegerDivision`).** `/` and `%` by a divisor
that is not a constant power of two left a unit trusted on both lanes
("operator / (only by an unsigned constant power of two)"): the diagrams
have no division, and a 32-bit multiply of two unknowns exceeds every
budget. The increment treats the quotient as the same kind of term the
floats are — `udiv`/`sdiv` in the operation table, an application shared
under Ackermann's functional consistency by every side that divides the
same operands (`Oak.Uninterpreted.ackermann_sound`) — and spells every
remainder as `a - (a / b) * b`: the Oak `%`, the AArch64 lowering's
`sdiv`/`udiv` followed by `msub`, and RISC-V's `rem`/`remu`, which the
RV64 executor expands the same way (`rv64ALUTerm`). That spelling is
the machines' definition (`Oak.IntegerDivision.umod_eq_sub_udiv_mul` at
every width through the natural numbers, `srem_eq_sub_sdiv_mul_8` at the
bit level; RISC-V unprivileged spec §7.2, Arm's `msub` after a zero
quotient), so an RV64 `remw` and an AArch64 `msub` are one term. Both
lanes trap on a zero divisor before dividing and the Oak semantics trap
too, so the applications compared lie off `b = 0`; the theorem decider
states the zero divisor as a trap obligation, and the witness evaluation
returns the AArch64 result there. A structural decision follows the
diagrams' budget in the straight-line decider and precedes them in the
coupling's obligations (`termEquivalent`: equal in the low bits up to
the width adapters' masks and the RV64 extension idiom `(x shl 32) sar
32`): `(a / b) * 100 + a % b` is
the same term on both sides once the quotient is shared, and `divmod`,
`quot`, and `rem` are proven on both lanes (`asm/division_test.go`;
swapped operands and signed against unsigned division are mismatches).
The lowering written in Oak mirrors the rule (`FOP_UDIV`, `FOP_SDIV`, the
trap, `int_sdiv` for the fold), and `spec/oak/intrinsics.oak` states
`rem_is_sub_div`, `signed_rem_is_sub_div`, and `div_same_operands`.

**Thirty-second increment — parameters in the caller's outgoing area
(2026-09-15; `asm/verify.go` executeBodyChunk, `asm/unit.go`,
`Oak.StackArguments`).** The thirtieth increment read a callee's stack
arguments from the caller's side; the callee's own side still refused
them ("parameters beyond the register contract (the incoming stack area
is not modeled)"), so `nine`, `twelve`, `tail_sum`, and `records_last`
of the stack-argument corpus were trusted. The executor now holds such
a parameter in the frame slot at its offset above the entry sp (the
binding's `Stack`, the layout the checker and the backend share), at the
size the caller stored it — a narrow scalar its own bytes, a `Bool` the
four of the C int, a 64-bit scalar eight, a span its base at the offset
and its length eight on, a by-value record its chunks, a by-reference one
its address — and the body's `ldrb`/`ldrh`/`ldr` of the slot reads the
parameter as it reads any frame slot (`Oak.StackArguments`: the slot
round-trips at its width, the span pair's slots are disjoint). A unit may
now spell the binding as the compiler does, `bind [sp, #N] = p`, under
the packed convention. `nine` is proven; `twelve`, a 64-bit sum of
twelve unknowns, reads them all and stays evidence at the diagrams'
budget; dropping a stack parameter from the body is a mismatch
(`asm/stack_params_test.go`); `tail_sum`, whose span arrives on the
stack and is walked in a loop, is proven.

**Thirty-third increment — the RV64 lane's parameters beyond the
registers (2026-09-15; `nativegen/rv64.go`, `asm/rv64_check.go`,
`asm/rv64_verify.go`).** The rv64 lane left every function with more than
eight argument words to the C backend ("more than eight parameters", "the
parameters exhaust the eight argument registers"), and every call with
more than eight arguments. It now lays the integer-class parameters out
by the shared rule (`asm.LayoutArguments`, unpacked: XLEN-sized slots in
order, as the LP64 psABI passes them) and reads a scalar beyond a0–a7
from the caller's outgoing area in the prologue — `ld t0, frame+N(sp)`,
the slot holding the value widened as a register would (`Oak.RiscV.widen`,
so the callee's homes hold the canonical form) — and a native caller
stores its scalar arguments beyond the registers into the outgoing area
at its frame's bottom (the return address and the callee-saved area move
up by it), each into its slot as it is evaluated when no later argument
calls. The checker learns the incoming area (a load of a whole slot binds
the parameter, widened for a `u32`; a store into the area is refused) and
the binding `bind [sp, #N] = p`, which a unit may now spell on either
lane; the verifier holds the slot as a frame slot at its offset above the
entry sp. A span or a record beyond the registers stays with the C backend
in this increment — the psABI may split a two-word aggregate across the
last register and the stack, which the shared layout does not model — and
the lane says so. A call's constant arguments and the variables homed in
callee-saved registers are read at the move, as on AArch64, holding no
scratch register: `through_c`, which passes ten arguments to a C function,
lowers where its eight register arguments alone exceeded the operand
stack. On the stack-argument corpus `nine` lowers and is proven and
`twelve` is evidence as on AArch64; `tail_sum` and `records_last` stay
with the C backend with the reason
(`compiler/e2e_native_rv64_stack_args_test.go`, the corpus run on the
bare machine under QEMU against the C backend's realization;
`asm/stack_params_test.go`).

**Thirty-fourth increment — the RV64 lane's span locals and value-less
records (2026-09-15; `nativegen/rv64.go`; `spec/lean/Oak/SpanLocals.lean`).**
A `main` that named a view
of its own array (`whole: []u32 = view(&buf)`), or declared a record
without an initializer, stayed with the C backend on the rv64 lane ("a
local of type ([]u32)", "the record local p without an initializer"),
while the AArch64 lane lowered both. The lane now binds a span or view
local over an owned frame array as it binds a parked span parameter: the
array's frame address (`addi sB, sp, off`) and its constant length (`li
sL, N`) in two callee-saved registers, the length register serving as the
raw and the normalized length, so the local reads and stores through the
checker's guarded-index idiom, passes on as a `{base, len}` pair, and
another named span aliases by copying the registers; a subslice stays with
the C backend in this increment. A record local without an initializer is
zero-filled from the zero register, word by word (docs/spec/90-backend.md
§6). The Lean model states the pair's two facts — a guarded element access
(`i < n`) stays inside the array's slots and so below the frame, as an
instance of the checker's span access rule, and the word-by-word zero fill
is the record's zero value — and the verifier's Oak side now holds every value-less aggregate
local — an array, a record, a sum — at its zero value, as both backends
fill it, where it refused a record or a sum. `compiler/e2e_native_rv64_span_locals_test.go`
runs a program with both on the bare machine under QEMU and on the
AArch64 host against the C backend.
**Thirty-fifth increment — variable shift counts (2026-09-15;
`asm/verify.go` lowerVariableShift, `Oak.Shifts`).** A body shifting by a
count that is not a constant — `shifts`, `byte_shift` of the rv64 extra
corpus — was trusted ("the Oak body contains a non-constant shift count")
unless the count's range stayed below the width. Oak traps at the width
(docs/spec/10-syntax.md §3b) and so does the native code — both backends
guard the count (`cmp wN, #width; b.hs trap`, `bgeu n, width, trap`)
before the register shift — and the executor already drops a trapping
path from its fork, so the equivalence is over the counts below the width,
where the guarded machine shift is Oak's. The Oak side now lowers the
shift at the machine's register width — a w register on AArch64 for
operands up to 32 bits, `sllw`/`srlw` on RV64 for a 32-bit operand and
XLEN for a narrower one — and truncates back, so that on the counts the
trap removes the term is the machine's wrapped value rather than a claim
about Oak's (trapping) result; below the width the two coincide
(`Oak.Shifts`: the widened shift masked back is the narrow shift for
every count below the width, and a count below the width is its own
remainder at the register width). The claim rests on the machine's
guard: the executor records, on every path, the trap bound under which a
register-count shift ran (`cmp wN, #K; b.hs trap` bounds wN below K, and
so does `li rK, K; bgeu rN, rK, trap` on the rv64 lane), and the Oak side
admits the variable count only when every such shift was guarded at or
below Oak's width — a shift with no guard, or one guarded at the
register's width rather than the operand's, stays trusted as before, since
there Oak traps where the machine delivers. The guard of a 64-bit shift
compares the x register (`cmp xN, #64`), recorded as a w compare's bound
is — below K in xN, the low half is below K too — so `push_lits`, which
shifts a `u64` by its loop counter, is decided in its span memory where it
was trusted (`compiler/e2e_native_callee_effects_test.go`;
`Oak.Shifts.count_below_width_wraps_to_itself64`). A signed operand keeps
the refusal, as the backends leave those bodies to C. `shifts` and `byte_shift` are proven
on both lanes (`asm/shift_test.go`; `compiler/e2e_native_rv64_test.go`);
the theorem decider's treatment — the trap as a recorded obligation — is
unchanged.
**Thirty-sixth increment — span arguments over the caller's owned arrays
(2026-09-15; `asm/span_args.go`, `Oak.SpanArguments`).** The call summary
took a span argument only as one of the caller's span parameters passed
whole, so every `main` that handed its own array to a helper —
`put(span(&buf), …)`, `fill(span(&buf), …)`, `sum(view(&buf))` — was
trusted ("the span argument v is not one of the caller's span parameters
passed whole"), on both lanes. The summary now recognizes the pair the
backends build for `span(&buf)` / `view(&buf)`: the array's frame address
(`add xN, sp, #off`; `addi rN, sp, off`) and its constant length, and
binds the callee's parameter as the Oak side's inline binds it — an
aggregate local holding the array's elements, each read from its frame
slot (a zero-filled array reads as zeros through the slot tiling), so the
body's element reads and writes, its `len`, and its data-dependent loops
(which carry the aggregate's leaves as fresh symbols, the same symbols on
both sides) are the aggregate's. After the body a writable span's final
leaves are stored back, leaf `i` into slot `i` (`Oak.SpanArguments`: the
slots are pairwise disjoint and lie inside the array, a leaf written back
is read back from its slot, and a second element's write-back leaves the
first's bytes). An array that follows a store at a data-dependent index
(the frame's unknown region), a length that is not a constant, or an
array beyond the summary's budget stays trusted with the reason. The
span-effects `main` is proven on both lanes, as are `filled` and `squares`
of the rv64 corpus, whose callees loop over the array
(`asm/span_args_test.go`; `compiler/e2e_native_span_effects_test.go`,
`compiler/e2e_native_rv64_test.go`). A constant table handed to a callee
(`sum_view(view(&TABLE))`) is the table passed whole: its address beside
its constant element count takes the span-parameter alias, and `len` over
the callee's parameter resolves through the alias to the table's count, so
`table_sum` is proven too (`compiler/e2e_native_tables_test.go`).

**The whole table's bound through the alias (2026-11-30).** The machine
side of such a call binds the callee's parameter with the length the ABI
passes, the constant element count (`summarizeCallAt`). The Oak side
resolved `len` through the alias, but took the bound of the callee's index
from a table of the parameter's own spelling (`witnessBound`), and so
spelled the bound of `set[i]` under `feed_prepared(c, bytes,
view(&hits_literal_bytes), …)` as the free symbol
`len(hits_literal_bytes)`. The machine's trap `starts[0] hs 6` then implied
no source trap, and a literal set's generated `name_feed` and its caller
were trusted ("loop 1 body trap-domain obligation is not proven"). Worse, a
parameter spelled like another table took that table's count, and a
correct call was reported as a mismatch. The index bound of a span
parameter that aliases a root whole (no derived extent of its own) is now
the root's declared count, read from the table's or the top-level array's
declaration and never from the machine. The trap-domain obligation is
unchanged and decides the same implication, between the constant the
machine passes and the constant the source declares: a call that passes a
shorter length traps where Oak does not and is refused
(`asm/table_view_call_bounds_test.go`); a longer length traps only where
Oak already traps, which the one-way trap-domain admission rule of that
date left without an obligation. That was a hole: the callee reads past
the table on the indices between the two lengths. Since 2026-11-30 the
admission is two-way ("Two-way trap-domain admission" below) and a longer
length is refused as a shorter one is. `hits_feed` and the `main` that feeds two chunks are
proven under the verified profile, each resting on its callees taken at
their Oak bodies and so on their own verdicts
(`TestE2EVerifiedLiteralStream`).

An owned frame array of records passed the same way (`span(&t)` over `t:
[2]Table`, `view(&stages)` over an array of stages) binds each element's
leaves from the frame at their offsets inside the element — the layout
the checker and the backend share (`compositeLeaves`), as a record
argument in the frame is read — and a writable span's final leaves are
stored back leaf by leaf at those offsets (a `Bool` leaf into its 4-byte
cell), so a `main` that hands its table of records to a writer and then
reads the fields the writer changed is proven through its callees rather
than trusted for "elements without a scalar model at the span's width"
(`compiler/e2e_native_frame_record_span_test.go`).

**Thirty-seventh increment — unit bodies without effects (2026-09-15;
`asm/effects.go` decideEffects, `Oak.UnitBodies`).** A unit function whose
body has no effect the model tracks — `check_all`, an assert over a call,
on both lanes — was trusted ("no integer result"): a unit body is decided
in the package cells and the span memories it writes, and with neither
side writing any there was nothing to compare. Nothing to compare is the
agreement: both sides leave the entry state as it is, so the body is
proven "(a unit body that writes no package state and no span memory on
either side)" (`Oak.UnitBodies`: the empty effect log is the identity, and
two empty logs agree exactly when the entry states do). A body that does
store through a span the signature lacks, or writes a cell the Oak body
does not, is decided as before (`asm/unit_bodies_test.go`).
**Thirty-eighth increment — frame loads at a data-dependent index
(2026-09-15; `asm/verify.go` boundedFrameLoad, `Oak.FrameIndex`).** A load
from an owned frame array at an index that is not a constant — `bytes[i]`
in `signed_bytes`, `ldrsb w0, [x10, w0, uxtw]` under the checker's guard
`cmp w0, #3; b.hs trap` — left the body trusted ("a frame load at a
data-dependent index"): the executor stored at such an index as a memory
(the bounded frame store) but read only at a constant one. The load now
reads the guard's K elements merged under the index, from the last element
down with the last as the default — the fold the Oak side already uses for
an array element under a symbolic index (elementUnderIndex) — so below the
bound both sides read element `i`, and on an index at or past the bound,
the path the guard's trap removes, both read the last element and no
mismatch is invented there (`Oak.FrameIndex`: `chain_select`,
`chain_beyond`). The value is extended as the load extends it (`ldrsb`
signed). An element in the frame's unknown region, a slot never stored, or
a bound past the subset's budget stays trusted with the reason.
`signed_bytes` is proven on the AArch64 lane (`asm/frame_index_test.go`;
`compiler/e2e_native_array_test.go`). The rv64 lane forms the element
address by a scaled add after the guard (`li k, N; bgeu i, k, trap; slli
i, i, s; add i, b, i`), so the guard's bound is recorded on the index's
term as well as its register and follows the index through the rewrite
(`asm/rv64_frame_index.go`): a load through add(frame address, index
scaled) reads the same merged elements, a store is the bounded frame
store, and `signed_bytes` is proven on that lane too
(`compiler/e2e_native_rv64_test.go`).

**Thirty-ninth increment — derived spans in the verifier (2026-09-16;
`asm/derived_spans.go`, `Oak.Subslice`).** A derived span —
`subslice(v, start, n)` of a span parameter, as a local or as an argument
— was opaque to the verifier on both lanes: the call summary took a span
argument only as a whole span parameter, the Oak side refused a span-typed
local ("a local of type (u8.)"), and the executor resolved an element
address only as one add over a span's base, so a load or store through a
derived base was "not a span element" and `fields`, `clear_middle`, and
`edge` of the subslice corpus were trusted. A derived span is now the root
span at an offset: the Oak lowering's span alias carries an index offset
term and a length term, so a callee's or a local's `w[i]` reads and writes
translate to the root at `start + i`, `len(w)` is the count, and a re-slice
composes the offsets (the C helper's check is a trap obligation, as the
decider records it); a span-typed local declared from another span or a
subslice is such an alias; the summary binds a span argument whose base is
a span's base plus scaled 32-bit index terms and whole-element constants
(spanAddressOf flattens the nested adds, a constant start having folded
into the base) and whose length is any 32-bit term; and both lanes' element
resolution flattens the same shapes — with or without a further scaled
index in the addressing mode, the rv64 lane's constant base offset counted
as whole elements. `Oak.Subslice`: every translated index below the count
names an element of the root, the element's bytes lie inside the root's, a
re-slice composes, and the count is below the width. `fields`,
`clear_middle`, and `edge` are proven on both lanes
(`compiler/e2e_native_subslice_test.go`,
`compiler/e2e_native_rv64_subslice_test.go`; `asm/derived_spans_test.go`);
`main`, which hands an owned array into `fields`, stays trusted — a span
local over an aggregate-bound parameter is the next shape.

**Fortieth increment — views over aggregates (2026-09-16;
`asm/agg_views.go`, `Oak.Subslice`).** A span or view local over an
aggregate local — `w: []u32 = view(&buf)`, `field: []u8 = subslice(v,
start, n)` where `v` is an owned array or a span parameter the summary or
the inline bound to a caller's array — was refused ("the span local field
over v, which is not a span"), so the `main`s of the subslice and array
corpora, which hand their own arrays to helpers that slice them, stayed
trusted. Such a local is now an aggregate view: it names its owner,
resolved through the locals at every use (the conditional lowering
re-points locals at copies), a 32-bit index offset, and a length term.
`w[i]` reads the owner's element merged under `offset + i`, `w[i] = e`
writes it, `len(w)` is the length, the bounds check against the view's
length is a trap obligation and the subslice guards are too; a view passed
on binds the callee's parameter to the same view over a copy of the owner,
written back on return as a borrowed array is; a store through a view in a
data-dependent loop carries the owner's leaves. The `main`s of the subslice
and array corpora are proven on both lanes (`asm/agg_views_test.go`;
`compiler/e2e_native_subslice_test.go`,
`compiler/e2e_native_rv64_subslice_test.go`,
`compiler/e2e_native_array_test.go`); `Oak.Subslice.view_index_in_owner`
states that the translated index of a view stays inside its owner.

**Forty-first increment — tables in a callee, records from the frame,
and the rv64 lane's register-held frame addresses (2026-09-16;
`asm/verify.go` frameRecordArgument, `asm/rv64_verify.go`).** Three small
gaps the corpus tally kept: an inlined callee saw only its parameters as
spans, so `sum_view(view(&TABLE))` inside `table_sum` was "not a borrow
of an aggregate local" and the tables `main` was trusted — the callee's
span table now carries the program's constant tables as the caller's
does; a by-reference record argument that is the caller's own copy in its
frame — a record local passed on, and on the rv64 lane every by-reference
record passed on, which the lane copies before the call — was "not a
record parameter of the caller" — the summary now reads the record's
8-byte chunks from the frame slots and unpacks them leaf by leaf, as a
by-value record's register chunks are (a chunk's unstored bytes the
frame's unknowns), so `push_ab`, `push_n`, `push_then_count`, and the
callee-effects `main` are proven on both lanes; and the rv64 executor
routes a load or store through a register holding a frame address —
`addi t0, sp, off; lw a0, 4(t0)`, or the address advanced by a constant
(`add t0, t0, t1` with a field's offset) — to the frame slot, as the
AArch64 executor's registerFrameMemory does. `Oak.SpanArguments.
record_chunks_disjoint`: the copy's chunks are disjoint slots, so reading
them back is the record. (`compiler/e2e_native_tables_test.go`,
`compiler/e2e_native_callee_effects_test.go`.)

**Forty-second increment — the native optimization program's first
steps (2026-09-15; `benchmarks/kernels/RESULTS.md`, `nativegen/scalar_arrays.go`,
`nativegen/word_fusion.go`).** With the kernel harness's `oak-native` row
as the measure (the native backend 2.3–3.3× behind clang over the C
backend on the plain loops at the start), the lowering gained, each landed
under the verifier's verdict: a float local's register home read in place
and written by the operation (the accumulator's two copies through a
scratch register per iteration gone); an array local whose every use is an
element at a literal index — never borrowed, passed, assigned whole, or
indexed by a computed value — lowered as its elements in registers
(`acc: [8]f32` as eight accumulators in `d8`–`d15`, the array's liveness
theirs); a squared operand evaluated once; and the little-endian word
assembly `u64(v[i]) | u64(v[i+1]) << 8 | … | u64(v[i+7]) << 56` over a byte
span lowered as one wide load under the slack guard `i + 8 <= len` — the
checker admits a wide scalar access under a slack guard as it admits a
vector one, and the verifier reads a load wider than the span's element as
the or of the elements shifted to their positions
(`Oak.Assembler.wide_load_assembles`, `wide_load_assembles32`), so the
fused load is proven equal to the eight reads and a big-endian body is
refuted; the rv64 lane fuses the same shape (`ld` at the element address
under its slack guard, the checker admitting a wider scalar access through
a region the guard marked K lanes deep). A word assembly whose base is a
literal and whose every byte the typechecker proved — the inlined
`crc32c_word_at(chunk, u32(48))` under the caller's `len(chunk) >= u32(56)`,
once the inliner substitutes the literal (`90-backend.md` §9) and the
extents checker folds `u32(48) + u32(3)` — is one load at the immediate
offset, `ldr x, [xB, #48]`, bounded by the span's proven minimum length,
and its `?` guard `len(chunk) >= u32(48) + u32(8)` folds to `cmp wL, #56`. Two checker facts came with them (§7): a length equality and the
sum shape of a slack guard. `dot` went from 13 to 8 instructions per
element and from 3.2× to 1.0× of the C backend, `tiled` from about twelve
per element to four (0.67×), `crc32c`'s 56-byte step from about 500 to 178
instructions, `sha256` to 0.92×; `sum` stays 2.75× (a multi-accumulator
reduction needs a coupling image that is a sum of registers), `crc32c`
1.86× (two calls per chunk where clang inlines), `search` and `page_probe`
2.3× (bounds facts through arithmetic). The order of the rest is in
`RESULTS.md`.

The forty-third increment is the bounds through arithmetic (§7): the
binary search midpoint, the narrowing copy, and the scaled index under a
shifted length, so `search` and `page_probe` elide their element guards
(`asm/bounds_arith.go`, `Oak.Assembler.midpoint_below`,
`narrowed_upper`, `upper_chain`, `shifted_index_slack`). It came with a
soundness repair: the label fixpoint's state was the guard facts alone,
so a span's length registers, its base, regions, and globals were read
linearly across a loop header — a length copy grown on the back edge
still bounded the index at the header. The state is now the whole
register state, met across every predecessor
(`asm/bounds_arith_test.go`).

The forty-fourth increment is the loop-invariant code motion (§9 "Loop
invariants"): a machine-level pass over the emitted items — hoisting,
copy propagation, guard peeling behind the exit test — that the seam
checker and the verifier judge as they judge the lowering itself
(`compiler/e2e_native_licm_test.go`: the hoisted form admitted and
proven, a loop that never runs not trapping on its peeled guard).

The forty-fourth increment is if-conversion (§9): a conditional chain over
one comparison whose arms only assign lowers as one compare and a select
per variable (`nativegen/select.go`, `Oak.Assembler.selectChain_firstArm`,
`select_upper`, `select_index`), the checker carrying the bound facts
through `csel`. Two branch-shape items were examined and deferred because
the verifier's loop recognizer (`asm/loops.go` findLoops) admits one
unconditional back edge and no body exit: leaving a loop from the arm that
sets its exit flag (`found = true` then `b done`) and threading a branch
into the back edge (`b endif; endif: b loop`) both demote a proven loop to
evidence. They wait on a loop summary that admits break paths.

The forty-fifth increment is the verified reduction unrolling (§9
"Reductions"): the first rewrite licensed by a type — integer addition
wraps and reassociates, so the plain reduction becomes four accumulators
and a remainder loop before lowering, the verifier proving the assembly
against the rewritten body and Lean proving the rewrite
(`Oak.Reduction.unrolled4_eq`). The lowering records the body it realized
(`asm.Function.Body`) so the verifier and the verdict cache judge the
right one.

The forty-sixth increment is the pair loads (§9): adjacent element loads
of one span become a block address and `ldp` pairs, the verifier reading
a pair as two loads (`asm/pair_loads_test.go`).

The fifty-fifth increment is the register budget (§9 "The register
budget"): a single-use span local is forwarded into its call, and the
loop invariants' reserve yields to a declaration that would otherwise
refuse the body (`Oak.SpanForward.forward_after_stable_reads`).

The fifty-sixth increment is constant conditions (§9 "Constant
conditions"): a literal scrutinee lowers as its arm alone, and the
verifier reads it as its bit (`Oak.ConstantConditions.select_true`).

The forty-seventh increment is vector operands in place (§9,
`nativegen/simd.go` `vecOperand`). A vector variable in its own register
is read where it lies by every simd operation; the operation writes a
fresh scratch when its first operand is a variable's home (its own
scratch otherwise); the result retargets to the assigned variable's
register as scalar results do (`retargetLast`, the arrangement `v16.16b`
renamed to the home's), the operations that accumulate into or insert
into their destination (`fmla`, a lane `mov`) copying a home first; and a
literal splat is one `movi` (zero in any arrangement, a byte in the byte
lanes) instead of `movz`, a mask and `dup` through a general register.
Before it every vector read was an `orr` copy into a scratch and every
result an `orr` copy back — the UTF-8 validator's `or(or(a, b), or(c, d))`
was eight instructions for three, its body 611 lines with fifty copies
and fifty frame-slot accesses; it is 330 lines with no copies and
thirty-six slot accesses, every unit proven at the bit level, at
0.12–0.14 ns per byte against the previous lowering's 0.17–0.18 and the
C backend's 0.10–0.11 in one alternated run (`benchmarks/native/README.md`).
The verifier's model of `eor vD, vN, vN` had read it as the vector move
`orr vD, vN, vN` is; it is zero (`asm/verify_vector_test.go`), and the
in-place `xor(v, v)` was the first body to spell it.

The forty-eighth increment is the late copy and branch cleanup (§9,
`nativegen/cleanup.go`, `Lane.Cleanup`, the `late-cleanup` transform of
the candidate search). The lowering spells a value's path through a
scratch register wherever an expression's result meets the place it is
used — `mov w10, w24; cbz w10, else`, `movz w10, #1; mov w9, w10`,
`mov x10, x12; mov x22, x10` — and a branch to the label that follows it
when an arm's tail is empty. Under a whole-function liveness of the
general registers over the item list (blocks at labels and after
branches; a call kills x0–x18 and x30 and reads x0–x8; a return reads
x0, x1, x8 and the restored callee-saved registers), eight block-local
rules run to a fixpoint (the sixth: a Bool materialized only to be
branched on — `cset wN, cond; cbz wN, L` with wN dead after the branch —
is the branch on the flags, `b.!cond L`, `b.cond L` for `cbnz`; the
seventh: a bit tested by mask, compare, and branch — `and xT, xS,
#(1<<k); cmp xT, #0; b.ne L` with xT dead after — is `tbnz xS, #k, L`,
`tbz` for `b.eq`, refused when the target's block reads the flags; the
eighth: a zero moved into a register only to be stored is the zero
register stored, the scheduler's independent instructions between them
kept; and the branch rule sees through a run of labels — `b endif` before
`else:` `endif:` is a fall-through. The OS walkers' status conditionals
and descriptor tests spent these at every level). Before the rules, and
alternating with them to a fixpoint, a constant branch fold
(`nativegen/const_branches.go`): a forward propagation of the constants
`movz`, `movk`, and moves from the zero register leave in the general
registers — a label knows a register when every predecessor knows the
same value, a call forgets the caller-saved ones — folds `cmp wR, #k;
b.cond L` where R is known (taken: `b L`; not: both go, when no later
instruction reads the compare's flags), threads `b L` whose target block
begins with such a compare that the edge's state decides (the block's
leading moves travel with the jump), and drops the blocks nothing then
reaches. The walkers' status byte, set to 1 and compared with 1 at each
level after a conditional clear, keeps no compare on either path:
`translate` goes from 84 to 78 instructions on the stage2 replica
(`nativegen/const_branches_test.go`): a copy read once by the next instruction is
forwarded into that instruction's reads (a W copy only into W reads, the
zero register and sp never forwarded, a call's implicit argument read
never renamed); a definition of the retargetable set copied once to a
destination writes that destination; a branch to the following label
goes. An X self-move goes. A W self-move goes when the preceding
instruction already wrote its W destination in the same block. An exact
dead-temporary scalar
`mov rV,rS; mov wI,wzr; str rV,[rB,wI,uxtw #scale]` becomes
`str rS,[rB]` with aliasing, width, addressing mode, and scale checked.
Since the lowering stores a scalar span value from the register that
already holds it (2026-12-01), the copy is usually absent, and the same rule
has a direct form: `mov wI,wzr; str rS,[rB,wI,uxtw #scale]` becomes
`str rS,[rB]` when wI is dead after the store, with the same checks (rS may
be the zero register; wI is neither the base nor the value).
`Oak.Forwarding.zero_index_store` proves the new local equality and states
only the observed address/value pair. Every
candidate is seam-checked, including after stale indexed facts are removed.
The semantic verifier judges the whole body only within its subset: a trusted
verdict (for example, a body containing DSB) is not a proof of cleanup. On the
kernel package the original four rules remove 2.2 percent of the
instructions with every verdict unchanged — the CRC-32C chunk step 98 to
82, the byte-order read and write helpers 112 to 102 and 105 to 95, the
UTF-8 validator 330 to 304 — and it corrected one selection: the hoisted
form of `blake3_compress` had been kept over the identity by the
identity-last policy though the static model priced it higher, and the
cleaned identity is now the cheapest verified body (report
`candidates`). Joining the registry surfaced two selection faults the
identity-last policy had masked, both fixed with it: the metrics read a
loop's stride from the first increment of a compared register, so a
value stepped in the body (`add x9, x9, #7` on a copy of a compared
register) priced `zero_page`'s plain loop at a seventh of its trips and
its hoisted form above it — the index steps last, before the back edge,
and the stride is read there now; and at one static cost the candidate
with more transforms applied comes first in the beam and the validation
order, since the model cannot see what a residency transform saves (a
vector home against a slot round trip is one load and one store either
way), so `live_across` keeps its vector home beside the cleanup.

The forty-eighth increment is owned arrays as values (§9 "Arrays as
values"): `[N]T` parameters, results, arguments, initializers, and
whole-array assignments and stores follow the record rules under the
one-field composite the C backend's wrapper struct is, the verifier
naming its leaves `p[k]` as the Oak side does
(`Oak.ArrayValues.leaf_names_agree`, `leaf_inside`, `chunk_lt_two`), and
HFA classification counting an array's elements as members.
The forty-ninth increment is rotates (§9 "Rotates"): a rotation spelled
with shifts is one `ror` once the literal folder folds the difference
that is its second count, proven by `Oak.AssemblerSemantics.ror_spelling`
and `rol_spelling`.
The fiftieth increment is slot forwarding (§9 "Slot forwarding"): a
frame slot's value is read from the register that stored or loaded it
while that register stands, and a comparison on a computed operand
branches on its compare (`Oak.Forwarding.load_store`, `cbz_cset`).
The fifty-second increment is pair copies (§9 "Pair copies"): aggregate
copies move sixteen bytes a step as `ldp`/`stp` where both sides are
8-aligned and a pair remains (`Oak.PairCopies.pair_copy`).
The fifty-first increment is copies at the boundary (§9 "Copies at the
boundary"): a returned local built in the `x8` area, a read-only
aggregate argument passed as the caller's storage, a call's result
received in the local it initializes (`Oak.BoundaryCopies.read_in_place`,
`build_in_place`).
The fifty-fourth increment is aggregate helpers (§9 "Aggregate helpers"):
the native lane expands small record- and array-typed helpers at their
calls, a field-path argument standing for a read-only parameter without
a copy (`Oak.Inlining.eval_subst`).
A later increment is instruction realizations (§9.as): a straight-line
unsigned function the verifier proves equal to an instruction expression
is lowered as that instruction and expanded at its calls, and the high
word of a product by 32-bit halves is spelled `umulh`
(`Oak.Stdlib.Bits.mul_wide_u64_high_is_umulh`).

The fifty-third increment is fields in registers (§9 "Fields in
registers"): the scalar fields a loop touches of a top-level record
local live in callee-saved registers, flushed where the record is used
whole and reloaded where it is written whole
(`Oak.FieldPromotion.promoted_reads`, `flushed_memory`).

The fiftieth increment is slot forwarding (§9 "Slot forwarding"): a
frame slot's value is read from the register that stored or loaded it
while that register stands, and a comparison on a computed operand
branches on its compare (`Oak.Forwarding.load_store`, `cbz_cset`).
The fifty-seventh increment is read-only borrows (§9 "Read-only
borrows"): `view(&p…)` leaves a by-value parameter untouched, so it is
read in place and passed as the caller's storage
(`Oak.ReadOnlyBorrow.view_of_copy`).

The sixty-third increment is nested record spans (§8 "An array field of
records"): `s[d].surfaces[i].x`, an array field whose elements are
records, read and stored through a span of records. It was trusted, and
it is what a window manager's scene invariants need
(OAK-REQUEST #10).

The sixty-second increment is a computed condition operand in any arm of
a chain (§9 "If-conversion"): a later arm's comparison operand is
evaluated before the chain when it is speculable, where it used to leave
the chain unrecognized and the first arm branching. 1.8 times faster on
an unpredictable three-arm chain, free where it predicts.

The sixty-first increment is value-position select forms (§9 "Select
forms"): a compare and one `csel` — or `csinc`, `csneg`, `csinv` where
the arms share a variable — where the lowering branched over two moves.
The verifier modeled all four already. Free where the branch predicts,
3.4 times faster where it does not.

The sixtieth increment is multiply-add forms (§9 "Multiply-add forms"):
an integer product and its addend in one instruction — `madd`, `msub`,
`mneg` — which the verifier already modeled, so no extension came with
it. Integers only, since Oak's float expression is two roundings where
`fmla` is one.

The fifty-ninth increment is vector block loads (§9 "Vector block
loads"): the vector loads of one basic block read off a single element
address at immediate offsets, dropping an index add and an address add
each. The `u32` reduction's main loop goes from eighteen instructions to
eleven; the checker and the verifier already admitted the form.

The fifty-eighth increment is reduction vectorization (§9 "Reduction
vectorization"): the recognized integer reduction's accumulators as the
lanes of four fixed vectors, licensed by the same law at as many
accumulators as the shape has lanes (`Oak.Reduction.vector16_eq`,
`vector8_eq`), with the verifier's vector load gaining the
element-address form the wider lanes use and the cost model's assumed
trip count calibrated from the measurement. A `u32` reduction runs at
2.6× the scalar unrolling, a `u64` one at 1.4×, both proven.

The fifty-ninth increment is the SHA-256 path (§9 "The SHA-256 path"):
pair loads through a frame-address register verify as frame memory, an
array-returning call matches its expected array type structurally, and a
loop's record fields reclaim the invariants' reserve.

Next increments: stores in data-dependent loops as a summarized memory
(the span-writing loops behind `sb_str`, `px_acc_list`, and the 52 bodies
with a store in a loop body); guard elision from the checker's facts; the foreign-call subset only if the shell itself is to
be verified —
calls by inlining or by the callee's proven contract, and effects through
spans as the result — so that "trusted" shrinks toward the foreign
boundary; then two-chunk and `x8`-area record results in the verifier,
`break` as a second loop exit in the recognizer, `view` over record fields
and the other survey items, and the slicing syntax `v[lo:hi]` once the C
backend lowers `len` over it.



**SME/SME2 (landed).** The Apple M4 implements the Scalable Matrix
Extension (SME, SME2, SME_F64F64, SME_I16I64 — the features LLVM enables
for apple-m4) and reaches SVE only through SME's streaming mode. The
generator now reads Arm's `sveindex.xml` and `mortlachindex.xml` beside the
base and SIMD&FP indexes, gated by the shared M-series profile
(`asm/internal/armfeat`: a boolean evaluator over Arm's arch_variant
feature expressions — `FEAT_SVE || FEAT_SME` holds through SME,
`FEAT_SVE2p1 || FEAT_SME2p1` does not; non-streaming SVE is skipped where
its pseudocode says `CheckNonStreamingSVEEnabled`). Every encoding carries
the mode its pseudocode checks (`sm`, `za`, `smza`, or `nosm` for the
Advanced SIMD illegal in streaming mode) and whether its Execute writes
NZCV. New template symbols: z registers with element sizes and elements,
predicates with `/M`, `/Z`, and `/<ZM>` qualifiers, predicate-as-counter
registers (`PNg` plus 8), ZA tiles and slices (`<ZAt><HV>.S[<Ws>, <offs>]`,
`ZA.<T>[<Wv>, <offs>{, VGx4}]`, `ZA[<Wv>, <offs>]`, slice ranges
`<offs1>:<offs2>`), multi-vector groups (`{ <Zn1>.<T>-<Zn4>.<T> }`, the head
"times 2/4"), zero's tile mask, `MUL VL` offsets, `MUL #<imm>` multipliers
with the offset the Decode leaves implicit (`UInt(imm4) + 1`), and the SVE
immediate encodings (shift amounts in `tszh:tszl:imm3` as `esize + shift`
or `2·esize − shift`, dup's index above the size marker in `imm2:tsz`,
`16 minus imm4`, the FP constants). The parser knows the scalable register
file (§3), and the checker's forms for these mnemonics are exactly Arm's
template readings — the encoder's structural match decides — with the mode,
zeroing, and authority disciplines of §3 on top (`asm/isa_sme.go`).
Checked against llvm-mc: 254 hand-written SVE/SME spellings agree (the ten
LLVM rejects for apple-m4's features we reject too), the seeded fuzz over
every template reading now covers 2471 encodings with none differing, and
the whole-function differential and objects are unchanged. Executed:
`examples/sme` multiplies matrices by outer products on the M4's matrix
unit — `smstart`, `whilelt`, `zero {za0.s}`, `ld1w`/`fmopa za0.s` per step
of k, `st1w {za0h.s[w12, 0]}` per row, `smstop` — through the native
object, through the C toolchain's assembler (`.arch_extension sme`), and as
its Oak fallback (`TestE2EExampleSMEPackage`). Not modeled, reported by the
audit: strided multi-vector lists, `psel`, `movt` to `zt0[…]`, and the SME
features beyond the M4's.

**RISC-V: the RV64 lane (first increment landed).** The second
architecture, RV64IM first (the base integer set with multiplication,
control transfer, loads and stores — what a hypervisor's or a database
engine's hot integer paths need), then the F/D and V extensions, and the
A extension's `lr`/`sc` and `amo*` (`asm/rv64_atomics.go`: through a span
element as the plain accesses, with their `.aq`/`.rl`/`.aqrl` suffixes,
the checker holding them to the same bounds and the verifier deciding
them under the sequential model of `65-machine-memory.md` §7a). A unit
names the lane in its path (`name.rv64.oakasm`) or with an `arch rv64`
directive before its bindings; every phase dispatches on it
(`Function.Arch`). The specification situation is better than Arm's: the
instruction list comes from riscv-opcodes (redistributable, so the table
`asm/rv64_encodings_gen.go` is *generated and committed* by
`asm/internal/riscvgen`, recording the upstream commit); the semantics
have riscv/sail-riscv as the ratified golden model, which already targets
Lean. What is new against the AArch64 lane, and how it landed:

- *The contract* is the LP64 psABI (`asm/rv64_check.go`): integer
  parameters in `a0`–`a7` in declaration order, a span or view as the
  `a_i`/`a_{i+1}` pair, the result in `a0`; `sp` is x2 and parses as the
  frame register so the frame machinery is shared. The psABI widens a
  narrow integer by its own sign to 32 bits and then sign-extends — so a
  `u32` arrives sign-extended and the verifier binds it so
  (`Oak.RiscV.widen`), unlike AAPCS64's unspecified upper half.
- *No flags*: the checker's flags dataflow rule becomes the
  comparison-branch rule — a conditional branch reads two registers, so it
  needs them readable and nothing else. In the verifier the branch is the
  same comparison term (`cmpTerm`) the AArch64 flags produced;
  `Oak.RiscV.Br.holds_eq_condHolds` proves each branch holds exactly when
  the condition code the verifier assigns to it (`beq`↔`eq`, `bne`↔`ne`,
  `blt`↔`lt`, `bge`↔`ge`, `bltu`↔`lo`, `bgeu`↔`hs`) holds on the flags of
  the same subtraction, so the shared term has one meaning across lanes.
- *The link register* `ra` and the callee-saved `s0`–`s11` carry the
  AArch64 lane's obligation: save to the frame (`sd reg, imm(sp)`) before
  a write, restore from the same entry-relative slot before `ret`; a call
  (`call sym`, `jal ra`, `jalr ra`) requires `ra` saved first and forgets
  the caller-saved `a1`–`a7`, `t0`–`t6` (`a0` carries the callee's
  result). `ra` and `s*` cannot be clobbers. The frame moves only by
  `addi sp, sp, ±imm` in multiples of 16 within the declaration, and every
  `imm(sp)` access is inside `[-frame, 0)` and aligned. Memory through any
  other base is outside this increment and refused (fail closed; the span
  element rule follows).
- *The W-forms* (`addw`, `subw`, `sllw`, `srlw`, `sraw`, `mulw`, `addiw`,
  …) compute at 32 bits and sign-extend (`Oak.RiscV.addw_eq`); `slt`/`sltu`
  are comparison terms; division and remainder carry RISC-V's total
  semantics (a zero divisor gives all ones and the dividend, the signed
  overflow the dividend and 0 — `Oak.RiscV.div_zero` and its kin,
  `rv64Divide` in Go); `auipc` and calls are outside the verified subset
  (checked, trusted). The pseudo-instructions `mv li not neg negw sext.w seqz snez sltz sgtz
  j jr ret nop beqz bnez bgez bltz blez bgtz call` are the assembler's
  spellings of base encodings (`li` up to 32 bits as `lui`+`addiw`,
  `call` as `auipc`+`jalr` under one `R_RISCV_CALL_PLT`).
- *The encoder* (`asm/rv64_encode.go`) places the fields by name from the
  generated table (the permuted `jimm20`, `bimm12hi/lo`, `imm12hi/lo`
  forms); the ELF writer emits `EM_RISCV` objects (e_flags 0: LP64
  soft-float, no RVC) that link with `riscv64-elf-gcc -march=rv64im
  -mabi=lp64`; the C emitter guards the unit with `defined(__riscv) &&
  (__riscv_xlen == 64)` in GNU syntax and fails closed elsewhere.
- *The oracles*: `TestRV64EncoderAgreesWithGNUAs` encodes every mnemonic
  of the lane and compares words with `riscv64-elf-as`;
  `TestRV64QEMUDifferential` links four units into a bare-metal image and
  runs them under `qemu-system-riscv64 -machine virt` on edge and random
  inputs, comparing the machine's results with the verifier's concrete
  execution of the same units — the silicon-differential shape of the
  AArch64 lane with the emulator as the machine (no RISC-V silicon on the
  host). Both skip without the tools.

**Lanes and targets (landed with `90-backend.md` §2a).** The build's
target selects the lane: a unit applies when its lane is the target
architecture's; one unit per lane may realize a signature (`pick.arm64.oakasm`
beside `pick.rv64.oakasm`), and a unit of another lane yields to the Oak
fallback body or, without one, fails the build at compile time. The
fallback body is emitted under the negation of *its unit's* lane condition
(`!(defined(__riscv) && (__riscv_xlen == 64))` for an rv64 unit), the
companion object follows the target (ELF `EM_RISCV` with the lp64d float
ABI for a hosted RISC-V target, lp64 for freestanding), and `oak build
--target linux/riscv64` links the assembled unit into a static musl binary
through `zig cc` from any host.

**Span element memory (landed).** A `[]T`/`[*]T` parameter arrives as the
`a_i`/`a_{i+1}` pair with the `u32` length widened like any other `u32`
argument — sign-extended from bit 31 (`Oak.RiscV.widen`), so the raw
register compares correctly only against another widened `u32`. The
checker admits a bound from the normalized copy, the exact pair
`slli rX, a_{i+1}, 32` then `srli rX, rX, 32` (one definition of rX, so the
fact survives labels), against any index; or from the raw register
against an unmodified widened `u32` parameter (below). From there the guard facts
mirror the AArch64 lane, computed on straight-line code and forgotten
where paths meet (a label) and after a call: the fall-through of
`bgeu idx, lenN, exit` proves `idx < len` (`Oak.RiscV.index_guard`, and
`index_guard_lt32`: the index fits 32 bits, so the psABI's sign-extended
upper half of a `u32` index cannot pass the guard); `bgeu idx, K, exit`
against a constant register (`li`) proves `idx < K`; the fall-through of
`bltu lenN, K, fail` proves `len >= K` (the minimum-length fact);
`slli t, idx, s` carries the guard scaled by `2^s`
(`scaled_index_exact`: no wrap), and `add r, base, t` with `2^s` the
element size makes `r` the address of one element — a region of `2^s`
bytes, writable iff the span is; `r` may be the base register itself (the
write forgets the span, the region takes its place). GCC's shape for the
prelude's `oak_0index` at `-O1` is admitted as well: `bgeu idx, len` on the
*raw* pair, with both registers unmodified widened `u32` parameters (the
index a scalar, the length a span's), proves the low halves' order
(`index_guard_widened`: sign extension preserves the unsigned order of
two 32-bit values) and yields a *raw* index fact that addresses nothing
by itself; the fused zero-extend-and-scale `slli t, idx, 32` then
`srli t, t, 32-s` turns it into the scaled index (`widened_scale`:
`(widen i << 32) >> (32-s) = zext i << s`), from which `add` forms the
region as above. A raw guard on a register that is not a widened `u32`
parameter (a `u64`, a rewritten index or length), or scaled without the
zero extension, is refused. Memory through a register other than
`sp` is then admitted in exactly two shapes: inside a region
(`offset + width <= 2^s`), or at a constant offset below the proven
minimum length through the base itself, at the element width and a
multiple of it; a store needs a writable span; `ebreak` is the failure
arm's trap. The verifier resolves such a load to the element term — the
address `&v + K` names element `K / elem`, `&v + (idx << s)` element
`idx` — so `first(v) = v[0]` is proven and the QEMU differential's `vsum`
runs the element loop against the verifier's fixed memory.

**Loops over elements are proven (landed).** The loop summarizer executes
an RV64 body with the lane's own semantics, and the inductive coupling of
loop variables admits a 64-bit register carrying a 32-bit Oak variable
*widened*: `r = zext(x) + b` for a counter kept below `2^32` by the loop's
guard (`Oak.RiscV.zext_increment`, `lt_bound_ne_allOnes`), or
`r = sext(x) + b` for an accumulator the W-forms sign-extend
(`addw_sext`, `addw_sext_truncate`); the length normalization
`(len << 32) >> 32` folds to the length's zero extension. The element sum
`sum_rv` is thereby *proven equal at the bit level* to its Oak `while`
body, coupled as `i ↔ t0` (zero-extended) and `total ↔ t3`
(sign-extended) under the invariant `i <= len(v)`.

**The Sail oracle (landed).** The same differential units run under the
Sail RISC-V model's C emulator (`external/sail-riscv`, the ratified golden
model; `TestRV64SailDifferential`), the harness reporting through the
HTIF `tohost` device — device 1 for the console, device 0 to exit — which
the emulator locates by the ELF symbol. QEMU and Sail both agree with the
verifier's concrete execution on every input, so the term semantics are
now checked against two independent machines.

**The Sail bridge (landed, in two halves).** The Sail model's Lean export
(`sail --lean`) spells each instruction's `execute` as register plumbing
around a pure expression over the Sail Lean library's bit-vector
primitives and the model's prelude helpers. `spec/lean/Oak/SailRiscVBridge.lean`
restates those definitions verbatim — `asm/rv64_sail_bridge_test.go`
fails if they drift from the fetched library (lean-sail `v4`) or the
export — and proves that the expression the model computes for each
instruction the verifier decides is `Oak.RiscV`'s function of the same
register values: `addw`, `subw`, `sllw`, `srlw`, `sraw` (the
`execute_RTYPEW` result), `slt` and `sltu` (the `execute_RTYPE`
comparisons), and the six branch conditions of `execute_BTYPE`. The
register plumbing (`wX_bits rd <expression>`, `if taken then jump_to`) is
read off the generated definitions by inspection; the data semantics are
the theorems. The second half, `spec/lean-sail/`, states the theorems
against the export itself, imported as a lake dependency, so nothing is
restated there. It builds (2026-09-14) against the export of sail-riscv
497209b9 generated by Sail from git under lean-sail v5 — the last model
commit whose export compiles; the current one exports `vmem_types.sail`'s
type-level `root_level('v)` with unbound variables, and sail-riscv's own
Lean workflow is red for it — and it is the wider half: beyond the RTYPEW,
comparison and branch theorems it bridges the register ALU (`add`, `sub`,
`and`, `or`, `xor`, `sll`, `srl`, `sra` with the count the low six bits),
the immediate forms (`addi`, `andi`, `ori`, `xori`, `slti`, `sltiu`, the
immediate sign-extended), the shifts by immediate at both widths, `addiw`,
the multiplies `mul`, `mulw`, `mulh`, `mulhu` (`BitVec.ofInt` a ring
homomorphism, so the model's integer product truncated is the bit-vector
product, its high half the high half of the extended product), and the
divisions and remainders `div`, `divu`, `rem`, `remu` (the model computes
on `Int` with `tdiv`/`tmod` and spells the zero-divisor and overflow cases
out; `BitVec.toInt_sdiv`/`toInt_srem` and the bound `|a tdiv b| ≤ |a|`
carry them to Oak's totalized `sdiv`/`srem`), and their W forms through
the width-generic `divN`/`remN` — every integer instruction the
verifier's tables decide. Of the loads and stores the pure parts are
theorems: the effective address `rX rs1 + sign_extend imm`
(`ext_data_get_addr`), the alignment guard (`is_aligned_vaddr`, the
checker's multiple-of-width obligation), the loaded value's extension
(`extend_value`) and the stored data's truncation, against
`Oak.RiscV.effectiveAddress`, `loadValue`, `storeData`; the model's
address translation and memory access (`translateAddr`, `mem_read`,
`mem_write`, in the monad) are what the checker's bounds and the
verifier's flat element memory stand in for — an audited hop. 53
theorems in all. The generation
and build steps are in `spec/lean-sail/README.md`; the Go test builds the
project when the export is present and skips otherwise.

**F and D under LP64D (landed).** The floating-point file is a register
class of its own (`f0`–`f31`, `ft*`, `fs*`, `fa*`); the generated table
gains riscv-opcodes' `rv_f`, `rv64_f`, `rv_d`, `rv64_d` (127 encodings in
all), with the `rs3` field of the fused multiply-adds and the `rm` field
of the arithmetic and conversions — a trailing rounding-mode operand
(`rne`, `rtz`, `rdn`, `rup`, `rmm`, `dyn`) or, absent, `dyn` as GNU as
encodes it, and `rne` for the three exact conversions (`fcvt.d.w`,
`fcvt.d.wu`, `fcvt.d.s`) as GNU as encodes those. The contract is LP64D:
`f32`/`f64` parameters in `fa0`–`fa7` in declaration order independently
of the integer file, the result in `fa0` (`Oak.RiscV.lp64dBinding`,
`lp64dBinding_kinds`, and distinctness decided exhaustively for every
list of kinds up to the contract's width); `fs0`–`fs11` carry the
save/restore-from-the-same-slot obligation through `fsd`/`fld` on the sp
frame; `ft0`–`ft11` and the `fa` registers are clobberable; floating-point
memory is frame memory only. A unit touching the floating-point file is
checked and *trusted* — the verifier's terms are integers — and it needs
an lp64d toolchain: the hosted RISC-V targets carry it (their companion
object declares lp64d), and the stitcher refuses such a unit for the
freestanding RISC-V target, whose default processor is soft-float, naming
the alternative. Every F/D mnemonic agrees with `riscv64-elf-as
-march=rv64imfd -mabi=lp64d`, and the QEMU and Sail differentials carry an
`f64` unit (`fmul`, `fadd`, `fsub`, `fdiv`, `fsgnjx`, `fsqrt`, constants
through `fmv.d.x`) whose expected results are Go's IEEE-754 arithmetic:
both machines agree on every input, subnormal and overflowing ones
included; the harnesses enable the FPU (`mstatus.FS`) before calling in.

**The vector extension as checker state (landed).** The vector file is a
register class of its own (`v0`–`v31`), every register caller-saved and
clobberable (`clobber v1`), readable once written on the path. The
generated table gains the subset of riscv-opcodes' `rv_v` the strip-mining
idiom needs (20 encodings: `vsetvli`/`vsetivli`, `vle8.v`/`vle32.v`,
`vse8.v`/`vse32.v`, `vadd`/`vsub`/`vand`/`vor`/`vxor`/`vminu`/`vmaxu` `.vv`,
`vmv.v.x`, `vmv.x.s`, `vredsum.vs`, `vmseq.vv`, `vmsne.vx`, `vmerge.vvm`,
`vcpop.m`), unmasked, with the vtype spelled in full — `e8|e16|e32|e64,
m1, ta|tu, ma|mu` — so the configuration the checker tracks is the one the
author wrote. The configuration is straight-line state: `vsetvli` (or
`vsetivli`) sets the SEW and what is known of the AVL; every other vector
instruction needs one in effect, and a label or a call forgets it (the
psABI preserves neither `vl` nor `vtype`, so a strip-mining loop re-issues
`vsetvli` at its head — the same rule the simd realizations follow). A
vector load or store moves `vl` elements of the configured width from its
base, and `vl ≤ AVL` on every legal implementation (RVV 1.0 §6.3,
`Oak.RiscV.vsetvlOK`; QEMU's and Sail's `min(AVL, VLMAX)` is one,
`vsetvl_min_ok`). The checker admits it through a bound span base when the
AVL is the span's normalized length, or an immediate within a proven
minimum length (`immediate_access_in_bounds`); and through a guarded
element address `&v[idx]` when the AVL register holds `len - idx` —
`sub avl, len, idx` under the guard `idx < len`, a *remaining-count fact*
— over the same index at the same write generation the address was formed
from: `idx + vl ≤ idx + (len - idx) = len` (`strip_access_in_bounds`), and
the loop advances (`strip_progress`). Element width and SEW agree, and a
store needs a writable span. **Masks and groups (second increment).** A
maskable form takes a trailing `v0.t` (`vm = 0`): the checker reads `v0`,
and the bound is unchanged, since the masked-off elements are a subset of
the vl the unmasked access already covers (`masked_access_in_bounds`).
`vsetvli` with `m2`, `m4`, or `m8` makes every vector register operand a
group of LMUL registers aligned to LMUL (RVV 1.0 §3.4.2,
`group_within_file`): every register of the group is read or written, so
a group must be wholly clobbered before it is written and an unaligned
group is a finding; mask destinations and mask sources (the comparisons'
`vd`, `vcpop.m`'s source, `v0`) stay single registers. **Fractional LMUL
(fourth increment)**: `mf2`, `mf4`, and `mf8` are admitted — the checker
keeps LMUL in eighths, a fractional group is one register
(`Oak.RiscV.groupOf`), the ratio `SEW / LMUL` must stay within `ELEN = 64`
(`e64` needs `m1`, `e32` at least `mf2`, `e16` at least `mf4`, `e8` any;
otherwise the configuration would be reserved, `fractional_within_elen`),
widening from a fractional LMUL doubles the eighths and stays in one
register until `m1` (`wide_group_fractional`), and an extension's source
group below `mf8` is refused; the differentials carry the `[]u32` sum
loaded at `e32/mf2`, widened to `e64/m1`, and reduced there. **Vector
floating point (fifth increment, 2026-09-14).** The table gains
`vle64.v`/`vse64.v` and the floating-point forms `vfadd.vv`, `vfsub.vv`,
`vfmul.vv`, `vfmacc.vv` (spelled `vd, vs1, vs2`; the accumulator `vd` is
read and written), `vfmv.v.f`/`vfmv.f.s` (an `f` operand class: the F
register the scalar crosses through), `vfcvt.f.xu.v`, and the *ordered*
reduction `vfredosum.vs` — float addition is not associative, so the
unordered `vfredusum.vs`, whose grouping is implementation-defined, is
outside the table; the ordered form folds a strip left to right from the
scalar it is handed, and a strip-mining loop that hands each strip the
previous result computes the sequential fold over the whole span
whatever `vl` each `vsetvli` chose (`Oak.RiscV.ordered_strips_fold`). The
checker requires `e32` or `e64` under a floating-point form
(`floatSewOK`: Zve32f/Zve64d; `e16` would be Zvfh), reads and writes the
F operands under the F lane's rules (bound, clobbered, or written), and
treats element-0 operands as single registers whatever the LMUL — a
reduction's scalar input and result and `vmv.x.s`/`vfmv.f.s`'s source
(RVV 1.0 §14, §16) — so a read of a group's upper register after a
reduction is a finding. The differentials carry `q = x·k + (x − k)²` per
element (`vfcvt`, `vfsub`, `vfmul`, `vfmacc` with one rounding) folded in
order into an f32 sum; QEMU and Sail agree with Go's float32 arithmetic and
an exactly rounded fma. **Widening (third increment).** `vwaddu`/`vwadd`/`vwsubu`/`vwsub`/
`vwmulu`/`vwmul .vv` write `2*SEW` elements into a `2*LMUL` group,
`vzext.vf2`/`vsext.vf2` read a half-width source group, `vnsrl.wi` reads a
`2*LMUL` source, and `vle16.v`/`vse16.v` move 16-bit elements: each
operand's group is its EMUL's size, aligned and wholly clobbered; a
destination group that overlaps a source group is refused (the ISA's
overlap rule, fail-closed), as is widening past 64-bit elements or a wide
group past the file (`wide_group_within_file`, `widening_within_64`). The
differentials carry the u32 elements multiplied into u64 products and
reduced at e64/m2. A vector unit is checked and
*trusted* — the vector state is outside the term language, as the
floating-point file is — and its inline realization scopes
`.option arch, +v` to the unit so any host assembler accepts it. Every
mnemonic agrees with `riscv64-elf-as -march=rv64imv`; the QEMU
(`-cpu rv64,v=true`) and Sail (V "Full") differentials carry the
strip-mined `[]u32` sum, expected from Go's wrapping arithmetic, with the
vector unit enabled (`mstatus.VS`) beside the FPU; and `TestRV64VectorChecker`
holds the rejections — no configuration, configuration lost at a label or
across a call, width against SEW, an AVL that is not the remaining count,
the index rewritten between the address and the count, an unclobbered
vector register, a store into a view, an immediate past the minimum, an
unaligned group, a mask register never written, a group not wholly
clobbered, `e64` at `mf2` — and the differentials carry the masked
strip loop at LMUL=2 (the sum of the elements that differ from `k`,
under `mu` so the accumulator's masked-off lanes stay zero).

**RVC (landed).** Under `option rvc` a function is encoded with the C
extension's 16-bit forms wherever one exists and the operands fit — the
compressed register set `x8`–`x15` where a form names three bits, the
6-bit signed immediates (`Oak.RiscV.imm6_round_trip`), the scaled and
bounded offsets of `c.lw`/`c.ld`/`c.sw`/`c.sd` and their `sp` forms
(`scaled_offset_exact`, `lwsp_offsets`, `ldsp_offsets`), `c.addi16sp` and
`c.addi4spn` for the frame, `c.mv`, `c.add`, the `x8`–`x15` arithmetic,
`c.j`, `c.jr`, `c.jalr`, `c.beqz`/`c.bnez`, `c.ebreak`, `c.nop`; a 32-bit
`li`'s `lui` and `addiw` halves compress on their own; `call` never does.
The choice is GNU as's — compress whenever a form exists and fits — so the
bytes agree with `riscv64-elf-as -march=rv64imc` on every spelling
(`TestRV64RVCEncoderAgreesWithGNUAs`, which also holds a branch beyond the
compressed range). Branches and jumps take their size from the layout: the
function starts as four-byte instructions and shrinks each branch whose
offset fits until nothing changes, so label arithmetic converges with the
sizes. The checker and the verifier see the base instructions and are
unchanged; the object carries `EF_RISCV_RVC`; the QEMU and Sail
differentials run the strip-mined sum compressed. A compressed function
holding an odd number of 16-bit instructions ends on a half word, so the
object writer pads to the next entry in `nop` words closed by one `c.nop`
(`Oak.Assembler.gap_reaches`, `pad_halfwords_reaches`) — a word-sized pad
alone would never reach the boundary (`pad_words_misses`).

**The processor decides (landed).** The compiler reads the RISC-V
extensions of `--cpu` (`target.CPUFeatures`: `+c`/`+v` on a zig-style name
such as `generic_rv64+m+a+c+v`, or the letters of an ISA string such as
`rv64gcv`; a named processor without them carries none; the freestanding
default `generic_rv64+m` has neither; a hosted RISC-V target assumes its
toolchain's `rv64gc`). A unit that uses the vector file is refused unless
the processor has V, naming `--cpu ...+v`; and unless a unit spells
`option rvc` or `norvc` itself, its native encoding compresses exactly
when the processor has C — the same choice the C toolchain's assembler
makes for the inline realization under that `-mcpu`, so the two
realizations of a unit carry the same instruction sizes
(`compiler/e2e_rv64_cpu_test.go`).

**The native backend's RV64 lane (first increment landed; `nativegen/rv64.go`).**
The compiler's own output joins the units on this lane: `oak build --native
--target linux/riscv64` (or `freestanding/riscv64`) lowers a type-checked Oak
function of the fixed-width integer subset to an asm function of the rv64
lane — the object an `.rv64.oakasm` unit yields — so the seam checker
above holds it to the LP64 contract, the callee-saved obligation, the
frame, and the comparison-branch rule (a finding is a backend bug and
rejects the compilation), the verifier proves it equal to its Oak body
where the term language reaches (a mismatch rejects), the encoder and the
ELF writer realize it in the companion object, and the Oak body stays as
the portable realization under `!(defined(__riscv) && (__riscv_xlen ==
64))`. The subset is the AArch64 lane's first increment: parameters,
locals, and results of the fixed-width integers and `Bool`; literals;
wrapping `+ - * & | ^`; `/` and `%` with a zero divisor trapping through
`ebreak` and `MIN / -1`, `MIN % -1` as the ISA's total division gives them
(the C helpers' values); shifts whose count at or beyond the width traps;
comparisons; short-circuit `&&`/`||`; `!`, `-`, `^`; the widening
constructors and `trunc`/`bits`; the Bool conditional; typed locals and
assignment; `while`/`break`; `assert`; calls with scalar signatures through
`call`; a tail self-call as a loop. Every value is a 64-bit register in the
psABI's canonical form, which is what the W-form instructions produce: a
32-bit value sign-extended from bit 31 whatever its signedness (so
`addw`/`mulw`/`divuw`/`sllw`/… keep the form, `and`/`or`/`xor` of two
canonical values are canonical, and `sltu` orders two canonical u32 values
as the unsigned values order — sign extension is monotone on each half of
the range and keeps the halves apart), a narrow unsigned value
zero-extended, a signed one sign-extended; a `u32` widened to 64 bits is
the one conversion that moves bits (`slli 32; srli 32`), a 64-bit value
narrowed to 32 is `sext.w`. Expressions evaluate into `t0`–`t6` as an
operand stack spilled to frame slots around `call`; variables live in
`s1`–`s11` in declaration order, saved in the prologue and restored before
`ret`, with frame slots past eleven; parameters bind at `a0`–`a7` (a narrow
one arrives canonical: the psABI widens by the type's sign to 32 bits and
sign-extends, which is what the verifier's binding models) and the result
leaves in `a0`; `ra` is saved at the frame's base when the body calls; a
comparison in a condition branches on its two registers directly. A
constant beyond `li`'s 32 bits is its two halves — `li hi; slli 32; li lo;
add` — with the high half adjusted for the low half's sign. Landed with it:
the checker takes a label's displacement from the branches that reach it
when no path falls through (the trap block after `ret`), and refuses a
label reachable only by a later branch, as the AArch64 checker does; the
encoder writes the zero-operand words (`ebreak`, checked against GNU as);
and both lanes type a negated literal by its context, as the checker's
literal rule does — the verifier caught the lane reading `i64(-5000000000)`
at the negation's recorded 32-bit width, a mismatch that rejected the
build before any test ran. Executed (`compiler/e2e_native_rv64_test.go`): the AArch64 lane's
twelve-function corpus and a second corpus of what the canonical form makes
delicate — a 64-bit constant with bit 31 of its low half set, 16-bit
arithmetic and negation, variable shift counts, unsigned 32-bit and 64-bit
division and remainder, `>`/`<=` at the 32-bit sign boundary in both
signednesses, `||`, thirteen variables (frame slots), calls nested in
arguments, the u32 → u64 widening of a value with bit 31 set, truncations,
`^`, a negative 64-bit constant — lowered entirely by the backend, thirteen
of the second corpus's functions **proven** at the bit level against their
Oak bodies (`mix`, `byte_sum`, `clamp8`, `between`, `widen`, `narrow` of
the first; the u16 product agrees on every witness, the rest are trusted
for their calls, variable shift counts, and divisions), and run to their
expected exits under `qemu-system-riscv64`
(`-M virt`, the Oak companion object linked beside the C shell by zig into
a bare-metal image whose harness prints `oak_main`'s result over the UART
and lands an `ebreak` in a machine-mode handler), with the C backend alone
as the oracle and a failing assertion trapping; the hosted build runs under
user-mode QEMU where one is installed (the CI cross-targets job), and the
same second corpus runs through the AArch64 lane on an arm64 host. Loops
and callers are trusted on this lane as on the other (the verifier's
budget, `call`); the later increments of the AArch64 lane — spans and
views, owned arrays, records, unions, floating point — are the lane's next
steps, in that order.

**RV64 lane, second to fourth increments — spans, owned arrays, floating
point (landed).** *Spans and views* bind as the LP64 pair; the prologue
normalizes each length once into an argument register past the parameters
(`slli n, aL, 32; srli n, n, 32`, written exactly once so the checker
carries the fact across labels), and every element access is the checker's
guarded idiom right before the memory instruction: the index zero-extended
(a canonical u32 is sign-extended; the guard compares 64-bit values), `bgeu
idx, n, trap`, `slli` by the element's log, `add` to the bound base, then
`lw`/`lh`/`lhu`/`lb`/`lbu`/`ld` (or `sw`/`sh`/`sb`/`sd` through a writable
span) at offset 0 — so an index at or past the length traps as `oak_0index`
does and the checker's own rule admits the access. `len(v)` is `sext.w` of
the normalized length. A span kernel is a leaf on this lane for now: a
call clobbers the bound pair and the checker keys the span's facts on it
(the AArch64 lane's parking of pairs in callee-saved registers is the
next port). *Owned arrays* occupy whole frame slots, zero-filled through
the zero register or stored element by element from a literal; a literal
index addresses its slot through `sp`; any other index goes through the
array's frame address under a constant guard — `addi b, sp, off; li k, N;
bgeu idx, k, trap; slli idx, idx, s; add idx, b, idx` — and `view(&buf)` /
`span(&buf)` hand a callee the {frame address, N} pair. The checker gained
the matching facts: `addi rD, sp, imm` records an entry-relative frame
address, and `add rE, rD, t` over a frame address with `t` a guarded,
scaled index below a constant K makes `rE` a writable element region when
every one of the K elements lies inside the declared frame and the base is
aligned to the element (`TestRV64SpanMemoryChecker`: the accepted array,
and the rejections past the frame, without a guard, at the wrong scale);
floating-point loads and stores through a region are admitted like integer
ones. *Floating point* under LP64D: `fa0`–`fa7` carry f32/f64 parameters
and `fa0` the result by their own count, expression temporaries live in
`ft0`–`ft11`, variables in `fs0`–`fs11` saved with `fsd` and restored with
`fld` under the checker's obligation; literals travel as their IEEE bit
pattern through the integer file and `fmv.d.x`/`fmv.w.x` (an f32 NaN-boxed);
`+ - * /` and negation are `fadd`/`fsub`/`fmul`/`fdiv`/`fsgnjn` (nothing is
contracted); comparisons are the quiet `feq`/`flt`/`fle` into an integer
register, `!=` the complement of `feq` and `>`/`>=` with the operands
swapped, so an unordered pair is unequal and neither below nor above, as
C reads them; the precisions convert through `fcvt.d.s`/`fcvt.s.d`,
integers to floats through `fcvt.d.w`/`wu`/`l`/`lu`, `bits` through `fmv`;
`iN_saturating_fM` is `fcvt` with `rtz` (which saturates at the register)
multiplied by the `feq x, x` bit, since the ISA sends NaN to the largest
positive value and the helper to 0, then clamped to a narrow target with
compare-and-branch selects; `iN_trunc_fM` traps on NaN (`feq x, x`) or
outside the target's open interval (`flt`/`fle` against the bounds) before
converting; `sqrt`, `abs`, `min_num`, `max_num`, and `fma` are `fsqrt`,
`fsgnjx`, `fmin`, `fmax`, `fmadd` (the ISA's fmin/fmax are IEEE minNum/
maxNum: the NaN-propagating `min`/`max` and the rounding intrinsics have
no single instruction and stay with C). A call's floating-point result is
readable in `fa0` as its integer result is in `a0` (the checker sees no
callee signature). The freestanding target compiles soft-float, so a
body touching floating point stays with the C backend there, with the
reason. Executed under QEMU against the C backend: the AArch64 lane's
span corpus (an index at the length traps), its array corpus without the
float function (an index at the array's length traps), and its whole float
corpus — fourteen functions including `main`, lowered for
`linux/riscv64` and run on the bare machine under lp64d with the FPU
enabled by the start code, the out-of-range `trunc` trapping. The
guarded element load is proven; the loops are trusted on this lane
(the verifier's loop coupling recognizes the AArch64 shapes — porting
the recognizer is open), floats are trusted as on AArch64.

**RV64 lane, fifth and sixth increments — record locals, tagged unions
(landed).** A declared record type is placed by `semir.RecordLayoutWithSpec`
exactly as the C backend asserts it (the shared placement of the AArch64
lane); a local occupies whole 8-byte frame slots, a literal's fields
evaluate before the name is bound and store at their offsets and widths
(a Bool field as the 4-byte enum through `sw`/`lw`), `p.f` loads at the
field's width and extension (`lw`/`lh`/`lhu`/`lb`/`lbu`/`ld`, `fld`/`flw`),
whole-record copies move the exact bytes in the widest units both offsets
are aligned to (the checker requires every `imm(sp)` access naturally
aligned), nested records and scalar array fields are places in the same
frame. A tagged union is the synthetic record of `semir.TaggedUnionLayout`
— the u32 tag at 0, payloads at the union's offset — built with every byte
zero first, the tag stored, the payload at its field; a `match` loads the
tag once and compares per arm (`li k, tag; bne tag, k, next`), binds a
scalar payload into a variable and a record payload into a fresh copy, and
falls off every unmatched arm into the trap block (the checker proved
exhaustiveness); a scalar scrutinee matches literal patterns the same way;
a record-valued match (a Bool conditional over variants) lands every arm in
one temp. Records and unions do not cross calls on this lane yet — the
psABI's composite rules and the checker's composite binding are the next
increment — so a record parameter, result, or argument leaves the function
to the C backend. Executed under QEMU against the C backend: the AArch64
lane's record corpus (lp64d, for its f64 field) and a union corpus over
locals — variants with scalar and record payloads, value and statement
matches with payload bindings and a wildcard, a record-valued conditional,
a literal-pattern match, reassignment — the latter also through the
AArch64 lane on an arm64 host.

**RV64 lane, seventh increment — spans in functions that call (landed).**
A span or view parameter arrives in its argument pair, which a `call`
clobbers; the lowering of a function that calls parks the base, the raw
length, and the normalized length in three callee-saved registers in the
prologue (`mv sB, aB; mv sL, aL; slli sN, sL, 32; srli sN, sN, 32`, saved
and restored with the variables) and walks the span from there, and a span
parameter passed on to a callee moves its parked pair into consecutive
argument registers. The checker follows the copies with facts that
separate a span's *identity* from a register's *liveness*: `mv rD, aB`
over a bound base makes `rD` a base of the same span, `mv rD, aL` over a
raw length (or a copy of one) a raw length the normalization pair may
read, and a normalized or half-normalized copy names its span by the
bound raw length register — a name, not a live dependency, since a
span's length never changes — so it survives the call that clobbers
`a0`–`a7` and stays across labels when its own register is written once
(a restore `ld sK, imm(sp)` is not a definition the body reads and does
not count; it forgets the register's facts instead). What does not
survive: the facts of every caller-saved register at a call (a pair
parked there is gone — reading the callee's result in `a0` as a base is
refused), and a clobbered raw register normalizes nothing further
(`rawDead`), so `slli t, a1, 32` after a call proves no length.
`TestRV64SpanMemoryChecker`: the parked pair walked after a call is
accepted; the bound base after a call and a clobbered raw length
normalized are refused. Executed under QEMU against the C backend: the
AArch64 lane's span-call corpus — a view forwarded twice with `len` read
after the calls, a store loop calling a helper for every element, two
views parked in six callee-saved registers with a leaf called before and
inside the loop.

**RV64 lane, eighth increment — records and unions across the call
boundary (landed).** The LP64 psABI's integer calling convention, as the
C compiler applies it: a record or union of up to 16 bytes travels as
`ceil(size/8)` consecutive argument registers, each an 8-byte chunk of its
memory image (`Point {x: i32, y: i32}` is one, `Pair {lo, hi: u64}` two),
a larger one by reference to a copy the caller owns; a result of up to 16
bytes comes back in `a0` (and `a1`), a larger one is written into the area
whose address the caller passes as a *hidden first argument* in `a0`, the
declared parameters following in `a1`… (where AAPCS64 spends `x8`). The
lowering stores a parameter's chunks into its record local in the
prologue (or copies the referenced record in, whole words then a 4/2/1
tail), loads a record argument's chunks from its local (or copies it into
a fresh temp and passes `addi aN, sp, off`), places a record result by
loading its chunks into `a0`/`a1` or copying into the area through its
address parked in a callee-saved register (a call clobbers `a0`), and
stores a callee's chunks into the temp that receives them. Records with
floating-point fields stay with the C backend (the hardware floating-point
convention passes them in `fa` registers; the AArch64 lane refuses HFAs the
same way). The checker's contract gained the composite rules: a record
parameter binds `aN` (or `aN, aN+1` for two chunks; a by-reference one
`aN` alone, which becomes a readable region of the record's size), a
two-chunk result may write `a1` and must before `ret`, the hidden result
pointer binds `a0` as a writable region and shifts the parameters, a
region in a register written once survives labels and calls (the parked
area), `mv` copies a region, and `a1` is readable after a call exactly
when the backend recorded the callee as returning two chunks
(`asm.Function.TwoChunkResults`, from the program's signatures — the
checker sees no callee signature; after any other call `a1` stays dead).
`TestRV64CheckerComposites`: one and two chunks in and out, a by-reference
read, the result area written, a two-chunk callee's `a1` read; refused: a
two-chunk record bound alone and the converse, a second chunk not
written, a store through the reference, accesses past the reference and
past the result area, `a1` after an unknown callee. Executed under QEMU
against the C backend: the AArch64 lane's record-ABI corpus (one- and
two-chunk records in and out, a 24-byte record in by reference and out
through the hidden pointer, a record argument that is a call's result, a
record result chosen by a condition) and its union corpus (unions as
parameters and results, matched by the caller on the call itself), every
function lowered natively.

**RV64 lane, ninth increment — the loop recognizer (landed).** The
verifier's loop recognizer (§8) admits this lane's shapes: an exit test
whose branch is preceded by one data-processing instruction setting up a
comparison operand (`sext.w t0, len` or `li t0, k` — the ISA compares in
the branch, so the native backend spells the exit that way), `ebreak` as
the trap block a guard inside the body branches to, a byte element
addressed by the unscaled index, and the setup register dropped from the
loop-carried set (it holds no value the loop carries). The coupling
already knew the lane's widenings (a 64-bit register carrying a 32-bit Oak
variable zero- or sign-extended). With that, the native backend's RV64
loops are proven as the AArch64 ones are: `sum`, `byte_total`, and
`count_down` couple inductively (`acc↔s1, i↔s2` under `i ≤ len(v)`), the
guarded element load `at` is proven, and `fact` agrees on every witness
(its 64-bit product's continue-condition proof exceeds the budget on both
lanes). Loops with `break` (an unconditional jump out of the body) and
bodies addressing owned arrays through a frame address stay trusted on
both lanes. `OAK_VERIFY_TRACE=1` prints each failed coupling attempt with
the two sides' terms.

**RV64 lane, tenth increment — the fixed vectors (landed 2026-09-14;
`nativegen/rv64_simd.go`).** The native backend lowers `simd.U8x16`/
`U16x8`/`U32x4`/`U64x2` on this lane when the processor carries V
(`93-simd.md` §1.4 "The RV64 lane"): one LMUL=1 register per vector under
a `vsetivli` the lowering emits before every vector instruction group,
`v8`–`v15` the operand stack, sixteen-byte frame slots for locals and
call spills. The checker gains what the lowering needs. **The slack
guard**: `li k, K; bltu len, k, trap` proves `len ≥ K` (the span's minimum
length, as before); `sub t, len, k` (or `addi t, len, -K`) under that
minimum records `t = len − K` (`deriveSlack` — the subtraction cannot
wrap); `bltu t, idx, trap` then records `idx + K ≤ len` on the
fall-through (an index fact with slack K, `Oak.RiscV.slack_guard`); the
element address `base + (idx << s)` formed from it is a region K lanes
deep, and a vector access through it with an immediate AVL at most K is
in bounds (`slack_access_in_bounds`, `slack_vector_in_bounds`). A slack
narrower than the AVL is refused. **Frame vectors**: a vector access
through a frame address (`addi t, sp, off`) with an immediate AVL of K
elements is admitted when the K·SEW bytes lie inside the declared frame
at an aligned entry-relative address (`frame_vector_in_bounds`); a
register AVL through the frame is refused. **The table** gains
`vssubu.vv`, `vsrl.vx`, `vmslt.vx`, `vmsltu.vx`, `vrgather.vv`,
`vslideup.vi`, and `vslidedown.vi` (208 encodings, GNU as agreement for
each, masked and unmasked); the gather's and the slides' destinations
must not overlap their sources (RVV 1.0 §16.3, §16.4, fail-closed), and
the less-than masks are single registers like the other comparisons. The
differentials carry `vslack` — the four elements at a guarded index summed,
or zero when the span is too short — under QEMU and Sail against Go. The
units are checked and trusted: the RV64 verifier's terms do not yet reach
the vector file.

**RV64 lane, eleventh increment — the float vectors (landed 2026-09-14;
`nativegen/rv64_simd.go`).** `simd.F32x4`/`F64x2` lower on this lane under
`e32`/`e64` configurations on a hard-float processor with V (`93-simd.md`
§1.2a): `splat` → `vfmv.v.f`; `add`/`sub`/`mul`/`div` → `vfadd`/`vfsub`/
`vfmul`/`vfdiv .vv`; `fma` → `vfmacc.vv` into the addend's register (one
rounding); `sqrt` → `vfsqrt.v`; `neg`/`abs` → `vfsgnjn`/`vfsgnjx .vv` of a
value with itself; `min`/`max` → `vfmin`/`vfmax .vv` (IEEE minimumNumber/
maximumNumber: `-0.0` below `+0.0`, a NaN operand suppressed) with the
catalog's NaN propagation restored lane by lane — `vmfne.vv v0, x, x`
marks `x`'s NaN lanes and `vmerge.vvm` puts `x` back there, for each
operand (`Oak.Simd.rvvMinMax`, `rvvMinMax_nan`, `rvvMinMax_numbers`);
`extract` at a literal lane → `vslidedown.vi` then `vfmv.f.s`; `insert`
at a literal lane → `vid.v`, `vmseq.vx` against the lane, `vfmerge.vfm`;
`reduce_add` → the specification's pairwise tree `(l0 + l1) + (l2 + l3)`
as two slide-and-add steps, `t = x + slide(x, 1)` then `(t + slide(t,
2))[0]` (`Oak.Simd.rvv_reduce4`, `rvv_reduce2`; the slides read the
register's tail past `vl` into lanes the result never reads), never
`vfredosum`'s sequential fold; loads and stores through `[]f32`/`[*]f64`
spans under the slack guard and through frame addresses as the integer
vectors. **The table** gains `vfdiv.vv`, `vfsqrt.v`, `vfmin.vv`,
`vfmax.vv`, `vfsgnjn.vv`, `vfsgnjx.vv`, `vmfne.vv`, `vid.v`, `vmseq.vx`,
and `vfmerge.vfm` (218 encodings, GNU as agreement for each, masked and
unmasked); the float forms need `e32`/`e64`, `vmfne.vv`'s and `vmseq.vx`'s
destinations are single mask registers, `vfmerge.vfm` takes its mask
from `v0` like `vmerge.vvm`. The differentials carry `vfpair` — four `u32`
elements converted, divided by `k`, negated and made absolute, rooted,
the NaN-propagating minimum against `1.0`, `2.0` inserted at lane 1, and
the pairwise tree — under QEMU and Sail against Go's `float32`
arithmetic; the float corpus (`compiler/e2e_native_rv64_float_simd_test.go`)
runs under QEMU at VLEN 128 and 256 beside the C backend. Left to the C
backend on this lane: vectors in signatures (the LP64 lane-array
contract; an `_rvv_abi` entry with a converting shim is the design, as
the AArch64 lane's `_neon_abi`), records or arrays of vectors, a
non-literal shift, `prev`, `extract`, or `insert` count, and the
ctz/popcount helpers.

**RV64 lane, twelfth increment — vectors across the call boundary (landed
2026-09-14; `nativegen/rv64.go`, `codegen/codegen.go`).** A function whose
signature carries a fixed vector lowers on the RV64 lane under the RVV
psABI's vector calling convention: its native entry is the Oak name
suffixed `_rvv_abi` (`asm.VectorEntrySuffix`, the AArch64 lane's
`_neon_abi`), vector parameters arrive in `v8`–`v23` in declaration order
— a file of their own beside `a0`–`a7` and `fa0`–`fa7`
(`Oak.RiscV.lp64dBinding` with the vector kind, `lp64dBinding_vector`,
`vectorArgReg_within`, and distinct registers decided for every list of
up to six parameters over the three files) — and a vector result leaves
in `v8`. The generator binds each vector parameter whole and stores it to
its frame slot in the prologue, moves a vector result to `v8` (`vor.vv`
over the whole register), and at a call spills every live vector
(the operand stack `v8`–`v15` is the argument file) before reloading the
vector arguments from their slots straight into `v8`, `v9`, …, copying a
vector result out of `v8` into a fresh register before the spills reload;
a call that passes or receives a vector clobbers `v16`–`v23` too. The C
backend's lane-array struct crosses a C call in the integer registers,
so the C emitter defines the Oak name as a converting shim over the entry
under `defined(__riscv_vector)`: each vector argument is
`__riscv_vle{8,16,32,64}_v_*m1( arg.lanes, lanes )`, the entry's
prototype spells `vuint8m1_t`/`vfloat32m1_t` parameters and result (the
compiler's vector calling convention for such prototypes: `v8`–`v23`, a
result in `v8`, every vector register caller-saved), and a vector result
is stored back with `__riscv_vse*`; the Oak fallback body serves where
the entry's types do not (no V). The checker binds `bind v8 = a` in
declaration order (v8–v23; a wrong register, an integer register, or an
unbound parameter is a finding), a bound register is readable on entry,
a fixed-vector result must be written to `v8` before `ret`, and `v8` is
readable after a call as `a0` and `fa0` are. The verifier binds the
lanes `p[k]` into the parameter's register, reads a vector result from
`v8` one 64-bit half at a time (the AArch64 lane's `v0`), and takes a
vector-contract callee at its Oak body through the suffixed entry name
— vector arguments read from `v8`–`v23`, the callee's lanes written to
`v8`, the vector file and configuration forgotten across the call — so
`doubled_mask` and `scaled` are proven through their calls to
`double_it_rvv_abi` and `scale_rvv_abi`, which are proven on both
halves (`compiler/e2e_native_rv64_simd_test.go`,
`compiler/e2e_native_rv64_float_simd_test.go`, exit 42 under QEMU with V
at VLEN 128 and 256 and under the C backend alone;
`asm/rv64_vector_test.go`, `asm/rv64_verify_vector_test.go`). With this
the RV64 lane lowers every function of the AArch64 simd corpora but the
`ctz`/`popcount` helpers (no Zbb), and the two lanes' native backends
stand at parity on the fixed vectors.

**RV64 lane, thirteenth increment — IEEE `min`/`max` (2026-09-14).** Oak's
`min`/`max` (754-2019 minimum/maximum: a NaN operand yields NaN, `-0.0`
below `+0.0`) had no single F/D instruction on RISC-V — `fmin`/`fmax` are
the number-selecting minNum/maxNum — and stayed with the C backend. They
now lower as `fmin`/`fmax` behind two NaN tests (`rvMinMax`: `feq` of each
operand with itself is false exactly on a NaN, which is then kept as the
result), the scalar form of the mask merge the vector lowering uses. The
verifier proves both against the Oak body up to the NaN payload (`least`,
`most` in the shared float corpus, `compiler/e2e_native_float_test.go`,
proven on both lanes), and the AArch64 lane's `fmin`/`fmax` stay the one
instruction they were.

**RV64 lane, fourteenth increment — `subslice` (2026-09-16;
`nativegen/rv64.go` subsliceInto, `asm/rv64_check.go` deriveSpan,
`Oak.Subslice`).** The lane left every body with a span local or a span
argument built by `subslice(v, start, n)` to the C backend ("the span
local field from subslice(...)"), while the AArch64 lane lowered the
derived pair since its ninth increment. The lane now lowers the C helper's
check over the zero-extended start and count — `bltu norm, start, trap`
(start > len), `sub rest, norm, start`, `bltu rest, n, trap` (n > len -
start) — then the base advanced by the start scaled to the element size
(into a fresh register: the guards' facts are keyed by the start register)
and the count copied by one write into the length register, callee-saved
for a local, scratch for an argument. The checker follows the idiom as
the AArch64 checker follows its own: the first guard proves start ≤ len
over a normalized length, the subtraction under it forms len - start, the
second guard proves n ≤ len - start, and the add over the span's base with
the scaled start derives the span whose length register is n — which is
also its own normalized length, since a count the guard admitted is at
most len - start, below 2^32 (`Oak.Subslice`: every index below n names an
element of the original span, a re-slice composes, and the count is below
the width). The derived facts die with a write to any register involved,
at labels, and at calls, so the length register must be written once for
a derived span used inside a loop. The AArch64 corpus (`fields`,
`clear_middle`, `edge`) lowers whole and runs on the bare machine under
QEMU with the C backend's exit code
(`compiler/e2e_native_rv64_subslice_test.go`; `asm/rv64_subslice_test.go`);
the verifier trusts the derived spans' bodies on both lanes as before (a
derived base is not a span parameter to the summary).

**Executables linked by the Oak assembler (landed; `asm/executable.go`,
`oak build --link oak`).** A program whose every body the native backend
lowered links into a final ELF64 executable here on Linux and the
freestanding boards (on darwin/arm64 into a Mach-O executable, below),
with no system linker and no C toolchain: `Compilation.EmitExecutable`
refuses — naming the functions — unless every Oak function with a body
that `main` reaches was lowered natively (see "Entry reachability for
executables" below) (and the program declares `main`, no globals, and
no extern bindings: a natively linked program has no C to provide
them), then encodes the
functions and lays them out after a `_start` stub at the target's load
address (0x10000 on Linux; the start of RAM on the freestanding boards,
0x80000000 for RISC-V's virt machine, 0x40000000 for AArch64's), resolves
the calls between them — what the object writer would have handed a
linker as relocations — by patching the words with range checks
(`call26`/`jump26`/`condbr19` immediates on AArch64, the `auipc`/`jalr`
pair of `call` on RV64 with the high part rounded so the low part is a
signed 12-bit remainder), and writes one read-and-execute segment holding
the text at the load address itself (so the stub is the first word there:
the RISC-V virt board's reset vector jumps to the start of RAM, not to
the ELF entry) with `.symtab`, `.strtab`, and `.shstrtab` for tools. Every
offset and count is computed from the bytes and checked; a relocation
kind the writer does not resolve, an undefined symbol, or a branch out of
range is an error, never a silently wrong word. The `_start` stub is
`.oakasm` text assembled by this package's own parser and encoder — the
program's whole runtime: on Linux it calls the entry and leaves through
the `exit` system call with its result (`svc #0` / `ecall`); on the
freestanding boards it sets the stack pointer, calls the entry, and
reports the result to the machine so an emulator exits with the program's
code — the sifive_test finisher on RISC-V's virt (PASS, or FAIL carrying
the code), semihosting `SYS_EXIT` with `ADP_Stopped_ApplicationExit` and
the code on AArch64's (`hlt #0xf000`, now in the v1 table as a trap). A
failed guard traps (`brk`/`ebreak`) with no handler: the machine stops
there. Checked (`asm/executable_test.go`): the ELF parses, the entry is
the load address, every function is a symbol, and the stub's decoded call
lands on `oak_main`. Executed (`compiler/e2e_native_exec_test.go`): the
integer, span-call, array, record-ABI, union, and second integer corpora
linked for `freestanding/riscv64` and `freestanding/arm64` run under
`qemu-system-riscv64 -M virt` and `qemu-system-aarch64 -M virt
-semihosting-config` and exit with the programs' results, natively on both
lanes; the Linux executables run under user-mode QEMU where it is
installed (the CI cross-targets job); a program with a body outside the
subset is refused by name. This is the first Oak program to reach a
binary with no code but Oak's own: the lowering, the checking, the
encoding, and the linking are the compiler's. What remains for
self-hosting: the runtime the C shell still provides for the rest of the
language (strings, the assertion message, the host boundary) as Oak or
asm units, and the compiler itself in Oak.

**Mach-O executables on darwin/arm64 (2026-11-28; `asm/macho_executable.go`,
`oak build --link oak` and `--verified`).** For `darwin/arm64` the same
admission, layout, and relocation resolution write a Mach-O executable —
no C compiler, no system linker — in the only form arm64 macOS runs:
position-independent, started by dyld, and code-signed. There is no start
stub: `LC_MAIN` enters the program's `main` itself, which dyld calls as
C's `main(argc, argv, envp, apple)` and whose `i32` result it passes to
libSystem's `exit` — the contract the Linux stub keeps with the `exit`
system call, whose Darwin numbering is not a stable interface. The image
is `MH_EXECUTE` for `CPU_TYPE_ARM64`/`CPU_SUBTYPE_ARM64_ALL` with
`MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`, in three segments:
`__PAGEZERO` (4 GiB, no access: the kernel's hard page zero), `__TEXT`
(r-x at 0x100000000 from file offset 0, padded to the 16 KiB arm64 page:
the headers, `__text` with the functions at their alignment, and `__const`
with the constant tables), and `__LINKEDIT` (r--: the
`LC_DYLD_CHAINED_FIXUPS` payload of an image with no fixups — a version-0
header, a zero chain start for each of the three segments, no imports — an
export trie naming `__mh_execute_header` alone, the symbol table with the
functions and tables as local symbols, and the code signature last,
16-aligned, ending the segment and the file). The thirteen load commands,
in the system linker's order: the segments, `LC_DYLD_CHAINED_FIXUPS`,
`LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER`
(`/usr/lib/dyld`), `LC_UUID`, `LC_BUILD_VERSION` (macOS; minos and sdk
12.0, the deployment target from which Apple's linker writes chained
fixups by default; no older release is claimed), `LC_MAIN`,
`LC_LOAD_DYLIB` (`/usr/lib/libSystem.B.dylib`, compatibility 1.0.0, from
which the program imports nothing: dyld refuses a main executable that
links no dylib — "missing LC_LOAD_DYLIB (must link with at least
libSystem.dylib)", enforced for binaries claiming a current SDK — and
Apple's linker will not write one), and `LC_CODE_SIGNATURE`. No `__DATA`:
a natively linked program has no writable globals. Every reference in the
text is PC-relative — the B/BL/B.cond immediates and the ADRP+ADD pairs —
so the image needs no rebase or bind: the kernel slides it by a multiple
of the 16 KiB page, which preserves each displacement and ADRP's 4 KiB page
difference. The signature is ad hoc (`kern/cs_blobs.h`): an
embedded-signature SuperBlob with one CodeDirectory (version
`CS_SUPPORTSEXECSEG`, flags `CS_ADHOC | CS_LINKER_SIGNED`, no special
slots) holding the SHA-256 hash of each 4 KiB page before the signature,
`codeLimit` the signature's offset, and `__TEXT` as the executable segment
with `CS_EXECSEG_MAIN_BINARY`. The image is a function of the program: no
timestamps; `LC_UUID` is SHA-256 of the signed bytes (the UUID zero) as an
RFC 9562 version-8 UUID, and the signing identifier is `oak-` with its
first eight bytes in hex. Refused besides what the ELF writer refuses:
another lane, a load address other than 0x100000000, and `--link
oak-image`, which is the freestanding ELF image. Checked
(`asm/macho_executable_test.go`, on any host): Go's `debug/macho` decodes
the header, the load commands and their sizes, the segment and section
bounds, the symbol partition, and libSystem as the only dependency; the
test recomputes every page hash and the UUID, decodes the fixups and the
trie, and decodes each patched BL, B, B.cond and ADRP+ADD word to its
target; the same program links to the same bytes; the refusals refuse.
Executed on an arm64 Mac (`compiler/e2e_native_darwin_exec_test.go`,
darwin/arm64 hosts only): 53 programs — the native execution corpus, the
constant tables, 37 syntax-corpus programs and 9 golden sources — linked by
Oak pass `codesign --verify --strict` and dyld's own validator
(`dyld_info -validate_only`), run, and exit as the system-linked `--native`
build of the same bodies does, and as the syntax corpus's file names
record; one flipped `__text` bit in the unit test's image makes the kernel
kill it, so the signature is load-bearing; a `--verified` build is
byte-identical to the plain link (`link_cli_test.go`); a C body, an
extern binding, a global, a missing `main`, an unproven body under
`--verified`, and `darwin/amd64` refuse by name. The proof boundary does
not move: the Mach-O container (load
commands, symbol tables, the fixups and trie encodings, the signature) is
trusted as the ELF writer is, and the environment — XNU's Mach-O loader and
code-signing enforcement, its acceptance of an ad-hoc signature, dyld, and
libSystem's `exit` — is assumed, outside every per-body verdict. Assumed
too: macOS 12 or later on Apple silicon (exercised on macOS 26).

The AArch64 direct-branch patch is a first formally specified part of that
in-process link. `Oak.ObjectRelocation` states the exact `B`/`BL` opcode,
signed scaled 26-bit displacement range, low-bit replacement, decoding, and
target-reachability laws. The production helper refuses an unknown kind, a
word with the wrong opcode, an unaligned or out-of-range target, and address
arithmetic that would wrap; it checks the decoded result before returning a
word. A Go-to-Lean decision table pins its boundary behavior, and the
executable test pins the patched call word in the final ELF text. This is a
proof of the direct-branch arithmetic and bits only. Function layout and
symbol-address authority, ELF headers and sections, every other relocation,
and the final image as a whole remain trusted.

The executable writer's AArch64 `adrl21` pair is a second word-level slice.
`Oak.AArch64AddressRelocation` specifies exact `ADRP Xd` plus unshifted
`ADD Xd, Xd, #lo12` admission, the signed 21-bit page interval, immediate
placement, fixed/register-field preservation, and reconstruction of the exact
64-bit target. The production helper avoids signed narrowing, requires the
complete eight-byte pair to fit the address space, validates one non-SP
destination/base register, independently decodes the candidate, and writes
neither word when that pair refuses. Boundary decisions are rendered back to
Lean for kernel checking. This proves pair arithmetic and bit patching only:
symbol and section layout, relocation records, file formats, loading, register
execution, global transactional linking, and the complete image remain
trusted.

**Constant top-level bindings.** A body's read of a constant integer
top-level binding (never assigned or addressed, a constant initializer;
`90-backend.md` §8a's `static const`) reaches the native generator and the
verifier as the typed literal `T(init)` on a copy of the body, so
`page_size` and `entries` cost nothing and leave nothing to the C backend;
the emitted C keeps the constant (`compiler/native_bodies.go`).

**Scratch overflow.** Expressions evaluate in x9–x15; when all seven are
live the generator takes x16 and x17 in a function that makes no call,
then the next unclaimed callee-saved registers (counted with the locals,
saved by the prologue, restored by the epilogue, declared as clobbers), so
a deep expression lowers rather than falling back (the OS pilot's N6).
Spilling to the frame is the step after this pool.

**Large elements.** A span or array element wider than 65 536 bytes is
addressed with its stride built as `movz` then `movk` before the `umaddl`,
and a field past 4 095 bytes into it through `add xF, xE, #hi, lsl #12`
and a small remainder in the operand; the checker keeps the stride's
constant fact through the `movk` and narrows the element region through
the shifted add — and through a second add in place (`add xA, xA, #48`),
reading the region the source held before the write (the OS pilot's N2,
a 409 600-byte regime, and N8's field at 393 264 bytes).

**An element address may consume its inputs (2026-09-17).** The checker's
indexed `add xD, xB, wI, uxtw #s` and `umaddl xD, wI, wK, xB` derive
their result from the complete pre-write state. The destination may therefore
reuse the base, index, stride, or length register: all operands are read
before that register is written. The usual write invalidation still removes
the old span, index, constant, and length facts; only the derived bounded
region is installed afterwards, with its writability and nominal record
provenance intact. The existing `elementRegionOf` decision and its
`Oak.CheckerRefinement` model are unchanged; this is implementation coverage,
not a new aliasing or memory-permission assumption. Refusal tests retain
guards, exact strides, read-only restrictions, and field boundaries.
This lets the reallocated stage-2 `translate` be selected and remain `proven`:
137 instructions and 25 `mov`s become 120 and 8. Loaded-host timings and
their limitations are recorded in `benchmarks/native/README.md`.

**Array fields of elements, read anywhere.** `pool[i].f[j]` — an owned
array inside a record element of a span, view, or array — is addressed
once, when the access is lowered: the element idiom, then the field
offset through `add`, then the constant guard `cmp wJ, #N; b.hs trap` and
the scaled load. The generator's type queries resolve the array by its
declared layout without emitting code, so the same read repeated, inside
a comparison, or in nested `?` arms costs one element address per read
and no scratch register between reads (the OS pilot's N4). Through a
view the field is readable and a store into it is refused.
For a scalar store into an array field, the generator evaluates and
checks the enclosing record selection before a later index or value can
call a function. When it needs that address after the call, it rebuilds
it from the stable receiver and index. An effectful row index is evaluated
once and retained as a scalar across the call. This keeps the checked
span base available to the machine verifier. The final array bounds check
and store follow evaluation of the value (`10-syntax.md` §3d).

**Spans of records, verified.** A parameter `[*]T` or `[]T` with `T` a
record binds in the verifier as a span of `T`'s size whose element
fields are the record's scalar leaves: a field of element `i` is the
select term over the memory `v.f` at `i` (the parameter `v[k].f` for a
constant `k`), an element of an array field `v[i].a[j]` the select over
`v.a` at the linear index `i·N + j`, and both sides form the same terms —
the executor from the element address (the shifted add or the `umaddl`
term, then the field offset) and the Oak lowering from the expression —
over the same deterministic witness memory. Readers of spans of records
are therefore proven against their Oak bodies, and a lowering that reads
the wrong field or element is a mismatch. Stores go into the same
memories' write logs (the effects model above), one memory per scalar
leaf and one per array field, guarded by the path condition, marked at a
data-dependent loop, and the verdict compares each written memory at a
fresh index — so writers of spans of records are proven too, and a store
into the wrong field is a mismatch. In a data-dependent loop body the
iteration's stores through a span of records are collected per leaf
memory on both sides (`s.pages`, `s.entry_count` — the loop's marker per
leaf, the coupling proof per leaf at its width), so the table-zeroing
loops of the OS pilot's `reset` and `alloc_table` are proven rather than
trusted for "a store through a span that is not a writable parameter",
and a loop that assigns through the span carries no local for it. The
induction's base — the two sides' memories at the loop's entry — is
compared under the machine's condition for reaching the loop: a store
before a loop inside an arm (`ok ? { s[dom].free_count = …; while … }`)
is unguarded on the machine's path and guarded by `ok` on the Oak side,
and the two agree exactly there (the OS pilot's `alloc_table`). A callee's
loop taken from its Oak body at a call summary is reached where the
machine's path reached the call and the callee's own arm holds, and the
proof checks that the machine and source reach the same iterations. A
read-only callee can still trap on a span read or assertion. The caller
checks the callee's entry traps at its invocation guard and phase, and the
loop's header and body traps at the corresponding induction phases.
The induction rule replays the entry test over symbolic loop variables and
therefore requires a header that preserves storage, including on the final
false test. Assertions and read-only span predicates can qualify. A loop
whose condition mutates a caller local, package cell, or span stays outside
induction. A bounded loop that fully unrolls executes every test directly.
For an opaque pure call the complete input tuple also determines an
uninterpreted trap bit. A skipped call supplies no source trap.

Two reductions bound the cost of checking these guards. A common typed
subexpression can be replaced by one fresh input in the query. A proof
for every assignment includes the assignment of its original value
(`Oak.Uninterpreted.instantiate_shared`). Small positive Boolean trap
formulas may be distributed into cases. Each feasible machine case must
imply a source case at the same entry (`Oak.TrapDomainAdmission.guard_cases_exact`,
`guard_coverage`). Before the case split, the checker simplifies guards
under the source entry facts. It tries direct source checks before adding
optional first-iteration evidence to cover a hoisted guard. Proving coverage
against either subset suffices. A caller path that includes a disjunction of callee
traps can also be checked one alternative at a time under the other
path facts. Every alternative must establish a source trap. The path
checker shares its 511-visit allowance across conditional and
disjunctive branches. With an escalated verification budget, the result
and written values can be checked for every value of a shared typed
subexpression. This lets two copies of a page-table walk agree without
constructing a diagram for the address of each shared load. Masks with a
clear low bit discard a comparison result at every register width
(`Oak.BitwiseCanonical.comparison_and_high_mask`). The Go
lowering, normalization and equality decisions remain implementation
obligations.

A loop proof is first tried with every
loop's reach condition — the Oak arm it sits in, the machine's path to
the call it came through — replaced in the coupling's premises by a
fresh one-bit symbol, under a sixteenth of the proof's allowances
(2026-09-25, `verifyLoops`): a proof for every value of the symbol is a
proof for the reach term, so a proven verdict stands, and any other
verdict of that attempt is discarded and the full premises decide. The
reach terms are what the diagrams ran out on in a nest called under
table lookups; the prover's `row_named` and `signed_marks` prove this
way, and the cap keeps the attempts that cannot finish cheap (five
percent more verification time over the prover's 141 hardest bodies,
where the uncapped attempt cost forty-three), while the OS walkers,
which need their reach facts, keep them through the second run. One iteration is decided under both
sides' reach conditions, the machine's path to the loop and the Oak arm
it sits in (2026-09-29, `reachedBoth`): the Oak side's values after an
iteration are guarded by that arm, and with the machine's condition
alone a valuation satisfied the premise with the arm false and refuted a
correct pairing, eleven of the prover's bodies ending in the search's
fallback "no register is an affine image". Assuming both is assuming
either, since the coupling proves the two equal or refuses. A deep nest, thirteen loop events or
more, gives the attempt the whole allowance (`deepNestLoops`): the
scanner's step functions (thirteen loops) and `count` and `find_from`
(thirty-two) finish the coupling only under it, and their reach terms
are what the full premises cannot decide. With the trap obligations
below they prove again, after ten days as evidence; the prover's own
deep nests pay for the attempt, eleven percent more verification time
over its 141 hardest bodies, and gain nothing. Counted loops past the 64-trip
unrolling limit use the same per-leaf markers on both sides; the Oak
lowering treats the record-span root as memory rather than a carried
local, and an inlined callee's parameter resolves through its alias to
the caller's writable root. A span of records passed
to a callee binds as the callee's alias of the caller's span — in the
call summary as in the inlined call — so its leaf memories are the
caller's and the caller is proven through its callees (the OS pilot's
V1: `stage2` and `addr_space` enter the proof chain, readers, writers,
and the functions that call them). A view or span of an array field of
one element passed to a callee — `total(view(&stages[k].coeffs))`,
`fill(span(&stages[k].state), v)` (`50-borrowing.md` §2) — binds the
callee's span parameter as an alias of that field's leaf memory
(`stages.coeffs`) at the linear offset `k·N` with the field's constant
length, a derived span like `subslice`'s: the executor reads it off the
argument's base (the element address plus the field's offset) and
length, the Oak lowering off the expression, and a constant element of
the leaf memory is named as the record span names it (`stages[3].coeffs`),
so the two meet in one unknown. The SIMD pilot's span-of-record kernels
are proven through the callees they hand a stage's coefficients to
(`compiler/e2e_native_field_view_proof_test.go`).

The loop marker is field-sensitive. A discovery run records which scalar leaf
memories any body path can write; an untouched leaf is restored to its entry
log and is not invented as loop-carried state. Thus a loop that changes only
`tables.words` frames `tables.count` and `tables.tag` exactly. The final memory
marker is also guarded by the loop's reconstructed first-entry condition. A
zero-trip execution therefore retains every entry memory rather than acquiring
an unconditional unknown loop memory. Reconstruction substitutes saved header
values and saved entry memories and fails closed when either is unavailable.
`compiler/e2e_native_licm_test.go` pins both the positive-trip LICM case and its
zero-trip frame, with the selected optimized body proven.

**Package globals.** A mutable top-level scalar (`st: u32 = u32(0)`,
assigned by some function) is addressed storage on the AArch64 lane: the
body names its cell as `adrp xA, G` then `add xA, xA, :lo12:G` and
reads or writes it with one `ldr`/`str` at the scalar's width (a `Bool`
is the C backend's 4-byte cell). The checker follows the pair — `adrp`
records the page of a global the function declares in `Function.Globals`
and refuses any other symbol, the `add :lo12:` over that page records the
address, both facts die with a write to the register and at a call — and
admits exactly `[xA]` at the width: an offset, an index, a pair, or a
narrower or wider access is refused. The verifier reads the cell as the
parameter `global:G`, the value it holds on entry, and carries every store
as the cell's new value along the path (merged at a fork like a result,
a cell written on one side meeting its entry value on the other); the
verdict compares the result and then every cell either side writes, and a
unit function that only writes state is proven in its cells alone. A
`Bool` cell is one bit, zero-extended into its word. The cells thread through
calls: a callee's summary starts from the cells as the caller's path
holds them and its writes return to the path, a unit callee is
summarized for its writes alone, and on the Oak side the inlined callee
shares the caller's cell locals. Around a data-dependent loop the cells
are compared after the loops under the coupling and the exit premise, as
the result and the span memories are (`st = u8(0)` before or after the
table-zeroing loop of the OS pilot's `reset`). A cell the body stores
inside a loop body (`count = count + u32(1)` beside the counter) is a
loop-carried variable on the machine side — the body's `adrp`/`add`
names the cell and the store through it is found by a scan of the body
(`cellsStoredIn`), the cell takes a fresh symbol at its width with its
header value the cell as the path holds it, and the coupling pairs it
with the Oak side's cell local like a register — so the loop is proven
with the cell's final value (`compiler/e2e_native_loop_cells_test.go`). If
memory promotion keeps that same Oak value both in a result register and in
the package cell, the primary coupling remains one-to-one and an otherwise
unused `global:` carrier is added only as an exact identity alias. The verifier
separately proves its header value and one body iteration under the established
coupling before accepting the alias; undecided proofs and divergent stores
fail closed (`asm/rv64_loop_globals_test.go`).
A flag loop (`while un { st = u8(4); un = false }`, an `if` spelled as a
loop) whose flag short-circuits before the header still leaves the
result as evidence: the machine's paths that never reach the loop hold
the entry cell while the Oak side's summary stands for both; spell it as
the statement conditional it is. An unsigned quotient or remainder by a
constant power of two on the machine side (`udiv`, then `msub`; `divu`,
`remu`) is read as the shift and the mask, the spelling the Oak lowering
and the strength-reduced lowering use. A unit's `Function.Globals` names the
cells its callees reach as well as its own (`nativegen`'s
`reachableGlobals`, the call graph walked from the body), so a summary
of `alloc_table` inside `walk_leaf` finds the cell `st` declared though
`walk_leaf` never addresses it; declaring a cell the body never names
admits nothing at the checker, whose facts arise only from an `adrp`. A
cell assigned inside the arm of a value-position conditional (`ok ? {
st = u8(1); idx } | { u16(0) }`) is merged on the condition like a local
the statement conditional assigns — every conditional form runs its arms
from one snapshot of the locals and selects the outcomes (`forkLocals`,
`selectMatch`), so an assignment cannot escape its arm's condition. The C emitter gives
an addressed global external linkage under the assembler label
`oak_0g_G` (a digit after the prefix, which no function's mangled name
can produce), the symbol the companion object's `adrp`/`add` relocations
(PAGE21/PAGEOFF12 on Mach-O, ADR_PREL_PG_HI21/ADD_ABS_LO12_NC on ELF)
name; the inline-asm mode spells the pair through `OAK_ASM_PAGE` and
`OAK_ASM_PAGEOFF`. A top-level record, or an array some statement writes
(an unwritten array is a constant table, above), is an aggregate global
(the OS pilot's N9): the same `adrp`/`add` pair names it and the body
holds it as a record or array place at that address — a field at its
offset, an element of an array field under the constant guard, an
element of an array of records through the scaled add or `umaddl` from
the field's base — while the checker reads the `add :lo12:` of an
aggregate as a writable region of the aggregate's size, bounds every
field offset inside it, and derives element regions under the guard as
it does for a frame array. The verifier leaves a body that reads or
writes an aggregate global trusted. Constant globals keep folding (above). The rv64 lane
spells the address as `la rd, G` (auipc then addi, relocated as
`R_RISCV_PCREL_HI20` and `PCREL_LO12_I`) and reads or writes the cell with
one `lw`/`sw` (or the width's load and store); its checker admits the
whole cell at offset 0 alone, and its verifier reads and writes the same
cells (the OS pilot's N3).

**Atomics.** The builtins of `65-machine-memory.md` lower on the AArch64
lane when the cell is reached through a writable span (§7a there): the
element address as a region, `ldar`/`stlr` and their narrow forms,
`dmb`, and the `ldxr`/`ldaxr` … `stxr`/`stlxr` loop for the
read-modify-writes. The checker admits the exclusive store through the
element region; the verifier reads the acquire and exclusive loads as the
element and models an atomic load as the cell's read, so straight-line
atomic reads verify while writers and retry loops are trusted against
the C oracle. The rv64 lane leaves atomics to the C backend.

**Instruction functions on the native lane (landed).** The machine
library's calls lower to the instructions they name, through the
assembler's own parser (`asm.ParseInstructionLine`), so the spelling the
checker and the encoder see is the units': `arm64.read_X()` is `mrs` and
`arm64.write_X(v)` is `msr` over the same catalog the C backend's helpers
come from (`semir/sysreg.go`, the name lowercased into the encoder's
table), `dmb`/`dsb` with their scope and `isb` for the barriers, the
event-control instructions (`msr daifset, #2`, `wfi`, `wfe`, `sev`),
`rev`/`rbit`/`clz` for the scalar functions (which the verifier proves as
the instruction terms it already knows), and a control transfer `eret_x0(v)`
as `mov x0, v` then `eret`, the end of a `never` function (which has no
epilogue and no `ret`). A body using a system instruction carries the
checker's `system` capability, so the checker's access-direction table
judges every register access as it judges a unit's; an instruction
function is an instruction, not a call, so it neither saves `x30` nor
parks a span. Executed (`compiler/e2e_native_instructions_test.go`):
`cntvct_el0`/`cntfrq_el0` reads, barriers, and the scalar functions on an
arm64 host; the hypervisor adapter's EL2 register program (the DAIF
mask, the `hcr`/`vttbr`/`vtcr`/`sp_el1`/`elr`/`spsr` writes, `isb`, and
an `eret_x0` entry) lowers, is admitted, and encodes for
`freestanding/arm64` — the bodies that kept the pilot's modules in C.

**Freestanding modules realized natively (landed).** `oak build --target
freestanding/arm64 --native --asm native` produces the one relocatable
object the build promises: the C compiles to its object and the driver's
partial link (`-r`) joins it with the Oak companion object, so the pilot
links one file as before while some bodies stay with C. `--link oak` on a
freestanding target writes the Oak object alone (`EmitNativeObject`: every
body native, no globals, no extern bindings, `main` not required — a
module exports its `pub` functions, which with the entry function are the
object's global symbols; every other function and constant table is a
local symbol, so two modules with a private function of one name link,
`90-backend.md` §9a); `--link oak-image` writes the
standalone image with the start stub; on Linux `--link oak` is the static
executable, on darwin/arm64 the signed Mach-O one (above). Checked
(`compiler/e2e_native_object_test.go`): the native
object of the integer corpus for both lanes with every function a symbol,
the refusal by name, and the partially linked mixed module; and
(`compiler/e2e_c_linkage_test.go`) two modules' objects, their private
functions local, linked into one.

**Check elision under the checker's own facts (landed, AArch64 lane).**
An element access the typechecker proved in range (`IndexProven`, the
extent facts of `50-borrowing.md`) is lowered without its guard, reading
the index from the loop variable's own callee-saved register — the
register the loop's exit test compared — so the fact that test left on
the path is what admits the access; the seam checker then admits or
refuses the body, and on refusal the compiler lowers it again with every
guard (`compiler/native_bodies.go`; the diagnostic names the finding).
The optimizer never decides safety: the elision is only what the checker
already knows, and its refusal is the fallback. The span sum now has one
compare, the loop's exit test, before its load (`ldr w10, [x0, w20, uxtw
#2]`), and the verifier still proves it. On the RV64 lane the exit test
compares canonical (sign-extended) values while the guard fact needs the
zero-extended index, so its guards stay until the index representation
changes; the C backend elides through `IndexProven` as before.

*The fallback is per source line (2026-09-15).* A refused elision no
longer costs the body every guard: the checker's finding names the line
of the access it could not admit (`function:line:`), the compiler adds
that line to the lane's `GuardLines` and lowers the body again with the
guards of those lines kept, and repeats — at most eight rounds, a finding
without a line or on a line already kept falling back to every guard as
before — so the accesses the checker does admit stay elided. A binary
search reads `probes[p]` under `while p < len(probes)` (admitted off the
exit test) and `keys[mid]` under `mid < hi ≤ len(keys)` (proven by the
decreasing-bound law, which the checker cannot read at the seam): the
probe read is now unguarded and the key read keeps its guard, where
before both were guarded (`compiler/e2e_native_guard_lines_test.go`;
`bench_search` and `bench_page_probe` each lose one guard, their verdicts
unchanged, `benchmarks/native/README.md`). The optimizer still decides
nothing about safety: every unguarded access is one the checker admitted.

*Checked fact transport (2026-09-16).* The typechecker retains a deterministic
`IndexProof` identity with its normalized proposition, container, scope,
witness, dependencies, and fixed extent when one exists. Native lowering may
attach that opaque identity to the exact indexed memory operand realizing the
source access; MachineIR preserves the instruction-local reference while
rewriting registers. Metadata has no authority on its own: ordinary `Check`
ignores it, while the compiler calls `CheckWithFacts` with a separately copied
typechecker authority set. The checker verifies the ID, proposition, container,
operand number, and concrete machine capacity. A dynamic view extent is
admitted only when the checked Oak body contains one unshadowed,
never-reassigned `view(&TABLE)`/`span(&TABLE)` binding and the addressed machine
region carries that exact constant-data symbol. Thus
`Oak.Extents.div_bound_scaled` can remove the normalization tables' guards
without asking the assembler checker to rediscover source arithmetic, while
stale, forged, retargeted, or ambiguous references fail closed
(`compiler/e2e_native_fact_transport_test.go`).

An unsigned integer guard `x > 0` or `x <= 0` branches directly on
the width-matched W or X register using `cbz` or `cbnz`. The branch
preserves NZCV. Both successors require a fresh flag producer before
reusing facts from this comparison. The decoded-word theorem
`Oak.AArch64ZeroBranch.checked_step` relates the target and fall-through
PCs to the source condition for every input word and flag state.

The verifier spells the two sides of such a guard alike (2026-12-02;
`asm/verify.go`, `cmpTerm`, `unsignedOrderZeroTest`). The branch records
its condition as the zero test, `x ne 0` or `x eq 0`; the Oak body's
`x > 0` was lowered to the unsigned order `x hi 0`. Where a proof pairs
the two sides by their spelling (the conditions selecting between a loop's
memory and the entry's in the trap-domain obligations), the two did not
meet, and a body proven before the direct branch was left as evidence
("loop 1 body trap-domain obligation is not proven", `sat_heap_up`).
`cmpTerm` now builds an unsigned order against a constant zero as the zero
test it equals at every width: `x hi 0` and `0 lo x` as `x ne 0`,
`x ls 0` and `0 hs x` as `x eq 0` (`positive_iff_nonzero` in
`Oak.AArch64ZeroBranch`; `asm.TestUnsignedOrderAgainstZeroIsTheZeroTest`
checks the identity on every 8-bit value). Signed orders, orders against
another constant, and the flags of another operation keep their spelling.
This repairs the spelling only: proofs the direct branch lost to a work
budget (the literal stream's `feed_prepared` and
`verify_first_neon_abi`) are not recovered by it.

**Condition selection (2026-09-15, AArch64 lane).** Four selections in
the lowering of conditions and compares, each the mechanical layer's
(`90-backend.md` §16 rule 2) and each gated by the verifier as every body
is: a negation in condition position inverts the branch instead of
materializing a Bool (`!found` was `mov; eor #1; cbz`, is `cbnz` on the
variable's own register); a Bool variable homed in a register is tested
where it lives, no copy; a small constant on a comparison's right — a
literal, a folded conversion, a named constant — or in a match arm's
literal pattern is the compare's immediate (`movz w10, #1; cmp w9, w10`
is `cmp w9, #1`); and a bitwise `and`, `orr`, or `eor` with a constant
inside the type's mask is not masked again (`and w9, w5, #7; and w6, w9,
#255` is the first alone). On the kernels (`OAK_NATIVE_DUMP=1`):
`bench_dispatch` 68 to 60 instructions (seven `movz` gone from its match
chain), `bench_search` 57 to 54, `bench_page_probe` 93 to 90, the verdicts
unchanged (`compiler/e2e_native_condition_test.go` asserts the shapes and
the value against the C backend). A fifth, the same day: the second
`cmp` of a conditional chain (`k == t ? … | k < t ? …`) repeated the
first with no flag writer between them, but a label lay between and the
checker's flags fact did not cross labels. The checker now carries flag
validity through the same label fixpoint as its guard facts
(`guardState.flags`: valid at a label when every predecessor arrives
with flags a producer set), and the lowering reuses a compare at an else
label whose every transfer is that compare's branch and which nothing
falls through into (`Lane.ReuseFlags`; a refusal re-lowers without the
reuse). `bench_search`'s inner loop reads `cmp x26, x6; b.ne else; …;
else: b.hs else2`: 53 instructions from 54, `bench_page_probe` 89 from
90, verdicts unchanged. Two more of the same kind: an unsigned value
shifted right by a constant is not masked after the `lsr` (it stays
inside its width), and a scalar match whose scrutinee is a variable in a
register compares that register in every arm instead of a copy
(`bench_dispatch` 58 from 60, still proven). The per-line fallback keys
its kept lines by the line the emitted instructions carry — the
statement's — which is the line a finding names; an access token on a
later line of a multi-line statement had escaped the first version and
sent the body to every guard.

**Loop invariants (2026-09-16, AArch64 lane; `nativegen/licm.go`).** A
pass over the emitted items of a function, judged like every lowering by
the seam checker and the verifier. A loop is the generator's shape — the
`loop_N` header, its exit tests to `done_M`, the body, the back edge —
and, innermost first, three things leave the body for a preheader before
the header, and a fourth leaves the header itself: an exit test whose
operands the loop never writes (the unrolled reduction's `cmp wL, #4;
b.lo done`) decides the same way on every iteration, so it is peeled —
placed once right before the header label, where the verifier reads it
as the loop's entry-only test ("Bottom-tested loops" below), gone from
the header — and a pure setup instruction over invariant sources that
feeds a test (`sub wT, wL, #4; cmp wI, wT`) is hoisted under a new name
when its old destination is dead after the header (the body writes it
before reading it, or never reads it); the tests are conjuncts, pure
compares in any order, and the header keeps at least one. When a guard
is peeled the invariant tests stay in the header, so the guard's copy of
the exit tests holds every test. In the candidate search the unrolling
comes first in the loop phase, so the invariant pass and the rotation
see the unrolled shape. A pure instruction (a constant, a global's address, an element
address, arithmetic) whose sources the loop never writes is hoisted, its
destination renamed to a scratch register the whole function never names
and its readers in the block renamed with it — either the old destination
is written again in the same block, or no reader the old name can reach
is left: a walk over the body's blocks from the block's successors (the
fall-through, a branch's target in the body, the back edge into the exit
tests and the body's first block) that stops where a block writes the
register before reading it, so a read in another block that every path
writes first (the join after two arms that each set `w9`) does not pin
the value to its register (2026-09-22; before, any read outside the block
did, which left two of `next_pending`'s five field bases in the loop). Two
hoisted instructions that compute the same value — the same mnemonic,
destination class, and source operands as the body spells them after the
earlier renames — hold it once: the second disappears and its readers
take the first's name (`shared`; the five field bases of one record are
one `movz #80`, one `umaddl`, and four offsets, in six registers rather
than fourteen). A copy of a register
(`mov wD, wS`, `add xD, xS, #0`) is propagated instead of moved when the
source holds until the copy's last reader: its readers take the source
and the copy disappears; a copy of the zero register makes `str xzr`. The
first trapping instruction of the body, when it is an element guard `cmp
wA, wB; b.cond trap` over invariant registers and only pure instructions
and loads precede it, is peeled into the preheader behind a copy of the
loop's exit tests — the preheader runs exactly when the body would have
run once, so the trap fires on the same inputs as before, once — and the
fact it establishes holds at the header on both edges, so the element
address it licenses hoists after it (§7: constants, global addresses,
element regions, and index guards are in the label state). A write into a
register a variable lives in is the variable's value, read where no block
sees — after the loop, at the header, in another arm — so it is neither
moved nor propagated away (the verifier refuted a `result = true` hoisted
and an `x = y` propagated during development, `dec_prefix_less`,
`utf8_first_error_at`); a write into an argument, result, or platform
register belongs to a call or a return and stays too (a call reads its
argument registers without naming them — the pass once dropped `mov x1,
x24` before a `bl`, and the linked program faulted where the verifier's
witnesses had not reached). A hoisted value takes a scratch register the
function never names, or one of the callee-saved registers the lowering
reserves for the pass: the first lowering reports the values it could
not place — a value it could not place and every value that would have
followed it, so the count covers the chain behind a missed constant, not
its first instruction — and the second reserves that many, bounded only
by the callee-saved registers left after the parameters, saved and
restored with the variables'; the reserve yields to every other taker
("The register budget" below), so it only ever holds what would sit idle. A loop that calls hoists nothing into a
scratch register (a call clobbers every one); its copies still propagate
and its guard still peels, and its reserved registers survive the call.
A load of a scalar global (`ldrh w10, [x15]` after the hoisted `adrp;
add :lo12:`) leaves a loop that stores to no global's address and calls
nothing: a span cannot alias a scalar global — its elements lie in arrays
and aggregates — so the loop's span stores leave it alone, a fact the
type system gives and C's aliasing rules do not. A register is the
global's address from the `add :lo12:` that forms it until the loop
writes it again — the lowering reuses a spent temporary's register for
an element base — so whether a store or a load goes through a global's
address is read at the instruction, straight back to the register's last
write; a write the walk cannot see (past a label, or before the header)
leaves it uncertain, and then a store counts as the global's and a load
stays. Other loads stay (a span the loop stores through may alias one it
reads), as do stores and calls.
The os pilot's page-zeroing loop (`alloc_table`, sampled at 87 percent
of its decoder cycle) went from twenty-two instructions per element to
nine: the exit test, the index's add, the element guard, `str xzr, [x17,
w6, uxtw #3]`, the increment, the back edge, and one constant the reserve
did not reach; the C backend under clang runs it in five. A 64-bit constant is a `movz` and up to three `movk` into one register; the pass hoists the whole chain or none of it — the first two alone left the later `movk` extending a register the loop had taken for something else, a defect the verifier caught on an inlined JSON scan (`TestE2ENativeLICMConstantChain`), and a `movk` that extends a register past a hoisted point refuses the rename.

**The chain's assignment cap (2026-09-17).** A chain of more than four
assignments is left to the branch form. The bound reads as register
pressure, and by that measure it is loose — a right-hand side already in
a register is read where it lies and needs no temporary — but counting
only the values that need one, and converting the chains that then fit,
is slower: nothing where the comparison is unpredictable, and a factor
of 1.6 to 2.8 where it is not (`benchmarks/native/README.md` "The chain
assignment cap"). A branch skips the arms after it, while a converted
chain's selects all execute and, per variable, form a serial dependency
that lengthens a loop's critical path. The cap stays at four.

**A computed condition operand in any arm (2026-09-16, AArch64 lane;
`nativegen/select.go`).** The chain's compares are emitted before its
selects, so a condition operand the compare cannot take directly — a
register or a small immediate — is evaluated there. Only the first arm's
could be: the recognizer admitted a computed operand for the first arm
alone, and the lowering evaluated only the first group's, so a later arm
needing one left the whole chain unrecognized. The first arm then
branched and the else body was re-recognized as a chain of its own, which
is how a two-comparison chain came out half converted:

```
cmp  w6, w2                          add  w9, w6, #1
b.hs +8                              cmp  w9, w3
b    +20                        ->   csel w10, w2, w7, hs
add  w9, w6, #1                      csel w11, w3, w10, lo
cmp  w9, w3                          cmp  w6, w2
csel w10, w2, w7, hs                 csel w7,  w6, w11, lo
csel w6,  w3, w10, lo
```

Widening it exposed a fall-through the chain's representation had always
had, and the fix comes with it. The groups are applied outward, the
earliest last, so a variable takes its value from the earliest group
whose taken arm assigns it — but a group whose taken arm does *not*
assign it leaves whatever the later groups computed, where the source
leaves the value it held before the chain. In
`a < b ? { m = a } | c < d ? { n = c } | { n = 9 }` the second
comparison set `n` even where the first arm matched. The verifier
refused such a body, so the native build failed rather than
miscompiling, and it failed on `specification` before this change too —
the widening only made the shape reachable more often. A variable a
later group assigns must now be assigned by every arm of every earlier
group that can be taken; an outcome no arm of a group covers is a real
fall-through and is not in question.

Every group's computed operands are now evaluated, and a later arm's
operand is admitted when it is `speculable` — the condition for it is
the arms' own: the first arm's condition is where the source evaluates
it too, while a later arm's runs only where the arms before it did not
match, so evaluating it ahead of the chain is speculation. A call in a
later arm's condition keeps the branch.

Measured on a three-arm chain in a loop over 2^12 `u32` elements
(`benchmarks/native/README.md` "Chain condition operands"): where the
comparisons are unpredictable the loop goes from 1.01–1.10 ns an element
to 0.54–0.62, and where they always take one arm the two are the same
within noise — the same shape as the select forms above, for the same
reason.

**Select forms (2026-09-16, AArch64 lane;
`nativegen/value_select.go`).** A conditional in value position lowered
to a branch over two moves, where the machine selects between two
registers on the flags in one instruction:

```
pick: (a: u32, b: u32): u32 = a < b ? b | a

cmp w0, w1                        cmp w0, w1
b.hs else_4                  ->   csel w0, w1, w0, lo
mov w0, w1
b endif_5
else_4: endif_5:
```

The ordinary ARM64 lowering now emits this pair for integer minimum and
maximum. The comparison uses `<`, `<=`, `>`, or `>=` on two identifiers
of the result type that already reside in registers. Each arm selects one
of those identifiers, in either order. A plain block containing just the
identifier also qualifies. The general value-select forms remain candidates
in the optimization search.

`Oak.AArch64RegisterSelect.checked_extremum` decodes the two instruction
words and proves the selected minimum or maximum for all 32- and 64-bit
signed and unsigned inputs, including ties and a destination that aliases
either input. The W form clears the high half of the destination register.
The compiler test checks actual ELF words for all four comparisons, both
arm orders and all four integer types. The theorem starts with the input
values in their registers and covers the CMP/CSEL pair.

Three arms are one instruction on their own, when both arms share a
variable the machine can transform inside the select: `c ? x + 1 | x` is
`csinc`, `c ? T(0) - x | x` is `csneg`, and `c ? ^x | x` is `csinv`. Each
is spelled with the condition inverted, since the machine applies its
increment, negation, or complement to the *false* operand. The verifier
models all four already (`asm/isa_semantics.go`), so the bodies are
judged with no extension.

Both arms are evaluated before the compare, as if-conversion does below:
the select has no untaken path, so an arm that reads memory through a
guard, calls, or divides would run where the source never ran it, and
`speculable` decides. A float result keeps the branch — a float compare
sets the flags the same way, but its unordered case belongs with the
branch form that handles it. The transforming forms read one variable and
let the machine do the arithmetic, so they need only that variable to be
readable, not the whole arm to be speculable.

Measured on a clamp over 2^12 `u32` elements
(`benchmarks/native/README.md` "Select forms"): where the comparison is
unpredictable the loop goes from 1.38–1.59 ns an element to 0.40–0.42, a
factor of 3.4, and where it always takes one arm the two are the same
within noise. That is the shape of the change — it costs nothing when the
branch predicts and removes a mispredict when it does not — and it is
also why the branch mattered beyond its instruction: a value conditional
inside a loop body split the body into blocks that the loop shape the
verifier recognizes has to step around.

**If-conversion (2026-09-16, AArch64 lane; `nativegen/select.go`).** A
conditional chain in statement position whose every condition compares
the same two operands and whose every arm only assigns register-homed
integer locals from expressions safe to evaluate on either path —
identifiers, literals, conversions, and the wrap-free operators; no
memory through a guard, no call, no division — lowers as one `cmp` and a
`csel` per assigned variable, no branch and no label: `k == target ? {
found = true } | k < target ? { lo = mid + u32(1) } | { hi = mid }` is
`cmp x26, x6; csel w24, w10, w24, eq; csel w7, w9, w7, lo; csel w23, w25,
w23, hi` after the arms' right-hand sides. Each arm's condition is the set
of comparison outcomes (below, equal, above) its operator accepts less the
outcomes of the arms before it, so the conditions are disjoint and the
nested selects, the first arm outermost and the variable's old value
innermost, equal the first matching arm
(`Oak.Assembler.selectChain_firstArm`); an arm whose set is empty is never
taken and is not evaluated. Consecutive arms over one comparison share a
compare; a chain over several comparisons (`x < lo ? { y = lo } | x > hi
? { y = hi } | { }`) is one compare per group, the groups' selects nested
from the last group to the first, so first-match order holds without an
exclusivity condition across compares. The first condition is evaluated
on every path, as the source does, so its operands may be computed (a
guarded element read, `keys[mid * u32(512)] <= target`); every later
condition is evaluated speculatively, so its operands are registers and
immediates. The right-hand sides are evaluated before the compare, every
arm's, so within an arm none may read a variable the arm assigned before
it. The compare a chain's guard left live is reused when no evaluation
wrote the flags (`asm.SetsFlags`). The select that produces a variable's
final value writes the variable's home directly when no later instruction
of the chain reads the value or the home (retargetSelect). An arm
assigning `true` or `1` is `csinc wD, wCur, wzr, !cond` (`cond ? 1 :
cur`, no constant built in the loop) and an arm assigning `v + 1` to `v`
is `cinc wD, wCur, cond`; a Bool local as the chain's condition, or its
negation, compares against zero (`cmp wF, #0` with `ne` or `eq`), so
`found ? { hits = hits + u32(1) }` is a compare and a `cinc`. `csinc` is
the checker's and the verifier's as `csel` is (`Wd = cond ? Wn : Wm + 1`).
The strength-reduced power of two reads its operand where it lies (`lsl
w10, w23, #9` for `mid * u32(512)`), as the constant shift does. The checker keeps the
facts through the select: a `csel` of two values at most a referent is at
most it, and of two indices below one bound is below it
(`Oak.Assembler.select_upper`, `select_index`; §7 "Bounds through
arithmetic"), so the if-converted binary search's `hi = mid` still bounds
the next midpoint. A loop body that is one block is also the shape the
verifier's loop recognizer reads and the shape the branch predictor has
nothing to learn from: the search kernels' inner loops went from five
branches per step to the header's two exits and the back edge.

**Reductions (2026-09-16, both lanes; `nativegen/reduction.go`,
`spec/lean/Oak/Reduction.lean`).** A plain integer reduction over a span —
`while i < len(v) { acc = acc + v[i]; i = i + u32(1) }`, the accumulator
a local of a declared integer type, the index a `u32`, the body those two
statements — is rewritten before lowering into a four-accumulator main
loop under the guard the vector kernels spell, `len(v) >= u32(4) && i <=
len(v) - u32(4)`, reading `v[i]` through `v[i + u32(3)]` into `acc` and
three fresh locals, the remainder loop as written, and the combine `acc =
(acc + acc_u1) + (acc_u2 + acc_u3)`. The loop-carried chain is a quarter
as long and the four loads are independent. The lowering sees the
rewritten body and the verifier proves the assembly against it
(`asm.Function.Body`, two loops coupled inductively as the tiled kernels
are; the verdict cache keys on it); the rewrite itself is the theorem:
integer addition wraps, so it is associative and commutative at every
width, and the strided four-way fold of the elements equals the
sequential fold (`Oak.Reduction.unrolled4_eq`, `unrolled4_sum`). The
main loop's element reads are elided as typechecker-proven reads are —
they lie inside the span under the guard — and the seam checker confirms
each elided form or keeps its guard, as for every elision. Not rewritten:
a float accumulator (its addition does not reassociate), a loop with any
other statement, another stride, or an accumulator read elsewhere in the
body; a use of the index after the loop reads `len(v)` on both sides.
`bench_sum` went from six instructions per element to nineteen per four.

**Reduction vectorization (2026-09-16, AArch64 lane;
`nativegen/vector_reduction.go`, the `vectorize-reductions` candidate).**
The same recognized reduction, vectorized: four vector accumulators —
four `simd.U32x4` over sixteen elements an iteration, four `simd.U64x2`
over eight — under the same slack guard, the remainder loop as written, and a combine
that folds the vector accumulators pairwise in the vector domain, stores
the one vector left into a frame array of its lanes, and adds the lanes
to the scalar as a balanced tree. The lanes reach the scalar through
memory because the integer vectors have no lane `extract` in v1
(`93-simd.md` §1.2a reserves it with the comparison masks); the round
trip runs once after the loops. The license is the same law at as many
accumulators as the shape has lanes (`Oak.Reduction.vector16_eq` over
`u32` lanes, `vector8_eq` over `u64` ones, with their `_sum` corollaries),
and the verifier proves the assembly against the rewritten body, the
lanes coupled as packs to the halves of their registers.

**In-register u32 combine (2026-09-25).** The ARM64 lowering now recognizes
the compiler-generated private four-lane scratch-array combine and emits
`addv sTmp, vSource.4s`, `umov wTmp, vTmp.s[0]`, and the scalar accumulator
add. The source vector remains intact. Eligibility requires a private marker,
the exact u32 array/store/lane-add shape, and no other array references anywhere
in the function; user-written lookalikes, escapes, other widths and floats
keep their existing lowering. The public SIMD API is unchanged. The verifier
still receives the original array-store/read AST, and independently proves
the new machine body; no admission rule or assumed identity was added.
Free-vector/free-seed proofs and wrong-lane, omitted-seed, and live-source
clobber mismatches cover the local lowering, with tail/overflow correctness
checked by the independent four-language harness.

In that initial batch, on the unchanged reduction input, proven `sum32` shrank from
80 to 66 instructions and from a 160-byte to a 144-byte frame. `sum64` remained
51 instructions/160 bytes in that recorded baseline.
These are static measurements, not timings or a ±8% parity claim. See
`benchmarks/native/results/horizontal-reduction-2026-09-25.json` for artifact
provenance, target-profile limits, and stage2 regression validation.

**u64 and leaf-home follow-up (2026-09-25).** The same private matcher now
also recognizes the exact two-lane u64 combine, emitting scalar `addp dTmp,
vSource.2d`, `umov xTmp, vTmp.d[0]`, and the scalar seed addition. The verifier
models only that two-operand D/2D form, reads both halves before writing, and
clears the destination's upper half. Other ADDP forms remain unsupported by
this new rule. Exact pinned Sail declaration audits and hardware differential
cases guard the reviewed semantics; neither is a new kernel-checked ASL
refinement or proof of SIMD-enable trap admission.

Together with preferring existing unused leaf vector argument homes (§9.af),
both unchanged reduction inputs now select zero-frame bodies: `sum32` is 58
instructions and `sum64` is 37. Both remain Proven against the original
rewritten scratch-array AST and pass all 112 four-language correctness cases.
The public SIMD interface, floating-point reduction policy, and proof
admission rules are unchanged. These are again static observations only;
`benchmarks/native/results/arm64-reduction-ordering-2026-09-25.json` records
the build provenance, regression gates, and remaining proof boundaries.

Four accumulators, not one, because a single vector accumulator is one
loop-carried chain: measured over 2^20 `u32` elements, one `simd.U32x4`
runs at 0.18 ns an element against the scalar unrolling's 0.16, two at
0.11, and four at 0.063 — 2.6× the scalar form. A `u64` reduction's four
`simd.U64x2` run at 1.4× (`benchmarks/native/README.md`). The combine
folds the accumulators pairwise in the vector domain before storing,
which is both proven and cheaper than storing each accumulator into a
wider frame array: that form is witnessed, the verifier not equating the
results after the loops.

Two things had to give first. The vector loads are the form §8's
`loadVector` gained with this increment — `add xE, xB, wI, uxtw #s` then
`ldr q, [xE]`, the address the lowering forms for lanes wider than a
byte, read as the span's elements from `wI`
(`asm/verify_vector_test.go`) — where before only the byte-lane form
`[base, wI, uxtw]` was modeled and every wider-lane vector kernel was
trusted. And the cost model's assumed trip count, 32, made a
sixteen-element main loop's fifteen-trip remainder half the work, so no
strided form could pay for its tail; it is 256 now, calibrated from
these rows (`opt/cost.go`, §16 of `90-backend.md`).

**Map vectorization (2026-09-16, AArch64 lane; `nativegen/vector_map.go`,
`spec/lean/Oak/Map.lean`, the `vectorize-maps` candidate).** An
element-wise map over span parameters — `while i < len(a) { dst[i] =
E(…); i = i + u32(1) }`, `E` over elements at `i` of span parameters of
one element type (a zip reads several: `dst[i] = a[i] + b[i]`),
loop-invariant scalars of that type, and constants under `+`, `-`, `&`,
`|`, `^` for `u8`, `u16`, `u32`, or `u64` lanes (sixteen, eight, four,
or two a trip) and `+`, `-`, `*`, `/`, or an explicit builtin `fma` for
`f32` or `f64` lanes; `dst` a writable span; the index a `u32`; every span read
or written the loop's own span `a` or one known to have its length from
an enclosing `len(dst) == len(a) && len(b) == len(a) ? { … }` (the
equalities close transitively), or `dst` itself in place (`v[i] = (v[i]
^ k) + u32(1)`) — is rewritten before lowering into a main loop over one
vector a trip under the slack guard the vector kernels spell, `len(a) >=
u32(L) && i <= len(a) - u32(L)` for `L` lanes, each invariant scalar and
constant splatted once before it (`k_v: simd.U32x4 = simd.splat_u32x4(k)`),
the body one `simd.load` per span read, the lane-wise operations, one
`simd.store` into `dst` at `i`, and the remainder loop as written. The
main loop is the `ldr q`s, the vector arithmetic, and a `str q`, no
scalar element access. The license is the lane-wise semantics of
`93-simd.md` §1 alone — `load` reads and `store` writes consecutive
elements, the integer operations wrap per lane as the scalar operators
do (`20-types.md`), the float operations round once per lane as the
scalar operators do — so the blocked map is the element-wise map for any
function of the elements (`Oak.Map.blocked_eq`, `block_eq`); nothing
reassociates, no fact of the body is required, and the remainder loop is
the source loop itself. An in-place map may also use `while i < n`
after `n: u32 = len(a)` or `n := len(a)` in the same block. Only a
constant declaration of the induction variable may separate the bound
from the loop. The recognized loop body updates the index and span
elements, preserving the captured extent. The lowering sees the rewritten body and the
verifier proves the assembly against it: the two loops coupled
inductively and the span memory of `dst` compared after them (§9 "Span
memories through loops", "Loops that never ran keep the entry memory",
"Loops that never ran keep their variables"). Not rewritten: a value
reading an element at another index or a scalar the loop assigns, spans
bound in the body, spans of different element types or without the
equal-length guard, Bool or signed lanes, integer multiplication and
shifts, and the remainder loop of a map this rewrite made (the loop
after a slack guard over the same span and index). One vector a trip, not four: a map carries nothing across trips,
and the four-element trip runs 2.2–3.6× the scalar loop over 2^20
elements (`benchmarks/native/README.md`, "Map vectorization").

Explicit FMA maps (2026-09-17) keep one fused rounding per lane; they do
not contract an ordinary multiply/add. The matcher requires the checked
builtin width at the invocation's source position, exactly three recursively
lane-wise arguments, and the map's element width. Same-spelled user calls,
effectful arguments and unsupported intrinsics are not reinterpreted. The
process-local rewrite cache also keys on checker identity; materialization
revision v7 records the changed lowering. Nested FMA and zip arguments use
the same map theorem, with no associativity assumption and the scalar tail
unchanged. Host tests cover f32/f64, zero and tail lengths, cancellation,
signed zeros, subnormals, infinities and NaNs (classification, not payload
identity). Measured map and reduction results are kept separately in
`benchmarks/native/exact_fma/README.md`: fewer instructions did not make
the scalar dot-product contraction profitable on the measured host.

**Two-vector maps (2026-09-17; `unroll-vector-maps`).** An additional
candidate groups two consecutive vectors under `len(a) >= 2*L &&
i <= len(a) - 2*L`, stores the blocks at `i` and `i+L`, and advances
by `2*L`. It then runs the original one-vector cleanup and scalar tail.
The same checked lane-wise vocabulary and equal-length/borrow conditions
apply. `Oak.Map.two_blocks_eq` and `grouped_eq` compose the map blocks;
`grouped_bounds` bounds both accesses and the updated index without u32
wraparound. No floating arithmetic is contracted or reassociated. The
three loops and their destination memory must prove under the existing
verifier; unproved or unprofitable candidates do not displace the prior
forms. The transform is enabled in AArch64 search, not RV64 search.

The grouping flag is part of both the rewrite cache key and materialization
recipe v9. Cost-only recurrence hints recognize smaller-vector cleanup as
bounded: a stride-8 loop followed by stride-4 and scalar loops suggests at
most one vector-cleanup trip and three scalar trips. Bounded `MaxTrips`
values count trips, so the cost model must not divide them by stride a
second time. A guard's branch into the trap block is not an exit the exact
count reads (2026-09-21, `machine/exact_trips.go`): it aborts the function
on an invalid input and every trip runs it alike, so a counted loop keeps
its exact trips with its guards in place and is charged the same trips
once a proof removes them — read as an early exit, the guard made a
guarded body cost half of the same body without the guards, and the
search kept the OS virq scan's four redundant span guards per element
although their elision fired and the checker admitted it. Metric/cost
artifact revisions are v2. These estimates confer no semantic authority. `benchmarks/native/exact_fma/README.md` records the
one-vector control, timings, code-size tradeoffs, and rejected experiments.

**Fold vectorization (2026-09-16, AArch64 lane; `nativegen/vector_fold.go`,
`spec/lean/Oak/Fold.lean`, the `vectorize-folds` candidate).** A float
reduction whose element expression is lane-wise over span parameters of
one length — `total = total + a[i] * b[i]`, the dot product — computes one
vector of element values a trip (the map vectorization's reading of the
expression: `simd.load` per span, the lane-wise operation per operator,
invariant scalars and constants splatted before the loop) and adds the
vector's lanes to the accumulator one at a time, in element order
(`simd.extract`), under the slack guard, the remainder loop as written.
Nothing is reassociated: the accumulator meets the products in the order
the scalar loop did and rounds the same, which is why a float reduction
vectorizes here where `vectorize-reductions`' strided accumulators take
integers only. The license is `Oak.Fold.blocked_eq` — the blocked fold
equals the sequential fold for any lane function and any accumulation —
and the verifier proves the assembly against the rewritten body, reading
the lane moves (`mov sD, vN.s[k]`) as the lanes. A bare element
(`acc = acc + v[i]`) saves no work as a vector and is left to the scalar
loop. With `unroll-vector-folds` (registered after the fold, so the search
composes them) the main loop takes two vectors of elements a trip, the
lanes still added in element order, and a one-vector loop cleans up before
the remainder — each loop the blocked fold over what the loops before it
left, the same law. `bench_dot`'s selected loop is sixteen instructions for four
elements against the scalar loop's seven for one: two vector loads, one
`fmul.4s`, four lane moves and four `fadd`, the index step, and one slack
test — the second span's lanes stand under the first span's test, the
loop sitting under `len(a) == len(b)`: the lowering carries a
conditional's length equalities into its vector guards (`equalLens`), and
the checker reads a bound against a register proven equal to a span's
length as a bound against the length (§7, `lenEqual`, resolved through
any register holding the same length — the compare reads a copy where a
slack fact names the primary), for the proven minimum, the element
region, and the access alike.

**Constant-trip loops (2026-09-17, AArch64 lane;
`nativegen/unroll_constant.go`, `spec/lean/Oak/ConstantUnroll.lean`, the
`unroll-constant` candidate).** A loop from zero to a literal bound —
`round: u32 = 0` then `while round < u32(7) { …; round = round + u32(1) }`,
the bound at most sixteen, the index written by its step alone, no
`break` — becomes its trips, flat in the enclosing scope: the kth copy of
the body with the index the literal `k`, its locals renamed for the trip
(`g0` to `g0_t3`, one declaration each as the verifier reads a body), a
conditional on the index folded to the arm it takes, and the index at
its final value after them. The license is
`Oak.ConstantUnroll.loop_eq_unrolled`: the loop from zero is the unrolled
sequence for any body, so no fact of the body is required and the
verifier proves the straight-line form as it proved the loop. The gain is
downstream: a frame array the loop indexed by its variable is indexed by
constants afterward, so the lowering keeps its elements as scalars
(scalar replacement, whose limit is sixteen elements now and which
admits the array as the body's result, stored element by element into
the result area) and the machine passes see registers where they saw a
frame. The search prices the trips against the loop; where the
lowering's homes run out and the copies price above the loop's trips
(a hash compression's sixteen state words with seven rounds), the loop
stays.

Constant-unroll generated locals are reserved across the entire rewrite,
not just checked against names in the original body. A later loop whose
trip-local names collide stays rolled. If an inner loop expands, its
outer loop also stays rolled: the outer match's original declaration list
cannot freshen the inner expansion's newly generated locals. These are
conservative name-safety refusals, not a change to the unroll law or the
verification gate. The native/C regression cases cover nested loops and
successive loops reusing a scoped local name.
Materialization recipe v24 includes these refusals and retains small-unroll's
placement veto, scalar-global and sparse record-base sharing, v19's
result-home budget, v18's extent folding, and the explicit lane flags.

An independent experimental **`unroll-small`** strategy uses the same matcher
and `Oak.ConstantUnroll.loop_eq_unrolled` license, but spends at most 512
expression-walker nodes multiplied by trip count across accepted loops in
one body. This is a copy-cost heuristic, not a bound on the entire output
AST. A large refused loop does not prevent a later small loop from expanding.
All generated-name refusals above still apply. Full `unroll-constant` keeps
its original policy; the two strategies cannot be combined in one lane.

Small unrolling additionally preserves pre-unroll scalar-array eligibility
as a **placement-only veto**. The rewritten function must pass the ordinary
scalar-replacement check, and an immutable snapshot taken after helper
expansion and span forwarding must independently admit the same array.
Missing, ambiguous, or mismatched original declarations refuse scalar homes.
The snapshot is never the lowering or verifier body, nor authority for an
access: both lowering passes still use the actual rewritten body, and the
native verifier judges that body under the ordinary source-rewrite license.
Earlier stage fallbacks have no veto. This lets a small final loop disappear
without forcing newly constant-indexed result state into registers and
displacing the already scalarized message state.

The compiler offers this separate AArch64 candidate only with
`OAK_NATIVE_UNROLL_SMALL=1`; `OAK_OPT_SKIP=unroll-small` overrides it.
Materialization v24 and the rewrite-stage cache distinguish the strategy.
The candidate requires an independent semantic verdict, cannot inherit a
shape-neutral verdict, and never changes the verified profile's proven-only
requirement. BLAKE3's candidate is proven for all eight result words, but its
loaded-host timings are provisional; ordinary builds remain unchanged pending
broader measurement. See the benchmark record linked from
`benchmarks/native/README.md`.

**Dead frame stores and copies through redefined sources (2026-09-17,
`machine/slots.go`, `machine/simplify.go`).** A frame slot the promotion
qualifies — plain loads and stores of one width, its address never taken,
inside the declared frame, not a callee-save — has no reader but those
accesses, so a store no load reaches is dead and goes with the promotion,
whether or not the slot is ever loaded (`Allocation.DeadStores`). Copy
propagation reads a copied value at its source not only where the source
has one definition and is live, but where the read sits in the copy's own
block with no redefinition of the source between them (no instruction
defining the register, no call); the simplifier's fixpoint runs to a
thousand and twenty-four rounds, one copy a round, ending at the first
round that changes nothing.

**Scalar replacement widened (2026-09-17, `nativegen/scalar_arrays.go`).**
A replaceable array may be initialized from another array (its elements
read one by one), returned as the body's result (stored element by
element into the result area), and assigned whole from an array literal
of its length — a permutation of its own elements realized cycle by cycle
in two scratch registers, any other literal of at most eight elements
evaluated first then assigned. The expanded helper's block around such a
literal is read through. The inliner substitutes a constant-index read of
the caller's owned array for a scalar parameter the callee never assigns
when the callee has no writable span, in place of a declared copy.

**Destination passing and in-place expansion (2026-09-17,
`nativegen/nativegen.go` `aliasSafeCall`, `nativegen/inline.go`
`expandInPlace`).** An assignment `v = f(…, v, …)` whose callee returns a
record larger than sixteen bytes passes `v`'s own storage as the result
area when the callee cannot observe that the area is also its argument:
a callee that copies its result out only at its end, or one that builds
its result in place and reads the parameter bound to `v` exactly once, as
the whole initializer of its return-slot local. The callee's copy from
the parameter into the result area is kept even where it is an identity
(the verifier reads the result area as memory every field must reach).
When such a callee is expanded at the assignment, the expansion runs the
body on `v`: the return-slot local is renamed to `v`, its declaration from
the parameter and the trailing result are dropped as identities, and no
other argument may mention `v`. The source and the expansion compute the
same values (the inliner's substitution, `Oak.Inlining.eval_subst`, with
two identity copies removed), so the verifier judges the body as the
copy form's.

**A constant table as a value (2026-09-17, `asm/verify.go` `tableValue`).**
The Oak side reads an identifier naming a constant table, in aggregate
position (`next.cv = BLAKE3_IV`), as the array of its elements, each the
element term `T[k]` the span reading of the table gives — the same term
the asm side's load through the table's address yields — for tables of
at most sixty-four elements.

**Lane-wise accumulators (2026-09-17, AArch64 lane;
`nativegen/vector_lanes.go`, `spec/lean/Oak/Lanes.lean`, the
`vectorize-lanes` candidate).** A loop under the slack guard `len(a) >= L
&& i <= len(a) - L` whose body is `L` statements `acc[k] = acc[k] + E_k`,
`k` in order, each `E_k` lane 0's expression with every element read moved
`k` along the index (`a[i + k]`), over spans of one length, invariant
scalars, and constants, then `i = i + L` — the tiled reduction's shape,
`acc` an owned array of `L` float elements the body indexes by constants —
becomes the same loop over `L / lanes` vector accumulators (one to four):
each gathered from `acc` before the loop (a splat and inserts), each trip
loading the block's elements as vectors, applying the expression
lane-wise, and adding each lane to its accumulator, and each lane stored
back into `acc` after the loop (`extract`), before the remainder loop and
whatever reads the accumulators. Lane `k` meets exactly the values `acc[k]`
met, in the same order, so a float accumulator rounds as before; the
license is `Oak.Lanes.blocks_eq` — the block's statements touch distinct
lanes, so their order is immaterial and one lane-wise step is all of them
— and the verifier judges the assembly against the rewritten body.

**Peephole fusion (2026-09-16, AArch64 lane; `machine/fuse.go`, the
`fuse` candidate).** Two instructions the lowering spells one after the
other become the one instruction that does both, where the lifted webs
show the intermediate register has one definition and one use in the
same block and nothing the pair reads is written in between: `lsl`, `lsr`,
or `asr` by an immediate into the add or sub that reads its result
(`add wD, wA, wS, lsr #k`), and `add wT, wX, #1` into the `csel` that
selects it (`csinc wD, wB, wX, !c` for `csel wD, wT, wB, c`; `csinc wD,
wA, wX, c` for `csel wD, wA, wT, c`). Machine shape only, gated on the
verifier's verdict like the reallocator and the scheduler, and judged by
the checker, whose bound arithmetic reads the fused midpoint (§7: `add
wMid, wLo, wT, lsr #k` under `wT = hi - lo` is `wMid < wHi`, the lemma of
`lsr` then `add`, Oak.Assembler.midpoint_below). The binary search's
inner loop is ten instructions from twelve.

**Exit-test fusion (2026-09-16, AArch64 lane; `machine.FuseExits`, the
`fuse-exits` candidate).** A loop whose two exit tests are a compare and
a branch on a register against zero — `while lo < hi && !found` — spends
two branches a trip; AArch64's conditional compare spends one. In a
bottom-tested loop's tail (§9), `cmp wI, wL; b.cond exit; cbz wR, back`
becomes `cmp wI, wL; ccmp wR, #0, #nzcv, !cond; b.eq back`: where `cond`
held the flags are the second compare's, and where it failed they are the
constant `nzcv`, chosen to fail the branch (Z clear for `b.eq`, Z set for
`b.ne` where the register test was `cbnz`). The loop's entry test — the
same compare and register test, both branching to the exit — becomes
`ccmp wR, #0, #nzcv, !cond; b.ne exit` with the constant flags chosen to
take it, so the entry and the tail stay mirrors, which the verifier's
tail shape needs. Machine shape only, gated on the verifier's verdict,
and read by all three readers: the seam checker carries the first
compare's fact through the `ccmp` to the branch it feeds — the taken
path knows it where the constant flags fail the branch (the back edge,
so the body's elided guard stands), the fall-through knows it where they
take the branch (the entry, so the loop begins under `lo < hi`); the
verifier's tail shape accepts a `ccmp` in the tail run and before the
back edge and judges the fused loop by the loop argument; and the search
validates the fused form as its own shape — gated transforms declare
whether they are shape-neutral (`opt.Neutral`: the reallocator and the
scheduler are, the fusions are not), and only the neutral ones drop out
of the shape a validation is spent on. The binary search's inner loop is
ten instructions and one branch, clang's shape but for one instruction.

**Multiply-add forms (2026-09-16, AArch64 lane;
`nativegen/multiply_add.go`).** AArch64 computes a product and its addend
in one instruction, so the integer expressions `a + b * c`, `b * c + a`,
`a - b * c`, and `T(0) - b * c` are `madd dD, dB, dC, dA`, `msub`, and
`mneg dD, dB, dC` where the lowering emitted a `mul` and an `add`, a
`sub`, or a zero and a `sub`. A dot-product-shaped loop
(`acc = acc + x[i] * y[i]`) pays one instruction less an element. The
verifier reads all three as the product and its term — it modeled `madd`
and `msub` already — so the bodies stay proven with no extension. The
operands are evaluated in the order the source writes them: `a + f() * g()`
reads `a` before it calls anything, `f() * g() + a` after, so a fused form
observes what the unfused one did.

Integers only: Oak's `a + b * c` over floats is two roundings, the
multiplication's and the addition's (`20-types.md` §11.3.3, and the C
backend's `-ffp-contract=off`), where `fmla` is one. The fused float
form is a different function and is reached only through `simd.fma`. A
constant product operand excludes the `madd` form. For a power-of-two
stride on the right, the shifted `add` or `sub` uses that scale directly.

Measured on a `u32` dot product over 2^12 elements: the loop is seven
instructions an element and becomes six, at 0.389–0.459 ns an element
without the fused form and 0.425–0.458 with it — no change on this core,
whose spare issue slots absorbed the separate multiply, as with the
vector block loads (`benchmarks/native/README.md` "Multiply-add forms").
What the increment buys is the instruction itself, and the lanes whose
cores have less spare issue than an M4 are where that tells.

For a full-width 32- or 64-bit integer expression `base + index * 2^k` or
`base - index * 2^k`, the native lowering uses the shifted register operand
of `add` or `sub`. The operand before the product is evaluated first. The
scale can occur on either side of the multiplication. The selector checks
that the multiplication has the enclosing operation's width and that the
literal or named constant is a representable power of two greater than one. The underlying
modular identity is `Oak.StrengthReduction.scaled_add_sub`. The independent
`Oak.AArch64ScaledAddend.checked` decoder connects the exact emitted
word to Arm ASL addition or subtraction for any initial register state.
The object gate covers four complete leaf arithmetic instructions and
all five indexed frame/cache address calculations in the native `bdd_apply`
worker. The high-child descent addresses its header at a fixed offset within
the checked parent/child span.

**Vector block loads (2026-09-16, AArch64 lane;
`nativegen/vector_blocks.go`).** For lanes wider than a byte the lowering
forms a vector load's address in a register (`vecAddress`), so the
vectorized reduction's four loads each paid an index add and an address
add. Within one basic block, a vector load whose address is `add xA, xB,
wJ, uxtw #s` with `wJ` the group's index — directly, through a copy
(`mov wJ, wI`, before the late cleanup forwards it), or at an offset
(`add wJ, wI, #k`) — reads the same span at element `wI + k`, so it is
the first load's address at the byte offset `k << s`, and the address and
index instructions it owned are dropped. The pass requires that nothing
between the two loads writes the base, the index, or the kept address,
and that the dropped registers are dead after the load, which the
whole-function liveness of the general registers answers (the cleanup
pass's `liveAfter`). The offset must be a multiple of sixteen inside the
`ldr q` immediate's range.

Neither the seam checker nor the verifier needed extending: the slack
guard that admits the first load marks a region of its bound's elements
(`elementRegionOf`; sixteen `u32` elements is 64 bytes) and
`regionAdmits` takes every offset inside it, while the verifier reads a
vector load through an element address at a non-zero offset as the span's
elements from that index (`loadVector`, §8). The `u32` reduction's main
loop is eleven instructions for sixteen elements where it was eighteen —
one address, four `ldr q`, four `add v.4s`, the index step, the test —
and stays proven. Measured: no change on a 4 MiB stream, which is
bandwidth-bound at 0.057 ns an element either way, and about eight
percent on a 16 KiB array that fits L1 (0.039–0.042 against
0.044–0.047); the instructions are what the increment buys, which is
where a core with less spare issue than an M4 — the RV64 lane, an MCU —
would feel it.

**Late vector address sharing (2026-09-17, AArch64 lane;
`share-vector-addresses`).** After late copy cleanup, another candidate
retries address sharing for `ldr q` and `str q`. Cleanup can remove temporary
W-register writes that previously prevented retaining an X-register address.
The second access then uses `[kept_address, #16]`, dropping its private index
and address adds. Memory accesses remain in their original order; neither
loads nor stores are moved or combined, and floating arithmetic is unchanged.

This is a separate verifier-gated transform, not an extension of the earlier
load-only pass's authority. Both use conservative register-version and
liveness checks: a kept address must not consume its base/root register;
resolved index roots must still denote the same value; dropped temporaries
must have no other intervening readers and be dead afterward. Calls, atomics,
system operations and unknown instructions bound the sharing region. Immediate
offsets are range-checked before shifting. The candidate still needs ordinary
seam admission and the search's semantic verdict gate; an unsupported or
unprofitable form leaves an earlier candidate available. Materialization v10
keys the new lane flag and changed matcher behavior.

For the two-vector f32/f64 maps, the selected proven main loop has 13 rather
than 17 instructions, still two loads and two stores. The explicit-FMA body
shrinks from 244 to 228 encoded bytes with its 144-byte frame unchanged.
Runtime acceptance uses the same-compiler `native-no-address-sharing` control
and short-input measurements, recorded in `benchmarks/native/exact_fma/README.md`.
These static counts alone do not establish a speedup or a claim for RV64.

**Paired-load liveness (2026-09-17, AArch64 lane).** Shared native
register bookkeeping distinguishes both `ldp`/`ldpsw` data outputs from
their address inputs. A destination that also supplies the memory base
is still read through the memory operand, but a destination-only second
register does not keep an earlier value live. Copy propagation preserves
both loaded outputs, and register reservation includes both even when
neither is read. SIMD register numbers do not alias general-register
numbers. Pre/post-indexed bases remain read/write operands; cleanup and
LICM do not propagate a base copy by moving writeback to its source.
Conditional `b` instructions retain both target and fallthrough liveness.

These fixes restore one address for the four `sum32` vector loads without
weakening its existing shape assertion or semantic verifier. On the measured
fixture the main loop has twelve rather than fourteen instructions;
`sum64` is unchanged. The materialization producer advances to v12. Unit
tests pin operand roles, output/base aliases, writeback, register classes,
copy propagation and conditional paths; native execution tests cover empty,
vector-boundary and tail lengths with wrapping u32/u64 inputs. Runtime
measurements, including controls where the assembly does not change, live
in `benchmarks/native/paired_loads/README.md`. Fewer instructions alone are
not a performance claim.

**Pair loads (2026-09-16, AArch64 lane; `nativegen/pair_loads.go`).**
Within one basic block, two element loads of one span at consecutive
indices — `ldr x9, [x19, w3, uxtw #3]` and, after its index add, `ldr
x10, [x19, w10, uxtw #3]` with `w10 = w3 + 1` — become the block's element
address formed once, `add x15, x19, w3, uxtw #3`, and one pair load at
the immediate offset, `ldp x9, x10, [x15]`; the next pair reads `[x15,
#16]`. The second load moves up to the first, so nothing between them may
write the base, the index, or the block address, read or write the second
destination, or store; the index temporary the second load consumed dies
with it, and the block address is a scratch register the whole function
never names (a register the second lowering pass gave a variable is live
across blocks that never mention it). The seam checker admits the pair
through the element region the index's slack guard marks (§7: `add xE, xB,
wI, uxtw #s` under `wI + K <= len` is a region of K elements, and a pair
of two elements at offset `2j` lies inside it for `2j + 2 <= K`); the
verifier reads a pair load as two loads of the register width, in a
straight path and in a loop body alike. The unrolled reduction's four
loads are two pairs: `bench_sum`'s main loop is thirteen instructions per
four elements.
**Arrays as values (2026-09-16, AArch64 lane; `spec/lean/Oak/ArrayValues.lean`).**
An owned array of scalars `[N]T` crosses the boundary as a value under the
record rules: it is the one-field composite the C backend's wrapper struct
is (a `T v[N]` member at offset zero, the element's alignment, no
padding), so a parameter of up to 16 bytes arrives as `ceil(N*size/8)`
register chunks and a larger one by reference to a copy the caller owns,
a result of up to 16 bytes comes back in `x0`/`x1` and a larger one is
written into the `x8` area, and an argument loads its chunks or passes
`add xN, sp, #off` to a temp copy. The lowering gives an array parameter
its frame storage as an array local the prologue fills (chunk stores or
the word-and-tail copy), reads an untouched by-reference one in place
through the parked address register as it reads an untouched record
parameter, and admits an array value wherever a record value is:
`state: [8]u32 = h` and `= f(…)` initializers, `h = bump(h, 1)` and
`next.h = sha256_block(next.h, …)` whole-array assignments and stores
(previously "a store to the array"), `[8]u32{…}` literals built in fresh
storage, and results by chunk or through `x8`. The composites table
carries the array type under its spelling (`(u32[8])`), so the checker's
binding rules and the verifier's leaf model follow: the leaves of the
array composite are the elements themselves, named `p[k]` on both sides
(`Oak.ArrayValues.leaf_names_agree`), at offsets `k*size` inside the
composite (`leaf_inside`, `leaf_disjoint`), in at most two chunks when
it travels by value (`chunk_lt_two`). Homogeneous floating-point
aggregates count an array field's elements as members (AAPCS64 §5.9.5.3:
`[4]f32` is an HFA, `[8]f32` a 32-byte composite by reference;
`isHFA_float`), which also corrects a record with a float array field.
Executed (`TestE2ENativeArrayValues`): `sum8: (h: [8]u32) -> u32` by
reference and in place, `pair_sum`/`quad_sum` from one and two chunks,
`halves: (x: u32) -> [2]u32` returned in `x0` — all four proven — and
`bump: (h: [8]u32, by: u32) -> [8]u32` through `x8` with `next.h =
bump(next.h, u32(1))` in a record-returning `step`, agreeing with the C
backend. The verifier still stops at a result returned through memory
("a record result beyond two register chunks"), for arrays as for
records; that summary is the next step for the SHA-256 path, whose
`sha256_rounds`, `sha256_compress`, `sha256_block`, `sha256_compress_view`,
`sha256_init`, `sha256_update`, and `sha256_final` this increment moves
from the C backend to the native lane.
**In-place array permutations (2026-09-17, AArch64 lane;
`nativegen/array_permutation.go`).** A whole assignment of an owned frame
array whose right-hand side is exactly a permutation of that same array no
longer builds a second array and copies it back. The recognizer accepts a
direct array literal or the one-expression block aggregate-helper inlining
produces, and only when every element is a constant in-range read of the
destination, every source index occurs exactly once, the optional literal
type is the destination type, and the destination is writable frame storage.
Any statement, call, repeated or missing index, other source, dynamic index,
record element, by-reference array, or unsupported element representation
uses the ordinary value-copy lowering unchanged. For each nontrivial cycle,
the lowering retains its first value in one scalar register and walks the
cycle with a second, writing `new[i] = old[source[i]]`; fixed points emit
nothing. The exact recognition makes all source reads pure and proves that no
write can destroy a value not retained by its cycle. The checker and semantic
verifier still judge the resulting ordinary frame loads and stores against the
unmodified Oak body. BLAKE3's sixteen-word message permutation consists of two
eight-cycles: its per-round assignment is 32 scalar memory instructions rather
than 32 literal loads/stores plus an eight-instruction array copy, removes its
64-byte temporary, and saves 48 dynamic instructions over the six rounds that
permute.
**Rotates (2026-09-16, AArch64 lane; `Oak.AssemblerSemantics.ror_spelling`).**
A rotation spelled with shifts — `(x >> k) | (x << (W - k))` or the
mirrored `(x << k) | (x >> (W - k))` over an unsigned `x` of 32 or 64
bits, both counts constant and summing to the width, the operand one pure
expression — lowers to one `ror`: `rotr32(x, u32(7))` from the hash
library, inlined with its literal count, was `lsr w9, w3, #7; mov w10,
w3; movz w11, #32; sub w11, w11, #7; cmp w11, #32; b.hs trap; lsl w10,
w10, w11; orr w5, w9, w10` and is `ror w5, w3, #7`. Two rules meet. The
literal folder (`constantValue`, the extents checker's `constantIndex`,
and the verifier's `constantIndexValue`, kept in step) now folds a
difference of two literals of one unsigned type when it does not go
below zero, so `u32(32) - u32(7)` is the constant `25` and a shift by it
takes an immediate with no trap guard (a difference that would wrap,
`u32(1) - u32(2)`, is lowered as the operation, as a wrapping sum is).
The rotate recognizer then reads the two shifts as the rotation the
theorem states: for `k < w`, `(a >>> k) ||| (a <<< (w - k))` is
`a.rotateRight k` (`ror_spelling`), and the left form is the right
rotation by `w - k` (`rol_spelling`). A rotation's result is normalized
whenever its operand is, so no mask follows. The verifier executes `ror`
by its ISA semantics and proves each body against the shift spelling
(`sigma0`, `mix64` in `TestE2ENativeRotates`, both proven; the diagnostic
counts "N rotation(s) lowered to ror"). The RV64 lane keeps the shifts
(`rori` is Zbb, outside its base contract). SHA-256's compression has six
rotations per round: the saving is forty-two instructions a round, and
the trap guards leave the loop with them.

The verifier canonicalizes a constant `ror` back to this exact source
spelling before comparing terms (`asm/rotate_canonical_test.go`). This
entry requires 32- or 64-bit operations and operands of that same width.
The integrated `canonicalBitwise` also handles zero/wrapped constant
counts under `Oak.BitwiseCanonical`'s modulo-width laws; symbolic counts
and mixed-width terms do not enter it. There is no change to proof
budgets, decision order, or verdict authority. Independently
parsed one- and seven-quarter-round integer fixtures now prove by
structural equality instead of exhausting the bit-level budget; an
incorrect rotation is still refuted. This is a verifier-time improvement,
not a new machine optimization. The isolated rotate experiment predates
the fuller BLAKE3 normalization described below. Timings and scope:
`benchmarks/native/results/rotate-verifier-2026-09-17.json`.

**Slot forwarding (2026-09-16, AArch64 lane; `nativegen/forward.go`,
`spec/lean/Oak/Forwarding.lean`).** The generator keeps, per frame slot
addressed from `sp`, the integer register whose value the slot holds: a
store records the register it stored, a load the register it loaded into.
A later load can reuse the held register at the same width, or reuse its
low word for a 32-bit load. A load into the same W register still clears
the upper half of the corresponding X register. Forwarding emits a W
self-move unless that upper half is known to be zero. So
the increment of a record field, `ldr w9, [sp, #304]; add w9, w9, #1;
str w9, [sp, #304]`, followed by the field's test, no longer reloads what
it just stored (`sha256_update`'s `next.filled`). Every write of a
register drops the slots it held; a label (paths meet), a call (the
callee owns the scratch registers and may write frame memory through a
span), a store through a base other than `sp` (frame memory reached by
address), an `sp` move, a truncation of the emitted items, and the
retargeting of an emitted instruction's destination drop them all. The
rule is the frame's write-then-read (`Oak.Forwarding.load_store`,
`forward`), and a store elsewhere leaves a held slot in place
(`held_survives`) — the generator forgets exactly the slots a store's
extent overlaps. Alongside it, a comparison whose left operand is
computed — a record field, `next.filled == u32(64)` — evaluates it into
a scratch and branches on the compare, `cmp w9, #64; b.ne`, where before
the Bool was materialized and tested (`cmp; cset; cbz`;
`Oak.Forwarding.cbz_cset`, `cbnz_cset`); the flags such a compare leaves
are not offered for reuse at the else label, since a scratch's spelling
names no operand. `TestNativeShapesForwarding` pins the byte loop of an
absorber: no `cset`, no reload after a store, the `== 64` test on the
register the increment was stored from; `TestE2ENativeForwarding` agrees
with the C backend. The RV64 lane is untouched.
**Copies at the boundary (2026-09-16, AArch64 lane;
`spec/lean/Oak/BoundaryCopies.lean`).** Three copies of aggregates at
calls and returns go. A record local the function returns through `x8` —
the body's tail is the bare name of a local declared once at the body's
top level, of the result type, not from a literal, its address never
taken (`returnSlotLocal`) — is the caller's result area itself: its
fields live behind the parked result register, `next: Sha256State =
state` copies the parameter into the area, `next.filled = next.filled +
u32(1)` reads and writes `[x21, #96]`, and the return copies nothing
(`sha256_update` copied 112 bytes twice: in and out). A by-reference
argument whose callee only reads it — the callee's body never assigns,
borrows, or addresses the parameter (`recordParamTouched`), is a body and
not an extern or a unit, and no parameter of the callee is a writable
span, through which it could reach the caller's storage — can use the
original address if later argument expressions preserve its value. A
potential write takes a by-value copy while evaluating this argument.
With stable storage it is passed as
the address of the caller's own storage, `add x9, sp, #off` for a frame
record or `add x9, xR, #off` for one behind a register, where before a
temp was filled and its address passed (`sha256_compress(next.h,
next.block)` copied 96 bytes per block). And a local initialized from a
call returning a record through memory, `y: Big = step(x)`, receives the
callee's result in its own storage — reserved before the arguments
evaluate and bound after, since an argument may name an outer binding of
the same name — where before a temp received it and was copied. The
same untouched-parameter rule now admits parameters whose records hold
arrays: an array field behind a register is walked as an array field of a
computed element is (`arrayAddressReg`), so `Sha256State` arrives in
place. The theorems: the callee's reads through the caller's address are
the reads of the copy, since nothing writes the storage during the call
(`Oak.BoundaryCopies.read_in_place`), and an aggregate built at the
result area holds word for word what one built in the frame and copied
would (`build_in_place`). `TestNativeShapesBoundaryCopies` pins `step`
(no frame slot in the body: the parameter read in place, the result
written in place) and `twice` (its locals passed by their own addresses,
results received in place; one spill across a call);
`TestE2ENativeBoundaryCopies` agrees with the C backend. Not elided: a
result stored into existing storage, `next.h = f(next.h, …)`, whose
target may alias an argument passed in place — the temp stays; a callee
with a writable span parameter; a parameter the callee passes to its own
recursive call.

When a native helper is inlined, its scalar initializers can read a by-value
aggregate directly from the caller's storage before a write through a span.
A scalar store can also use its evaluated index and value. The inliner checks
each aggregate separately. A later use of that argument after a possible
write, or a later call argument that could change it, requires the original
snapshot. This permits overlap between the span and the aggregate.
`Oak.BoundaryCopies.scalar_prefix_before_writes` proves that these prefix
reads produce the same scalar locals and the same result through subsequent
writes. `TestE2ENativeSpanHelperReads` exercises both orders with an
overlapping span.

The named-local result-area rule also admits integer arrays on AArch64
(`nativegen/array_result.go`, 2026-09-17). The local must have the exact
indirect-result layout, `u32/i32/u64/i64` elements, and an extent above
16 and at most 4080 bytes, divisible by eight. Zero, literal, and copied
initializers write through the array's actual base; the name is bound
only after initialization. Exact eight-byte extents keep zeroing from
writing frame padding beyond the caller's result buffer. Any whole-array
assignment, including in a nested arm or loop, keeps the frame path so
the existing in-place permutation lowering is not disabled. Element
stores remain eligible. Parameters, address-taken locals, nonmatching
layouts, narrow/float arrays and the RV64 lane keep their previous paths.

The caller's existing by-value snapshot rules are unchanged: assigning
`words = copy_words(words)` still receives the call into distinct storage
before overwriting `words`. External callers must obey the same result
area/input non-aliasing ABI contract as for returned records. Regression
fixtures require both direct and selected bodies to be proven, including
a partial result write, a real native call, and a later result read/write
through the parked result pointer. The array-storage change itself does
not promote evidence grades; this is not a new
universal implementation-refinement theorem. The existing
`Oak.BoundaryCopies.build_in_place` is the content/location model law.

Integrated with the bitwise normalization, the real BLAKE3 compression
body using this storage is proven for all eight result chunks; the
wrong-rotate mutant is refuted (`TestNativeBlake3CompressionProven`).
This does not extend the claim to the surrounding hash API or final
linked executable.

An independent **experimental** `loop-result-homes` candidate (2026-09-17)
caches selected literal-index cells of that exact result array in callee-saved
registers for one loop, then flushes written cells before later memory uses.
The compiler offers it only under `OAK_NATIVE_LOOP_RESULT_HOMES=1`; an explicit
`OAK_OPT_SKIP=loop-result-homes` overrides the opt-in. Materialization v24 keys
it independently from private-frame `loop-array-homes` and records the smaller
two-result-home budget (the combined frame/result cap remains eight). The
budget resets per loop and leaves uncached cells on the memory path; it is a
profitability restriction, not new memory authority. It remains a
non-neutral, verifier-gated mechanical candidate; generic admission can still
be Witnessed, so enabling it is not a proof-only compilation policy.

The storage tag records origin, not a no-alias theorem. The candidate requires
the exact named return local, result layout/base/extent, zero interior offset,
u32/u64 elements, and at most 64 cells. Its whole rewritten function must be
call-free (only the closed inline conversion/`len` forms), with scalar or
owned u32/u64 fixed-array inputs, no mutable-global/nonconstant-global-aggregate
access, and no borrowed storage, address escapes, ordered blocks, unsupported
control or early exits. Immutable constant tables are allowed. The cached
loop condition and body additionally exclude dynamic indices, out-of-range
literal indices, dynamic shifts, division/remainder, and trapping float-to-int
truncation; a language trap must not bypass the flush. Computed accesses after
the flush remain allowed. These are conservative implementation checks, not a
mechanically verified matcher.

The external caller must supply ordinary nonvolatile result RAM, disjoint
from inputs and all other callee-observable objects, unpublished and unobserved
while the function executes. This is **not** an MMIO, DMA, atomic, or shared
page-table transformation. Oak-generated calls retain the existing fresh-result
and by-value snapshot rules, including a temporary for assignment back to an
input. Neither those Go rules nor caller allocation are proven by the new
algebra. [Arm's AAPCS64 result-return convention](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst#69result-return)
specifies x8 as the indirect-result address; it does not itself establish
these separation or unobservability premises. The verifier's synthetic
result-area address likewise is not a proof about an external caller's memory.

`Oak.LoopResultHomes` extends `Oak.LoopArrayHomes` with separate result/external
state. Each admitted external step supplies both a result-region frame law
and a result-blindness law; the cached step sees the actual, potentially stale
backing memory. Logical equivalence is preserved through mixed writes and
external steps, and final flush equals resident execution. The premises are
explicit: there is no theorem here about the Go generator, control flow/traps,
ABI allocation, memory ordering, atomicity, or official Arm ASL execution.
Fixed zero/one/three-trip u32/u64 fixtures prove against unchanged Oak bodies,
and a deleted flush is refuted. A dynamic input-snapshot fixture agrees with
C and is Witnessed, not Proven. Opt-in BLAKE3 remains Proven for all eight
result chunks. Despite a smaller loop, higher stack traffic and inconclusive,
regressed native timings keep this candidate off by default; the measurements
are in `benchmarks/native/results/blake3-loop-result-homes-2026-09-17.json`.
At isolated base `0ee3b6b5`, the subsequent two-home budget preserves all eleven
BLAKE frame-word promotions and reduces experimental SP-memory instructions
from 46 to 30, while all eight result chunks still prove. Selected and unselected result
writes are tested together. The same arbitrary-selected-set Lean law applies;
no caller/ASL/ordering premises change. Timing remains inconclusive; the
follow-up sweep is recorded in
`benchmarks/native/results/blake3-result-home-budget-2026-09-17.json`.
After integration onto `9530ae6f`, upstream scalar replacement and frame-store
cleanup win instead: both default and experimental search select the same
283-instruction, ten-SP-memory-instruction, 160-byte-frame body, Proven for all
eight chunks, with no result homes. The smaller budget does not replace that
body. Dedicated computed-post-flush fixtures still require actual result
homes. Historical timings are not transferred to the integrated object.

**Pair copies (2026-09-16, AArch64 lane; `spec/lean/Oak/PairCopies.lean`).**
An aggregate copy — between two locations (`copyBytes`: a record or array
value assigned, stored, passed, or received), from a by-reference
parameter's address into the frame in the prologue (`copyIn`), or from a
local into the `x8` result area (`copyOut`) — moves sixteen bytes a step
as a register pair, `ldp x9, x10, [src, #off]; stp x9, x10, [dst, #off]`,
while both locations are 8-aligned, a whole pair remains inside the
value, and both offsets fit the pair form's scaled 7-bit field (−512 to
504); the 8/4/2/1-byte tail follows as before. A 40-byte record copies
as two pairs and a word where it copied as five words; `Sha256State`'s
112 bytes as seven pairs where it took fourteen. The seam checker admits
`ldp`/`stp` on frame slots and inside regions as it admits `ldr`/`str`;
the verifier reads `ldp` as two loads and tiles `stp` on frame and
result-area memory. The theorem is that a pair copy is the word copy it
replaces (`Oak.PairCopies.pair_copy`). `TestNativeShapesPairCopies` pins
`shift` (a 40-byte parameter copied in and its result copied out by
pairs, and still proven); `TestE2ENativePairCopies` agrees with the C
backend. The RV64 lane keeps its word copies (no pair form in its base
contract).

**Carried scalar-fill indices (2026-09-17, AArch64 lane).** The
`carry-loop-index` candidate (`nativegen/affine_index.go`) replaces a
recomputed `base + i` in a rotated scalar fill with a carried index and an
endpoint `base + N`. Both are modular `u32` values; an equality exit, not
an unsigned-order comparison, handles a wrapping endpoint. The original
zero-based counter must have a dominating initializer, unit step, and a
positive immediate bound no greater than 4095. The matcher accepts one
scalar store with its original bounds guard; no additional entry or body
instruction, calls, live-out temporaries, or overlapping counter/base
registers. The old counter's register holds the endpoint. All memory
accesses retain their order and width, including writes before a bounds
trap; this is not blocked-fill or pair-store authorization.

This is a **verdict-gated** machine candidate: the existing verifier must
prove the affine coupling, loop-condition agreement under the inductive
counter bound, and the guards and write effects. There is no new checker
or verifier authority. `asm/affine_index_loop_test.go` proves the modular
shape and refuses wrong endpoints, strides, and values; the native matcher
tests pin aliases, live-outs, extra entries, and initialization refusals.
The compiler's record-field fill agrees with C, preserves neighboring
words/records/fields, and still traps on invalid table/domain indices.

The actual OS stage-2 `alloc_table` is selected and `proven`: its zeroing
loop falls from seven to six instructions per word (one scalar store and
one bounds guard remain), with one additional setup instruction, unchanged
register footprint, and the same 80-byte frame. Translation, map, and unmap
bodies are unchanged. Seven alternating whole-pilot benchmark pairs on a
loaded M4 Max do **not** establish a decoder-cycle speedup: the median
paired candidate/baseline ratio is 1.002, with three of seven pairs faster.
See `benchmarks/native/results/stage2-affine-index-m4-max-2026-09-17.json`
for raw timings and provenance. Static work removed is not a measured
whole-OS timing claim.

**Dominated span guards (2026-09-17, AArch64 lane).** The
`elide-redundant-guards` machine candidate
(`nativegen/redundant_guards.go`) recognizes adjacent `cmp wI, wL; b.hs
trap` pairs whose target label immediately traps. It removes a later pair
only when the earlier identical pair dominates it in the item-level CFG,
both registers are unchanged on every path between them, no call lies on
such a path, and no reachable instruction consumes the later comparison's
flags before overwriting them. `asm.ReadsFlags` exposes the parser's exact
NZCV-read classification so the transform does not maintain a second
instruction list. Unknown direct targets refuse the pass.

The first guard remains. An invalid index therefore traps there before any
effect, as it did before; a path reaching a removed guard has already
established the same unsigned bound. No load or store is removed, widened,
reordered, or moved. This is a **verdict-gated** candidate and adds no
checker or verifier rule: only a whole body the existing verifier proves
can select it. Unit refusals cover non-dominance, either operand changing
on one arm, calls, live flags, a different comparison/target, and a target
that does not trap. The compiler differential covers both branch arms and
the invalid-domain trap.

On the actual stage-2 pilot, the selected `proven` bodies remove 7 guard
pairs from `alloc_table` (128→114 instructions), 5 from `map_page`
(210→200), 3 from `unmap_page` (339→333), and 2 from `translate` (120→116).
All five OS differential tests pass. Seven alternating M4 Max pairs measure
the complete decoder cycle at a median paired ratio of 0.984 (1.6% lower),
with six pairs faster; see
`benchmarks/native/results/stage2-redundant-guards-m4-max-2026-09-17.json`.

**Shared record-span bases (2026-09-17, AArch64 lane).** The
`share-record-bases` machine candidate (`nativegen/record_base_cse.go`)
recognizes the final scheduled spelling of a wide record-span element base:
`movz wT, #lo; ...; movk wT, #hi, lsl #16; ...; umaddl xD, wI, wT, xB`, and
the two-instruction spelling of a stride below 2^16 without the `movk` (the
OS pilots' 2096-byte `Regime`, whose walkers repeated the base four times
where the wide form never occurred). The
elided positions may contain nearby independent scheduled instructions; a
label, branch, call, or any intervening read/write of `wT` refuses the site.
When one such
definition dominates later identical definitions, and neither the span base
nor its index changes on any path between them, the first result is retargeted
to a declared caller-saved scratch and later local reads use that carried
value. Calls delimit the region. The scratch must be absent from the whole
function suffix; a later stride temporary must be dead after the deleted
multiply; and every replaced destination must be local to its straight-line
region. The stride cannot alias the index or base through its W/X view. A
cyclic machine CFG is outside this late pass; loop optimization keeps its
separate proof and profitability path.

This changes no load, store, guard, branch, or arithmetic result. It composes
only with the scheduler and runs after it, so an unscheduled parent cannot win
by acquiring the sharing flag and scheduling cannot lengthen or split the new
live range. It is a non-neutral **verdict-gated** candidate: only the unchanged
whole-body verifier can authorize it. Unit refusals cover non-dominance,
changed base/index (including inside a sparse site), calls and control
boundaries, different stride words, intervening stride uses/definitions,
over-wide sparse sites, W/X aliasing, live deleted temporaries, cross-boundary
destinations, unavailable scratches, and undeclared scratches. The compiler
differential exercises both conditional arms and the invalid-domain trap over
a record whose stride exceeds sixteen bits.

Native materialization recipe v23 composes v22's small-unroll placement veto
with the sparse scheduled record-base recipe, v20's constant-unroll name
guards, v19's two-result-home budget, v18's exact local-view extent folding,
and the scalar-global address candidate. The key also carries
`share-record-bases` alongside v16's explicit `carry-loop-index` and
`elide-redundant-guards` keying. This closes the artifact-cache contract for
the late candidate; the registry-wide test requires every transform switch
to change the recipe key.

On the actual stage-2 pilot, the three changed selected bodies remain `proven`:
one base is shared in `map_page` (198→195 instructions), one in `translate`
(114→111), and five in scheduled `unmap_page` (287→272). The cyclic
`alloc_table` and `reset` keep their baseline proven candidates (173 and 160
instructions). All five OS differential tests pass. Seven alternating pairs
on a non-isolated M4 Max improve translation in every pair: the median paired
ratio is 0.940 (6.0% lower), with separate medians 4.36→4.07 ns/op.
Decoder-cycle timings are neutral/mixed (4 of 7 faster; median paired ratio
0.998), so no decoder speedup is claimed. Raw timings and provenance are in
`benchmarks/native/results/stage2-record-base-cse-m4-max-2026-09-17.json`.

The subsequent sparse-schedule extension, against the same byte-identical
disabled baseline, shares one base in `free_table` (32→29 instructions), one
in `walk_leaf` (145→142), two in `map_page` (198→192), one in `translate`
(114→111), and eight in `unmap_page` (287→263). `alloc_table` and `reset`
remain 173 and 160 instructions. This removes 39 instructions (156 bytes of
Mach-O `__text`; the object is 160 bytes smaller after alignment); every
selected body remains `proven`, and all five OS differential tests pass. No
follow-on runtime claim is attached because the
available host was heavily loaded during the attempted measurement.

The separate `reuse-record-base-carriers` child candidate handles the case in
which no whole-suffix scratch is free but the first computed destination
already remains intact. It is eligible only after scheduling and
`share-record-bases`. The first definition must dominate every renamed read;
the span base and index remain stable; later stride temporaries are dead; and
the acyclic linear suffix contains no call or surviving write of the carrier
through the final replacement. A later destination is rewritten only through
its dominated reads before its next definition. All materialization
instructions of that later base disappear, but guards, branches, loads, and
stores stay in place. Calls, loops, unresolved direct branches, carrier
clobbers, and non-dominated reads refuse the pass. The established
scratch-carried candidate remains an independent fallback.

This child is likewise non-neutral and **verdict-gated**; it adds no semantic
checker rule. Materialization v29 keys its lane flag independently. Against a
same-compiler `OAK_OPT_SKIP=reuse-record-base-carriers` control, the stage-2
pilot removes 3 instructions each from proven `free_table`, `translate`, and
`walk_leaf`, and 21 from the now-proven `unmap_page`. The 30 instructions are
exactly 120 bytes
from Mach-O `__text` and the object; 27 relocations remain. Both fresh builds
report zero of 22 verdict-cache hits and pass all five OS differential tests.
No runtime claim is attached because final load averages were 79–113. Exact
provenance is in
`benchmarks/native/results/stage2-record-base-carriers-2026-09-17.json`.

The `reuse-remaining-record-base-carriers` child closes the same rewrite to a
fixed point only after the one-group carrier candidate fires. Each successful
iteration removes at least one complete materialization; the next iteration
rebuilds the item CFG and liveness before making another decision. The CFG
must remain acyclic, every definition must dominate its renamed reads, the
index and span base must remain stable on every relevant path, and calls or a
write of the carrier refuse the group exactly as in the parent. The one-group
body remains an independent fallback, and the fixed-point child has its own
materialization-v31 key and non-trusted whole-body verdict gate.

Against a same-compiler
`OAK_OPT_SKIP=reuse-remaining-record-base-carriers` control, the fresh stage-2
pilot closes one additional group in proven `walk_leaf`. Its selected body
falls from 126 to 123 instructions, five to four multiplies, 19 to 18 modeled
stalls, and static cost 206.5 to 201.0. The exact removal is one redundant
`movz`/`movk`/`umaddl` record-base triple; all other selected bodies remain
unchanged. Mach-O `__text` shrinks by 12 bytes and the aligned object by 8;
all 27 relocations remain. Both objects pass all eight current stage-2 native
conformance tests. No runtime claim is attached because host load averages
were 185–237. Exact provenance is in
`benchmarks/native/results/stage2-record-base-closure-2026-09-18.json`.

The separate `reschedule-record-base-carriers` child closes one consequence of
that late rewrite: the original scheduler could not see the dependence graph
after the first destination became the long-lived carrier and the redundant
materializations disappeared. The child invokes the same MachineIR scheduler
after all record-base and scalar-address cleanup, but adopts its result only
when `machine.StallEstimate` strictly decreases. A zero-move or equal-cost
schedule leaves the byte-stable carrier parent untouched. The child has its
own materialization-v30 key, the carrier parent remains an independent
fallback, and selection still requires the ordinary seam checker and a
non-trusted whole-body verdict.

Against a same-compiler
`OAK_OPT_SKIP=reschedule-record-base-carriers` control, the fresh stage-2
pilot keeps all instruction, multiply, text-size, object-size, and relocation
counts fixed. It moves three instructions in proven `translate`, reducing
estimated stalls 15→14 and static cost 123.5→123.0, and seven in proven
`unmap_page`, reducing stalls 52→51 and cost 294.0→293.5. `free_table` is
unchanged, and a stall-neutral `walk_leaf` reorder is not selected. Both
artifacts pass all five OS differential tests. No runtime claim is attached:
the final host load average was 47–57. Exact provenance is in
`benchmarks/native/results/stage2-record-base-reschedule-2026-09-17.json`.

**Shared scalar-global addresses (2026-09-17, AArch64 lane).** The
`share-global-addresses` machine candidate (`nativegen/global_address_cse.go`)
recognizes a declared non-aggregate package global's exact address pair,
`adrp xA, G; ...; add xA, xA, :lo12:G`, after scheduling. Nearby independent
instructions may be interleaved; a label, branch, call, or intervening mention
of `xA` refuses the pair. When the completed first pair dominates later pairs
for the same symbol, and every path between them is call-free, the first pair
is retargeted to an otherwise-unused declared caller-saved scratch. Later
pairs disappear and their block-local address reads use the carried value.

The scratch is absent from the whole function suffix, every replaced address
dies at its next control boundary or definition, unresolved CFG targets and
cyclic CFGs refuse the pass, and a call always ends a group. The pass may start
a new group after the call. It does not share aggregate-global addresses and
does not move, combine, or remove any load or store. It runs after scheduling,
composes after record-base sharing, and is a non-neutral **verdict-gated**
candidate; the ordinary checker and unchanged whole-body verifier remain the
only authority for selection. Materialization v24 keys the new lane flag.

On the stage-2 pilot, selected `proven` bodies share eight addresses in
`check_range` (66→50 instructions), thirteen in `map_page` (192→166), two in
`translate` (111→107), and seventeen in `unmap_page` (263→229). The other
selected bodies are unchanged. Forty removed address pairs are 80 instructions
(320 bytes of Mach-O `__text`) and 80 relocation entries (640 bytes), shrinking
the object from 7224 to 6264 bytes. All five OS differential tests pass. Runtime
is not reported from the loaded host; static provenance is in
`benchmarks/native/results/stage2-global-address-cse-2026-09-17.json`.

**Scalar-global store/load forwarding (2026-09-17, AArch64 lane).** The
`forward-global-loads` candidate runs after scheduling and recognizes only an
exact adjacent ordinary store/load pair through `[xA]`, where the last
definition of `xA` is a declared non-aggregate global's matching
`adrp`/`add :lo12:` address. The access widths and register views must exactly
match the declaration. A byte or halfword reload becomes the equivalent
unsigned mask of the stored register; a word or doubleword reload becomes a
move, or disappears when its destination is the stored register. The store
always remains. Indexed, offset, writeback, signed, conditional, atomic,
aggregate, undeclared, width-mismatched, and non-adjacent shapes refuse.
The post-schedule rule below separately admits one final-spelling exception:
an exact dominated reload of a 64-bit scalar global already stored as zero.

The local observation is `Oak.Forwarding.narrow_load_after_store` or
`full_load_after_store`; the retained store still passes the independent seam
check, including its address provenance. This is a non-neutral
**verdict-gated** candidate, so neither those small equalities nor the matcher
can authorize a body: the unchanged whole-body verifier must prove the final
candidate against its Oak source. Materialization v24 keys the separate lane
flag and `OAK_OPT_SKIP=forward-global-loads` retains the reloads.

On the stage-2 pilot, the selected proven `check_range`, `map_page`, and
`unmap_page` bodies forward 2, 5, and 6 loads. Instruction and object sizes are
unchanged because all thirteen cells are bytes, but selected load counts fall
6→4, 20→15, and 27→21; estimated stalls fall 20→18, 41→34, and 60→52. The
same-compiler disabled control is byte-identical to the preceding
scalar-global-address artifact, and all five OS differential tests pass.
Runtime is not reported from the loaded host; static provenance is in
`benchmarks/native/results/stage2-global-load-forward-2026-09-17.json`.

**Normalized scalar-global forwarding (2026-09-17, AArch64 lane).** The
separate `elide-global-load-masks` candidate is eligible only after
`forward-global-loads`. It recognizes the exact adjacent `strb`/`strh` and
unsigned-mask spelling produced by that parent, authenticates the declared
non-aggregate scalar global again, and replaces the mask with a move, or
removes it when source and destination are the same register. Every other
shape refuses. The masked parent remains a separately selectable fallback.

The local equality `Oak.Forwarding.narrow_load_of_normalized` deliberately
takes normalization as a premise. Neither the matcher nor that theorem
establishes the premise: only the unchanged whole-body verifier may show that
the stored Oak value was already normalized to its declared width and select
the stronger body. The transform is non-neutral and **verdict-gated**.
Materialization v25 keys its separate lane flag;
`OAK_OPT_SKIP=elide-global-load-masks` keeps the masks.

On the stage-2 pilot, all thirteen byte masks are eligible: seven become moves
and six disappear. Selected `check_range` and `map_page` remain `proven`, at
46→44 and 159→157 instructions; `unmap_page` retains its pre-existing
`witnessed` trap-domain/node-budget verdict at 218→216. Stalls fall by two and
static cost by three in each body. Mach-O `__text` and the object both shrink
24 bytes (4600→4576 and 6120→6096), relocations stay at 27, and all five OS
differential tests pass. Runtime is not reported from the loaded host; static
provenance is in
`benchmarks/native/results/stage2-global-load-mask-elision-2026-09-17.json`.

**Post-schedule cleanup (2026-09-17, broadened 2026-09-18 and 2026-10-08, AArch64 lane).** Scheduling and the final
scalar-global passes above can expose copies after the ordinary late cleanup
has run. The separate `post-schedule-cleanup` candidate reruns the same
block-local `cleanupItems` fixpoint on that final spelling. The original pass
added no rewrite rule: the six rules, whole-function general-register liveness,
control-flow boundaries, and refusal conditions specified by "Late copy and
branch cleanup" remained unchanged. The 2026-09-18 ordered phase registers this transform after
ordinary `late-cleanup` and makes it eligible after cleanup. That order is what
lets the one-way phase search reach the separately checked final child for
unscheduled bodies and bodies without normalized scalar-global forwarding. Its
earlier cleaned parent remains selectable.

The rerun is non-neutral and **verdict-gated**. The seam checker checks the
rewritten machine body, and the unchanged whole-body verifier remains the
authority for selection; the cleanup equalities do not promote a witnessed
body. Materialization v26 keys the new lane flag, and
`OAK_OPT_SKIP=post-schedule-cleanup` retains the final copies.

On the stage-2 pilot, selected `map_page` removes three instructions
(157→154, static cost 249.5→246.5) and `unmap_page` removes four
(216→212, 344→340); `check_range` has no site and remains unchanged. The
current stricter verifier reports the two loop bodies as `witnessed` because
their existing root trap-domain obligations are not proven, independently of
this cleanup. The same-compiler disabled control establishes a 28-byte
Mach-O `__text` reduction (4420→4392), a 32-byte object reduction after
alignment (5944→5912), and 27 unchanged relocations. All five OS differential
tests pass. Runtime is not reported from the heavily loaded host; static
provenance is in
`benchmarks/native/results/stage2-post-schedule-cleanup-2026-09-17.json`.

The 2026-09-18 final cleanup increment adds a branch rule over adjacent alias
labels: `b L`, followed only by labels including `L`, falls through to the same
instruction and loses the branch. It never crosses an alignment or instruction.
Keeping this rule in the separately verdict-gated final child avoids perturbing
register allocation. Materialization v32 separates the new cleanup recipe from
earlier cached bodies. Against the untouched `4dac5e05` compiler, the fresh
stage-2 pilot removes 17 branches from four selected proven bodies: `map_page`
139→136, `translate` 76→71, `unmap_page` 172→168, and `walk_leaf` 123→118
instructions. `alloc_table` keeps its proven parent rather than a smaller
trusted scheduled form. Mach-O `__text` shrinks by 68 bytes and the aligned
object by 72 bytes, all 27 relocations remain, and both objects pass all eight
current OS conformance tests. Exact provenance is in
`benchmarks/native/results/stage2-alias-label-cleanup-2026-09-18.json`.

Revalidation at `79c5e56f` (2026-10-05) leaves two selected sites after later
cleanup work: one final copy in `translate` and one alias-label branch in
`walk_leaf`, both proven, for 8 bytes less Mach-O text/object and 27 unchanged
relocations. The child refuses a fill-unrolled parent: composing it there used
the bounded validation slots before `reset`'s established unrotated proof
fallback, while refusing it preserves the same optimized proven body as the
baseline. All eight OS conformance tests pass; exact provenance is in
`benchmarks/native/results/stage2-alias-label-cleanup-2026-10-05.json`.

The 2026-10-08 increment adds one deliberately narrow cross-block rule for the
final spelling: an exact repeated `add rD, rS, #imm` disappears when the first
add dominates the second, `rD` and `rS` are distinct same-width general
registers, and neither register changes on any path between the two sites. A
call, an unresolved edge, a write on one incoming path, a self-updating add, or
any other arithmetic shape refuses. The pass repeats only after a removal and
rebuilds its conservative item CFG each time. Selection remains seam-checked
and verdict-gated; this local test acquires no proof authority.

At compiler `07bca9f9` plus that rule, the fresh stage-2 OS pilot removes one
instruction from selected `translate` (54→53, cost 80.5→79.5) and three from
`unmap_page` (160→157, 259.5→256.5); both remain `proven`. Mach-O text and the
object shrink 16 bytes, all 27 relocations remain, and all eight native
conformance tests pass. Two interleaved host pairs put the isolated Oak
translate at 4.24 ns/op against 4.40–4.47 ns/op before the rule (about 4–5%);
the complete decoder cycle remains within host variance of both its baseline
and Zig. Exact provenance is in
`benchmarks/native/results/stage2-dominated-add-cleanup-2026-10-08.json`.

The second 2026-10-08 increment adds a deliberately narrow rematerialization
rule for already colored assembly. A standalone `movz`, `movn`, immediate
`mov`, or zero-register `mov` is retargeted to its only same-width copy reader
and its carrier definition disappears only when it has one reader in that
definition's reachable live range, the definition dominates the reader, and
no call or clobber lies on any path between them. The CFG walk stops at later
register kills and rejects a cycle back to the definition. Multiple reads, a
second definition on an incoming path, a bypass path, an unresolved edge, a
multi-instruction `movz`/`movk` constant, or an ordinary register source
refuses. This is not general colored-assembly value reconstruction; that work
remains with virtual-register MachineIR. The rule has no authority of its own:
the final candidate is independently seam-checked and verdict-gated.

On the stage-2 pilot, the success constant of `translate` moves from its early
carrier directly to `w0`. The selected body remains `proven` and falls 51→50
instructions (cost 79.0→78.0); Mach-O text shrinks 4 bytes and the aligned
object 8 bytes, all 27 relocations remain, and all eight OS conformance tests
pass. Interleaved translate samples average 4.26→4.24 ns/op, too small to claim
beyond the static reduction. Exact provenance is in
`benchmarks/native/results/stage2-single-use-constant-2026-10-08.json`.

The third 2026-10-08 increment carries one exact zero value through final
control flow. After the established zero-store cleanup has produced
`str xzr, [xA]`, a later `ldr xD, [xA]` becomes `mov xD, xzr` only when the
store dominates it, the matching `adrp`/`add :lo12:` authenticates a declared
non-aggregate 64-bit global, and every path between is free of calls, system
calls, all memory writes, and changes to `xA`. Other widths and values,
aggregates, bypass paths, unresolved edges, or any possible intervening write
refuse. The whole-body verifier remains the only selection authority.

Stage-2 `translate` keeps 50 instructions but loses its failure-path reload of
`trans_result`: selected loads fall 5→4, estimated stalls 15→12, and static
cost 78.0→73.5. The body remains `proven` with zero verdict-cache hits; text,
object size, and all 27 relocations are unchanged, and all eight OS conformance
tests pass. Interleaved runtime samples moved in both directions under a large
host-frequency shift, so no timing improvement is claimed. Bypassing the now
redundant shared store requires a separate branch-threading/unreachable-block
transform. Exact provenance is in
`benchmarks/native/results/stage2-dominated-zero-global-load-2026-10-08.json`.

**Dead callee-save trimming (2026-09-17, AArch64 lane).** Reallocation can
make a parameter home in x19–x28 dead while the lowering's conservative frame
still saves and restores that register. The separate `trim-callee-saves`
machine candidate runs only after `reallocate`. It recognizes the exact
lowering-generated prefix of x19–x28 saves and the matching restores, at the
same offsets, in a unique return block. Machine def-use webs remove only dead
register copies into those saved registers. A register no remaining
instruction mentions then loses its save, restore, and clobber declaration;
when one member of a pair remains, `stp`/`ldp` become `str`/`ldr` at that
member's original slot. The frame size and every other offset remain fixed.
Unknown, unmatched, and multi-return shapes do not transform.

On AArch64, the ordinary `reallocate` search path also applies one cost hint:
a web which lowering parked in x19–x28, but which crosses no call, tries an
otherwise-free x9–x17 after copy-partner coalescing and before retaining its
original register. Register pressure falls back to the original coloring, and
call-crossing values retain the callee-saved-only rule. Keeping the aggressive
coloring on the main search path lets fusion, address sharing, and cleanup
compose with it before the bounded beam prunes intermediate candidates. Where
it wins, trimming and then empty-frame elision can remove complete leaf frames
rather than only homes made dead by copy propagation.

The `retain-callee-save-carriers` child preserves the other side of the choice
without widening that beam. The ordinary fixed-point carrier closure runs
first. Only a first-carrier candidate on which aggressive closure did not fire
may atomically retry stable coloring and closure; branching at the end would be
too late because coloring itself can expose the remaining-carrier and
rescheduling opportunities. The candidate counts as fired only when the
allocator retained an admissible caller-saved alternative *and* stable coloring
enabled at least one remaining-carrier rewrite. This keeps it out of unrelated
bodies and lets an already-closed aggressive winner enter the beam first. An
identical coloring cannot masquerade as a transform. `trim-callee-saves` and
`elide-empty-frame` remain separate children immediately after reallocation;
their lane flags are preserved when the later stable branch recompiles the
body. This topology keeps carrier-heavy stable forms reachable while preserving
the aggressive path's downstream optimization opportunities and established
validation-shape ordering.

Fresh uncached OS-pilot revalidation at `da898fa2` proves every selected body
(stage2 20/20, addr_space 29/29; zero verdict-cache hits). Stage2 `translate`
falls 63→54 instructions, `map_page` 134→129, and `unmap_page` 164→160;
`walk_leaf` grows 118→121, so the complete map path is still two instructions
smaller. Stage2 Mach-O `__text` falls 3536→3436 bytes. On addr_space,
`translate` falls 81→70 and `__text` 4016→3896 bytes. No runtime result is
claimed. Artifact hashes and the complete delta table are recorded in
`benchmarks/native/results/os-leaf-callee-save-eviction-2026-10-06.json`.

The carrier-aware fallback follow-up at `ac493e3b` recovers the stable
`walk_leaf` without surrendering any of those aggressive wins. Fresh uncached
verification selects all 20 stage2 symbols as proven with 22 verdicts and all
29 addr_space symbols as proven with 31 verdicts. `walk_leaf` falls 121→118;
stage2 Mach-O `__text` falls another 12 bytes to 3424 and the object 16 bytes to
4944. Stage2 keeps `reset` 121, `alloc_table` 122, `map_page` 129,
`unmap_page` 160, and `translate` 54 instructions. Addr_space is byte-identical
to the aggressive baseline: `map_page` remains 262, `translate` 70, `__text`
3896 bytes, and the object 6080 bytes. Exact hashes and recipes are in
`benchmarks/native/results/os-stable-carrier-fallback-2026-10-06.json`.

Reallocation, stable retention, trimming, and empty-frame elision remain
**verdict-gated** candidates. Reallocation and stable retention are
shape-neutral for evaluation budgeting; the unchanged seam checker and
whole-body verifier still authorize every recoloring and edited ABI scaffold.
Materialization v33 keys both the eviction execution flag and the retention
recipe marker, while the exact machine reallocation cache also keys the
allocation options. `OAK_OPT_SKIP=retain-callee-save-carriers` keeps only the
aggressive coloring; `OAK_OPT_SKIP=trim-callee-saves` retains conservative ABI
traffic.

On the stage-2 pilot, the same-compiler disabled control establishes 28 fewer
selected instructions and 112 fewer bytes in both Mach-O `__text` and the
object (4280→4168 and 5800→5688), with all 27 relocations unchanged.
`translate` falls 91→88 instructions and stays proven; `unmap_page` falls
206→202 and retains its existing witnessed trap-domain/node-budget verdict.
The proven `walk_leaf`, `get_root_pa`, and six small accessors account for the
other 21 instructions. All five OS differential tests pass. Runtime is not
reported from the loaded host. Exact provenance is in
`benchmarks/native/results/stage2-callee-save-trim-2026-09-17.json`.

**Empty-frame elision (2026-09-17, AArch64 lane).** Callee-save trimming can
leave a call-free function with only `sub sp, sp, #frame` and the matching
`add sp, sp, #frame` observing its old frame. The separate
`elide-empty-frame` candidate is eligible only after `trim-callee-saves`. It
requires the exact lowering-generated adjustment at entry and immediately
before the unique return, equal unshifted immediates, no call, no other
explicit `sp` operand, no incoming stack arguments, and no frame objects.
Unknown, mismatched, multi-return, call-bearing, and still-stack-using bodies
do not transform. A successful rewrite removes exactly the two adjustments
and changes the declared frame to zero; every other instruction and metadata
stay fixed.

The transform is non-neutral and **verdict-gated**. Its trimmed-but-framed
parent remains selectable, and the ordinary seam checker and whole-body
verifier authorize the frameless body. Materialization v28 keys the new lane
flag; `OAK_OPT_SKIP=elide-empty-frame` retains the adjustment pair. On the
stage-2 pilot, six proven getters each lose two instructions and an otherwise
unused 80-byte frame. Mach-O `__text` and the object both shrink 48 bytes
(4168→4120 and 5688→5640), all 27 relocations remain, and both artifacts pass
all five OS differential tests. Runtime is not reported from the loaded host.
Exact provenance is in
`benchmarks/native/results/stage2-empty-frame-elision-2026-09-17.json`.

**Bottom-tested loops (2026-09-15, AArch64 lane).** A `while` whose
condition is a conjunction of simple tests — comparisons of simple
operands, Bool variables in registers, their negations — is lowered with
its test once before the loop and again at the bottom, every conjunct but
the last leaving to the exit when false and the last a conditional back
edge when true — `cmp; b.hs done; loop: body; cmp; b.lo loop; done:`; for
`lo < hi && !found`, `cmp; b.hs done; cbz wF, loop` — one branch an
iteration where the top-tested form paid its tests, a conditional exit,
and an unconditional jump (`Lane.RotateLoops`, the `rotate-loops`
transform of the candidate search, loop phase, mechanical; a disjunction
keeps the top-tested shape). The rotation is a pass over the emitted
items (`nativegen/rotate.go`), run after the loop-invariant pass, whose
loop finder reads the top-tested shape; the exit run ends at its last
exit branch, so a guard's compare first in the body (the hoisted loop's
`cmp wI, #64; b.hs trap`) is the body's and the hoisted form rotates too;
a header whose exit test hides a later test behind a setup instruction
is left as it is — the unrolled reduction's `cmp wL, #4; b.lo done; sub
wT, wL, #4; cmp wI, wT; b.hi done` until the invariant pass peels the
first test and hoists the setup (2026-09-16, "Loop invariants" above),
after which its header is `cmp wI, wT; b.hi done` and rotates: the
four-accumulator loop runs ten instructions and one branch a trip, from
fourteen and three, and proves (`sum`, `bench_sum`). The search's cost
model decides where the rotation pays: it rotates a plain byte sum over
the unrolled form when both are evidence, and leaves a three-trip
remainder loop top-tested rather than pay the peeled test. The verifier
recognizes the shape by its conditional back edge (`asm/loops.go`
`tailLoopShape`): the tail test is a run of compares and branches to the
exit label ending in the back edge, the entry test right before the
header label is the same run with its last branch to the exit under the
complementary condition, and nothing else branches to the header. Before
the entry test (or a top-tested header) may stand the loop's entry-only
tests (`invariantEntryTests`): compares and branches to the same exit
label over registers the loop never writes, the peeled invariant
conjunct. They are exits of the shape — the executor meets the loop at
the first undecided one, before any path forks around it, so the loops
keep their program order and pair with the Oak body's — and conjuncts of
its continue condition (`headerCondition` walks them first): a test the
loop cannot change decides every iteration as it decided the first, so
the summary over "entry tests and header tests" is the machine's loop
without a lemma the shape does not carry. Such a loop runs its body exactly as the
top-tested loop with that test at its header — the entry test is the
first iteration's, the tail test every later one's — so the shape is the
top-tested one with its test range at the tail: `headerCondition` walks
the tail test over the header state, an exit branch taken as the exit
and the back edge taken as the continue, and the loop is keyed at every
entry branch, so the executor summarizes it at the first undecided one
(a Bool cleared before the loop decides its own test) with the entry
state. The checker learns the taken side of `cmp wI, wL; b.lo header`
carries `wI < wL` (the fall-through of `b.hs exit` did already, the same
`Oak.Assembler.index_access` fact), so an elided element guard inside the
body stays admitted on the back-edge path. A body the verifier judges
weaker than its top-tested form — or the checker refuses — is lowered
again top-tested. On the kernels `bench_sum` is five instructions and one
branch an iteration (`ldr; add; add; cmp; b.lo`), `bench_dot`,
`bench_dispatch`, `bytes_equal`, `bytes_find`, `bytes_fill`,
`bitset_count`, and the CRC word helper rotate and prove; `bench_search`
and `bench_page_probe` rotate both their loops (the inner conditions are
conjunctions) with their verdicts unchanged; on the stdlib-bearing
program 39 bodies rotate and prove and none falls back
(`compiler/e2e_native_rotation_test.go`; 50 in the stdlib builder once the
hoisted forms rotate). The checker's taken-edge facts
are general: the taken path of `b.cond` after a compare knows what the
fall-through of `b.inverse` would, so a `b.hi header` back edge carries
the slack fact as `b.lo header` carries the index fact.

When a preceding proof establishes that the loop runs at least once, the
optimizer may delete the mirrored entry test and leave the body header
followed by one `cmp; b.cond header` tail and its immediate fallthrough
exit label. The verifier does not trust that deletion: on the sequential
arrival at the header it replays the tail compare over the actual machine
state and starts induction there only when the continuing branch is a
constant true. Unknown or false entries execute normally, and concrete
witness runs never take the shortcut. The source lowering is told to use
the same exact induction boundary, after which the ordinary coupling checks
the header values, condition, one-step transition, effects, and result. This
keeps the sixteen-way `virq.next_pending` scan compact and proven instead of
building its conditional best-so-far update into a billion-node bit term
(`TestVerifyGuaranteedEntryTailLoop`, 2026-10-06).

**Loops that break (2026-09-20, both lanes; `asm/break_form.go`,
`loopShape.breaks`).** A `while` whose body leaves it early — Oak's
`break` (`85-discipline.md` §3a), lowered as a branch from the body to
the loop's exit label — was refused on both sides: the recognizer's body
may branch only within itself, and the Oak lowering met a statement it did
not lower. Both sides now summarize such a loop as the loop that carries a
one-bit flag, which is what a `break` is once the exit is not a jump:
`#brk` is 0 at the header, an iteration that breaks sets it (the machine
side reads a body path ending at the exit label as that iteration; the
Oak side rewrites the body once, `break` to `#brk = true` and the
statements after the statement that broke under `!#brk`), and the
continue condition reads it first — `!#brk && c` — so the exit tests and
their traps are not evaluated after a break. The coupling pairs the two
flags (`#brk@L↔#brk`, L the loop's line). A counted loop with a break is
summarized rather than unrolled on both sides: unrolled, the machine forks
at the break and each path keeps a constant counter, where the Oak side's
merged selects lose the count. The Oak side lowers a loop's condition
before placing its memory markers, as the machine evaluates its exit
tests before marking: a condition reading a leaf the body never stores
(`while i < s[dom].count`, the body storing `s[dom].slots`) read the
marker on one side and the entry memory on the other. The OS pilots'
scans (`grant`, `timer`) wrote a done flag into the loop condition by
hand for want of a verified `break`; the two shapes now prove alike, and
so does an early `return` from inside a loop, which the parser lowers to
this flag form (`10-syntax.md` §2e; `compiler/e2e_native_return_test.go`)
(`compiler/e2e_native_break_test.go`: a counted scan, a span search, a
store before and after the break, a nested loop's break, on both lanes).

**Two copies removed (2026-09-15).** A widening from a narrow unsigned
type to a wide one wrote `mov wR, wR` to clear the upper half; a value a
w instruction just computed has it clear already, so only a value that
arrived otherwise — an argument register, whose upper half the caller
leaves unspecified — is written once as w, and the declaration's
retargeting then lands the computation in the variable's home
(`lsr w6, w4, #3` for `arg: u64 = u64(b >> u8(3))`, from `lsr w9; mov w6,
w9`). A function whose result is a variable in its home register moves it
to the result register directly (`mov w0, w3`, from `mov w9, w3; mov w0,
w9`). `bench_dispatch` 57 instructions, `bench_sum` 20.
**Slot forwarding (2026-09-16, AArch64 lane; `nativegen/forward.go`,
`spec/lean/Oak/Forwarding.lean`).** The generator keeps, per memory word
addressed as a constant offset from a base register — a frame slot from
`sp`, a field of a record behind a register (an in-place parameter, the
`x8` result area) — the integer register whose value the word holds: a
store records the register it stored, a load the register it loaded into.
The forwarded load reads the stored bits, including the low word of a
64-bit store for a 32-bit load. A 32-bit load zero-extends its result
when it reuses its own register. A prior W write can establish that
this extension is redundant. So
the increment of a record field, `ldr w9, [sp, #304]; add w9, w9, #1;
str w9, [sp, #304]`, followed by the field's test, no longer reloads what
it just stored (`sha256_update`'s `next.filled`). Every write of a
register drops the words it held and the words addressed through it; a
store drops the words under every other base (two bases may address the
same memory) and the words its extent overlaps under its own; a label
(paths meet), a call (the callee owns the scratch registers and may write
memory through a span), an `sp` move, an indexed store, a truncation of
the emitted items, and the retargeting of an emitted instruction's
destination drop them all. The
rule is the frame's write-then-read (`Oak.Forwarding.load_store`,
`forward`), and a store elsewhere leaves a held slot in place
(`held_survives`) — the generator forgets exactly the slots a store's
extent overlaps. Alongside it, a comparison whose left operand is
computed — a record field, `next.filled == u32(64)` — evaluates it into
a scratch and branches on the compare, `cmp w9, #64; b.ne`, where before
the Bool was materialized and tested (`cmp; cset; cbz`;
`Oak.Forwarding.cbz_cset`, `cbnz_cset`); the flags such a compare leaves
are not offered for reuse at the else label, since a scratch's spelling
names no operand. `TestNativeShapesForwarding` pins the byte loop of an
absorber: no `cset`, no reload after a store, the `== 64` test on the
register the increment was stored from; `TestE2ENativeForwarding` agrees
with the C backend. The RV64 lane is untouched.

**The register budget (2026-09-16, AArch64 lane; `nativegen/span_forward.go`,
`spec/lean/Oak/SpanForward.lean`).** Two rules against the callee-saved
file running out, which is what left the SHA-256 chain a call after the
aggregate helpers could have folded it (RESULTS.md "Aggregate helpers").
A span or view local used exactly once, in the statement that follows its
declaration, as an argument of a call to a program function — `hs: [*]u32
= span(&state); sha256_block_hw(hs, block, k)`, `w: []u8 = subslice(a, i,
u32(4)); total = total + sum4(w)` — is forwarded: the declaration goes and
the argument is the span expression itself, which the call evaluates into
a fresh pair for the call alone (`forwardSingleUseSpans`), so no
callee-saved pair is taken for the local's whole scope (a span local's
pair is never returned to the pool). The call must be unconditional in the
next statement. Earlier operands must be literals or identifier reads
whose values the initializer preserves. A subslice can trap, and its
bounds can read or change state. The original declaration stays in place
when a conditional could skip the use or an earlier call could change
a bound. `Oak.SpanForward.forward_after_stable_reads` proves this rule
for an initializer and a continuation with state and trapping outcomes.
The source verifier separately checks the body's returning inputs.
And the callee-saved registers the second lowering pass reserves
for the loop invariants (as many as it wanted, of those left after the
parameters) yield to a declaration that would
otherwise refuse the body or fall to a slot: a span local's pair, an
overflowing scratch, a scalar's home take them back (`reclaimReserve`,
`takeCalleePair`), and the pass hoists into what remains.
`TestE2ENativeRegisterBudget` pins a loop with three span parameters, a
real call, and a span local that refused as "the callee-saved registers
are exhausted" and now lowers natively; the C backend agrees. The RV64
lane keeps its own pools.

**Constant conditions (2026-09-16, both lanes; `spec/lean/Oak/ConstantConditions.lean`).**
A conditional whose scrutinee is the literal `true` or `false` — `true ?
{ … }`, the source's idiom for a scope (the hash library's `sha256_block`
opens one around its span), or a `false` that disables an arm — lowers as
the selected arm alone, in statement, value, and result position
(`constantArm`): no Bool materialized and tested (`movz w11, #1; cbz w11`),
no else label, no dead arm for the checker to find unreachable; a literal
in condition position branches always or never (`conditionBranch`). The
verifier's Oak lowering reads a literal condition as its bit where it
refused "a condition that is not a comparison", so `sha256_block` and the
bodies that call it are no longer trusted for that reason alone. The
model is the conditional itself (`Oak.ConstantConditions.select_true`,
`select_false`, `bit_true`). `TestNativeShapesConstantConditions` pins
`scope` and `pick` — no branch, select, or conditional label —
`TestE2ENativeConstantConditions` proves both and agrees with the C
backend. A block in condition position reads as its last expression
after its statements run (2026-09-23): a parenthesized condition `(a &&
b) ? { … }` is a block of one expression, and an inlined predicate's body
— `!has_mark(…)` with the callee's bindings before its test — is a block
of several; both were refused as "a condition that is not a comparison
(*ast.BlockExpression)", five of the prover's bodies among them.

**Fields in registers (2026-09-16, AArch64 lane; `nativegen/fields.go`,
`spec/lean/Oak/FieldPromotion.lean`).** A record local declared once at
the body's top level whose scalar fields a loop reads or writes keeps
those fields in callee-saved registers, as hidden locals named
`record.field` — the fields of a loop's accumulator record are then the
loop's variables. A field read is the register (in place for compares
and operands, as a local's home is), a field store writes it
(`assignVar`), and the record's memory sees the values only where the
record is used whole — copied, passed to a callee by address or by
chunks, returned, or reached as a place by any other path — when the
homes are written back first (`flushPromoted`, at `placeOf` of the
record as a whole); a whole write of the record — an assignment from
another record, an initialization by copy, literal, call, or zero —
reloads the homes from memory afterward (`reloadPromoted`). Between,
register and memory may differ, and every read goes to the register.
Promoted: 32- and 64-bit integer and Bool fields, most-touched first,
while callee-saved registers remain beyond a reserve of two for the
locals declared after the record. Not promoted: fields whose address is
taken (`&r.f`, `&r`, or a deeper path under `r`), fields of records
declared more than once or inside a loop, of parameters, of tagged
unions, and float or narrow fields. The theorem: along any sequence of
stores, flushes, and whole writes, the register reads what the
memory-resident field would hold (`Oak.FieldPromotion.promoted_reads`),
at a flush the memory holds it too (`flushed_memory`), and after a whole
write the register holds what memory holds (`reloaded`).
An index in its own register — a local's home or a promoted field's —
is guarded and read where it lies (`indexHome`: `cmp w21, #64; b.hs
trap; strb w9, [x10, w21, uxtw]`), where before it was copied into a
scratch first. `TestNativeShapesFieldPromotion` pins the byte loop of an
absorber whose `filled`, `blocks`, and `total` live in `w21`, `w22`,
`x23`: the loop's only memory operations are the byte load from the view
and the byte store into the block — `sha256_update`'s loop, with the pending
increments, comes to ten instructions where clang's is thirteen.
`TestE2ENativeFieldPromotion` agrees with the C backend, including a
record assigned whole inside its loop (`a = seed`, the homes reloading).
The RV64 lane is untouched.

**Aggregate helpers (2026-09-16, AArch64 lane; `nativegen/inline.go`,
`spec/lean/Oak/Inlining.lean`).** The native lane's helper inliner, so far
the vector helpers' (§9 "Vector helpers expanded"), also expands a small
helper that takes or returns a record or an owned array — the shape the
source-level inliner leaves alone, since an aggregate temporary is a
binding of its own there: a body of at most eight statements and no loop,
every parameter a scalar, record, owned array, span, or view, the result a
scalar, record, owned array, or unit, no dispatch and no effects row
(`aggregateHelper`). The call's argument copies, the callee's prologue,
epilogue, and result copy go with the `bl`. An argument whose later
arguments might write its storage is copied at its original evaluation
point. A stable caller-local identifier can substitute for a parameter
the callee only reads. A
field-path argument — `next.h`, `acc.h` — to a parameter the callee never
assigns, borrows, or addresses (`recordParamTouched`), when no parameter of
the callee is a writable span (through which it could reach the path's
storage) and the callee does not mention the path's root, stands for the
parameter at every use with no copy (`substituteBound`); every other
argument is declared as a copy under a fresh name. A record- or
array-valued call in expression position becomes a block expression, which
the record lowering evaluates as its statements then its tail
(`recordValueAs`); a record local the tail names keeps its storage past
the block's scope. The verifier still compares against the body as written,
the callees taken at their Oak bodies. The theorem is the substitution
lemma over a small expression language: evaluating the body with the
parameter replaced by the argument equals evaluating it in the environment
that binds the parameter to the argument's value, the declared copy
(`Oak.Inlining.eval_subst`). `Oak.Inlining.delayed_read_iff_stable`
proves that equality for every helper body is equivalent to the
argument's value staying stable until the body starts.
`TestNativeShapesAggregateInline` pins
`absorb`, whose loop drives `acc.h = step(acc.h, k)` and `fold(acc.h)`
with no `bl`; `TestE2ENativeAggregateInline` agrees with the C backend.
On the SHA-256 path, `sha256_compress` and `sha256_block` fold into
`sha256_update`'s loop once owned arrays travel as values (#472).
**Read-only borrows (2026-09-16, AArch64 lane; `spec/lean/Oak/ReadOnlyBorrow.lean`).**
A by-value record or array parameter counted as touched when its address
was taken — any `&p…` — so `sha256_compress`'s `sha256_block(h,
view(&block))` copied the 64-byte block into the callee's frame and made
the caller copy it into a temp first. A read-only borrow, the address as
the argument of `view(…)`, reads the parameter and nothing else: it no
longer touches it (`recordParamTouched`), so the callee reads the
parameter in place through its park register, the caller passes its own
storage (`readsInPlace`, which still refuses when the callee has a writable
span parameter through which that storage could change — `bump_first(b.block,
span(&b.block))` keeps its copy and reads the value before the write, as
Oak's by-value semantics say), and the native inliner substitutes a field
path for the parameter. `span(&p…)` and every other address taken still
touch. The theorem: reading through a view of the copy is reading the
storage (`Oak.ReadOnlyBorrow.view_of_copy`), and a store outside the
aggregate leaves the view's reads unchanged (`view_unchanged`).
`TestNativeShapesReadOnlyBorrow` pins `sum` reading its block in place and
`main` copying the block once, for the call with the writable span;
`TestE2ENativeReadOnlyBorrow` agrees with the C backend.

**The SHA-256 path (2026-09-16, AArch64 lane and the verifier).** Three
gaps the dbs frame scan's `sha256_update` still showed after the copies,
the pair copies, the fields in registers, and the aggregate helpers. The
verifier read a pair load through a register holding a frame address —
`ldp x10, x11, [x22, #32]`, the parked result register, a record copied
by pairs inside the loop — as "a load through a register that is not a
span base" and left the body trusted; `registerFrameMemory` now admits
`ldp` as it admits `stp`, and `frameAccessAt` tiles the pair
(`Oak.PairCopies.pair_copy`). The Oak-side model refused a call returning
an owned array where an array was expected — `acc.h = bump(acc.h, k)`,
`next.h = sha256_block(next.h, …)` — because an array type is built
afresh at each spelling and the check was pointer identity; `sameOakType`
compares arrays by length and element, scalars by width, records and
unions by their one instance. And the loop-invariant pass's reserve,
claimed before the body lowers, could take the callee-saved register a
loop's record field needed, leaving the field in memory and the hoisted
form costlier than the plain one (`sha256_update`'s report: 3293 against
2817); field promotion's `takeCalleeRegister` reclaims a reserved register
when the unclaimed ones run out. `TestE2ENativeSha256Path` pins `absorb`
— its accumulator the result area, `h` copied by pairs through the parked
register in the loop, `filled` and `blocks` in registers — no longer
trusted for the pair loads (witnessed on 410 inputs; the coupling of the
result area's loop-carried words is the next step), agreeing with the C
backend.

**The whole standard library through the checker (2026-09-13).** Running
the native backend over every function a stdlib-bearing program carries
(`examples/stdlib_builder.oak`, some six hundred bodies) found the seam
checker refusing 68 lowerings on the AArch64 lane and 165 on the RV64 lane,
and the verifier refuting three — each a fail-closed rejection of the
whole build, none a wrong binary. The causes, now closed: (1) the verifier
read a Bool field at the start of a copied 8-byte word as zero — a 1-bit
leaf rounded to zero bytes fell out of the window — and refuted the
library's correct `!parsed.scheme.present` (`recordBytes`); (2) both lanes
wrote the result register inside each arm of a result conditional, and
the checker, which is linear, then forgot the parameters' span and record
facts for the arms after it — arms now meet in one scratch register (a
frame temporary for a record result) and `x0`/`a0` is written once at the
join (`resultInto`, `resultRecordInto`); (3) a scratch register allocated
for a value not yet computed was spilled around a call, a read the
checker knows is uninitialized — only defined registers spill
(`markDefined`; every emission path goes through it); (4) the RV64
checker dropped a by-reference record parameter's region at its first
guard-forgetting point because the register is written again by a later
arm — a parameter region now holds until that register is actually
written on the path; (5) the AArch64 checker refused the write of `x1`
for a two-chunk record result while requiring it at `ret` — the second
chunk is a result register. After: the RV64 lane admits every lowering
(the build succeeds), the AArch64 lane refuses two (`text_fold_next`,
`utf8_to_utf16_bytes`: a span base copied into another register across a
label, the checker's remaining flow-insensitivity), and the verdicts over
the lowered bodies are 92 proven, 5 witnessed, 304 trusted on AArch64 and
38, 3, 295 on RV64, with `bl` the dominant trusted reason (the verifier
does not summarize calls). Pinned: `compiler/e2e_native_bool_field_test.go`;
the tally is `docs/notes/verification-chain-2026-09.md`.

**Call summaries (2026-09-13).** A call was the largest reason a lowered
body stayed trusted (`bl` in 159 of 304 AArch64 bodies, `call` in 119 of
295 on RV64). The verifier now takes a call to a program function with a
scalar signature at the callee's Oak body (`asm.Function.Callees`, set by
the native backend from the program): the arguments are the contract
registers' terms at the parameters' widths, the callee's body lowers to a
term over them — its own calls the same way, recursion refused — and the
result register receives the term in the lane's canonical form: on RV64
widened as the psABI does; on AArch64 with the bits above the result's
width a fresh unknown, since AAPCS64 leaves them unspecified (above the
low word for a Bool, the C enum). Every caller-saved register and the
flags are forgotten, as after any call. The caller's verdict is then
relative to the callee's Oak body, which the callee's own verdict covers,
and it names the callees so taken (`proven … (callees taken at their Oak
bodies: inc)`); the Oak side inlines the same calls (`inlineCall`, the
theorem decider's rule). The model found a real gap on landing: the
AArch64 lane read a narrow call result (`u8`, `u16`) straight from `w0`,
relying on the callee's zero-extension, which the ABI does not promise —
the caller now normalizes a narrow result as it normalizes a narrow
parameter, and the summary's fresh upper bits are what holds it to that.
A call the summary cannot take — no callee known, a span or record in the
signature, a body outside the term language, a data-dependent loop —
leaves the body trusted with the reason. Pinned:
`asm/call_summary_test.go` (proven, refuted, opaque, span parameter; both
lanes), `compiler/e2e_native_call_summary_test.go`.

**The last two refusals (2026-09-13).** `text_fold_next` computed an
element address (`umaddl` over a span of records), held it across the
call that produced the value, spilled and reloaded it — and the checker
cannot carry a region through a spill, so the store was refused. Both
lanes now evaluate a calling value before its place (`placeStore`: the
place is computed once for its type and rolled back, then again after the
value). `utf8_to_utf16_bytes` parked a frame address (`add x27, sp, #168`)
and a loop bound (`movz w28, #2`) in callee-saved registers and compared
the index against the register; the checker forgot both at the call and
read the compare as a register guard. A frame address or a constant in a
callee-saved register now survives a call (the callee preserves the
register and cannot touch this frame; a later write still forgets it), a
constant is part of the label fixpoint's state (kept where every
predecessor agrees), and a compare against a register holding a known
constant is the constant guard it is (`asm/check_test.go`, "guard against
a register holding a constant"). With these, `oak build --native` of the
stdlib-bearing program succeeds on both lanes: every body the backend
lowers is admitted by the checker.

**The encoder against the Sail encoder (2026-09-13).** The Sail RISC-V
model's `encdec` mapping is the ISA's own statement of an instruction's
bits, and its Lean export spells the forward direction as one clause per
instruction form. `Oak.RiscV.Enc` restates the encoder's placement
(`placeField`, `encode`: the fixed bits, each field masked to its width and
shifted to its low bit, exactly `encodeRV64Instruction`) and the table
entries the verifier decides — thirty mnemonics across the R, RW, I,
shift-immediate, and B forms, generated from `asm/rv64_encodings_gen.go`
by `asm/rv64_encoding_lean_test.go`, which holds the Lean block to the
table. `spec/lean-sail/OakSailBridge/Encoding.lean` states, for every
register number, immediate, or branch offset, that the word Oak writes for
a mnemonic is `encdec_forwards` of the instruction it spells — so the
machine words follow from the specification, and, `encdec` being a
bijection, the decoder reads them back. The thirty statements build
against the export (2026-09-14; sail-riscv 497209b9, see above). Two
shapes mattered: `encdec_forwards` is a 232-arm match, which `simp` cannot
unfold within the heartbeat budget, so each theorem `unfold`s it and
rewrites the concrete arm; and the model's branch arm is defined only for
even offsets (it guards on bit 0 and fails the match otherwise), so the
branch theorems carry the hypothesis `delta &&& 1 = 0`, which Oak's
B-form offsets — differences of instruction addresses — satisfy by
construction. Beyond the data theorems, `OakSailBridge/Execute.lean`
rewrites the generated `execute_RTYPEW`, `execute_RTYPE` and
`execute_BTYPE` bodies to their canonical monadic shape — read the two
sources, write Oak's function of them, or branch on Oak's `Br.holds` —
through the monad laws, so the register plumbing is checked as well; and
the `rv64-bridge` job of `formal-sail.yml` builds Sail from git, the
export, and the bridge on every pull request (the export required).

**Statement conditionals and `i32` indices (2026-09-13).** Three statement
shapes the standard library uses stayed with the C backend on both lanes:
a conditional with no false arm in statement position (`c ? { … }`), a
chained conditional (`a ? { … } | b ? { … } | { … }`) as a statement, and
on RV64 an `i32` element index. The lanes lower the first two as the
branch structure they are (`statementConditional`, `lowerArm`: an absent
arm falls through, a chained arm is the next test), and the verifier's
lowering takes the same shapes (`asm/verify.go`, `statementConditional`).
An `i32` index is kept in its canonical sign-extended form and guarded as
an unsigned quantity: a negative index is a huge unsigned value the guard
traps, exactly as the C backend's cast does. The RV64 prologue rule for
functions that park span parameters in callee-saved registers without
frame variables is fixed en route (the saves need a frame). Pinned by
`compiler/e2e_native_statement_shapes_test.go`.

**Constant tables (2026-09-13).** A top-level array of fixed-width
integers, `f32` or `f64` with a literal initializer that no statement writes —
no assignment, no element assignment, no mutable borrow — is a constant
table (`nativegen.GlobalArrayOf`, `compiler.nativeGlobalArrays`). Float literals
round directly to the element width and preserve signed zero. The table
bytes are a data symbol of the object (`asm.DataSymbol`, `data_<name>`
under the backend's C symbol prefix) placed in a read-only data section
after the text: `.rodata` in ELF, `__TEXT,__const` in Mach-O, and in the
executable the tail of the one loadable segment. A body takes the table's
address with one pseudo-instruction per lane — `adrl xR, sym` (`adrp` +
`add`, relocation kind `adrl21`: `R_AARCH64_ADR_PREL_PG_HI21` and
`ADD_ABS_LO12_NC`, or the Mach-O `PAGE21`/`PAGEOFF12` pair) and `la rd,
sym` (`auipc` + `addi`, kind `riscv_pcrel`: `R_RISCV_PCREL_HI20` and
`PCREL_LO12_I` against a local label) — and reads elements through it as
it reads a record's array: a literal index inside the table is a plain
offset, any other goes under the constant guard `cmp wI, #N; b.hs trap`
(AArch64 uses either the unshifted 12-bit field or its `lsl #12` form; a
bound outside that vocabulary is materialized in a register, which the
checker reads as the same constant guard) or `li; bgeu`. The
checkers know the address as a read-only region of the table's size
(`asm.Function.Tables`): an element region derives from it as from a
frame array (`elementRegion`, `deriveTableRegion`), a store through it
is refused, a symbol the program does not declare is refused. A view of
a table (`view(&T)`) is a span whose base is the table's address and
whose length is its element count; `span(&T)` is refused, the table
being read-only. With `--native --emit-c`, the inline assembly addresses the C array
itself. The generator retains arrays referenced by a table-address
instruction even when compiled C has no use for them. On AArch64 it
spells the page and low-offset relocations for the platform assembler.

**Names the lane reads twice (2026-12-03).** Three names had two readings
inside the lane, and the two met in a program the C backend builds. In
each the seam checker or the object writer refused what the lane made, so
no wrong program was built and the build ended in an error. Each has one
reading now.

- **A function under a float intrinsic's name.** The intrinsics of
  `20-types.md` §11.3.5 are names a program may declare a function under,
  and the function is then what a call names. The lowering read the call
  so; the test for a body that calls (`mentionsCall`), which decides
  whether the body has a frame record and which operands outlive a call,
  read every such name as the instruction. A caller of the program's
  `max` was lowered as a leaf with a `bl` in it, and the checker refused
  it (`bl in a returning function before saving the link register`). The
  test takes the program's functions and reads the name as the lowering
  does.
- **A local of the name of an array that went out of scope.** An array
  lowered as its elements (`scalarArrays`) stayed bound when its block
  ended, as no other kind of local does. A local of the same name in a
  sibling block, a span for one, was then read as the first array's
  elements, whose homes were gone, and the checker refused the body (`read
  of w9 before any write or binding`). The binding ends with its scope.
  One name declared twice in nested scopes is refused by the front end, so
  sibling blocks are the whole case.
- **A table beside a function of its symbol.** The table `t` has the data
  symbol `data_t`, and a function may be spelled `data_t`. A unit, the
  checker and the object know a symbol by its name alone, and the object
  writer refused the pair (`symbol oak_data_t defined twice`). Such an
  array is no table of the lane: nothing is laid out for it, a body that
  names it is left to the C backend as for any global the lane does not
  hold, and the function keeps its symbol. A natively linked program, which
  has no C backend, is refused with the reason (`the global t is a table
  whose data symbol data_t is the name of a function of the program`).
  The clash is a limit of the symbol's spelling and not of the language. A
  spelling no identifier has would remove it, and is not here.

Pinned by `compiler/e2e_native_names_test.go`.

**A sum type stored through a span (2026-12-03).** The verifier reads a
span of records or of a sum type as one memory for each leaf of the
element: `items.tag`, `items.Circle`, `items.Square` for `[*]Shape` with
`Circle: i32 | Square: i32 | Empty`. The payloads of a sum type's variants
share their bytes, so two of those memories were one place, and the two
sides did not agree on it. The machine side finds a leaf by its place (the
offset and the size of the access) and knew one leaf there, the first. The
Oak side wrote a variant's value leaf by leaf: the payload to its
variant's memory and zero to the others', which is the value's convention
for an inactive variant. So a callee that stores `.Circle(6)` through its
span parameter, lowered as it should be (the eight bytes of the value,
filled with zero, then the tag and the payload, stored to the element
under its bounds check), disagreed with its Oak body in `items.Square`,
and its caller, which takes the callee at its Oak body and writes the
result back to its own frame leaf by leaf, had the zero of the last leaf
where the payload was: `asm yields 9, Oak yields 15`. A disagreement ends
a build, so a program the C backend runs was refused. No wrong program was
built, and a body that only reads such a span was proven before and is
now.

The leaves of one place and one width have one memory, named for the
first (`recordSpanArg.leafMemory`), on both sides. A value written to an
element, or written back to a caller's frame after a call
(`frameBorrow.writeBack`), is written once for each place, as its leaves'
terms joined with `or` (`leavesByPlace`): a value carries the active
variant's payload and zero for the others, and a value read from memory
carries the same bytes under each name. A variant without a payload
therefore leaves zero in the shared bytes, which is what the lane's fill
of the value does; a body that writes the tag alone and leaves the
payload's bytes is a mismatch, not a proof. Variants whose payloads share
bytes without sharing a place (a `u8` and a `u32` at one offset, or leaves
inside one another) have no single memory. The machine side declines the
store that covers them and the call summary declines the write-back, each
with the reason, and the bodies are trusted and labeled so; before, such a
program was refused as the others were.

Pinned by `asm/union_span_store_test.go` (four stores proven; six that
differ in the tag, in the payload, in which half is written or in what a
variant without a payload leaves are mismatches) and
`compiler/e2e_native_union_span_test.go`. The verdict cache's namespace
moved (30).

**A variant an instance excludes (2026-12-03).** The decision is over
well-typed inputs: a tag parameter is one of its variants' tags
(`recordTagDomains`, `domainCondition`, `inDomain`, and the theorem
decider's `tagsNameVariants`). An instance of an indexed sum type has
variants no value of it is (`Flag` in `Expr[i64]`, with
`Flag: Bool => Expr[Bool]`; `30-adts-patterns.md` §9), and the readers
counted their tags as values. A match that omits the excluded arm is
exhaustive and its lowering traps at that tag, so the verifier refused
the build ("the machine traps where Oak yields a value"), and the theorem
decider refuted a theorem that holds with the excluded tag as its
counterexample.

The checker marks such a variant on the instance's declaration
(`ast.ADTVariant.Excluded`, `90-backend.md` §5c), and both readers now
leave a marked variant's tag, and the inputs under its payload, out of
the domain. The variant keeps its tag and its place in the layout. An
instance every variant of which is excluded has no value, and no input is
inside its domain. A variant that is not marked stays in: where the
checker has not decided, the variant is a possible value.

This is an assumption of the decision, as the tag domain is, and it is
the typing rule of the source. What makes it true is stated in
`90-backend.md` §5c: storage whose zero value would be an excluded
variant is refused (`OAK-T0303`), and the C caller of an exported
function is trusted to pass a value of the parameter's type, as it is
trusted with the tag of any sum type (`92-ffi.md` §2.3). That last trust
is not checked by anything.

Pinned by `asm/excluded_variant_test.go` (the domain, its condition and
the theorem hypothesis at each tag, with none, one, the first and every
variant excluded) and by the `d54-*` cases of `regressions/cases/
post-review`: seven `prove` lines left the ledger and twenty cases gained
a `native` line. The verdict cache's namespace moved (31).

**A narrow constant under a wider operator (2026-12-03).** The lane reads
a constant operand at the type of the operator it is an operand of
(`constantOperand`), and folded an operator inside it at that same type.
A side narrower than its operator is not of that type: in `a + (b + c)`
with `a: u16` and `b, c: u8` the inner sum is a `u8`, which wraps before
it widens (docs/spec/20-types.md §11.1). With literal arguments the
expanded call is `u16(1) + (u8(255) + u8(1))`, the inner sum was folded
as a `u16`, and the lane had 257 where the C lane and the interpreter
have 1. The verifier compares against the body as written and refused the
build where it reads the caller; where the caller is trusted (it prints)
the wrong value was built. With operands read at run time the
instructions wrap, and the value was right.

An operator is now folded at its own type, which the checker recorded,
whatever type its reader passes, and each side of it at the side's own. An
unsigned side narrower than its operator folds at its width and widens by
zeros. A signed side of another type is not folded (its widening extends
the sign, which the fold does not model) and is left to the instructions.
Without a checker (a direct `CompileFor`), an operator whose two sides do
not have one type structurally is not folded, and an explicit conversion
of a compound operand is refused as before. Unknown is not folded.

Pinned by `compiler/e2e_native_narrow_constant_test.go`: 72 constant
calls over the six pairs of widths, signed and unsigned, `+`, `-` and `*`,
the narrow operator on either side, from a caller the verifier reads and
from one that is trusted. 20 of them had another value before.

**Bounds on what is laid out (2026-12-02).** The lane's work on an array
grows with the array where it writes the whole of it, and those places had
no bound. Each has one now, a named constant of `nativegen` that is checked
before anything is allocated or emitted. Past it the lane declines: the
function, or the table, is the C backend's, and the build goes on as it
does for any body outside the subset.

- **Filling and copying in place** (`nativegen.MaxInlineBytes`, 4,080
  bytes, the largest AArch64 frame). The zero value of a local, a copy of
  an array or a record, and a result written to the caller's area are
  straight-line code: a store, or a load and a store, for every eight or
  sixteen bytes. A local of more bytes than the bound, a copy of more and
  a result of more leave their function to the C backend with the reason
  (`the local a of 1048576 bytes (the lane fills or copies at most 4080
  bytes in place)`, and `a copy of` or `a result of` so many bytes) before
  any of the object is lowered. A local past the bound loses no body. It
  does not fit a frame the lane lowers (`90-backend.md` §2c), so its
  function was left to the C backend already, but only after the lane had
  emitted the stores: 268 million of them for `a: [4294967297]u8`, which
  did not finish. The same holds of a copy into the frame, such as an
  array passed by value. A result, and a copy between two places outside
  the frame, are in no frame, and there the bound moves bodies: a function
  that returns 8,192 bytes was lowered, in 5 s where one that returns 4,080
  takes 1.4 s, and is the C backend's now. The cost grew with the square of
  the size and nothing ended it: a result of 16,384 bytes was not lowered
  in ten seconds, one of 65,536 held seven gigabytes when its build was
  stopped after thirty, and a copy of 16,388 bytes ended the build in the
  assembler, on a load whose offset the instruction cannot hold. The sum
  is bounded as each local is: a declaration is declined when the slots of
  its function are already past the lane's frame (`a frame of more than
  4080 bytes before the local a2`), so a function of many locals under the
  bound is not filled local by local before its frame is found too large.
  A loop would lift the bound and is not here. It is new machine code: it
  needs a frame beyond 4,080 bytes to hold the local, and a verifier that
  reads a counted loop of stores as the zero value of the whole array.
- **Zero tables** (`nativegen.MaxTableBytes`, 67,108,864 bytes for a
  program). A table is built whole in the compiler and carried whole by
  the object, whether or not a lowered body reads it. A table whose
  elements are written out is as large as the source that spells it. A
  zero table, one with no initializer or an empty one, is not: its length
  is one number, and `big: [4294967296]u8` held four gigabytes in the
  compiler for a program whose `main` is `42`. So the zero tables of a
  program are laid out in the order they are declared while their bytes
  together stay within the bound. The bound is a limit of this layout and
  not of the language: a zero table is written out in bytes. A symbol of
  the zero-fill section, which takes no bytes of the compiler or of the
  file, would remove its reason, and is not here. Until then the bound is
  64 MiB, the largest zero table measured to build: the compiler holds
  five bytes for each byte of it, some 360 MB at the bound. Up to the
  bound a program is laid out as it was, in every mode: a zero table of 2
  MiB that `main` reads is proven and exits 42 under `--native`, under
  `--link oak` and under `--verified`. Past it a zero table is not laid
  out: nothing is allocated for it, the object does not carry it, and a
  body that names it is left to the C backend with the reason (`the zero
  table big of 67108865 bytes (the lane lays out at most 67108864 bytes
  of zero tables)`). The C backend keeps the array, in no bytes of the
  file. A program linked by the Oak assembler, or held to the verified
  profile, has no C backend and is refused with the array's size and the
  bound.
- **The count of an array** (`nativegen.MaxArrayElements`, 4,294,967,295
  elements). The lanes count an array in 32 bits: an index is compared in
  32 bits against the length as a 32-bit constant, and an index of more
  bits traps when a high one is set. An array of more elements, which the
  compiled lanes otherwise index (`90-backend.md` §6d), is not the lane's:
  as a global, a local or a parameter it leaves the function that names it
  to the C backend where it is resolved (`the array big of 4294967297
  elements: the lane counts an array in 32 bits`). This is a limit of the
  lanes and not a repair of the count: they are not widened to count in 64
  bits. Before it the length was taken modulo 2^32, and `big[last]` with
  `last: u64 = 4294967296` trapped on a `[4294967297]u8` where the C
  backend stores and reads the element. The verifier has the same limit
  on its side and reads no such array ("Arrays the verifier does not
  count", above), so a body that reached it with one would be trusted and
  not proven; with this bound no lowered body names one.

A function declined for any of these is reported as any other that stays
with the C backend, and `--verified` refuses the program with the same
reason. Pinned by `compiler/e2e_native_large_arrays_test.go`, and by the
corpus cases `post-review/d25-slice-of-a-long-array-that-fits` and
`post-review/d25-long-array-is-zeroed`, which state a native result.
The verifier reads a table as the span its Oak name
denotes (below, "Table reads"). A constant scalar global is
folded into every body that reads it, so a natively linked program admits
both kinds of global (`allNative`). Measured constants (§10b of
`60-effects-allocation.md`) use writable storage initialized from the
host and range-checked before `main`. The system-linked mixed build supplies
this startup hook through the C backend. The Oak linker currently refuses
a program declaring a measured constant. On the stdlib-bearing program the
tables lowered every body that indexed a global on both lanes with no
checker refusal, and `oak build --link oak` moved from refusing the first
global to naming the bodies still with the C backend (36 on AArch64, 120
on RV64). Pinned: `compiler/e2e_native_tables_test.go` (both lanes
native; the C build agrees; the freestanding executables carry the bytes
and run under QEMU), `asm/isa_test.go` (the `adrl` sample), the object
and executable writers' tests.

**The type of a conditional's arms (2026-12-04).** The arms of a
conditional widen into its type (`20-types.md` §11.1): `c ? n | x` with
an `i32` `n` and an `i64` `x` is an `i64`. In value position the lane
read a conditional at its first arm's type (`typeOf`), lowered every arm
at that type and widened the result: the wider arm was cut to the first
arm's width and what was left extended, so `4294967294` came out as `-2`.
A function whose body is such a conditional returns each arm on its own
path and was right; the expansion of a call with literal arguments, and a
local declared with the conditional, were not. Where the verifier reads
the unit the build was refused ("asm yields 7, Oak yields 42"); in a unit
that is trusted the wrong value was built. The type is now the one every
arm widens into (`joinArmTypes`): a literal arm takes the type of the
arms beside it, an arm without a type of its own has no say, and arms
neither of which widens into the other leave the function to the C
backend. Both lanes share the reading. Pinned:
`compiler/e2e_native_conditional_arm_width_test.go` (every pair of
widths, both orders, a caller the verifier reads and one that is
trusted).

**A refinement named like a primitive (2026-12-04).** A refinement may
carry a primitive's name (`u8: type = u32 where value > 5`); in a type
position the name is still the primitive, and the call `u8(x)` is the
refinement's construction, which the checker marks
(`ast.CallRefinement`). The lowering of a theorem took the construction
by its guard and so had its value, but gave the call the width of its
spelling where a context asked for the operand's own width
(`operandContract`): `u32(u8(x))` was widened from 8 bits, so `oak prove`
decided `f(x) < 256` for `f: (x: u32): u32 = u32(u8(x))`, which is false
at 300, and refuted `f(x) == x`, which holds. A construction now has its
base's width, signedness, and kind wherever a call is read: its
contract, whether it is a float, a constant index through it, and, where
no guard was handed over, the constructor's own case, which refuses it.
The Go serializer of the lowering written in Oak (`asm/syntax.go`)
leaves a theorem with a construction to the Go lowering, as it does one
under any other name. The checker's binding decides where the call carries one, both ways:
a call it bound to the builtin (`ast.CallIntrinsic`), such as the
`u8(0)` the compiler writes for a derived check beside a refinement
named `u8`, is the constructor and has no predicate (`guardOf`); a call
without a binding is read by its name among the guards. No call is read
by its spelling once the checker has marked it: a constant index through a construction (`t[u8(1)]`,
whose predicate fails) was read as the constant, and the theorem
decided where the program traps. The functions of `asm/` that read a
call or a type by its name are listed with what keeps a refinement from
each (`asm/call_by_name_sites_test.go`); one that is not listed fails
the test. On the native lane a refinement under a primitive's name
left the function to the C backend (`NativePrimitiveRefinement`); one
under a conversion's name did not, so `u8_trunc_u32: type = u32 where
value > 5` was lowered as the truncation and its unit proven against an
Oak body read the same way: 300 came out as 44. The check now takes
every name the lane reads as a builtin (`nativeBuiltinSpelling`: the
scalars, the named conversions, the checked arithmetic family, the
float intrinsics, the atomics, and `len`, `assert`, `span`, `view`,
`subslice`), and every function of `nativegen/` that starts a lowering
asks it, the unused entry `Compile` included, which did not
(`nativegen/call_by_name_sites_test.go` holds both, and the list of the
lane's functions that read a call by its name). Pinned:
`compiler/e2e_native_refinement_named_conversion_test.go`,
`prove/refinement_named_like_a_primitive_test.go`
(over `u32` and `u16`, beside the same program under another name and,
over `u16`, the enumeration of every value).

**A value of a refinement (2026-12-04).** A refinement is its base
(`20-types.md` §12): the C backend passes `S: type = u64 where value <
4` in one register. Its declaration has the shape of a sum type of one
variant whose payload is the base, and the lane laid a value of it out
as one (`adtLayoutOf`): a tag and a payload, sixteen bytes in two
registers. A unit with a parameter of the type took its next parameter
from the register after, where the C backend's caller had passed
nothing: `second: (g: S, x: u64): u64 = x` was proven against a model of
the same layout and returned what `x2` held. The lane and its callers
in C agree on no value of the type, so a function that takes, holds, or
returns one is left to the C backend ("a value of the refinement S"),
and the verifier reads no refinement as a sum type (`namedType`). The
verified profile had refused such a program already, its caller being
the C backend's. The fault needs one side of a call in C, so every
kind of type the lane places by a rule of its own goes through that
boundary both ways, as a parameter before another one and as a result
(`compiler/e2e_native_c_boundary_test.go`): sum types of one variant
with and without a payload, of bare variants, of payloads of two
widths; records of one field, of one byte, of two halves, with padding,
of three words, nested, and with a `Bool` field (four bytes on both
sides); an array of two words; `Bool`; the narrow
integers of both signs; and a refinement. All have the C backend's
value; the refinement by being left to it. Not in the table: floats and
records of them, vectors, spans and views, and function values, whose
functions the lane's marker for "the C backend's" does not reach or
which have their own tests. Pinned:
`compiler/e2e_native_refinement_value_test.go`.

**A literal-only operand (2026-12-04).** An operand built from literals
alone has no type of its own; beside a typed operand it takes that
operand's (`25-type-inference.md`). For an operator the checker left no
record for, the lane typed the expression by its left operand
(`typeOf`), and a bare literal with no context reads `i32`: `q := 7 | x`
over a `u64` `x` made `q` a 32-bit local, and a value past 32 bits lost
its upper half; `(0 | ^3)` beside a `u16` was compared signed at 32 bits
(`operandType`, which took only a bare literal for untyped). The unit
of the first is trusted, its inferred local being one the verifier does
not type, so the wrong value was built; the second was refused. The
lane now reads a literal-only expression as the checker does
(`literalOnly`, the rule of `typechecker.literalOnlyWalk`): beside a
typed operand the operator has that operand's type, and a literal-only
side of a comparison is untyped as a bare literal is. Pinned:
`compiler/e2e_native_literal_left_operand_test.go` (four operators, a
literal and a difference of literals on either side, at `u64` and
`u16`, bound without an annotation, over a conditional, and under a
comparison; a caller the verifier reads and one that is trusted).

**The result of an expanded helper (2026-12-04).** The lane expands a
small helper over aggregates in its caller (`aggregateHelper`), the
callee's body in place of the call. It took every type name that is not
a scalar it places for a record's, the builtins it does not place among
them (`u128`, `int`, `uint`), so `pub H: (): u128 = 18446744073709551610`
was a helper returning an aggregate, and its body stood in `H() > 3`
without the type the helper gave it: two literals, compared signed at
32 bits. The caller is trusted, its comparison having no operand the
verifier types, and the wrong value was built; a helper with a record
parameter and a literal body made the same comparison, which the
verifier refused where it read the caller. A builtin's name is not an
aggregate's (`typechecker.BuiltinTypeName`), and a helper whose result
the checker types by its context (an expression of literals, or a
conditional or block of them: `contextTypedResult`) is not expanded:
the call stays, with the callee's declared type. Pinned:
`compiler/e2e_native_expanded_helper_result_test.go`.

**A negative constant in a narrow comparison (2026-12-04).** A value of
a signed type narrower than its register sits there extended by its
sign: an `i8` -4 is `0xfffffffc`. The AArch64 lane folds a constant
operand to its bits at the type's width (`constantOperand`: 252), which
serves as the immediate of a sum or a difference, the result being
normalized after it, and not of a comparison, which reads the register
as it is: `cmp w9, #252` against -4 is not equal, so
`assert((y + (3 - 10)) == (y + (3 - 10)))` at `i8` trapped. The
verifier refused such a unit ("the machine traps where Oak yields a
value"); a trusted one would have trapped. A constant that is negative
at a narrow signed type (`narrowNegative`) is no longer a comparison's
immediate, in a branch, a value, or a select: it is materialized
extended, as a literal is (`constant`). The RV64 lane compares
registers and was right. Pinned:
`compiler/e2e_native_narrow_signed_compare_test.go` (five spellings of
the constant at `i8` and `i16`; asserted, as a Bool, and selecting a
value; three comparisons at a value below, at, and above the constant;
a caller the verifier reads and one that is trusted).

**The inputs of a witness (2026-12-04).** A loop the verifier does not
prove is run on concrete inputs, on both sides, and the unit is
"witness-checked" where the runs agree. The inputs were a grid: every
scalar parameter drawn from one set of nineteen small non-negative
values (0 to 81), whatever its type. So a signed parameter was never
negative on a witness, none was above 81, and a constant the body
compares with was among them only by chance: a lane that compared an
`i8` with -4 wrongly agreed with its Oak body on all 293 inputs that ran
("A negative constant in a narrow comparison"), and the wrong program
was built. After the grid the witness now runs the edges
(`loopWitnessEdgeInputs`): for each integer parameter, at its own width,
the edges of its type (all ones and the value below, the top bit and the
value below it) and the integer constants of the body and its callees
(`witnessConstants`: literals, negated ones, and expressions of
literals folded) with their neighbours, each in three inputs of the
grid in the parameter's place. The constants a comparison or a pattern
reads are drawn first, whatever their size, since they decide a branch;
then the others, nearest zero first, up to sixteen in all; where a body
holds more, its line says how many were not drawn ("; k constants of
the body were not drawn"), and how many of those a comparison reads
where the compared ones alone pass the limit (", c of them compared").
The callees are the ones the body reaches, call by call. The line also
says how many of the agreeing inputs stand at an edge or a constant
("(e of them at an edge or a constant of the body)"), and where such
inputs were made and none ran to an end, each driving a loop past the
unrolling budget or trapping on both sides, it says that ("(none of the
m at an edge or a constant of the body ran to an end)"): the unit's
agreement is then the grid's alone. They run under a
work allowance of their own, so a body that spends the grid's on a few
inputs still runs them; an input that drives a loop past the unrolling
budget ends without a verdict, as before. With the lane's fault put
back, that unit is refused at `a=252, n=1`. "Witness-checked" remains
agreement on inputs, not proof: what it now says is that the inputs
reach the type's edges and the body's own constants, one parameter at a
time. The two witnesses that look for a trap on one side alone
(`oakTrapsWhereMachineYields`, `machineTrapsWhereOakYields`) still draw
from the grid, 48 inputs and 6 runs: a unit that traps on the machine
for a negative or a large input where Oak yields a value, in a body the
verifier does not otherwise read, is not seen by them. That is the next
step. Pinned: `asm/loop_witness_edges_test.go`.

**The operand of a named conversion (2026-12-04).** A named conversion
`{T}_{row}_{S}` states its operand's type, and the checker types the
operand by it (`20-types.md` §11.3.4). The lane typed the operand by the
target (`convert`, `convertOp`): under a float target an integer literal
had no integer type to take and was an `i32`, so
`f32_round_u64(18446744073709551614)` converted the low 32 bits as
signed, -2.0 where the value is 2^64; every literal of 2^31 or more
under `u32`, `u64` and `i64` rows to `f32` and `f64` was wrong. Where
the verifier reads the unit it refused; in a function with an effect,
whose unit is trusted, the wrong value was built. The operand is now
lowered at the type the name states, on both lanes. A literal below
2^31, a typed local, a constant, and a literal in a constructor were
right and are unchanged. Pinned:
`compiler/e2e_native_named_conversion_literal_test.go` (22 literals
across seven rows, each against the same value from a typed local; a
caller the verifier reads and one that is trusted).

**The first integer register of a function with a float result
(2026-12-04).** A function with a float or a vector result returns in
`v0` (`fa0` on RV64), so `x0` (`a0`) is to it an argument register like
any other, and a call in it that passes an integer writes it. Both lanes
left the first integer register out of such a function's clobbers, as
the place of its result, whatever the result's kind, and the lane's own
check of its lowering refused the body: "write to undeclared register
w0". A build that stopped, on programs every other lane builds: a float
result through a generic callee, a constructor, or any call that takes
an integer. The register is left out only where the result is an
integer's. Pinned: `compiler/e2e_native_float_result_call_test.go`
(both lanes).

**A body the verifier does not type (2026-12-04).** A unit the verifier
declines is trusted, with its reason (§5). Among the reasons are those
that say the verifier could not give an operand of the body a type or a
width: an inferred local without an unambiguous source primitive type,
a comparison with no parameter operand, a conditional or block the
checker types by its context, a float literal outside a float context,
a negation or an arithmetic operand of unknown type or width, a
conversion from an operand of unknown width (`asm` `untypedBodyReasons`).
Such a unit is not like one declined for a call it cannot follow or a
budget: the lane lowered the body at a type of its own choosing, and
nothing checked the choice. Three wrong values of the lane stood in
such units ("A literal-only operand", "The result of an expanded
helper"). A function whose unit is declined for one of these reasons in
its own body is left to the C backend (`asm.UntypedBody`), the line
reading "left to the C backend (the verifier does not type its body:
…)"; a caller, whose reason is its callee's body, stays the lane's. The
checker knows the types the verifier lacks; handing them to both the
lane and the verifier is the repair that gives these functions back.
Pinned: `asm/untyped_body_test.go` (the list; a body that reaches each
of the eight reasons where the verifier is handed it without the
checker's types; and that every reason of the lowering that speaks of
an unknown type or width is in the list),
`compiler/e2e_native_untyped_body_test.go`.

**A builtin type's name where a type is written (2026-12-04).** Where
a type is written, a builtin's name is the builtin, whatever the
program declares under it (`typechecker.BuiltinTypeName`): with `uint:
type = | A: u64 | B: u8` a parameter `f: uint` is a `uint`. Two readers
here took the declaration instead, for the builtins they do not place
as scalars of their own (`int`, `uint`, `ptr`, `uptr`, `u128`, the
storage floats, `string`, `never`, `any`).
The native lane resolved such a name through the program's records and
sum types (`layoutOf`), so the parameter was the declared type, sixteen
bytes in two registers, and the parameter after it was taken one
register late; the verifier's `namedType` read the same declaration
and proved the unit. `second: (f: uint, g: u64): u64 = g`, called from a
function of the C backend's, returned what `x2` held: a proven unit and
a wrong value. Under a refinement the lane was right only because a
refinement's value is left to the C backend ("A value of a
refinement").
The theorem lowering read the name through the decider's guards
(`oakTypeOf`), so with `int: type = u32 where value > 5` a field `f:
int` was the refinement's base under its predicate, and a theorem over
the record assumed `value > 5` of a field that holds -3: `r.f > 5` was
decided.
A builtin's name is now read through neither a guard nor a declaration
in a type position: the lane leaves a function with a value of such a
type to the C backend ("a value of the builtin type uint"), and the
lowering has no model of the type, so a theorem over it is not decided
by the Go ladder. The fixed-width names were taken before either reader
and are unchanged; a call of the name is still the declaration's
("A refinement named like a primitive"). Pinned:
`compiler/e2e_native_builtin_type_name_test.go` (three names under a
record, a sum type and a refinement, as a parameter, a local's type and
a result, the caller in C), `asm/builtin_type_name_test.go` (ten
builtin names beside a refinement, a record and a sum type under each:
neither the name nor a record with a field of it is read; a fixed
width is the builtin; a refinement under its own name is its base).

**The inputs of a trap witness (2026-12-05).** A body without a
summarized loop whose two-way trap-domain obligation is not proven is
"witness-checked", and built, unless a witness run shows the two sides
trapping on different inputs (`machineTrapsWhereOakYields`,
`oakTrapsWhereMachineYields`). Those runs took the grid alone, so a
difference on an input the grid does not hold was never a mismatch: a
machine body that traps at `b = 1234`, on a negative `i32`, or at the
minimum, against an Oak body that returns its argument there, was
witness-checked although the refuted obligation printed the very input.
A trap witness now runs three sets (`trapWitnessInputs`). First the
input the refuted obligation names: the decision's model, laid over an
input of the grid and taking the names the grid binds (scalars and span
lengths), so it is a witness only once both sides ran on it; an element
or a package cell the model chose is not carried. Then the grid. Then
the edges of "The inputs of a witness", ordered one value at a time
across the parameters, each of the last two sets under the same budget
of runs. A mismatch needs what it needed before: the machine's run
trapping and the Oak run yielding without a trap of its own, or the
reverse. What stays open: an obligation the deciders leave undecided
names no input, and a constant only the machine compares with is then
reached only if the grid or an edge holds it; a vector result has no
witness run; a body with a summarized loop takes the loop witness's
inputs. No verdict rises: the wider inputs can only refute.



**The contents of a witness's spans (2026-12-05).** Every witness
input read one memory, the fixed one (`elementValue`): element `k` of a
span is a mix of the span's name and `k`. So on every input two spans
had contents of their own and were equal nowhere but by chance, and no
element was zero or all ones but by chance. A body that compares two
spans, or looks for a zero, took one side of that comparison on all of
the grid and the edges: a machine loop that answers "not the same" for
every pair of non-empty spans agreed with a body that compares them on
all 190 inputs that ran, and was witness-checked. A witness input may now
name another memory (`witnessElement`, which every concrete read of an
element goes through on both sides, so the two runs of one input read
one memory): every span the same mix; every element zero; every element
all ones; the spans equal in their first three elements and their own
from there. After the grid and the edges a loop witness runs these
(`witnessContentInputs`), each standing in up to three inputs of the
grid whose first span holds two elements or more, and, for a unit with
two spans or more, the shared memories again with every span at the
longest's length, under an allowance of their own. A unit's line says
how many of them ran. What stays open: the memories are four, chosen by
hand, and say nothing of a body that turns on one particular element
value other than zero and all ones; a record span's leaves share the
memory's rule and are not varied apart; the trap witnesses of a body
without a loop still read the fixed memory; a vector parameter's lanes
are the grid's. No unit becomes proven by these inputs. One label can
rise, and did for one unit of the library: a unit none of whose witness
inputs ran to an end was "not verified ... no completed witness"
(trusted), and is witness-checked once one of these does. `base32_decode`
traps on both sides on every input of the fixed memory, whose bytes are
not base-32 text, and agrees on one input of another memory; its line
says "on 1 concrete inputs", which is the whole of its evidence.

The memory of all ones is a NaN in every element of a float span, and it
found a fault of the verifier's own, not of a unit: the summary of a
call gave the callee's span parameters a contract without the element's
floatness, so `left[i] == right[i]` in a callee was equality of the bits
on the machine's side of the comparison and the IEEE comparison on the
Oak side. A caller of the library's `matching_prefix_len` at `f32` was
then a mismatch, though its unit compares with `fcmp` and is right (a
program over spans of NaN has the same result from both backends). The
callee's contract now says its elements are floats, on both sides. With
the two sides one reading, callers that were witness-checked for this
difference alone are proven.

**The leaves of a record on a witness (2026-12-05).** The edge inputs
of "The inputs of a witness" stood in each integer *parameter*; a record
parameter's leaves, which the grid binds by name (`p.x`), stayed the
grid's: small and never negative, whatever their types. Each integer
leaf of a record parameter now has edge inputs of its own, at its own
width: the edges of its type and the first four constants of the body
themselves (not their neighbours: a record of sixteen leaves would
otherwise bring thousands of inputs). A Bool leaf, a float leaf and a
tag stay the grid's. And a trap witness of a body without a loop, which
read the fixed memory alone, runs a fourth set after the edges: the
inputs that name another memory ("The contents of a witness's spans"),
under the same budget of runs. A machine text that also traps where the
first bytes of two spans are equal was witness-checked, the input its
refuted obligation named carrying no element; it is a mismatch on the
memory in which every span holds the same contents. What stays open: the
named input still carries no element, so an obligation refuted at one
particular element value is decided only if a memory holds it; a leaf's
constants are four.

**The name of an instance at a wide value (2026-12-05).** A generic
declaration instantiated at a value (`Tag[41]`) is a declaration under a
name the checker makes from the argument (`Tag_41`), and the lane and the
verifier find it by making the same name from the type expression
(`asm.TypeApplicationName`). The lane spelled an integer argument itself,
by printing the literal's signed field. A literal from 2^63 to 2^64-1
holds its bit pattern there (`ast.IntegerLiteral.Wide`), so for
`Tag[18446744073709551615]` the lane asked for `Tag_-1`, where the
checker's name is `Tag_18446744073709551615`. No declaration has the
first name, so the lane failed closed: the function that names such a
type in a local, a field, a parameter or an argument of another
application was left to the C backend ("a local of type
Tag[18446744073709551615]", "the record Holder (field t: ...)"), where
the same program at 41 was a proven unit. No wrong value came of it. The
lane now asks the checker for the spelling
(`typechecker.ValueArgumentAtom`) and holds no copy. Measured on the
nineteen pairs of programs of the change that admitted such arguments
(D95): eight places and three programs written by hand were left to C at
2^64-1 and proven at 41; all nineteen now have the same lines of the lane
at both, and give 42. The census read a number in brackets as an array's
length and left six such cases out; it now takes a number for a length
only where the brackets open a type or follow another pair.

**A refinement's construction in a unit (2026-12-05).** The unit
verifier did not read a construction of a refinement: an Oak body
`Small(n)` beside `Small: type = u16 where value < 300` was "a call to
Small", the unit was "not verified … trusted per §5", and it was built
whatever it computed. A unit that masks its argument to eight bits stood
for the construction: 1 at 257, and no trap at 300. The verifier had the
reading already, for the theorem decider. The unit verifier now uses it
for a refinement the unit's program declares without type parameters:
the construction is its argument at the base's width, and the input on
which the predicate fails is one the Oak body traps on. In the value
comparison it carries no trap, as an index or a shift count does not;
in the trap-domain obligation the failed predicate is a source trap, and
on a witness's input the run stops there. So the unit above is a
mismatch ("disagrees with its Oak body"), the unit that returns its
argument without the guard is a mismatch ("Oak traps where the machine
yields a value"), and the unit that keeps the low sixteen bits and traps
at 300 and above is proven. A call the checker bound to a builtin is
not a construction, and a function of the program under the name is the
function (`guardOf`). Still not read, and trusted as before: a
construction of a refinement with type parameters, one whose base is not
a scalar, and one whose predicate the verifier cannot lower. A parameter
whose type is a refinement does not reach the verifier: the unit checker
refuses it at the asm boundary, so no hypothesis is taken from a
parameter's type. The guard for a refinement declared under a
primitive's own spelling is unchanged: such a unit uses its Oak body.

**The upper bits of a narrow argument on a trap witness (2026-12-05).**
On AArch64 the register bits above an argument narrower than 32 bits are
unspecified, and the machine's side has them as an input of its own. A
trap witness named no value for them, so the machine's run on a witness
input was not concrete: a compare of the register did not decide, the
trap behind it was not seen, and a unit over a `u16` that traps at 299
where its Oak body yields 299 was witness-checked and built. Every input
of a trap witness now gives those bits the value zero, and the named
input gives them the bits the refuted obligation chose. A unit whose
trap depends on bits that are not zero is found by the named input
alone; the grid and the edges do not vary them.

**The name of an instance at a type the root gave up (2026-12-05).** A
type the root declares under a name the language means stands in the
tree under an internal spelling (83-modules.md), and the checker names
an instance of a generic type at it as the program wrote it (`Pair_len`)
or, where a builtin type has the name, by a spelling no program can
write. The lane and its verifier named an instance by joining the
spellings of the application as the tree writes it, which then named no
declaration: a function over `Pair[len]`, or over the root's generic
`u8[u16]`, was left to the C backend where the lane lowered it before.
Both now ask the checker for the instance's name
(`TypeChecker.ADTApplicationName`, handed to a unit as
`asm.Function.ApplicationName`) and join only where the checker does not
know the application or where there is no checker: a hand-written unit,
whose join finds no declaration where it is not the checker's name. The
lane does not lower a function over an instance at the root's type under
a builtin type's name (`Pair[u8]` beside the root's `u8`): its argument
is a refinement or a declaration the lane reads as such, and the
function is left to the C backend.

**The flag of a joined return (2026-12-04).** A function without a value,
or with a scalar one, whose returns stand in conditionals of two paths is
joined by the lowering (docs/spec/10-syntax.md section 15): each return
sets a flag, and a test of the flag follows the conditional. The Oak side
of the verifier joined the flag as it joins any local, `has > i ? (x == i
? 1 : done) : done`, a conditional that holds the flag before it twice.
The terms are shared, so that is one more node for each return; every
reading of a term as a tree, and every rewrite that does not keep the
sharing, is twice the size for each. A body of sixteen such returns took
the native build a minute, one of twenty passed 3 GB in eight minutes,
and one of ninety did not end. Three things changed, none of them what is proven:

- **One conditional for a shared second arm** (`iteTerm`). `c ? (g ? a :
  d) : d` is built as `(c and g) ? a : d`, for every term and not for the
  flag alone: the two are equal on every assignment
  (`asm/conditional_shared_else_test.go`, which also holds that a chain of
  forty such links grows by a constant for each).
- **A path is read whole before it is split** (`sourceTrapProof.onPath`).
  The trap-domain obligation decides each machine end on its path, and
  split the path on every conditional among its facts, to a depth of
  eight: 255 walks for an end whose trap did not turn on any of them.
  The path is read first with its conditionals as facts, as the leaf of
  a split already reads them, and split only where that does not prove
  it.
- **What is normalized once is kept** (`sourceTrapProof`, `guardChain`,
  `pruneUnderFactsIn`, `respellIn`). The walks of one proof share a
  canonical table and a respelling memo, and the converse direction
  reads the machine trap's ends once for a body and not once for each
  source trap. `canonicalMemo` and `canonicalLinear` are functions of
  their term alone, so a table that is kept gives what a fresh one gave.

Sixteen returns build in six seconds and thirty-two in twenty-four, each
unit proven as before (`compiler/e2e_native_guarded_returns_test.go`).
Ninety build, proven, in seven minutes and 3.2 GB: the decisions of the
stores' values, one for each store over the stores before it, are what
is left, and they are not bounded as a whole. The allowance of the path
walks (`trapWorkLimit`) still counts the nodes it is handed and not the
ones it builds. On the standard library no verdict moved and the object
is the same bytes. The verdict cache's namespace moved (32).

**Leaves at one offset (2026-12-04).** The payloads of a union's variants
share their bytes, so the leaves of a by-reference record may stand at one
offset, each under its tag. Where a caller hands such a record on to a
callee, the verifier built the callee's parameter from one leaf for each
offset, the last the layout named: for `Both: i64` beside a record whose
first field is an `i64`, the callee's `Both` was the record's field under
the record's tag, which is zero where the value is a `Both`. The unit of a
function that hands a sum type on (`same: (a: Rel, b: Rel): Bool =
derive.equal` calls the derived function) was refused with a
counterexample the machine code does not have; where the widths differed
it was left trusted. The callee's leaf is now the bytes the record holds
there (`leafBytes`): every leaf of the caller's that stands in the range,
under its guards, a wider one's bytes there and narrower ones placed, as a
load reads them. A load of a range inside a leaf, which was outside the
subset ("a load from a record argument cutting through a field"), is the
leaf's bytes there: a derived function reads a `u8` payload where an `i64`
of another variant stands. A range that cuts through a leaf, and a
callee's leaf where none of the caller's starts, fail closed as before.
The model is the one a load had: a leaf is zero where its tag does not
hold. Pinned: `asm/shared_offset_leaves_test.go`,
`compiler/e2e_native_shared_offset_test.go`. On the standard library four
units that were trusted for a load inside a field are proven
(`varint_ok`, `varint_value`, `varint_signed_ok`, `varint_signed_value`),
no other verdict moved, and the object is 144 bytes smaller (458,984),
the proven units taking their optimized bodies. The verdict cache's
namespace moved (33).

**The verified profile (2026-09-14).** `oak build --verified` holds a
program to the verified native profile: every body the program reaches is
lowered by the native backend and carries a proven verdict — none
witnessed, none trusted, none left to the C backend — and the Oak
assembler links it alone (`--link oak` is implied). The theorem such a
build stands for is the chain of this section: each body's Oak semantics
(the extraction, `Oak.LoweringRefinement`) equals the emitted assembly's
(`Oak.AssemblerSemantics`, `Oak.ArmASL`, the Sail bridges) under the
checker's memory discipline; what the chain does not yet cover is stated
where it is trusted (the checker facts and the writers in STATUS, the
RV64 export in the audit note). A program the profile refuses gets the
burn-down list: every reason with the bodies it holds back, largest
first, so the distance to the profile is a number that moves
(`Compilation.verifiedProfile`, `SemanticModel.NativeVerdicts`,
`NativeFallbacks`). On the stdlib-bearing program the first list holds
380 bodies on AArch64 and 453 on RV64; the largest reasons are record
results beyond one register chunk, vector or floating-point parameters,
the path budget, table reads (`adrl`/`la`), unit callees, and calls
returning a `Result` — the order in which the verifier grows next.
Pinned: `compiler/e2e_verified_profile_test.go` (a proven program links
on both lanes; a variable shift count is refused with its reason; a body
left to C is refused with its reason). A proven verdict is relative to the callees its
summaries took at their Oak bodies (§8, call summaries), so the profile
accepts a body only when every one of them is accepted too, to a fixpoint
(`compiler.provenRestingOnUnproven`); a body that rests on a callee that
is trusted, witnessed, left to the C backend, or outside the native lane
is refused as "proven, resting on a callee that is not proven", naming
the callee — the chain the profile stands on is closed, not assumed. A
body proven only as an ordered sequence of system effects (§8, "System
effects") is held back too, under its own reason: the order and operands
of its system instructions are proven, what they do is not.

**Entry reachability for executables (2026-11-28).** "Every body the
program reaches" is now what the native backend lowers in an executable
build, not every body the program declares. `Options.EntryReachable`
(set by `EmitExecutable`, and by the CLI's executable builds and `oak
run`, not for objects, libraries, or tests, whose exported or named
functions are entry points too) restricts native lowering and verification
to `nativegen.CallGraph.EntryReachable`: `main`, every kernel, and
everything they mention by name — a call, a function used as a value, a
dispatch realization — over the program after source-level inlining and
operator rewriting. Exported functions `main` never mentions are not
roots: nothing outside a static executable calls them. The bodies left out
stay in the program, so the C backend still emits them; the Oak linker
encodes only lowered bodies, and a lowered body that named one would leave
an undefined symbol, which it refuses (`executable: undefined symbols`), so
an edge the graph missed fails closed rather than linking. Neither the
verified profile nor `allNative` counts the unreached bodies
(`SemanticModel.NativeUnreachable`). Before this, an executable that
imported the standard library lowered and verified every library body:
`examples/stdlib_ring.oak` spent 612 s of wall time and 10.5 GB of
resident memory on 726 verdicts for a program that reaches 7, and now
builds in 4.5 s and 290 MB with the verdict cache off; `--link oak` links
it for linux/arm64, and `--verified` refuses it on one reached body (`main`,
a local `[*]RingCursor`) instead of hundreds of unreached ones. The same
change fixed the hot spot that profiling found first: the BDD variable
order's union-find (`componentBlaster`) walked uncompressed parent chains,
quadratic in a comparison's atoms; `find` now compresses paths without
changing any root, so the order, and every verdict, is unchanged. Pinned:
`nativegen/callgraph_test.go` (`TestCallGraphEntryReachable`: exports
`main` never mentions are out, a function passed as a value is in, a
program without `main` has no entry reach) and
`compiler/e2e_verified_profile_test.go`
(`TestE2EVerifiedProfileIgnoresUnreachableBodies`: an unreached C body
neither refuses the profile nor the Oak linker; the same body reached from
`main` still refuses, naming it).

**Record results of two chunks, aggregate call summaries, unknown frame
bytes (2026-09-14).** The first burn-down of the verified profile. A
record or union result of 9 to 16 bytes comes back in two register chunks
(x0 and x1; a0 and a1) and is verified chunk by chunk: `Verify` runs the
paths once per chunk, each run delivering that chunk's register against
the same chunk packed from the Oak body's aggregate value
(`packAggregateChunk`, the padding masked by `leafMask`), and the verdict
is proof only when both chunks are proven (`(both result chunks)`). A
result past 16 bytes, returned through the area x8 addresses, is still
trusted, now with that reason. A call to a program function returning a
record or a sum type of up to two chunks is summarized like a scalar call:
the callee's body is lowered to its aggregate value over the argument
terms, packed into its chunks, and bound to x0 and x1 (a0 and a1), with
the padding bits fresh unknowns (`callN#padK`) as the ABI leaves them —
so a caller matching on a `Result` a callee returns is proven relative to
the callee's Oak body. A load of frame bytes no store on the path reached
— the padding of a record chunk stored at a narrower width, the payload
of a union variant not constructed — no longer refuses the body: the
bytes are fresh unknowns (`frame#<addr>`) that later loads of the same
byte see again, so a result that never reads them is unaffected and a
result that depends on them is refuted (the body computes from
uninitialized memory), never matched by accident; a witness run still
refuses such a load, since a chosen value could coincide. The RV64
frame model takes the AArch64 lane's byte-granular slots (`storeSlot`,
`loadSlot`): a record chunk stored with `sd` is read back field by field
with `lw` or `lbu`, which had been trusted as "a load whose width differs
from the slot's store". And the RV64 lane binds record and union
parameters as the AArch64 lane does (`bindRV64Params`): up to 16 bytes as
one or two register chunks assembled from the leaves, beyond that by
reference to the caller's copy, a load through which reads the leaf at
its offset — they had been trusted as "vector or non-integer parameters".
On the stdlib-bearing program the proven bodies rose from 115 to 127 on
AArch64 and from 42 to 113 on RV64, with no mismatch and no change in the
C build. Pinned:
`compiler/e2e_native_verdict_aggregates_test.go` (two-chunk results
proven chunk by chunk, a `Result`-returning callee taken at its body, a
one-chunk record parameter's padding, both lanes), `asm/frame_test.go`
(an unstored slot's bytes refute a result that reads them and leave one
that does not).

**Table reads (2026-09-14).** The verifier reads a constant table as a
span named by the table's Oak identifier: `adrl xR, sym` and `la rd, sym`
bind the register to the base `&T` (`asm.Function.Tables` carries the
element width and signedness beside the size, `asm.TableName` the Oak
name), a load through it is the element term `T[k]` — the same select
term the Oak side gives `T[k]`, with functional consistency between
reads — and `len(T)` on the Oak side is the constant element count. The
bytes themselves are not consulted: both sides read the same memory, so
the equivalence is over the same uninterpreted elements, and a witness
run draws them from the fixed element function as it does for a span.
The trusted reason `instruction adrl`/`la` is gone from the tally: the
proven bodies rose to 137 on AArch64 and 120 on RV64. With it, the
layout table a body carries (`Composites`) also spells the result types
of the program's functions, so a summarized call returning a record or
sum type finds its layout. Pinned: `compiler/e2e_native_tables_test.go`
(the table-reading bodies proven on both lanes).

**Span arguments in call summaries; a Bool's cell (2026-09-14).** The
call summary's span aliases (the twenty-ninth increment above) landed
the same day as a second implementation of the same idea, which is
dropped in its favor; what remains of it is a finding: a summarized
`Bool` field's cell is the C enum's whole word, defined 0 or 1 by the
callee, so the summary's padding unknowns must leave it alone
(`definedMask`, over `leafMask`'s single bit). The first tally with
aliased span arguments reported one mismatch (`path_get_esc`) that was
exactly that, and none after. Pinned:
`compiler/e2e_native_verdict_aggregates_test.go` (`head_sum` over
`first_two`).

**Aggregate arguments in call summaries; well-typed union tags
(2026-09-14).** A callee's record or union parameter of up to two chunks
is bound in the summary from its argument registers (`unpackAggregate`,
the inverse of `packAggregateChunk`: each leaf the slice of the chunk at
its offset and width), so `text_decode_ok(result)` and its kind are
taken at their Oak bodies; a parameter past 16 bytes, passed by
reference, is still refused. The layout table a body carries spells the
parameter types of the program's functions as well as their results.
Landing this exposed a latent gap in the decision itself: on the asm side
a union parameter's chunks are assembled with each payload leaf under its
tag (`compositeLeaf.guarded`, since the variants overlap in memory),
while the Oak side binds every payload leaf free; on a tag outside the
variants — an input no well-typed program produces — the asm traps where
the Oak match falls through its last arm, and once a summarized callee
read the payload the two sides disagreed there (`encoding_failure` and
seven more, all the `X_failure` shape). The decision is now over
well-typed inputs: `recordTagDomains` notes every union tag parameter's
variant values, `decideEqual` compares both sides under the condition
that each tag is one of them (`domainCondition`; outside it both sides
are the same zero), and the witness runs skip assignments outside it
(`inDomain`). The lowering's terms are unchanged, so
`Oak.LoweringRefinement`'s transliteration still holds; the assumption is
the decision's, and it is the typing rule of the source. Proven bodies:
149 on AArch64, 132 on RV64, no mismatch. Pinned:
`compiler/e2e_native_verdict_aggregates_test.go` (`check_ok` passing a
sum type to `is_ok`).

**RV64 stores through spans as memories (2026-09-14).** The RV64 lane
records a store through a span base in the path's write log
(`spanStoreRV64`, the address resolved as a load's is: `rv64SpanAddress`
over `&v + K` and `&v + (idx << s)`), so the Oak side's assignments are
compared as memories on RV64 as they have been on AArch64
(`decideEffects`). The trusted reason "a store through a span" is gone
from the RV64 tally: 149 bodies proven on RV64, 151 on AArch64.

**Exit tests that read memory (2026-09-14).** The path budget was the
verified profile's largest reason, and most of it was one shape: a loop
whose exit test reads an element under a guard — `while nd > 0 &&
digits[nd-1] == 48`, `while i < len(text) && text[i] == 32` — which the
recognizer did not take as a loop (its header held only pure register
instructions ending in a branch to the exit label), so the executor
unrolled it until the budget stopped it. The header is now every exit
test from the label to the last branch leaving the loop, and an exit
test may hold an element guard (a branch to the trap block, whose taken
path traps as the Oak side's element read does), the guarded load itself
(a scalar load through a span or table base, read as the executor reads
it), and — the RV64 lane's spelling of `&&` — a forward branch to a label
inside the header, which forks the header's paths (`loopShape.internal`,
`isGuardBranch`, `isHeaderLoad`). The continue condition is then the
disjunction over the header's paths of "this path is taken and no exit
test on it is taken" (`headerCondition`, a small path walk bounded by
`headerPathBudget`); the exit tests' temporaries — a compare operand's
setup, a loaded element, a short-circuit's flag — are scratch, never
paired as loop-carried and unbound past the loop, which generalizes the
one setup register the RV64 lane excused before. An undecided branch at
any header branch, internal or exit, summarizes the loop; a forward
branch after the last exit is the body's own conditional, as before. On
the stdlib-bearing program the path-budget bodies fell from 71 to 43 on
AArch64 and from 58 to 34 on RV64; proven bodies rose to 165 and 158.
Pinned: `compiler/e2e_native_loop_header_loads_test.go` (both shapes,
both lanes, the C build agreeing).

**Calls and spills inside loops (2026-09-14).** With the exit tests
reading memory, the remaining path-budget loops were, almost all of
them, loops that call a program function — in the exit test (`while i <
n && is_space(text[i])`) or in the body (`total = total + weight(t[i])`)
— and the spills the native backend places around such a call. A call
to a program function is now summarized inside the loop as it is outside
(`summarizeCallInLoop`): on the header's paths and on the body's, the
callee's result a term over the iteration's fresh symbols; a callee with
memory effects (stores through spans, package cells) is refused, since
the loop summary carries registers and frame slots, not memories. The
recognizer takes such a call in a header or a body when its target is a
function of the program (`findLoopsIn` knows the callees), and a spill
or reload of the frame in the header too (`isFrameSpill`); the call's
result registers are temporaries, never paired as loop-carried. The
loop-carried frame slots are now tracked at the store's width — a
spilled `w` register is a 4-byte slot (`s<addr>:4`), an `x` register an
8-byte one — where before a narrow store in a body refused the loop, and
the RV64 lane's body runner takes frame memory through the same slot
model instead of refusing it. `OAK_VERIFY_TRACE=1` now also reports
every back edge the recognizer does not take as a loop, with the reason
and the function, which is how these shapes were found. On the
stdlib-bearing program the path-budget bodies fell to 21 on AArch64 and
10 on RV64; what those loops leave behind is now mostly stores through
spans inside loop bodies (23 and 14 bodies), which need the span memory
carried through the summary — the next shape. Pinned:
`compiler/e2e_native_loop_header_loads_test.go` (`skip_blank`, `weigh`:
a `pub` callee in an exit test and in a body, both lanes).

**A call's result register as a loop variable (2026-09-18).** The
result registers of a summarized call were temporaries without
exception, and a value that travels through the call's argument and
result register with no move between the iterations was therefore no
loop variable at all: `crc32c_update` with its registers reallocated
keeps `state` in w0 into `crc32c_chunk` and out of it, the summarizer
read the header's value for w0 at every iteration, `state` had no
pairing, and every optimized form of the body was set aside as
witnessed while the identity was kept. A call's result register the
body reads before it writes — a call reads its argument registers, an
instruction its sources and memory bases (`callCarriedResults`) — is
now a loop-carried register at the callee's result width; one the body
consumes stays a temporary. The rotated, fused, scheduled, reallocated
form of `crc32c_update` proves (`i↔r25`, `state↔r0`) and is selected.
Pinned: `compiler/e2e_native_call_result_carried_test.go`.

**Span memories through loops (2026-09-14).** A store through a span
inside a data-dependent loop body was the last shape the loop summary
refused, and with the loops themselves recognized it was the largest
reason left after vectors and floats. The write log (`spanWrite`) now
has a marker: from a loop's marker on, a span's contents are the unknown
memory `loop<K>.<span>` — the span as some iteration of loop K sees it,
and as the loop leaves it — whose element at an index is a select over
that name (`memoryAt`). Both sides place the marker at the loop for every
span the body stores through: the asm side finds those spans by a
discovery run of the body whose other traces are undone, the Oak side by
a walk of the body (`spanStoresIn`). The iteration then runs on the
marked memory — its reads see the unknown memory, its stores layer on it
— and each side's loop event records the iteration's stores, each under
the body path it happens on (`loopEvent.writes`). The coupling proof
compares them pairwise (`coupledWrites`): the same spans, the same
number of stores, indices and values proven equal under the coupling and
the body premise, guards equal, an inner loop's marker matched by name.
The memories after the loops are then compared as `decideSpans` compares
them — the final element at a fresh index over the entry memory — under
the coupling and the exit premise; a unit function whose only effect is
the memory takes this path with no result term (its proof is the coupling
alone, with no witness run). This is an induction: equal memories at
entry, iterations proven to store alike on equal state, so the two
unknown memories are one memory. Found on landing: the executor returned
the effects of the state at a loop's exit branch, not of the run past
it, so the marker never reached the comparison. On the stdlib-bearing
program the bodies trusted for a store in a loop body (23 and 14) are
gone; proven bodies rose to 174 on AArch64 and 165 on RV64. Pinned:
`compiler/e2e_native_loop_stores_test.go` (a unit fill, a copy with a
result, a conditional store; both lanes), the `fill` case of
`compiler/e2e_native_span_effects_test.go`, now proven on both lanes.

**Unmarking a loop memory twice dropped an enclosing loop's marker
(2026-09-16, fixed).** `loopEvent` unmarked a memory the iteration never
stores to in two places — inside the loop that collects the iteration's
stores, and again after it. The first consumed the event's entry log, so
the second read an absent entry as "nothing was written before the
loop" and deleted the memory's write log outright. When the loop was
nested, that deleted the enclosing loop's marker with it, and the
enclosing loop then read its own log past the end: the compiler panicked
(`slice bounds out of range`) on any program whose loop over a span sat
inside another — `id_pool_allocate`'s bit scan, in
`TestE2ENativeDispatchingFunctionStaysWithTheCBackend` over the CRC and
SHA program. The first unmark now leaves the restore to the second,
which puts the entry log back and keeps the enclosing marker
(`TestE2ENativeNestedLoopKeepsTheOuterMemoryMarker`); the after-loop
obligations that rested on the deleted log still discharge —
`reset` keeps `s.free_stack` and `alloc_table` keeps `s.free_count`
(`TestE2ENativeCellsAroundLoopProven`,
`TestE2ENativeStage2AllocTableProven`).

Marking is still not idempotent: two writable parameters rooted at one
span of records flatten to the same leaf memories, so a memory can be
marked twice while one name has one recorded position in the write log.
Making the marked memories unique loses those two proofs to "the memory
after the loops was not proven equal".

**An array field of records (2026-09-17).** A span of records models each
leaf of its element type as its own memory, `s.count` for a scalar field
and `s.xs` for an array field, the leaf of element `d` living at index
`d` and an array element at the linear index `d·N + k`. An array field
whose elements are *records* had no model: `s[d].surfaces[i].x` was
refused on both sides — "a load through a register that is not a span
base" reading, and the store not recognized at all — so a body touching
one was trusted, and every proof over it was out of reach. It is the
shape a window manager's surfaces take, and the one its scene invariants
wait on.

The leaves were already enumerated correctly: `compositeLeaves` recurses
through a record element type and names them `surfaces[0].x`,
`surfaces[0].y`, `surfaces[1].x`, … at their true offsets. What was
missing was the index over them and the address that reaches them.

A leaf of such a field now keys its memory by the field *path* with the
index taken out — `s.surfaces.x` holds the `x` of every surface of every
record, at the linear index `d·N + i` — so one array of records yields
one memory per leaf of its element type, and a store to `x` cannot be
confused with a read of `y`. Each field's stride is the distance between
the same leaf of two consecutive elements, which is the element record's
size and not the leaf's cell; the cell was right only because an array of
scalars has one leaf per element.

The address is the other half. The lowering materializes both indices
into the base — the span base, `d` scaled by the record's size, `i`
scaled by the element's, and the field's offset within the element —
where a scalar array field leaves the element index in the addressing
mode. The machine side reads one scaled index and stopped, so it now
flattens the sum instead and classifies the two scaled terms by their
factors (`recordNestedElementOf`), the record's size naming one and an
array field's stride confirming the other. The load compares its size
against the *leaf's* cell rather than the stride, since a field of an
element is narrower than the element. The store takes the same path.

On the Oak side the walk down `v[i].f…[j]` accepted one array index and
only as the outermost level. It now takes each level as a field or an
index in either order, down to the span's own, so `v[i].a[j]` and
`v[i].a[j].f` both resolve — the second to the leaf memory the machine
side computes. An array of arrays is still refused: the leaves do not
name it.

Pinned: `compiler/e2e_native_nested_record_span_test.go` — every field of
an element read and proven at the bit level, narrow fields among them, a
store proven in `s.surfaces.x` by name, a write to one field followed by
a read of another, a constant element index, a comparison of two
elements' fields, and a loop storing through the field, with both
backends agreeing on the values.

**An element as a value (2026-09-17).** `sf: Surface = s[d].surfaces[i]`
binds a whole element to a local, and neither side had it. The machine
loads the element's eight bytes in one go, which matches no leaf — the
leaves are its fields. The Oak side stopped earlier still, at the span's
name: a place is walked down to an aggregate local, and a span parameter
is not one.

A machine access wider than a leaf is now read as the leaves it covers,
packed in the little-endian order the load put them in, provided they
tile the range *exactly* — in whole cells, with nothing left over. A
partial or straddling access is refused, and so is an element with
padding: a byte no leaf covers is not a field, the machine loads
whatever is there, and the two sides would not agree on it. The two
addressings differ only in where a leaf lives, so the reader takes that
as a parameter (`leafPlacer`) and serves an element of the span and an
element of an array field of records alike.

The Oak side builds the element from its type's own shape
(`recordSpanElementValue`), each leaf read from the memory that holds
that field across every element, so the value agrees leaf for leaf with
what the field accesses would have read. The element type's name is now
kept on the span's model, which is what makes the shape reachable.

**An element assigned as a value (2026-09-17).** The writer's
counterpart. `s[d] = Box { … }` and `s[d].boxes[i] = Box { … }` were
refused on both sides: the Oak side resolves an assignment's target to a
scalar leaf and an aggregate target is none, and the machine side
refused the `stp` a whole element of four words is spelled with.

The Oak side lowers the assigned expression as an aggregate of the
element's type and writes each of its scalar leaves to that leaf's own
memory at the element's index — leaf for leaf the mirror of the read, so
a value written and read back agrees. The machine side splits a store
wider than a leaf across the leaves it covers, under the same exact
tiling the wide read requires, and a pair store writes each of its two
registers at its own offset through the same splitter. A record whose
element has padding is still refused in both directions: a byte no leaf
covers is not a field, and writing through it would put something where
the Oak side has nothing.

The verdict names the leaves: `proven equal to its Oak body in the span
memory it writes (r.boxes.x, r.boxes.y)`. A pair store through a span of
*scalars* remains refused — a span's element memory is one element per
index, and a pair writes two.

**A loop bounded by a field, and where its coupling stops
(2026-09-17).** `while i < s[d].count` comes back witnessed rather than
proven — "no register is an affine image of the loop variable `total` of
loop 1 at its header" — while the same loop with the bound read into a
local first,

```
n: u32 = s[d].count
while i < n && i < u32(4) { … }
```

is proven, and is the better code besides, since the load leaves the
loop. The workaround is therefore no hardship, but the reason is worth
recording, because it is not the bound and not the counter.

**Fixed 2026-09-17: a loop marks what it can write.** Both sides now
decide the marker set before anything reads it, from a walk that fails
closed — the Oak side over the body's statements, answering yes to an
index assignment, a call that is not a conversion or `len`, or any form
it does not enumerate; the machine side over the body's items, answering
yes to any store, any call, and anything that is not an instruction or a
label. A body that can write nothing marks nothing, both sides read the
entry memory for a memory that genuinely does not change, and the loop
above is proven by coupling. A body that does write is unchanged: the
marker goes on, and the verdict still names the memory.

The two attempts that did not work are worth keeping. Lowering the Oak
condition before marking, to match the machine side's order, makes both
sides read the entry memory even for a memory the body *does* write,
which is wrong and would hide the case rather than expose it. And
lifting the guard into a separate path through `loopEvent` — rather
than leaving the one path and only skipping the marker set's population
— silently dropped the header's trap domain, because the condition must
be lowered before the loop event is pushed for a trap in it to belong
to the header. The minimal edit was the safe one.

What follows is the diagnosis that led there.

The message is doubly misleading, and the first reading of it here was
wrong. The search does reach the right pairing: printing every pairing
it tries shows `i↔r4`, the correct one, offered first at depth 0 — and
rejected before it recurses, by the pending check on the loop's continue
conditions. Everything after that is the search working through wrong
pairings, and the message names the last slot to run out of candidates.

The conditions differ in where they read the bound:

```
oak: (loop1.i lo ((d lo len(s)) ? loop1.s.count[d] : s.count[d])) and (loop1.i lo 4)
asm: (loop1.i lo s.count[d]) and (loop1.i lo 4)
```

The Oak side reads `count` from the loop's *unknown* memory
`loop1.s.count`, the machine side from the entry memory. Both are
reading a memory the body never writes — the body writes `xs` — and the
marker on `count` is dropped afterwards for exactly that reason (§8's
loop memory markers). The Oak condition has already captured it by
then.

The asymmetry is an ordering one. The machine side computes its header
condition *before* the markers are appended (`headerCondition`, then
`summarizeLoop` marks), so its condition reads the entry memory. The
Oak side appends the markers first and lowers the condition after, so
its condition reads the marked memory. Making the Oak side match would
fix this case in one move, and is not obviously right: a condition that
reads a memory the body *does* write should see the iteration's memory,
not the entry's, and that is a question about the machine side's order
as much as the Oak side's. Marking only the memories the body writes
would fix it from the other end and needs a conservative walk of the
body, which no longer exists in the tree.

Both are completeness questions, not soundness ones: the verdict falls
back to evidence, which is what it is for. Pinned:
`compiler/e2e_native_loop_bound_field_test.go` — the read-only loop
bounded by a field proven by coupling, the storing loop still proven in
the memory it writes, and both backends agreeing on the values.

**A match arm's payload binder belongs to its arm (2026-09-16).** The
Oak side lowers a match by running each arm from the locals the match
forked from (`selectMatch`, `lowerMatchStatement` restore them before
each arm) and selecting the arms' outcomes on the arms' conditions. The
pattern's payload binding was installed before that restore, so the
restore put the binder's name back to whatever it held beforehand — and
for a binder reused across two matches in one body, that was the previous
match's last arm. Every match after the first in a body therefore read
its arms' payloads as the earlier match's, which for a dead arm is zero,
and folded to its fallback.

The binding is now installed inside the arm, after the caller's restore,
and dropped when the arm ends, which is also the binder's real scope
(`matchArms` hands the caller a `bind` to call). It was a refusal, not a
weaker verdict: `area_sum`'s Oak term came out `3*r` where the machine
computed `3*r + w*w`, and the verifier refuted a correct body, which
fails the native build of any program with two matches over a union.
Pinned: `compiler/e2e_native_union_binder_test.go`, and the rv64 union
program (`compiler/e2e_native_rv64_test.go`), whose `area_sum` is three
matches in one body.

**A loop's memory marker holds where the loop is entered (2026-09-16).**
The marker says a span's contents past the loop are the unknown memory
`loop<K>.<span>`, but a loop whose condition is false at entry runs no
iteration and touches nothing, so what it says is true only under the
loop's own entry test — its continue condition at the header's entry
values (`loopEvent.entryCondition`). Both sides now guard the marker with
it (`guardMarker`), and the guarded marker reads as
`(entered ? loop<K>.<span> : <span>)` in `memoryAt`, the shape a guarded
marker already had for an inner loop reached on some of a body's paths.

Without the guard the two sides disagreed exactly where the trip count is
zero, and only when one side's code tested entry before the loop while
the other's model did not: the machine side reaches the guarded shape on
its own, by merging the path that skips the loop into the path that runs
it, so a body with a peeled entry test compared a conditional memory
against the Oak model's unconditional one and the memory after the loops
went unproven. Loop-invariant hoisting peels exactly such a test, so
every hoisted form of a loop over a record span lost its proof and the
search kept the plain body — the os pilot's page-zeroing loop stopped
hoisting anything (`compiler/e2e_native_licm_test.go`, the regression).

A memory no path of the iteration stores to is dropped with the same
argument, for the entry memory it replaced: the marker over-approximated
it and nothing wrote it. This matters because a span of records marks one
memory per leaf, so a loop writing one field marked every field, and each
unwritten leaf then had to be proven as an unknown function of its entry
memory. The two sides prune alike; a divergence fails closed, naming the
memory one side marked (`coupledEntryMemories`).

**The loop proof's budgets (2026-09-14).** Recognizing the loops that
call functions and store through spans made the prover's native build
(the shell test's `OAK_SOLVER_NATIVE=1`) run without end on one body:
`fill_chunk`, nested loops whose bodies call the Lean emitter's large
functions, where the coupling search substituted into and walked the
summarized calls' terms for every one of thousands of candidates. The
loop proof is now bounded three ways, each deterministic: the candidates
its search tries (`loopSearchBudget`), the diagram nodes all of its
implications spend together (`loopProofNodeBudget`, `impliesEqualWithin`
drawing from one `nodeBudget`), and the size of the events' terms it
will search over at all (`loopTermNodeBudget`); past any of them the
verdict is evidence with the budget named. A coupling's description is
built only for the couplings chosen, and an implication whose two sides
are the same term (`equalTerms`, memoized over the DAG) is decided
without a diagram — in `decideEqual` too, after the linear normal form.
The two sides of the loop proof's span memories would otherwise both be
blasted though they are built from the same stores. `OAK_NATIVE_TIMING=1`
prints each body's verification time (`compiler/native_bodies.go`). The
prover's native build: 180 s before this section's loop increments, 265
s after them with the budgets, 330 bodies proven where 294 were, no
mismatch; the standard-library tally keeps its 176 and 167. Found in the
same measurement, in the zero-test rewrite of the vector reductions: the
significant-bits bound walked a term as a tree, exponential over an ite
chain whose arms share subterms, and one body took twenty minutes; it is
memoized over the DAG (`significantBitsMemo`).

**Bool loop variables (2026-09-14).** `valid = false` inside a counted
loop — `text_is_ascii`, `utf16_count`, the searches that set `found` —
left the body witnessed: the Oak variable is one bit, the register holds
it as 0 or 1 in a word, and the coupling paired only variables and
registers of one width (or a 32-bit variable in a 64-bit register). A
1-bit variable now pairs with a 32- or 64-bit general register by
zero-extension (`widen` takes the register's width), the relation
`r = zext(x) + b` as for the widened 32-bit case. On the stdlib-bearing
program the proven bodies rose from 176 to 197 on AArch64 and from 163
to 175 on RV64 — the largest single step of the day — with no mismatch.
What the witnessed verdicts leave now: bodies past the bit-level node
budget, continue conditions and results after loops the coupling does
not prove, and two stores under conditions the proof does not relate.
Pinned: `compiler/e2e_native_loop_bool_test.go` (both lanes).

**The induction's base, and what the loop memory still leaves out
(2026-09-14).** The span memories through loops were an induction with
the step alone: the two markers made the memories at the exit one unknown
memory whatever either side had stored before the loop, so a body whose
asm stored `x + 1` at `v[0]` before a fill loop where Oak stored `x` was
proven. The base is now an obligation of the coupling
(`coupledEntryMemories`): for every marked span, the stores before the
loop over the span's entry memory, at a fresh index, equal on the two
sides under the coupling and — for a nested loop — the parent's body
premise. Alongside: the concrete layer compares the memories the two
runs leave, at every index either side stored, so a wrong store in a
loop body (and a differing store before it) is a mismatch with a concrete
input rather than evidence, and a unit function's loops have witnesses
as a result's do; when the iteration's stores do not pair one for one
(`coupledWrites`), the memories they leave are compared whole at a fresh
index over the loop's unknown memory before the verdict falls to
evidence; and a callee summarized inside a loop body may store through
the caller's spans, its stores joining the iteration's log (a callee
writing package cells stays refused). On the prover the proven count is
unchanged at 354 — no body relied on the gap, and none of the bodies
still evidence pairs differently — and the gap is pinned:
`asm/effects_test.go` `TestVerifyLoopStores` (a fill loop proven, a wrong
body store a mismatch, a result after the loop, a store before the loop
read after it, and the differing store before the loop refuted) and
`compiler/e2e_native_loop_stores_test.go` (a loop storing through a
callee, both lanes).
**Independent trap-domain admission (2026-09-17).** The historical
trap exclusion below was insufficient: Oak `rare(b) = b` and assembly
that returns `b` except for `BRK` at `b = 1234` received a proven verdict
because the concrete trap witnesses never reached that input. Non-loop
scalar, aggregate, vector, and unit-memory proofs now require a separate
obligation in `asm/trap_domain.go`: on well-typed inputs, a machine trap
implies a collected Oak trap. Crucially, this obligation does **not**
assume the machine does not trap. A fresh source lowering records
path-conditioned asserts, division/shift traps, and supported array/span
bounds; SIMD end-index checks widen before addition to avoid u32 wrap.
Trap path facts match by typed expression structure. A comparison can carry
its Boolean result in any register width. Its operand widths and the argument
widths of any enclosed function application remain part of the match.
For bitwise Boolean operations the verifier compares the observed low bit.
Proving that this bit is clear can settle a branch only when its condition
is known to be Boolean.
A conditional with a wider, unrestricted selector compares the entire
word with zero before the verifier splits paths or builds a Boolean diagram.
An unsupported lowering, unproved implication, or exhausted decision
budget cannot produce `Proven`; it remains labelled evidence. Concrete
trap mismatches are still early refutations. The verdict-cache namespace
changes so old admissions are not reused.

A loop proof's trap-domain obligations (root and per-iteration,
`decideLoopTrapDomains`) are decided end by end as the non-loop
obligation is: the machine trap is a disjunction of its trapping ends'
path conditions, and each end's path is a premise under which some
source trap must hold. Where the diagrams exceed their budget — a page
walker's fourteen ends, each carrying its status checks and two
table-entry reads — the end is decided without one (`sourceTrapOnPath`):
the path's conjuncts are pruned under one another and respelled
(`canonicalLinear`, to a fixpoint), the source traps are pruned under the
path's facts and respelled the same way, and a source trap holds when each
of its conjuncts is a fact of the path; a path that refutes one of its own
conjuncts (the executor keeps infeasible ends in the disjunction) traps
nowhere. The facts themselves read a comparison of a two-constant
conditional as its condition (`((c ? 4 : 0) eq 0)` is `not c`, the
machine's `((c ? 1 : 0) eq 0)` likewise) and a zero test as the one-bit
value it tests, so the Oak side's status chains and the machine's
materialized Bools meet. The same fact-pruned respelling backs a loop's
store indices, values, and guards and the results after the loops where
their bit-level decision is undecided (`sameUnderFacts`): a call summary's
conditional result, `((free_count ne 0) ? free_stack[…] : 0) or (hi shl
16)) and 65535`, is the Oak side's `free_stack[…]` where the premise holds
the branch (`asm/trap_domain_facts_test.go`,
`compiler/e2e_native_map_page_cases_test.go`).

`Oak.TrapDomainAdmission.admit_on_source_returns` proves the admission rule
assuming the collected predicates are sound and the value/effect equality
holds on the machine-returning domain. It is not a formal verification of
the Go collector or decider. At this date the rule was one-way partial
correctness: source-trapping inputs acquired no obligation at all, so a
machine body that returned where Oak traps was admitted. That rule is
superseded by "Two-way trap-domain admission (2026-11-30)" below, which
adds the converse; it still does not equate trap kinds or effects before
trapping. Architectural
exception entry, handler non-resumption, and concurrent memory ordering
are separate obligations.
Regressions include unseen and misplaced traps, matching guards, span
reads/writes, vector returns, SIMD index overflow, and strict-profile
refusal before ELF or Mach-O emission.

**Two-way trap-domain admission (2026-11-30).** The independent admission
above proved one direction only: a machine trap implies a collected Oak
trap. Inputs on which the Oak body traps carried no obligation, so a
machine body that kept running there was reported proven equal. Three
bodies showed it on the tip of that date: `{ assert(a > u64(3)); a }`
against `ret` with the assert dropped; `a / b` against a bare `udiv`; and
a caller that passed a four-element table to `read(v, i) = v[i]` with an
ABI length of 100, where the callee, taken at its Oak body, then read far
past the table on the indices 4 to 99. All three were proven, the third
with no finding from `Check`. A dropped assert is a dropped check, and the
third is a memory-safety violation in code labeled proven.

*The rule.* A body is `proven` only if, on every well-typed input,

1. the machine reaches a trap end only where the Oak body traps (the
   obligation above, unchanged), and
2. the Oak body traps only where the machine reaches a trap end (new),

and the result, package state, and span memory are equal wherever neither
traps (unchanged). Together: **the Oak body traps if and only if the
machine traps**, on every well-typed input. `Oak.TrapDomainAdmission`
states it (`admit_two_way`), states what it is worth as outcomes
(`two_way_outcomes_equal`: a run is a trap or an observation, and the two
runs are equal), and exhibits the hole of the one-way rule
(`one_way_admits_a_dropped_guard`: every premise of
`admit_on_source_returns` holds of a source that always traps and a
machine that never does).

*What is compared.* Trap sets, never individual guards. The Oak trap set
is the disjunction of the collected source traps, each its path condition
and its own condition; the machine trap set is the disjunction of the
trapping ends' path conditions, with a summarized callee's Oak traps under
the path of its call. Direction 2 is decided source trap by source trap:
the trap is a premise under which some machine end must hold
(`oakTrapsCovered`; in a loop proof, `covered` in
`decideLoopTrapDomains`). A guard the body itself makes redundant is
therefore elided at no cost: after `assert(len(s) >= 1)` the bound of
`s[0]` lies inside the assert's trap set, a second division by the same
divisor adds nothing to the first one's, and a weaker assert after a
stronger one holds nowhere new
(`Oak.TrapDomainAdmission.elided_guard_inside_trap_set`;
`TestTwoWayTrapDomainInBodyElision`).

*Premises.* The only premise of either direction is a well-typed input:
union tags within their variants, declared widths, a Bool that is its bit,
a span that is its ABI pair with the length the caller gave, and a table
or top-level array at its declared count. Nothing else is admitted, and in
particular:

- The typechecker's index proofs (`IndexProven`, the `index-in-extent`
  facts the `elide-guards` candidates consume) are not premises. They are
  flow-sensitive facts about the body's own text, so every one of them is
  in principle re-derivable from the body, and the verifier must re-derive
  it: the elided guard's source trap has to hold nowhere under its own
  path, or lie inside a machine trap. Where the decision procedure does
  that, the elision costs nothing; where it cannot (a bound established
  through a relation the term language does not carry), the body is
  `witness-checked` with the reason, never proven. The seam checker's
  facts (`Check`, §7) are the same: they admit the access as memory-safe
  and say nothing to this obligation.
- There are no caller-established facts. Oak has no `requires` clause and
  no call-site contract that the verifier could discharge at every call
  site, and typestate fact indices (docs/spec/112-protocols.md section 5a)
  are phantom types with no runtime guard to elide. A body whose elision
  would need one is not proven. If such a contract is added, it becomes a
  premise only when it is specified and something establishes it at every
  call site (`coverage_under_established_fact`); until then one
  well-typed input on which Oak traps and the machine returns refutes the
  body (`uncovered_source_trap_refutes`).
- Assuming the machine does not trap is circular in direction 1 and is
  never a premise there. In direction 2 it is the contrapositive of the
  claim. It is used in one place: a loop iteration's direction-2
  obligation may assume that the machine passed the guards it evaluated
  before reaching the loop (below).

*Scope of the claim.* Claimed: Oak traps iff the machine traps; equal
results and effects where neither does. Not claimed:

- the kind of trap. Every Oak trap is one `brk`/`ebreak`; a failed assert
  and a failed bound are not told apart;
- the stores made before a trap, on an input that traps. A machine body
  that stores and then traps where Oak traps before storing is proven.
  Covering this would take the system-effect model's treatment (§8, the
  ordered events) applied to traps: each trap an event, with the stores
  before it compared as ordered logs under the trap's path. That needs
  trap ends matched one to one across the two sides, which a comparison
  of trap sets deliberately does not have, so it would cost every elided
  or merged guard its proof unless the matching were made up to
  redundancy. It is not cheap and is not done;
- termination. In straight-line code the claim is total. Through a
  summarized loop it is by induction along the coupled iterations: the
  first iteration in which one side traps is the first in which the other
  does (`admit_loop_prefix_two_way`). A machine guard sunk below a loop,
  where the Oak body checks in the loop, has the same trap set as inputs
  and is still refused: the claim never rests on the machine loop
  terminating after the iteration Oak trapped in
  (`TestTwoWayTrapDomainHoistNeedsTheGuardBeforeTheLoop`);
- completeness of the source trap collector. Direction 1 needs the
  collected traps to be sound, direction 2 needs them to be complete, and
  neither is proven of the Go lowering (`admit_two_way` takes both as
  hypotheses). The collected families are the failed assert, the zero
  divisor, the shift count at the width (variable or constant), the
  trapping arithmetic forms, the truncating float conversion out of
  range, every span, array, table, record-field and vector bound, the
  subslice bound, the 64-bit index above 2^32, and a summarized call's
  trap bit. A construct that traps and is outside the lowering's subset
  (a refinement construction, a quantifier body that may trap, a constant
  index past an array) makes the lowering decline, and the body is not
  proven.

*Every path to `proven`, and what carries the obligation.*

| Path | Direction 2 |
| --- | --- |
| Straight-line scalar, record, and unit bodies (`verifyChunkSingle`) | `verifyTrapDomain`, now run whether or not the machine has a trapping end: a machine that never traps obliges the Oak body never to trap |
| Tier-1 compositional summaries (`abstractAllPure`) and the Tier-2 fallback | the same function. A summarized pure call contributes one uninterpreted trap bit over its complete finite input on both sides, so the two bits are the same term exactly when the arguments are proven equal; a span argument is never abstracted |
| Callees taken at their Oak bodies | the callee's collected traps join the machine trap set under the machine's own arguments, the length register included, so a fabricated length changes the machine's trap set and not Oak's. The callee's own body carries its own two-way verdict, which the verified profile requires |
| Two-chunk record results | each chunk's run decides the obligation; the combined verdict is admitted only if both were |
| Record results through memory | one run, one decision |
| Vector results (`verifyVectorResult`) | `verifyTrapDomain` per half; both halves must be admitted. No concrete trap witness is sought on this path, so an undecided obligation is `witness-checked`, not a mismatch |
| Summarized loops (`decideLoopTrapDomains`) | each loop's header and body and the root scope, under the same source-only premises as direction 1: a source header trap implies a machine header trap; under the source continue condition a source body trap implies a machine header or body trap; a root source trap implies a root machine trap |
| Rotated loops (the source reaches a header the machine loop skips) | the zero-trip source header must trap nowhere, or only where the machine traps around the loop (`admit_extra_source_entry`); otherwise "loop N may trap in a source header the machine skips" |
| Scalar tail steps (`verifyScalarTailStep`) | the machine side has no trapping end, so the Oak step must hold no trapping construct; one that does leaves the body to the general proof |
| System effects (`verifySystemEffects`) | unchanged: it runs after the admission and already compares event conditions in both directions |
| Any other path | the last gate of `Verify` (`requireTrapAdmission`, beside the system-effect gate): a verdict of proof that does not carry the admission becomes `witness-checked`, "this proof path does not decide the two-way trap-domain obligation" |

Two refinements keep legitimate loop proofs:

- *A guard hoisted before a loop.* The machine checks once before the
  loop what the Oak body checks in every iteration. Direction 1 already
  justifies the hoisted guard by the source's first-iteration trap
  projected to the root. Direction 2 lets the iteration assume the machine
  passed the trapping ends it had recorded when it reached the loop,
  restricted to ends that are in the final trap condition and read no
  loop state. These are guards evaluated before the loop on this path or
  on another branch, so a machine that has not trapped passed them. A
  guard placed after the loop is not among them.
- *A first-iteration trap projected to the enclosing scope.* The source
  lowering states a loop's first-iteration trap twice, in the loop and in
  the scope around it. The copy is covered by the loop's own obligations
  and is left out of the enclosing scope's direction 2; where it reaches
  the comparison respelled, the machine's own first-iteration trap of the
  same loop, under the machine's path to the loop, covers it.
- *A bound the body establishes across iterations.* The typechecker
  proves `keys[mid]` in range in a binary search from `hi <= len(keys)`,
  and the lowering elides the guard. That fact is no premise, so
  direction 2 re-derives it: for each loop it computes a source-only
  inductive invariant over the loop's own scalars (each stays at or
  below, or at or above, its value at the loop's entry, unsigned; and the
  guard's closure), keeping the candidates one iteration preserves under
  the guard and the candidates still standing. No machine fact enters it.
  Under it the elided guard's source trap holds nowhere.
- *Bounds through division and scaling.* `mid = lo + (hi - lo) / 3` stays
  below `hi` because a quotient by three is below its dividend, and
  `keys[mid * 512]` is in range under `mid < len(keys) / 512` because a
  number below a quotient, scaled back, is below the dividend. The
  diagrams do not model `udiv`, and a comparison of a word with another
  shifted nine bits has no small diagram under any variable order. Where
  an implication of a loop's converse obligation or of its bound invariant
  is not decided as it stands, it is decided again with every unsigned
  quotient by a constant (a `udiv`, or a logical right shift by a
  constant, the quotient by a power of two) and every scaling by the same
  constant of a quotient that occurs (a multiplication, or a left shift)
  replaced by an unknown, under the theorems of unsigned division about
  the unknowns (`abstractArithmetic`, asm/arith_abstraction.go). For
  q = floor(a / c) at width w with c >= 1:

  | Fact | Lean (`Oak.TrapDomainAdmission`) |
  | --- | --- |
  | q <= a | `quotient_le` |
  | c >= 2 and a != 0 implies q < a | `quotient_lt` |
  | q <= floor((2^w - 1) / c) | `quotient_bound` |
  | x < q implies x*c < a, and x*c does not wrap | `scaled_below_quotient` |
  | x <= q implies x*c <= a | `scaled_at_most_quotient` |
  | a - q*c < c, and q*c does not wrap | `remainder_lt` |

  and for a `udiv` by a divisor b that is not a constant, `b != 0 implies
  q <= a` (`quotient_le_any_divisor`) with AArch64's `b == 0 implies
  q == 0`. The remainder fact is assumed only where the others do not
  decide: it sets a quotient scaled back against its dividend, the
  misaligned comparison the abstraction exists to avoid. The abstraction
  is a generalization: every valuation of the original extends to the
  unknowns by giving each the value its term has, and that extension
  satisfies the facts because they are theorems, so it proves and never
  refutes. `TestArithmeticAbstractionFactsAreTheorems` evaluates every
  fact the Go code states on every eight-bit dividend. Nothing in it
  names a divisor, a width, or a function.

Direction 2 is decided by whichever of these succeeds first; each is
sound on its own and none is a premise:

- *From the machine's returning ends.* The ends of a run cover every
  input, since each fork keeps both sides, so an input on which the
  machine does not trap follows a returning end. On that end the path's
  branch conditions hold, and so does the negation of every guard the
  path passed: a trapping end is "path and guard", and where its path
  holds and the machine did not trap, the guard did not fire. A summarized
  callee's traps are passed the same way. Under those facts, the machine's
  own atomic tests, each source trap is pruned and must come out refuted
  (`machineReturnsRefuteTraps`;
  `Oak.TrapDomainAdmission.converse_from_returning_ends`, which takes the
  coverage as a hypothesis). This is direction 1's path decision turned
  around, and it decides a page walker's status chains where a source
  trap set against the machine's whole trap condition is beyond the
  diagrams. It applies to a straight-line body and to the root scope of a
  loop proof; a loop's header and body have no returning ends of their
  own. Three readings make the facts meet the traps, each an identity or
  a consequence of the end's own facts: a conjunction the machine did not
  trap on (a summarized callee's trap is its path and its condition) is a
  guard of its own, passed where every conjunct but the last holds
  (`denied_conjunction_is_guard`); a status fact is split into its atomic
  facts, a conditional with a false arm being its condition's negation
  and the other arm (`conditional_false_arm`); and a source trap's
  conjuncts are read under one another, since where the trap holds all of
  them do. An end whose facts set one term equal to two constants is
  infeasible. A merged end (the paths past the path budget are joined)
  holds few facts and refutes little; that is the conservative side, and
  the decisions below then stand in.
- *The implication deciders of direction 1, the sides exchanged*
  (`guardedTrapsImply`, `decideAbstractingShared`): each proves one
  Boolean term implies another under a premise, whichever side its
  arguments come from. A source trap is also set against the machine's
  small ends alone, as direction 1 tries the small source traps: the Oak
  side's `96 g + 16 > len(tables)` is answered by the one machine end
  `len < 16 or 96 g > len - 16`, where the whole trap condition of a
  thirteen-loop nest's scope is past the allowance (`step_first`).
- *The machine's guard chain.* The machine's end for its k-th guard is
  "guards 1 to k-1 passed and guard k failed"; the Oak lowering does not
  conjoin "every earlier assert held" onto a later trap. A source trap is
  covered when each conjunct of some machine end either holds on the
  trap's path or is the exact negation of the last conjunct of another
  end with the same earlier conjuncts (`guardChainCovers`): by induction
  along the conjuncts, the machine trapped at one of those ends or at
  this one (`Oak.TrapDomainAdmission.guard_chain_covers`). It uses term
  identity and the negation of a comparison only,
  so it decides traps over a summarized call's uninterpreted result,
  which no diagram does.
- *Status chains.* The Oak side carries a status computed through
  conditionals as one term, `(c ? 5 : (d ? 4 : 0)) eq 0`, and a
  short-circuit as `not (a or b)`; the machine's path holds each test as a
  branch condition. A comparison of a conditional with a constant is
  rewritten to the conditional of the comparisons and a negated
  disjunction to the conjunction of negations before the path decision
  (`liftTrapFacts`). Both are identities.
- *Cases on a nested conditional.* A status read back through a store at
  a symbolic index (`entry_count[leaf]` after a decrement, the walker's
  `empty`) is a conditional on an index equality nested inside a
  comparison, in whatever spelling the lowering gave it. Where the path
  decision fails, the source trap's path is decided by cases on the
  smallest such condition it neither holds nor refutes: under the
  condition and under its negation the path is pruned, the conditional
  settled wherever it occurs, and decided again, to a depth of six and
  sixty-four cases (`coveredByCases`;
  `Oak.TrapDomainAdmission.covered_by_cases`). This is what `unmap_page`
  and `map_page` needed: nothing about them was over a budget that should
  rise; one source trap's path held a conditional no syntactic lifting
  named. Where the path holds no such conditional the split is on a test
  of the machine's that the path leaves open, a conjunct of the machine
  end with the fewest open conjuncts: the machine reaches one guard by two
  paths where the source has one (a blocked fill leaves by its main
  loop's exit or its remainder's and checks the same bound after either),
  so the source trap is covered by the two ends together and by neither
  alone. A case no input satisfies is covered; the path decision sees
  that only where two facts are a comparison and its negation, so a small
  case is also given to the bit-level decision for infeasibility, at most
  eight times in one split (a machine test against the source's own
  spelling of the same read, `free_stack[24 dom + ((fc - 1) and 65535)] <
  24` beside `free_stack[(24 dom - 1) + (fc and 65535)] >= 24` under
  `fc != 0`).
- *A callee that cannot trap.* A summarized pure call's trap bit is
  uninterpreted. Where the machine inlines the call, the Oak side's bit
  has no machine trap to cover it. A callee whose body, lowered alone
  with every call expanded and every trap collected, collects none has
  the constant-false bit on both sides (`calleeNeverTraps`).
- *A guard the machine decided by inlining.* Where direction 2 fails with
  call applications on the Oak side, the Oak traps are collected once
  more with every call lowered from its body, and that trap set is
  compared with the same machine trap set.

*Verdict kinds.* A concrete input on which the Oak witness run traps and
the machine's concrete run completes with a value, its trap condition
false under the same valuation (a witness input does not bind a package
cell or the length of a span of records, and the machine run forks on
what is left open), is a `mismatch`, "Oak
traps where the machine yields a value", with the input
(`oakTrapsWhereMachineYields`; the witness pass of a loop proof). The
search runs only after direction 2 was left undecided or refuted. Without
such an input the verdict is `witness-checked`: "the Oak trap-domain
obligation is not proven, Oak may trap where the machine does not". A
symbolic refutation alone is not reported as a mismatch, because its
counterexample may assign a summarized call's unspecified bits. Neither is
ever `proven`.

*The fabricated length.* The caller above is refused by this obligation
and not by `Check`. `Check` is a memory-safety seam over one body: it
admits the caller, which performs no load, and has no model of what a
callee does with the length it is handed. The two-way obligation is where
the callee's Oak body meets the machine's actual arguments. Lengths 3 and
1 fail direction 1 as before; 5 and 100 now fail direction 2, as a
mismatch at the first witness index past the table. A `Check` rule that a
span argument's (base, length) pair names a region the caller holds would
be a second, independent guard and is not added here.

*A fix the converse exposed.* The bound of a subslice over a table was
the free symbol `len(T)`, so `subslice(T, 1, 2)` over four elements
collected a trap no input reaches; it is now the declared count, as an
index bound is.

*What the converse costs.* A body whose machine form is correct loses
its proof where the decisions above cannot re-derive why a source trap is
unreachable or covered; it is then `witness-checked` or trusted and the
candidate search (`opt.Search.RequireProven`) does not select it. A
realization that is not equal on trapping inputs is refused outright:
`rotr32(x, n) = (x >> n) | (x << (32 - n))` trapped at `n = 0` and at
`n >= 32`, `RORV` does not, and the realization of §9.as was admitted
only because the one-way rule said nothing there. Two helpers of that
shape (`rotr32` in stdlib/hash.oak, `uuid_rotl32` in stdlib/uuid.oak) are
now spelled as `bits.rotate_*` spells a rotation, both counts masked below
the width, so they are total and realized again; their Lean extracts are
regenerated and their laws build. The third, `rotl64` in
stdlib/random.oak, keeps its body as written: `Oak.Stdlib.RandomLaws`
proves over the unmasked form. It traps at a count of zero, its
realization is a mismatch there, and it is not realized.

Measured on the final code against the revision it was merged onto
(`ed2f4ecbe`), verdict cache off, one process at a time:

- *The standard-library prelude lowered whole as an object*
  (`examples/stdlib_builder.oak`, AArch64, 613 verdicts): 474 proven, 45
  witness-checked, 94 trusted before and after, no function's verdict
  kind changed, and the six realizations stand (this run had `rotl64`
  respelled as well; with it as written the realizations are five, and
  `random_next` and `random_below` hold the as-written helper). One
  candidate is no
  longer selected: the bottom-tested loop form of `uuid_name_block`,
  whose source trap `j >= len(block)` in the loop body finds no machine
  trap in the iteration and no guard recorded before the loop; the
  function keeps its as-written form, proven. Three other bodies differ
  by one "keeps its" note in either direction between the two runs
  (`url_parse_authority`, `float_format_decimal_g`, `percent_encode`),
  each on a trusted form in both. 1,265 s before and 1,144 s after, run
  one after the other at loads of 65 to 149 and 19 to 70, so the two
  times do not compare.
- *The hypervisor examples* (`examples/hypervisor`, through
  `TestE2ENativeSystemEffect*` and `TestE2ENativeBarrierExactWords`): 17
  bodies, 11 proven and 6 trusted before and after.
- *The compiler's fixtures*: every test matching `Native|Verif|Trap|Asm`
  passes, those that asserted the proofs and selections the first
  version of this rule lost among them
  (`TestE2ENativeMapPageProvenByCases`,
  `TestE2ENativeStage2ReplicaProvenUnderEscalatedBudget`,
  `TestE2ENativeGuardLines`, `TestNativeShapesSearchElidesGuards`,
  `TestNativeLargeBlockedFillBacksOffUnprovenRotation`).
- *Verifier time* over thirty-odd fixture tests, three alternating
  rounds, loads between 20 and 275: 212 s median and 193 s minimum
  before, 246 s and 204 s after. `TestE2ENativeMapPageProvenByCases` is
  41.6 s to 49.3 s (minimum 41.0 to 43.1), the stage-2 replica 17.5 s to
  13.7 s, the literal scanner 52.2 s to 66.3 s. Past half again on the
  median: `TestNativeShapesSearchElidesGuards`, 0.3 s to 6.6 s, of which
  four fifths is building diagrams for the bound invariant of
  `page_probe` (a candidate the abstraction does not prove is still
  given to the diagrams; leaving that out lost the proof);
  `TestE2ENativeNestedZeroingLoopProven`, 6.2 s to 11.3 s (minimum 6.0
  to 7.6); `TestNativeShapesBitsInstructionSelection`, 5.2 s to 8.7 s
  (minimum 5.1 to 5.8); `TestE2ENativeCalleeLoopReachedProven`, 2.5 s to
  3.9 s; `TestE2ENativeGuardLines`, 1.5 s to 2.3 s.

*Callees.* A caller's verdict takes each callee it calls at the callee's
Oak body (`Verdict.Callees`), in both directions of this obligation: the
caller's claim that it traps exactly where Oak traps assumes the callee's
machine body traps exactly where the callee's Oak body does. That is the
callee's own verdict to earn. A caller over a callee that is
witness-checked, trusted, or left to C is therefore proven *relative to*
that callee and no more; the verified profile closes over the dependency
and refuses it ("caller (via callee)"), and `opt.Search.RequireProven`
selects on the relative verdict as before. The label of such a caller is
unchanged by this section.

The verdict-cache namespace changes (`verdict-cache-16-two-way-traps-ordering`, which also separates proofs stored before the ordering decision of asm/ordering.go):
a proof stored under the one-way rule is not read. Adversarial cases are
`asm/trap_domain_two_way_test.go`: the three bodies above; a dropped,
weakened, and strengthened assert; a dropped divisor check for `/` and
`%`; an unguarded and an over-wide shift guard and a constant count at
the width; a wrapping add for `u32_trapping_add`; an unchecked and a
half-checked `i32_trunc_f32`; a length one past the span's handed to a
callee; a dropped call to an asserting callee; a dropped per-iteration
assert that no witness reaches, a moved one, a dropped header assert and
a dropped assert after the loop; a guard sunk below a loop; a guard kept
on one side of a fork only; a scale that does not undo its quotient; and
the positive controls, in-body elision among them.
`asm/trap_domain_mechanisms_test.go` holds the bodies built against the
deciding mechanisms themselves, each of which a mistake in one mechanism
would prove: for the hoisted-guard premise, a guard between two loops
(after the first loop's stores) and a guard on a sibling branch that does
not dominate the loop; for the first-iteration projection, a machine loop
guarded in its first iteration only against a source that asserts on
every input, one guarded in every iteration but the first, and a rotated
loop with each; for the returning-end decision, sixteen forks merged at
their joins with the assert dropped or on the wrong side, and a guard
missing on one of three returning paths; for the witness search, a body
whose Oak run traps on a package cell the witness does not bind, which
must be `witness-checked` and never a mismatch.

**Trap-domain decision cost (2026-12-01).** The two-way obligation of a
body with summarized loops (`decideLoopTrapDomains`) decided a scope one
machine end, or one source trap, at a time, and each such decision
spelled its path and the whole other side again. A scope with n ends over
terms of m nodes therefore cost n times m, with no bound over the whole.
The prover's `le_init` (three fill loops, then two calls taken at their
Oak bodies) has a root scope of 1053 machine ends and 1063 source traps
over 124 thousand term nodes on each side; its first direction alone was
still being decided, end by end and each end in about a second, when the
run was stopped after 44 minutes. Two things bound that work now.

*One spelling of the scope.* `trapsCoveredBySpelling`
(`asm/trap_spelling.go`) decides `premise and from implies to` for the
two trap conditions of a scope, in either direction, from one spelling of
each side: every disjunct of `from` must hold, among its own conjuncts
and the premise's, every conjunct of one disjunct of `to`, or hold a
conjunct together with its negation. That is
`Oak.TrapDomainAdmission.guard_coverage`, with the conjunctions of the
two sides as the rows, and it is the last step of the path decision the
ends were already decided by, without the pruning before it. In the
converse direction a conjunct of the machine's end may instead be the
exact negation of the last conjunct of another machine end with the same
earlier conjuncts, as a chain of machine guards reads
(`Oak.TrapDomainAdmission.guard_chain_covers`). Its cost is the two
sides' nodes and their conjuncts. It runs before every decision whose
cost grows with the ends, answers only a proof, and leaves anything else
to the decisions that were there. No new statement is needed in Lean: the
two theorems named are the ones the decisions it stands before rest on.
As for them, that the Go code finds equal conjuncts by term identity is
not established there.

*A work allowance.* The decisions past the spelling are charged to one
allowance per `decideLoopTrapDomains` call (`trapWork`): the distinct term
nodes of a scope's two sides for each decision of the whole scope, and of
a path and the other side for each decision of one end or one source
trap. The unit is a term node, counted on the term DAG, so the count does
not depend on wall-clock time, on scheduling, or on the order a map is
read in. The allowance is 4,194,304 (2^22) term nodes (`trapWorkLimit`).
Once it is spent no further decision is made and the obligation in hand
is reported not proven, with `(undecided: the trap-domain work allowance
of 4194304 term nodes was exhausted)` in the reason; the verdict is then
`witness-checked`, or `trusted` where no witness completed, as for any
obligation left undecided. Exhaustion is never proof and never a
mismatch: the allowance only ever declines to decide, so it needs no
theorem. The implication deciders keep their own node allowances as
before. `OAK_VERIFY_TRACE_TRAP_WORK=1` prints what each decision spent.

Tests: `asm/trap_domain_cost_test.go`. A loop followed by 250 calls
taken at their Oak body, a thousand trapping ends on each side, is
proven with nothing charged to the allowance, where it took one to two
minutes before. With the allowance lowered to one node, a hoisted guard
that the decisions past the spelling prove is `witness-checked` with the
reason, and a body that drops one call's assert is not proven and is a
mismatch only on a concrete witness.

The judgment that a pure finite callee never traps (`calleeNeverTraps`)
is compositional as of the same date. The callee's body is lowered once,
a nested call to a pure finite callee as an application whose trap bit is
dropped only where that callee never traps by this judgment. An
application's result is unconstrained, so a body that collects no trap
over it collects none over the callee's real results; a trap that only
the real result would rule out keeps the bit, which declines and never
proves. Before, nested calls were expanded, at the cost of the number of
call paths: the diamond call graph of depth 25 in
`TestNativeCallChainLinearScaling` did not finish and grew past 18 GB.
It is proven in under a second.

**Summarized-loop trap admission (2026-09-17).** The same rare-trap
counterexample existed at iteration 1234: the loop summarizer dropped the
trap branch, then proved the remaining counter transition inductively.
Machine events now retain path-conditioned header and body trap predicates,
including dropped body paths; substitution, event merging, symbol-use
analysis, and term budgets preserve those predicates. Source lowering
collects separate root, header, and body scopes. A hypothetical trap in a
nested loop cannot justify an unrelated trap in its parent or outside it.

A loop reached through the right operand of `&&` or `||` may call a read-only
helper in its header. Each helper in that call chain must be loop-free.
For example, `utf8.count` can probe a borrowed view for a complete ASCII
block while evaluating a guarded call. The helper's bounds checks belong to
the header under the caller's short-circuit condition, including the final
test that exits the loop. The existing checks for writes, mutable globals
and external calls apply throughout the helper chain.

After selecting the loop coupling, `decideLoopTrapDomains` checks header
traps even on exiting iterations and body traps only under the source
continue condition. A machine body trap must imply a collected source
header or body trap; a header trap must imply a source header trap. Root
traps are checked separately. A source loop contributes to its enclosing
scope only its first-iteration trap instantiated at saved entry values and
exact entry memories, with body traps guarded by source continuation. A
projection that still mentions this loop's or a descendant's fresh state
is refused. This permits valid peeled guards but rejects trapping on a
zero-trip loop or using a later iteration's assertion to justify an early
trap. Premises use only typed source inputs and
source reach/ancestor-continue conditions, never machine-returning paths,
machine reach exclusions, or loop exit facts. This deliberately stronger
check can leave valid loops as evidence; failure or budget exhaustion is
not a proof, nor itself a concrete counterexample. The cache namespace is
advanced again to discard earlier loop admissions.

`Oak.TrapDomainAdmission.admit_loop_iteration` proves this phase rule under
explicit source-collector soundness assumptions. `admit_loop_prefix` proves
composition along finite source-safe prefixes under source reachability
preservation. `first_iteration_trap_sound` supplies the entry-projection
rule under explicit projection and collector premises. None establishes
the Go coupling/collector/decider, termination, or an architectural
exception's non-resumption. Regressions
cover iteration-1234 traps, exiting-header checks, wrong conditional arms,
nested scope separation, root traps, memory-only loops, metadata merging,
and strict ELF/Mach-O refusal; matching source guards still prove.
The record-span collector also retains an array field's own element bound,
not just its enclosing span bound. This keeps the page-zeroing affine-index
and hoisted forms proven without weakening their trap obligations.

Explicit `.oakasm` units now retain their verdicts in `NativeVerdicts`
alongside compiler-generated bodies. Previously those verdicts were only
diagnostics and the strict profile could omit them. The profile now also
refuses an explicit unit without an Oak fallback specification and rejects
callers whose conditional proofs depend on an unproved explicit unit.
Ordinary non-strict emission still permits labelled evidence or trust.
The stricter trap check also rejects fixtures that compare unspecified
AArch64 u8 upper-register bits, compare a sign-extended RV64 u32 index at
XLEN without zero-extension, or unnecessarily guard an unused source span.
Corrected fixtures normalize the count/index or remove the unused access;
the old forms remain negative regressions.

**Asserts under the verifier (2026-09-14, historical).** A body with an `assert`, or
a call to a unit callee whose body asserts (`text_require`), was trusted:
the Oak lowering refused the assert wherever traps are not tracked, and
the assembler verifier's lowering does not track them — it has no
obligations to prove, since the executor drops a trapping path from its
fork (`brk` delivers no result) and the equivalence is over the inputs
on which every guard holds. An assert is therefore a no-op on the Oak
side of the verifier: the trapping inputs are outside the equivalence on
both sides, exactly as an element guard's or a divisor's are. The
theorem decider's reading (a trap obligation to prove impossible) is
unchanged. This exclusion now requires the independent trap-domain admission
obligation above; witness agreement alone is insufficient. Proven bodies
at that historical increment rose to 201 on AArch64 and 179 on RV64; the
asserting callees that remain trusted do so for their span arguments,
not their asserts. Pinned: `compiler/e2e_native_assert_callee_test.go`
(a body with an assert, a caller of an asserting unit callee; both
lanes).

**Callees with loops in the call summary (2026-09-14).** A call to a
function whose body has a data-dependent loop (`sb_str`, `px_acc_list`,
the syntax walkers) left the summary at "whose body has a data-dependent
loop". The callee's loop events are now the caller's: the callee's
lowering inside the summary numbers its events after the caller's
(`oakLowering.loopBase`) and nests them under the loop being executed,
its fresh symbols are declared for the verdict, and its markers are
keyed by the caller-rooted span names (`writableSpans` with
`rootContracts`, since the callee's names are aliases). The Oak side
inlines the same body and creates the same events in the same order, so
the coupling pairs them by identity — the same fresh names on both
sides — and the obligations are the callee's own; a witness run inside
the summary takes the caller's concrete span length for the callee's
(`isSpanLength`). On the prover: proven 354 to 362 (`bytes_equal`,
`find_tdecl`, `root_ident`, `taken_inside`, the mark walkers), no
disagreement, the rows identical; the callers of `sb_str` now stop at
its `%` by a data-dependent divisor. The verifier's time is unchanged by
this, but one body, `sat_extend`, went from a fast refusal to 75 seconds
of coupling search under the Bool-variable pairings that landed the same
morning (a `satisfied` flag pairing with every register of the enclosing
loops); the search budget bounds it and the verdict is evidence either
way, and it is the next thing to tighten. Pinned: `asm/effects_test.go`
`TestVerifySummarizedLoops` (a summing callee behind a result and a
filling callee behind a unit caller proven by coupling the callee's
loop; the wrong constant to the callee a mismatch).

**The verdict cache, identity masks, and the coupling's candidates
(2026-09-14).** Three things, found in order. First, the builds were
cached but the verifications were not: every `oak build --native`
re-verified every body. A verdict is a function of what the verifier
reads — the lowered assembly as the checker sees it, the Oak body after
inlining, the bodies of the program functions the body can reach through
calls (the summaries inline them), the program's type, global, and
constant declarations, the record layouts and addressed globals of the
unit, the lane and its stack convention, and the compiler executable
itself — and `compiler/verdict_cache.go` keys a verdict on all of it and
keeps it in the proof-cache directory (`115-tooling.md` §3.2; under the
temporary directory until 2026-11). A rebuild of an unchanged
program takes every verdict from the cache; an edit re-verifies the
edited function and the functions that reach it, no other; a changed
compiler (the SHA-256 of its executable's contents)
invalidates everything. The build reports `N of M verdicts from the
verdict cache`; `oak build --verify-fresh` and `OAK_VERIFY_CACHE=0` bypass
it for the full check. `TestVerdictCache` pins the cold build, the warm
build with identical verdicts, the callee change that re-verifies the
callee, its caller, and `main` but not an unrelated body, and the
bypass. On the prover a warm rebuild takes 30 seconds where the cold
build takes over three minutes. The version-2 record stores the verdict kind,
message, and the exact `Callees` proof-dependency list; the reader rejects a
legacy, partial, malformed, duplicate, or no-longer-known dependency instead
of reconstructing a weaker verdict. Its key includes both source-reachable
functions and every known function named by a direct machine `bl`/`call`, so
an optimizer-introduced call cannot leave a stale proof after that callee's
body changes. Unit, two-register aggregate, deferred-memory, and vector-result
verifier paths preserve the union of summarized callees before the record is
written. Cold and warm tests require identical dependency closure and rerun
the verified-profile fixpoint over the cached result. The cache remains local
proof-engine state rather than an independently checked proof certificate.
Second, a mask of every bit at a term's
width is now the identity in the constructors (`x & 0xFFFFFFFF` at 32
bits is `x`; a truncation of a zero-extension is the extended term), and
`x - x`, `x ^ x`, `x & x`, `x | x` fold when the two sides are the same
term to a small structural depth (two reads of one address are built as
distinct nodes): nine more bodies prove, `fact`'s 64-bit product on RV64
among them, and several proofs close as "the same term on both sides".
Third, the coupling search's candidates: a Bool variable pairs only with
a register whose header holds a 0/1 value (once an outer loop's register
is coupled, the outer variable's declared width decides; an uncoupled
one stays a candidate for the viability pass), and a variable the
iteration changes never pairs with a register the iteration leaves as it
found it, nor the reverse. `sat_extend` — three nested loops over the
SAT arena, the Bool `satisfied` inside — went from 96 seconds of search
to about a minute under this machine's load, still the slowest body by
far, still evidence; what remains there is a genuine pairing (`end` with
a register carrying `mem[l.state_at + 23]`) whose preservation is a
decision over the arena's memory terms, and it is bounded by the loop
proof's budgets. On the prover: proven 362 to 371, no disagreement, the
rows identical. **Found by the cache:** a warm rebuild missed 146 of the
979 verdicts, and the lowered assembly of those bodies differed between
two builds of one source — a register chosen as `w24` in one and `w25`
in the next — because the backend returned dead variables' registers to
its pools in map order (`popScope`, `releaseDead`). The pools are filled
in name order now; two builds produce identical assembly, verdicts, and
objects, and the warm rebuild of the prover takes fifteen seconds with
every verdict from the cache. **A counterexample reads the memory the
diagrams chose.** Integer division became an uninterpreted operation the
same afternoon, and nineteen bodies that divide by a constant the
machine shifts by (`at / 4`, `lit / 2`) were reported as mismatches —
"asm yields 51, Oak yields 51": the diagrams differ under values of the
operation that the operation never takes, and the terms agree on the
input. The bit-level difference is now confirmed by evaluating both
terms on the counterexample's input before it is a mismatch (the
thirty-first increment's rule, landed alongside). For that evaluation to
be the arbiter it must read the memory the diagrams chose, so a
counterexample reports each element read at the index its bits took
with the value its variables took (`v[k]`), and the evaluator reads such
an element from the input before the fixed memory — a compare-exchange
storing the wrong value under a symbolic index stays a mismatch
(`TestVerifyAtomicsCompareExchange`) rather than evaluating equal on the
fixed memory. On the prover the nineteen are evidence, and the native
build, which a mismatch fails, builds again: proven 376.

**The domain conjoined lazily; the coupling without a witness
(2026-09-14).** The trap domain that joined the decision the same
afternoon — the equivalence holds where the machine does not trap, and
where Oak traps on the same guard — wrapped both terms in the domain
before the diagrams saw them, and twenty-seven proofs on the prover fell
to the node budget under the wrapping. The domain is now handled as the
reads' consistency is: checked on every witness input, and conjoined at
the bit level only once a bit differs, since equality everywhere is
equality inside the domain; its own unknowns (a union tag, the operands
of the guard) join the decision's parameters — a parameter the diagrams
were not told of blasted to a constant zero, which made the domain false
and every difference a proof for the length of one test run, and the
blaster now fails closed on such a parameter, as if over budget. And a
body whose loops no concrete input decided within budget (a callee's
loop over a count the memory holds) was left trusted before the
coupling; the coupling is an induction that needs no witness, so the
decision proceeds and the verdict says how many inputs agreed, eighty
bodies among them. On the prover: proven 376 to 391, trusted 513 to 427,
evidence 63 to 134 — most of the new evidence is loops whose carried
record local (`params`) has no register image at the header, and loops
over the node budget — no disagreement, the rows identical.

**A callee's loop pairs by identity; the budgets without a witness
(2026-09-14).** The forty-seven bodies whose loop variable `params` had
"no register image at the header" were the callers of `syn_param_total`
through the call summary: a loop the summary takes from the callee's
Oak body names its variables as the Oak side does (`f`, `params`), and
the coupling read `f` as a register of the RV64 float file and never
offered it. An event a summary derived is marked (`loopEvent.oakDerived`)
and its variables pair by identity alone — the two sides lowered one
body — with no search over the others, no negated relation, and no
register-class reading of a name; a Bool variable is never paired
negated either. With the coupling proceeding without a deciding witness,
the bodies that end in evidence spent minutes under the full budgets
(a search over hopeless pairings that no witness could refute early),
so such a body gets an eighth of the proof's node and search budgets,
and every implication is now bounded by what the proof has left rather
than by its own order's budget; the coupling's valuations evaluate their
terms through the slice evaluator under the witness pass's visit budget.
On the prover: proven 391 to 429 — `type_kind`, `node_word`, the
`syn_*_at` layout accessors, and their callers — no disagreement, the
rows identical; the verifier's share of a cold build is about eight
CPU-minutes, four of them in the seventy-five witness-free bodies that
end in evidence, and a warm build takes it from the cache.

**A call's upper bits vanish under the width (2026-09-14).** Eighteen
bodies whose loops coupled still ended in evidence at the result: the
`node_*` and `variant_*` accessors, whose result is one element read at
an index the layout's loop determines. The two sides had the same select
at the same index, but the asm side carried the summarized call's
unspecified upper bits — `(r and mask) or (call#hi shl 32)` — under a
32-bit truncation, so the terms were not one term and a select at a
symbolic index of eight parameters went to the diagrams, where it
exceeded the budget. A truncation now drops an `or` operand shifted
entirely above its width, and the two sides are the same term. On the
prover: proven 429 to 455, evidence 125 to 105, no disagreement, the
rows identical. Two
corrections the fold surfaced: the term algebra's shift count wraps at
the width, as the machine's does (`y shl 32` at 32 bits is `y`), so the
fold drops an operand only when its shift's own width exceeds the count,
and the range bound reads a count modulo the width; and a float element
of a local array, or a float field of a record local, compared against a
literal at the literal's default width — `out[3] == -1.0` read the
literal as an f64 against f32 bits and the Oak side refuted itself —
which had hidden behind an undecided asm term until the fold made the
asm side definite and the mismatch confirmed (`floatWidthOf`;
`TestFloatElementWidth`, `TestShiftCountWrapsAtWidth`). With the
upstream commits of the same hour: proven 470. A call summary
refused a callee with more than eight parameters before it laid them
out, though it reads the ones beyond the registers from the outgoing
area; the count is no bar now (`term_new` with eleven, `sr_emit` with
ten). The loop-event budget is sixteen where it was eight: a body that
reaches its loops through summaries counts the callees' loops among its
own. And a division by a constant power of two on the asm side was
tried as the shift it equals, so that the `i / 8` of a bit-set walk
would meet the Oak side's shift rather than an uninterpreted quotient;
it proved four bodies and cost the build ten CPU-minutes in bodies
whose divisions had ended quickly as uninterpreted, so it is not kept.
Proven 477.

**A record returned through memory (2026-09-15).** A record result
beyond two register chunks comes back through the area the caller
passes in x8, and twenty-eight bodies stopped there ("returned through
memory"). The executor now binds x8 to a frame address of the area's own
— far above the frame and the incoming arguments (`resultAreaBase`), so
the body's stores through x8 tile it as they tile the frame — and the
`ret` delivers each word of the record assembled from the area's slots,
leaf by leaf; a leaf the body never stored leaves the body trusted with
its name. Verify ran one chunk per word at first, as it runs two for a
two-chunk record (since 2026-09-16 one run delivers every word, below),
and the Oak side packs the same chunk from its aggregate
(`packAggregateChunk`). Seven of the twenty-eight prove, eight are
evidence, and thirteen stop at a callee returning such a record — the
call summary does not carry the area yet. Alongside, the decision
canonicalizes a product by a constant power of two into the shift the
backend's strength reduction emits (`n * 8` against `lsl #3`; the
lowering keeps the product, which the refinement model renders), which
returned five proofs the reduction had unmade and added two. With the
strength reduction and the other commits of the evening: proven 529,
evidence 97, trusted 333, no disagreement, the rows identical
(`TestE2ENativeWideResult`).

**The area a callee returns through, in the summary (2026-09-15).** The
thirteen bodies that stopped at "a call to `rs_name` returning `Name16`"
called a callee whose record result exceeds two chunks. Their caller
passes the address of a frame slot in x8 (`add x8, sp, #off` before the
`bl`) and reads the fields from that slot afterward. The summary now
takes the address x8 holds — it must be a frame address, as the backend
emits it — lowers the callee's body to its aggregate value as the
register-returned case does, and stores every leaf into the caller's
frame at the leaf's offset and width (a Bool as its 4-byte cell); the
padding bytes between leaves keep what the frame held, which the Oak
body never reads; the caller-saved registers are forgotten as after any
call. The caller's loads then find the callee's leaves as frame slots,
and a load from the wrong offset is refuted (`TestVerifyMemoryReturnedCallee`:
a caller reading `w.a + w.b`, a narrow leaf `w.c`, and a caller reading
`b` where its Oak body reads `a`). A record holding a union stays
outside — its inactive payload bytes are unspecified, which a leaf-wise
store does not express — as does RV64, where the area's address arrives
in a0 and shifts the arguments. Alongside, the inliner's literal
substitution now reaches the field map of a record literal (a field whose
whole value was a parameter kept the renamed temporary;
`TestE2EInlineLiteralArgumentsIntoRecordLiteral`). Prover build: proven
538, evidence 100, trusted 329, no disagreement, no body left at a
record-returning callee; the rows identical.

**Memory-returned calls inside loops (2026-09-17).** The loop's frame
inventory includes the leaves a callee returns through x8, not just
explicit SP stores (`addCallResultSlots`). The address is reconstructed
through 64-bit moves and immediate add/sub instructions in one basic
block, rooted in SP that the loop never moves or in a loop-invariant
callee-saved register holding a frame address. This includes the caller's
own result area. Unknown writes, joins and varying bases are refused;
the existing exclusions for unions and RV64 memory results remain.
Explicit and implicit store ranges are split into disjoint pieces before
they receive fresh loop symbols, so a narrow field overlapping a wider
spill loses neither value. Bool occupies its four-byte ABI cell; padding
is carried only where an explicit store reaches it. Each field's header
and next value still passes the ordinary inductive coupling, using the
callee's Oak body for the next value. Repeated and conditional calls,
parked and forwarded result areas, overlapping widths and wrong offsets
are pinned by `TestVerifyMemoryReturnedCallee`; address invalidation and
field widths by `TestLoopCallResultAddress` and `TestLoopCallResultSlotWidths`.

**One loop event per site (2026-09-15).** The executor enumerates paths
by forking at every undecided branch, and every path reaching a loop
head — or a call whose callee has loops — appended an event of its own,
so a body with a diamond before its loop counted two events where its
Oak body counts one: thirty-nine bodies stopped at "the asm body has N
data-dependent loops, the Oak body M" (`lstr`: three summaries of one
call to `ap_lits`, one per path through the inlined `sb_begin`), and the
duplicates spent the loop budget of others (`span_owner_of`: forty
events for three loops). Events are now keyed by their site — the loop
head's position, or the call instruction's line — and a path reaching a
site another path summarized reuses its index and symbols and merges
its summary into the event field by field: each header value, the
continue condition, each next value selects the summary of the path
taken (`ite(path, fresh, prior)`), the entry memories and the
iteration's stores merge as a fork's write logs do; the loop's shape —
its variables, widths, symbols, nesting — must agree, else the body is
trusted ("a loop whose shape differs between two paths"). The path is
carried on the state as the chain of forks it took (`pathNode`: the
fork, the side, the condition), so the relation of two reaches is
structural: paths that left one fork on different sides are exclusive,
and the select is exact under both; a path that extends another's
(an unrolled counted loop calling the same callee twice) is the same
path reaching the site again, and its events stay distinct instances.
The loop budget counts sites. `TestVerifyLoopSitesAcrossPaths`: a
looping callee called with a count from either arm of a diamond is
proven, and an arm passing the wrong count is refuted. A trap guard's
fork is left out of the path: its taken side summarizes nothing, and the
inputs it excludes are outside the comparison on both sides, so a merged
event's selects spell the conditions the Oak body's guards spell (with
the guard in the path, the entry memory of a caller that stores under a
bounds check before its loop did not prove equal). Prover build: proven
546, evidence 129, trusted 292, no disagreement; two bodies still count
differently, five stop at a callee whose loops differ between two paths
(a constant argument on one path unrolls a loop the other keeps), and
the merged bodies mostly reach the coupling proof, where their diagram
budgets run out — the next work, with the path budget (eighty-five
bodies: sequential diamonds enumerate exponentially).

**Paths meet at their joins (2026-09-16).** The executor ran every path
to its end, so a sequence of diamonds — the inlined `sb_begin`,
`sb_str`, `sb_end` of a string builder, each a conditional — unfolded
into their product, and eighty-five bodies stopped at the path budget.
Every forward conditional branch now knows its immediate post-dominator
(`joinPoints`, the set equations over the items' control flow), and a
body past the budget runs again merging its paths there
(`executeBodyChunk` retries with joins; the first run keeps the select
tree on the branch conditions, which the decision splits well — the
UTF-8 validator's proof depends on it): each side runs to the join and
parks its state, the parked states merge into one continuation
(`mergeStates`: a register, slot, vector, or cell both sides hold
selects on the path condition, what one side holds is unbound, the
memories merge as a fork's effects, a bound survives when both hold it),
and the continuation runs once. The paths' outcomes are collected as
ends — a result with its effects, or a trap, each with the path that
reached it — and folded along the tree of forks (`foldTree`), the ends
past a join standing for both sides wherever a side parked; a trap
guard's taken side is such an end under the guard's condition, no fork
recorded, counted against the path budget as the path it was (a counted
loop guarding every iteration meets the budget as before, rather than
unrolling to the step budget with a write log the decision cannot
afford). The merged path is a join node holding the disjunction of the
merged paths' conditions, so every end's condition stays exact and the
trapping ends' disjunction is the machine's trap condition.
`TestVerifyJoinsMergeDiamonds`: twelve diamonds (4096 paths) are proven
and a wrong arm among them refuted; the nine-fold forking counted loop
of `TestVerifyCountedLoops` is proven through its joins. Prover build:
proven 562, evidence 139, trusted 265, the path-budget bodies down to
fifty-one (the rest fork in loop bodies or unfold loops), the
verifier's time unchanged.

**Frame bytes at joins (2026-09-17).** Two paths may know the same bytes
through different store widths: a record-returning callee writes 32-bit
leaves where another arm copies 64-bit words. `mergeTwo` retains the
intersection of their known byte ranges (`mergeFrameSlots`), selecting
each common piece under the path condition. Sorted, disjoint intervals
give a linear walk after sorting; unequal extents split into naturally
aligned pieces of at most eight bytes. Identical extents retain their
layout and shared terms. Gaps and bytes known on only one side stay
unbound; overlapping or invalid incoming layouts cannot merge.

A loop's body paths start with its fresh header frame. If a carried
slot is absent at an end, `valueOfVar` no longer substitutes the header
value: the loop summary stops with the lost value named. Otherwise a
join that forgot changed memory could invent an unchanged-field invariant.
`asm/frame_join_test.go` exercises both branch orders, narrow and wide
stores, unaligned overlaps, gaps, result-area and stack addresses, invalid
layouts and the lost-slot refusal. Its mixed-width loop proves, while a
wrong value stored by one arm is refuted.

Restoring the changed fields also restores the dependencies of their call
results. The coupling search caches the machine loop symbols each raw
next-value or continue condition mentions, including the symbols in their
chosen replacements, and defers preliminary valuations until they are
paired. It still checks the substituted value before building the full
obligation. A substitution could erase a raw dependency,
so deferring can miss an early refutation; every complete candidate
still faces the same guard and preservation implications under the same
budgets. This avoids rebuilding a large unresolved expression at each
intervening search depth.

**Declared-width equality through shared terms (2026-09-18).** The restored
BLAKE3 chaining-value slots all find their identity pairings. The first
preservation implication still exhausted the diagram budget: its canonical
terms differed only at the 64 block bytes, read at 32 bits on the Oak side
and eight on the machine side, with the same eight-bit declarations.
`equalTermsAtDeclaredWidths` checks the shared term pairs structurally,
allowing same-name parameter views only when they retain the same declared
bits. It leaves every operation's result width intact. Comparisons and
float operations also require equal operand widths; quantifiers use strict
structural equality because a bound name may shadow the declaration.
The rule neither rewrites terms nor changes global structural identity.

`TestImpliesEqualDeclaredByteViewsInSharedDAG` proves the reduced shared
arithmetic graph within 2,000 proof nodes, where the previous decider ran
out. Changed output bits, discarded high bits, signed comparisons, float
conversions, unknown bounds and quantifier shadowing remain distinct. The
full update now proves all four nested loops within the normal budgets.
The search also stops when its shared diagram or implication allowance
runs out, preserving that cause instead of continuing until the candidate
limit hides it. The equality rule alone leaves the native update unchanged;
measurements and validation are in `benchmarks/native/results/blake3-declared-equality-2026-09-18.json`.

**The machine traps only where Oak traps — checked (2026-09-16).** The
domain of the comparison excluded the inputs on which the machine
trapped, on the claim that Oak traps there too, on the same guard; the
claim was never checked. The backend's if-conversion (#465) speculates
both arms of `k < 8 ? lo | (b << (k * 8)) | hi | (b << ((k - 8) * 8))`
in `src_name`'s loop, and the else arm's shift-count guard traps when
`k < 8` — the machine traps where Oak returns — yet the verdict was
"proven", and the prover built natively trapped on its first name. The
claim is now checked on witness inputs (`machineTrapsWhereOakYields`
for a body without data-dependent loops, the witness loop of
`verifyLoops` for one with them): where the machine's trap condition
holds on an input, the Oak body's witness run must trap on it too, and
one that yields a value instead is a mismatch, "the machine traps where
Oak yields a value". Oak's traps are noted by the witness run, each
evaluated on the input under its path so a dead arm's trap is none
(`addTrap`): a failed assert, a zero divisor, a shift count at the
width, an element or record field read or written past a span's own
length (a derived span's, when derived), a vector reaching past it, a
table index past the table, an array index past the array, a subslice
past its span. Witness comparisons skip the inputs both sides trap on,
and a Bool parameter's witness values are its bit (an input outside is
ill-typed on both sides). `TestVerifyTrapDomain` now demands the
mismatch for an asm trapping where the Oak body returns 7, the proof
for an Oak body asserting the same condition, and the mismatch for a
speculated arm whose guard traps. The Oak witness run lowers only the
arm a decided conditional takes (a dead arm's callees would unroll for
nothing), stops at its first noted trap, and evaluates its notes through
one memo; the machine's run is the executor's own witness run rather
than the symbolic trap condition evaluated on the input, whose loop
symbols have no value there (`sat_decide` was reported trapping on an
input its loop never entered). Prover build: proven 561, evidence 139,
trusted 265, and one mismatch — `src_name`, the speculated shift guard
above — which the native build reports as an error and leaves to the C
backend. The if-conversion now speculates a shift only by a literal
count (`literalShiftCount`; a variable count is guarded at the width,
and the arm not taken may hold one past it), so `src_name` lowers with
its branches and is proven again, and the natively built prover builds
and runs (`TestE2ENativeSelectDoesNotSpeculateAGuardedShift`). Prover
build after the fix: proven 565, evidence 154, trusted 311, no
disagreement.

**Long counted loops inducted (2026-09-16).** A counted loop unrolled
whatever its trip count, and a loop clearing or copying a table of two
thousand words (`set_clear`, `set_copy`, `clear_depth`) unrolled into a
write log no decision affords — guarded at every iteration, it met the
path budget first. The counted loop's exception (`summarizeCounted`, both
sides: a loop over a loop past four trips is summarized rather than
unrolled) now takes any counted loop past sixty-four trips
(`countedTripLimit`), loop inside or not: both sides read the same
constant bound from the loop's compare, summarize the loop at its first
iteration, and the coupling proves it inductively — a store per
iteration, the loop memory equal — where the unrolling could not.
Sixty-four: above it the unrolled copies cost more than the induction
(`step_binding` took five minutes unrolled, under a second inducted);
four bodies of 128 and 512 trips proved unrolled where their coupling
does not yet (`intern_long`, `positional_arms_ahead`).
`TestVerifyLongCountedLoopInducted`: eighty trips are inducted and
proven, a wrong store is refuted on a witness input long enough, and
forty trips still unroll. The theorem decider takes neither rule: with
no machine side to couple with, a summarized loop is a law left open
(the lattice laws' loops over loops, `dnf_product_denotes`, went "Go
open, Oak decided" under the loop-over-loop rule), so it unrolls every
counted loop.

**Bounded decisions (2026-09-16).** Three walks without a bound came to
light when the natively built prover took hours to build under load.
The mask-pushing rule's walk over a conditional's arms had no memo and
went exponential on a merge of many paths (a body spent twenty minutes
in it); it visits each arm once now. A body's summarized callees add
their loop events past what one body may hold (`loopEventBudget` bounds
each summary, not the sum): `add_bits` gathered twenty-one and its
coupling searched for an hour, so the coupling refuses more events than
the budget. And an implication's terms were canonicalized, pruned, and
substituted — linear walks — before any diagram budget applied, over
thousands of implications of a write coupling on a memory's selects:
each implication now costs a call from the proof's allowance
(`implicationCallLimit`, 2048) first, and terms over
`implicationNodeLimit` distinct nodes (65536) are undecided at once,
charged a failed diagram. An implication the proof has met before is
answered from its record (`nodeBudget.decided`, by the terms' identity
and case-split depth) and costs no call: the congruence rule descends
both sides by operand pairs, and the sides are DAGs whose tree unfolding
may be exponential, so a shared pair recurred once per parent —
`crc32c_chunk`'s decision made half a million implications in 150 s
without finishing, and is proven in 7 s decided once each, under a loop
proof's allowance of nodes (a body's decision is one, where a loop
proof spreads the allowance over a coupling's implications; under one
implication's allowance it is witness-checked after 16 s). `add_bits`
is evidence in two minutes a candidate. The native prover's shell on `adts.oak`, which ran three
hours and three quarters without finishing in the root suite, agrees on
7 of 7 rows once its build completes. Prover build per body: proven
551, evidence 136, trusted 265, no disagreement — the backend's
small-helper expansion (#486) now inlines thirty-two of the bodies the
earlier count proved separately (`append_byte`, `bitset_set`,
`buffer_reset`), so the counts are not comparable body for body.

**Constant register indices into record arguments (2026-09-17).** A
record-array load whose register index is a known constant reads that
element directly, after checking the constant against the selected array
field's length. A decided bounds branch records no symbolic guard; this
previously left even an in-range read in an unrolled counted loop outside
the verifier. Symbolic indices still require the dominating constant
guard, and neither path may reach a sibling field. The record-index tests
cover first, last, and offset-field elements, a counted sum, a wrong
element, and both constant and symbolic indices past the field. The native
array-value end-to-end test proves a counted sum over an array parameter
and runs it against C. BLAKE3 compression now reaches witness comparison
and admits scheduling and reallocation under the existing evidence policy;
its full bit-level proof still exceeds the node budget. The measured
effect is recorded in `benchmarks/native/README.md`.

**Indexed loads through record arguments; the Bits family's cost
(2026-09-16).** Sixteen bodies of the prover's `Bits` family (`not_bits`,
`rotate_right`, `shift_const`, `count_leading_zeros`, …) stopped at "an
indexed load through a record argument": the backend now passes `a:
Bits` by reference and reads `a.at[i]` as `ldr w6, [x22, w5, uxtw #2]`
under `cmp w5, #64; b.hs trap`. The executor reads such a load as the
element of the array field the address starts, selected from the
field's leaves by the index under the guard's bound — the fold the Oak
side builds for `a.at[i]` (`TestVerifyIndexedLoadThroughRecordArgument`:
proven; the other field's elements refuted). The family then reaches the
coupling, and its cost came into view: a `Bits` result is 256 bytes,
thirty-two words returned through memory, and the verifier runs its
whole pipeline — the execution, the witness pass, the coupling search —
once per word; at four to five seconds a word `add_bits` takes two and a
half minutes a candidate deciding nothing it did not decide on the first
word. Three budgets landed with it, each deterministic: a loop proof
ends after three failed diagrams (`loopProofNodeBudget`, from eight —
`count_leading_zeros` spent seven minutes a candidate under eight); a
loop proof's witness pass stops when its runs have taken two million
machine steps in all, a lowering's loop iterations at two hundred and
fifty-six steps each (`witnessWorkBudget`); and a lowering counts the
loop iterations it runs, its inlined callees' included, against
`loweringWorkBudget` (32768) rather than unrolling the BDD apply's
sixty-four trips inside sixty-four trips for minutes. Two more followed
the measurements: an implication charges the proof its terms' distinct
nodes whether or not it decides (two thousand small decided ones over a
long write log took seven minutes), and each implication of a loop proof
gets half of the straight-line decision's nodes, the proof sixteen such
failures' worth. The cap was a quarter and the proof four failures at
first: a quarter lost the vectorized map's sixteen-lane store (one
implication needs more than that), four whole diagrams lost the UTF-8
kernel's three-loop coupling (it decides hundreds and loses a few), and
the half with sixteen holds both; only a loop proof's budget carries the
cap (`nodeBudget.loop`), the theorem decider and the straight-line
coupling keep the whole diagram. Prover build per body, measured at
three failures' worth:
proven 536, evidence 205, trusted 216, no disagreement — the `Bits`
family moved from trusted to evidence, and ten proofs at the budget's
edge came back at four. `protocol_line_done`'s remaining minutes are the
next increment.

**One run for every word of a record (2026-09-16).** A record result
through memory ran the whole pipeline once per word: `Verify` called
`verifyChunk` for each of a `Bits` value's thirty-two, and each call
executed the paths, lowered the Oak body, ran the witness pass and
searched the coupling again, deciding past the first word nothing it had
not decided already. Now the `ret` assembles every word of the result
area (`resultAreaChunks`), a path end carries the words past the first,
`runAll` folds each word along the same fork tree (`foldTree` takes the
word; the effects fold with the first), and the executor leaves them in
`moreResults`. The Oak side lowers its aggregate once and packs every
word (`resultTerms`), and `verifyChunk` decides the words in turn under
the one execution, one witness pass (every word of a witness run is
compared) and one coupling (`verifyLoops` takes the words; the exit-read
symbols, the mentions, and the final implication range over them). Two
register chunks still run twice (x0 then x1: the result register
differs). The prover's `add_bits` shape — a wrapper returning a callee's
256-byte field, the callee filling it in a loop — proves in 0.4 s where
it took 7.2 s (`TestE2ENativeRecordWords`). The prover build itself has
not typechecked since the lattice-assignability integration (a04754b8:
`match expression has branches with incompatible runtime types (semantic
join () | u32 ...)` in `prove/solver/syntax.oak` and `tree.oak`), so the
tally waits on that.

**Stores past conditionals: the write logs align (2026-09-16).** The
prover's `protocol_line_done` — seven guarded pushes through an
accumulator whose stack pointer lives in the same span, then an
unconditional and a conditional store — was evidence after minutes. On
its own it takes seconds, and the cost had four layers. The machine
side, folding every path to its end, logs a store past a conditional
once per path (`mergeWrites` guards each path's own writes by the fork's
condition), so the log doubles at every conditional: nine writes to the
Oak side's five after one push, twenty-seven to eight after two, and
the aligned fast path (`alignedWrites`, write for write) does not apply;
the whole memory at a symbolic index then goes to the diagrams, which a
handful of symbolic-index reads over 32-bit address sums exhaust even
for one push. Now (1) `mergeWrites` keeps one copy of a store both paths
make afresh after they meet (the common suffix, `sameWrite`); (2) when
the logs still differ in length, `decideSpans` defers the memory
decision (`deferMemory`, `deferredSpans`) and `verifyChunk` runs the body
again merging the paths at their joins (`executeBodyChunkJoining`, the
mode that was the retry past the path budget), whose log has one
guarded store per conditional arm and later stores once over the merged
memory, as the Oak side's has; the deferred decision runs only when the
joined run proves nothing more; (3) a pair whose operands read the span
through the log — the stack pointer read back after each push — decides
by its structure: each side notes its reads by node, span, log depth and
index (`noteRead`, `spanRead`), and before a pair is decided the
machine's reads over prefixes already proven equal become the Oak
side's nodes (`alignReads`); an index the linear forms cannot relate is
paired for decision rather than refused, and once a guard pair is
proven the Oak guard stands on both sides of the write's index and value
pairs; (4) the join's tautologies (`c or not c` from the two sides of a
fork meeting, `x == 0 or x != 0`) and a duplicate conjunct (`(ge and
eq0) and ge`: the path condition conjoined onto a guard that carries it)
fold in `conjoin`/`disjoin` (complementary conditions, constants,
absorption) — the term builder's own folds stay as the Lean
transliteration pins them. `protocol_line_done` with all seven pushes
proves in 3 s (`TestE2ENativeGuardedWrites` carries the body verbatim);
the pushes from one to seven prove in one to three seconds each, where
the seventh was evidence after five.

**Substitutions share what they do not change (2026-09-16).** The
prover's `add_carry` (a `Bits` loop whose body inlines the BDD `apply`
four times) took twenty-six minutes a candidate and seventeen gigabytes
— not in any decision: `restoreLoopEntryMemories` and `substituteMemo`
rebuilt every node of a term they walked, changed or not, so each inner
loop event of each inlined callee copied the whole graph once more.
Both now return the node itself when no child changed; `add_carry`
verifies in a second a candidate. Two pitfalls from the same afternoon:
the tests read the verdict cache (then `$TMPDIR/oak-verify-cache`) unless
`OAK_VERIFY_CACHE=0`, so a proof cached by an earlier verifier can hide
a regression until the cache is bypassed — the vectorized maps of
`TestE2ENativeVectorMap` are witnessed, not proven, since 63a6a47b
("the conditions for reaching loop 1 were not proven equal": the
machine's reach condition carries the vector loop's guards, the Oak
side's does not), which the cache masked; and `termSize` is a tree
size, so a "12 million node" term may be a 330-node graph. The loop
coupling's stages report their times under the trace (the witness pass
with its inputs and work, the coupling and the decisions), as does each
witness input's two sides. The prover tally itself waits: since
63a6a47b `ap_certificate_after_proven`'s coupling grows past ten
gigabytes in `pruneWritesUnder`/`pruneUnderFacts` (the unit verified in
5.6 s a candidate on the morning's binary), and a full build's optimizer
materialization holds ten more at its end on either binary; the last
complete tally with the candidates stood at 536 proven, 205 evidence,
216 trusted. Tallied on 2026-09-17 with every optimizer transform skipped
(`OAK_OPT_SKIP` naming all twelve, so each body verifies once as its
identity candidate; 43 minutes, 9.6 GB peak, where the build with the
candidates passes twenty gigabytes): 964 bodies, proven 573, evidence
193, trusted 198, no disagreement — `protocol_line_done` proven in 2 s,
`ap_certificate_after_proven` evidence in 5 s, `add_bits` and `add_carry`
evidence in 1.4 s each. The slowest bodies are `le_intern_consts` (162 s,
proven) and `utf8_valid` (58 s).

**Top-level arrays as span memories; pair loads in a loop header
(2026-09-17).** The prover's write family — forty bodies from
`write_byte` and `write_flush` up through `sat_emit_text` and the `txt_*`
reporters — stopped at "an index into out_buf (not a span parameter)":
`out_buf` is a writable top-level array, and neither side modeled one
(the lowering knew constant tables as spans, the executor refused "a
store into a top-level record or array (not modeled)"). Such an array is
now a span named by the global on both sides. The machine binds
`adrp`/`add :lo12:` of the array to the span base `&NAME`
(`bindGlobalAddress`, ahead of `step` at the main run, the loop-header
walk and the body summarizer), so the loads and stores through it are
the span's, under the checker's bounds as a frame array's are; the
lowering declares it as it declares a table (`declareGlobalArrays`), its
declared count the length; the stores are compared in `decideSpans` as a
span parameter's are, and a callee's stores to it reach the caller
through the summary, which lowers the callee over the caller's write
log. `TestE2ENativeGlobalArrayProven` proves a byte buffer's writer, a
caller of two writes, and a loop summing the buffer. A loop whose body
stores through such an array — `write_bytes` filling `out_buf` through
`write_byte` — marks it as loop memory on both sides as it marks a
writable parameter (2026-09-23; `summarizeLoop` over the function's
globals, `loopEvent` over the lowering's), where before the machine side
refused the body's store "through a span that is not a writable
parameter"; and a callee's own large arrays (`write_flush`'s `chunk`, its
frame, gone at return) leave the caller's write log when the summary
returns, since a caller's loop read them as stores through a span it did
not know. `write_bytes`, `write_str`, `write_lit`, `write_span`,
`write_names_of`, and `step_binding` prove; four more of the family stop
at the loop-event budget. Only arrays of
integer scalars qualify; a top-level record, or an array of records,
stays trusted. Alongside, fifteen bodies (`solve`, `project`, `ts_sum`,
the `sat_*` and `sr_*` walkers) stopped at "instruction ldp": a record
copied by `ldp`/`stp` ahead of a loop's exit test, which the loop-header
walk dispatched to `step`; it goes to `loadPair` as the body summarizer's
does. A caller declares the arrays its callees address as it declares
the cells they touch (`withArrayAggregates` in the backend's
reachability walk), since `write_byte` never names `out_buf` itself.
The tally held at 574 proven, 196 evidence, 194 trusted: the write
family passed the array and stopped one call deeper, at the extern
binding under `host_write_all` (`oak_host_write`, "a call"), which
neither side summarizes yet — an extern call would need its scalar
arguments and the contents of the views it is handed proven equal on
the two sides, its result an uninterpreted function of them, and its
declared effects (`Host.Write`) outside Oak memory taken on trust; that
is the next design, not an increment. `ts_sum` and its kin passed the
pair load and stop at "a loop whose shape differs between two paths".

**The coupling search takes an array's slots in order (2026-09-17).**
The largest evidence bucket (67 bodies: "the loop proof's diagram budget
ran out in the coupling search", "the coupling search exceeded its
budget") has the `Bits` family at its core: `shift_const`'s loop fills
`out: Bits`, whose sixty-four leaves all start at zero, so every slot of
the result area was a candidate for every leaf pair and the search
permuted thirty-two slots until the budget ended. A slot that is a run
of an array's leaves now prefers the frame slot at the leaf's own offset
(`preferredSlot`: the result area's slot at the leaf's offset, else the
candidate whose rank among the candidates' addresses is the leaf's
index), and the search takes the identity pairing at depth one. What
stops `shift_const` after that is the obligation itself: one iteration
preserving `out.at[0..1]` compares two sixty-four-way selects over the
record argument (`a.at[i - k]`, `a.at[i + k]`) under `left`, which every
variable order exceeds at the implication's allowance and the congruence
rule cannot close (the machine's eight-byte slot pairs pack the halves
differently from the Oak leaves). Coupling such arrays per element, or
a larger allowance for a select-heavy obligation, is the next step for
the family; `fill_chunk`'s nested loops sharing `n` are a different,
genuine search problem.

**Extern bindings as fresh results (2026-09-17).** A call to an extern
binding (`oak_host_write: (fd: c.Int64, data: c.Ptr, count: c.Size):
c.Int64 effects { Host.Write } = c.extern("oak_host_write_call")`,
docs/spec/92-ffi.md) made every caller trusted at "a call": the write
family flushes through `host_write_all`, whose loop calls it. The
lowering now takes such a call, when the binding's effect row is
declared and every effect is in the `Host` namespace and no parameter
is a writable span, as a fresh parameter of the result's width with no
effect on Oak memory (`lowerExternCall`), named by the symbol, the
outermost inlined callee's call line and the call's sequence within it
(`extern:oak_host_write_call@47#0`) — the machine side names the same
call by its `bl`'s line when it summarizes the callee, so the two
lowerings of one callee body agree. The arguments lower for their traps
alone (a subslice against its span's length, an element read); their
values do not reach the result, which the extern decides. The trust
boundary is the effect row: an extern declared host-only is taken not to
write Oak memory, as a callee is taken at its Oak body. The backend
hands the verifier the program's extern bindings (`Function.Externs`,
beside `Callees`, which holds only functions with bodies).
`TestE2ENativeExternCallProven` proves a caller of a push and a flush
through the host; the flush's own unit still stops at the call summary's
binding of a frame array view with a symbolic length
(`frameArrayArgument`: "its length is not a constant"), the next gap on
the write family's path. Alongside, the run that merges the paths at
their joins has a path budget of its own, sixteen times the flat run's
(`joinedPathBudget`): a fork whose sides meet again costs one merged
state, and a parser's few hundred sequential conditionals (`cnf_ite`,
`peek_precedence`, the `step_*_p` family) were refused on the merged run
too; `peek_precedence` proves in 33 ms
(`TestE2ENativeManySequentialConditionalsProven`, three hundred of them).
Tallied on the plain bodies at the extern increment: 574 proven, 218
evidence, 172 trusted — twenty-two bodies of the write family crossed
from trusted to evidence at the extern, and stop now at the loop budgets
behind `write_flush`'s chunking loops ("more data-dependent loops than
the verifier's budget", "a call writing package global out_len in a loop").

**A call in a loop body may write the cells the loop carries
(2026-09-17).** Seven bodies of the write family call `write_flush`,
which resets `out_len`, from their loops, and the loop summary refused
"a call writing package global out_len in a loop": the machine side
listed a loop's carried cells by scanning the body for stores through a
cell's address (`cellsStoredIn`), the Oak side by the body's own
assignments (`assignedLocals`), and a callee's stores were invisible to
both. Each side now walks the callees a body calls (transitively, each
once) for the cells their Oak bodies assign — `cellsWrittenBy` from the
`bl`'s resolved callee on the machine side, `cellsAssignedByCalls` over
`lo.functions` on the Oak side — and carries them; the summarized call's
stores to a carried cell are the iteration's stores to it, and a store
to a cell the loop does not carry is still refused.
`TestE2ENativeCalleeCellInLoopProven` proves a loop calling a function
that bumps two package counters.

**Next: a large owned array is a loop memory (design).** What now stops
the write family (`write_byte`, `txt_open`, `write_u32`: "the coupling
search exceeded its budget") and the `Bits` family alike is an owned
array filled in a loop — `write_flush`'s `chunk: [4096]u8`, `out: Bits`'s
sixty-four words — carried leaf by leaf: the Oak side makes every
element a loop-carried local (`loopEvent`, `leafRefs`), the machine side
every frame slot the body's probe touches (`hasIndexedFrameStore`), and
a coupling over thousands of slots ends in the budget. The design: an
owned array of integer scalars past `largeArrayElements` (64) is a span
memory on both sides for the whole body, named by the local. The
backend records its frame object with the local's name and element
size (`FrameObject{Offset, Size, Name, Elem}`, carried on
`asm.Function.FrameObjects`); the executor routes a frame access whose
sp-relative address falls in the object — `addr + state.disp` against
the object's offset — to the span model (a load is `element`, a store a
`spanWrite` at the element index, the prologue's unrolled eight-byte
zero stores split into element writes of zero), and lists the span among
the loop's marked memories; the lowering declares the local as a span
with `tableLens` its length and no aggregate local, its entry element
zero on both sides (Oak zero-fills, the machine's fill is straight-line
stores), its stores through `spanAssignment`, and `view(&chunk)` binding
as the span itself; `decideSpans` skips a local span's final memory,
which no caller observes — its reads after the loop are selects over the
loop's unknown memory as a span parameter's are, on both sides. The
threshold keeps small arrays on the leaf model that proves them today.
`fill_chunk`'s nested loops sharing one counter are a search problem
apart from this.

**Landed (2026-09-17).** The design above is in: `largeArrayElements`
(64) decides on both sides; the machine routes a frame access inside a
named object to the span (`frameSpanAccess`: the element index from the
byte offset, plus the register index when scaled by the element size and
bounded by the checker; a pair load or store is two elements; the fill's
wider zero stores split; any other width is refused), lists the span
among a loop's marked memories, and binds a callee's span argument that
is a view or subslice of the array as an alias of the span with the
argument's length (`summarizeCall`); the lowering declares the local as a
span with no aggregate local (`declareLocal`, `tableLens` its length,
`localSpanWidths` outliving an inlined callee's scope) and binds
`view(&chunk)` to it. A zero-filled array's log starts with the marker
`zero` on both sides, which `memoryAt` reads as "zero from here", so every
comparison, restore and witness evaluation sees the fill without knowing
the span. A local span's final memory is left undecided in `decideSpans`
and after the loops (no caller observes it; its reads went through the
one model). `TestE2ENativeLargeArrayLoopsProven` proves a 256-byte
array filled in one loop and summed in another;
`TestE2ENativeExternFlushLargeChunkProven` proves a caller of the
prover's flush shape — a 4096-byte chunk copied in a loop, viewed,
subsliced and handed through `host_write_all` to the extern — with both
loops coupled through the chunk, while the flush itself, a 4192-byte
frame, stays with the C backend by the native backend's own limit.
Two corrections followed the first prover tally of the model: the fill's
split zero stores are not logged while the array's log is still its
marker (zero over zero changes nothing, and a 4096-byte chunk's fill had
handed every later symbolic read a chain of thousands of constant-index
writes — the tally passed twenty gigabytes), and the blaster gives two
reads of one span whose indices are one linear form spelled two ways one
block rather than two tied by a consistency implication over the index
bits (`selectBits`): the OS pilot's `unmap_page`, evidence at the node
budget since its pin, proves in 1.9 million nodes, and with it the OS
pilot's two page-table walkers are fully proven: stage2 twenty of twenty
bodies, addr_space twenty-nine of twenty-nine (`map_page` and
`get_page_entry` crossed on this head too), where the pilot's pin had
seventeen and twenty-six with three evidence each.

**The trap-domain obligation end by end; a merged state has a term
budget (2026-09-17).** The independent trap-domain admission above
(`asm/trap_domain.go`) decided one bit-level equality, `machine trap ∧
¬Oak trap = 0`, over the whole fork tree, and `protocol_line_done` —
seven guarded pushes into an accumulator whose stack pointer is read
back from the span after each — fell from proven to "value/effect
comparison proven (evidence, not proof: the machine trap-domain
obligation is not proven)": the machine's trap is the disjunction of its
trapping ends' path conditions, each end's condition a chain of
selects over the log for the pointer it read back, and the diagram of
the whole exceeded its budget. A disjunction is false exactly when each
disjunct is, so the obligation now decides end by end
(`trapDisjuncts`), and each end first as an implication — the end's
path condition as the premise, the Oak traps as the conclusion — through
the loop prover's decider (`impliesEqual`), which settles the Oak
traps' guards from the path's facts and prunes the reads' chains under
them before any diagram; only an end the implication leaves undecided
goes to the flat decision. `protocol_line_done`'s ends every one prove
by implication and the body is proven write by write again
(`TestE2ENativeGuardedWrites`). A machine trap that can never fire is
dropped before the obligation is formed (2026-09-23,
`dropUnreachableTraps`): the machine guards a data-dependent shift count
at the width (`cmp count, #32; b.hs trap`) and the guard's condition
stood in its trap disjunction, where the Oak side had folded the same
trap away by the range bound (`asm/range.go`); a comparison against a
constant whose left side the bound holds below it is constant false and
leaves the disjunction, and the bound now reads a remainder spelled as a
subtraction, `x - (x >> k) << k`, the machine's `at % 4` before a byte
extract. Left in, the false disjunct stood beside the element selects
in the diagram and the loop trap-domain obligation ran out of nodes: the
prover's `str_less`, `rname_less`, `str_eq`, and `set_count` prove; the
bodies that call the first two are still refused, in the call summary,
for a loop whose entry condition is not reconstructed. An end is decided first against the source traps of at most
4,096 nodes, under an allowance of its own (2026-09-25, `smallTraps`):
implying some of the disjuncts implies them all, and the machine's ends
are usually small comparisons each matching one small source trap (`80 >
len(tables) - 16` against `96 > len(tables)`) where one source trap is a
path through a nest (3.9 million nodes in `count`'s root obligation),
and the shared allowance had been spent on it before a ninety-node end
was reached. Aligning the machine's reads with the
Oak side's through the proven prefixes, the fast path's move, was tried
first and is not needed here: the implication decides the unaligned
obligation. Alongside, the run that merges the paths at their joins
bounds the merged state itself (`mergedTermBudget`, 65,536 nodes over
the registers, frame, globals, and write logs of one joined state): a
merge past it is refused as "the paths merged at their joins exceed
the verifier's term budget" rather than grown, and `emit_header`, whose
merged run had passed twenty gigabytes under `joinedPathBudget`, is
trusted in five seconds. Tallied on the plain bodies: the two
obligations had taken the prover's build from 574 proven, 218
evidence, 172 trusted (9eca941a) to 535, 250, 166 of 951 identity
forms at 40e4c2f7, `unmap_page` and `map_page` among the fallen on the
OS pilot; the per-end decision and the fact-pruned respelling that
followed it (`sourceTrapOnPath`, below) bring it to 573, 212, 166 at
62ce8b44, and both walkers are fully proven again (stage2 twenty of
twenty, addr_space twenty-nine of twenty-nine).

**Locals assigned in a chained conditional's arms are carried
(2026-09-18).** `TestE2ENativeGuardLines`'s `count_hits` — the search whose
two element reads the checker's surviving ceiling now elides — had
been evidence since it was written: the Oak side of
its search loop carried `found` but not `lo` and `hi`, assigned in the
second and third arms of `k == target ? { found = true } | k < target ?
{ lo = mid + 1 } | { hi = mid }`, because a chained conditional's else
arm is a conditional itself and the summarizer's walk of a loop body's
assignments (`assignedLocals`, `assignedFieldPaths`) looked only into
block arms; the loop's continue condition then compared the machine's
`lo < hi`, carried in two registers, with the Oak side's entry values
`0 < len(keys)`, and every coupling was refuted. The walk now follows a
conditional arm into its own arms, and `count_hits` is proven with its
two nested loops coupled inductively (hits, p, hi, lo, found).

**A record argument's large array field is a memory (2026-10-04).** The
prover's `Bits` family passes `a: Bits` (`at: [64]u32`) by reference and
reads `a.at[i]`; both sides folded the read over the field's sixty-four
leaves (`(i eq 0) ? a.at[0] : (i eq 1) ? a.at[1] : …`), and a loop's
obligation over two such reads (`shift_const`'s `a.at[i - k]`,
`a.at[i + k]`) exceeded every diagram at the implication's allowance. An
indexed read of an array whose elements are the leaf parameters of one
memory — at least `spanArrayFieldElements` (64) of them, `a.at[0]`,
`a.at[1]`, … — is now a read of that memory (`termSelect` over `a.at`),
by one rule on both sides: the Oak lowering's `elementUnderIndexTerm`
when the array value's elements are all such parameters
(`leafMemoryOf`), and the executor's load through a record argument
when the field's leaves are (`recordArrayMemory`; a store into a record
argument is refused, so they stay the parameters). A constant index is
the leaf itself, as before; the trap on the index precedes the read on
both sides. The rule is the record argument's field only (a memory
named by a field path): an array parameter's own elements (`block[k]`
of BLAKE3's `block: [64]u8`) the machine reads as frame slots or span
elements and folds, and the first form of the rule read them as a
memory on the Oak side alone, which cost `blake3_update` its coupling
(`TestE2ENativeBlake3PackageAgreesWithReference`). The read is an atom of the linear form (`pick` proves as
`1*a.at[i]`, `pair` as `1*a.at[i + 1] + 1*a.at[i]`) and a block of the
blaster's select abstraction, two reads at one linear index one block
(`TestVerifyRecordArgumentArrayAsMemory`,
`TestE2ENativeRecordArrayMemory`, whose `count_set` loops over the
reads). `shift_const` proves under the model in 1.4 s a form where it
was evidence. Tallied on the plain bodies at a2418aa1: 590 proven, 236
evidence, 125 trusted of 951 identity forms (573, 212, 166 at
62ce8b44, upstream's loop-summarizer increments of the week between
sharing the gain); of the family, `not_bits`, `shift_const`,
`shift_right_arith`, and `permute_bits` cross to proven, while
`add_carry`, `add_bits`, `mux_bits`, `shift_barrel`,
`count_leading_zeros`, and `pop_count` stop at "the loops' terms hold
over 840,000 nodes, past the coupling's budget of 250,000" — the
result `out: Bits`, sixty-four leaves each a conditional over the
loop's index per iteration — and `pointwise`, `rotate_right`, and
`load_bits` at the coupling search's budgets: the write side of the
family, the local record's array field as a memory of its own, is the
next step.

**A result record's large array field is a span memory (2026-10-04).**
The write side of the Bits family: `out: Bits` is built in the caller's
result area (the return slot, `asm/return_slot.go`, which the backend
records as `Function.ResultSlot` when it places the local there), and
its sixty-four words were sixty-four leaves of the result, each a
conditional over the loop's index per iteration, until "the loops'
terms hold over 840,000 nodes, past the coupling's budget". When the
slot is declared value-less, each array field of the result record with
at least `spanArrayFieldElements` integer elements is a span memory
named `<local>.<field>` on both sides: the executor keeps a frame span
at the field's entry-relative address in the result area
(`resultSpanAt`, `frameSpanAccess`), its memory the caller's unknown
until the backend's fill has written every element with zero, when the
log collapses to the zero marker (`collapseZeroFill`); the Oak lowering
declares the field a local span, zero at entry, and routes the field's
indexed reads and writes through its log (`declareReturnSlot`,
`spanBackedElement`, `assignSpanBackedElement`), a whole read — the
result, a copy, a call's argument — materializing the elements at their
constant indices (`materialized`). A wide access over narrow elements
(an eight-byte copy over a byte array) splits into or joins the
elements' bytes; a call summary's record or span argument held in the
result area reads the span element by element rather than unpacking
chunks (`unpackFrameAggregate`, `resultSpanLoad`), writes back into it
through the log (`resultSpanStore`), and a span argument into the area
aliases the span as one into a local array does. The result's chunks
read the spans at constant indices. `TestE2ENativeResultSpan`'s two
bodies prove "the span memory it writes (out.at) … all 32 result
chunks" where their leaves exceeded the budget. Tallied on the plain
bodies at 6ca43a67: 593 proven, 233 evidence, 125 trusted of 951
identity forms (590, 236, 125 at a2418aa1); of the family `load_bits`,
`pointwise`, and `rotate_right` cross to proven, ten of sixteen now,
and the six left — `add_carry` and `add_bits` (the Bits inside a `Sum`
built in the frame), `mux_bits`, `shift_barrel`, `count_leading_zeros`,
and `pop_count` (a slot assigned whole from a call each iteration) —
stop at "the loops' terms hold over 840,000 nodes": the frame-held
record's array field, and a whole assignment of sixty-four elements per
iteration, are the family's next two steps. An initialized slot
(`next: Blake3State = state`) keeps the leaf model: under the span the
copy of the parameter into the field coupled past the search's budget,
where the leaves prove BLAKE3's update
(`TestE2ENativeBlake3PackageAgreesWithReference`); and the first form of
the rule, keyed on the return-slot rule alone, met a body the backend
had built in the frame after all (`sha256_update`), so the backend's own
record of the placement is what both sides read.

**A frame record's large array field is a span memory (2026-10-05).**
The result-area model above left the family's bodies whose Bits lives in
the frame: `add_carry` builds `out` and returns it inside `Sum { bits:
out, carry }`, `pop_count` fills a value-less `one: Bits` and hands it to
a callee. The backend now names a frame record's large array fields as
frame objects of their own (`local.field`, bindRecord, as an owned
array's object), and both sides declare those of a value-less local as
span memories by the one rule of the result area (the executor's frame
spans, the Oak lowering's `declareSpanFields`); a record literal or a
call argument that takes the local whole materializes the elements. The
call summary's bindings, write-backs, and aliases of an argument held in
the frame look the memory up in both kinds of span (`spanRegionAt`): the
first form consulted the result area alone, and a caller's `x: Bits`
passed by reference read fresh frame bytes where its stores had gone to
the span, a false disagreement on the witnesses. `TestE2ENativeFrameSpan`
proves `carry_add` (a Sum around the frame-held Bits) and `ones_of` (the
Bits passed to a callee), and `TestE2ENativeRecordWords`'s `add_bits`
through `add_carry` again. The prover's tally at d3eba6be stands where
the result-area model left it, 593 proven, 233 evidence, 125 trusted:
the six remaining Bits bodies are not the field's: `mux_bits` writes `out.at[i] = bdd_ite(l, mem, c,
t.at[i], e.at[i])`, and the callee summarized inside the loop brings
eighteen loop events a side — its hash probes and allocations — whose
terms the trace (`OAK_VERIFY_TRACE`, "loop terms") puts at 218,000
nodes of stores on the machine side and 302,000 nodes of the callee's
traps under their paths on the Oak side before the coupling begins;
`add_carry`, `shift_barrel`, `count_leading_zeros`, and `pop_count` call
`apply`, `mux_bits`, and `add_bits` the same way. A callee taken at its
contract — its result and its effect on the spans it writes one fresh
unknown a call on both sides, as an extern binding's result is — would
summarize these in a few nodes, but a call's result is a function of
every argument and of the memory it reads, which the term language
cannot name: a `select` takes one index, and one unknown per call site
inside a loop body would equate the iterations' results. The primitive
is an n-ary uninterpreted application with its congruence in the
blaster (equal arguments, equal results) — the term the floating-point
operations already are (`termFloat`, asm/floats_ops.go,
Oak.Uninterpreted.ackermann_sound), given a call's own operation name
and, beside its arguments, a token for the memory the callee reads,
which is the open design question (a per-call marker in the span's log
on both sides names the memory after the call but not the caller's own
stores between two calls); the step after the loop summarizer's own
work on callee loops (#603–#615). The coupling-search bucket shares the
cause: `ident`, `chain_cond`, and `add_trap` have no loop of their own
and reach the search through their callees' (`rstr`, `sb_str`,
`t_binary`).

**The n-ary application term (2026-10-05).** The verifier term language
now has that general `termApply`: a stable application namespace includes
the semantic name, result width, arity, and every argument width, while its
ordered argument slice is unbounded. Witness execution gives it one fixed,
deterministic interpretation; that interpretation is evidence only. The BDD
decision flattens the arguments' bits into the existing select-abstraction
table, whose Ackermann constraint proves exactly the required congruence.
`Oak.Uninterpreted.ackermann_nary_sound` generalizes the table soundness
argument to an arbitrary ordered argument list, and
`shared_nary_application` states its congruence law.
Structural equality, canonicalization, loop substitution and memory
restoration, parameter and memory-read discovery, term sizing, and evaluator
numbering all traverse every argument. Native proof-certificate replay and
the serialized Oak solver refuse the new kind explicitly, so it cannot cross
either proof boundary by being mistaken for an older node.

**Finite-value calls use applications (2026-10-05).** A first fail-closed
consumer now takes an internal call at `call:<callee>:result` (one operation
per aggregate result leaf) when the verifier itself establishes that the
callee's complete varying input is finite: scalar, record, tagged-union, or
fixed-array parameters, flattened in declaration and element order. The gate
refuses borrowed spans/views, mutable globals and global arrays, effect rows,
externs, atomics, methods, generics, recursion, vectors, floats, unknown
invocations, and transitive calls outside the same gate. Immutable declared
tables may remain implicit in the operation, since their state cannot change
between applications in one execution. A 4096-bit input ceiling is a
profitability fallback, not a semantic boundary. Eligible calls become
applications when their transitive body contains a loop or their finite input
plus result is at least 512 bits; smaller straight-line calls retain the more
precise and cheaper expanded term. Machine-call summarization
and Oak call lowering apply the identical namespace to the identical ordered
leaves; the caller verdict still records the callee dependency, while the
callee's internal loop events no longer enter the caller coupling. Every
refused call follows the prior expanded-summary path. Tests pin the stable
leaf order, each important refusal, cross-lane scalar call proofs, and a
data-dependent scalar loop whose caller imports zero callee loops. The six
Bits bodies still require the open part: a sound argument for every mutable
memory state a callee reads, including caller stores between two dynamic
applications.

During native comparison the machine execution records the callees it
represents as applications. The source lowering expands an inlined wrapper
and can keep its inner call as the same application seen on the machine
side. For example, the BLAKE3 update proof expands the absorption helper
and compares both calls to the compression function with their full argument
lists. Concrete witnesses still execute the callee bodies.

**Equality bit by bit, conjunctions from the deepest literal up
(2026-10-05).** The study of the coupling-search bucket began with
`ident`: its loop proof spent its whole allowance before the callee
loop's continue conditions came up, every implication's premise
exceeding the decision's budget, and the probe (`OAK_VERIFY_PREMISE_PROBE`
under trace: each conjunct of the premise blasted alone) named the
conjunct: `lean_reserved(rs_name(…))`, fifty-two comparisons of a
name's two 64-bit words against constants under its length — a
disjunction of points that is a few thousand nodes as a function in any
order. The blaster built each `eq` as the difference's zero test
through the subtractor's borrow chain, and grew that zero test, the
bitwise equality of the consistency constraint, and every such
conjunction from the shallowest literal down, re-creating the whole
path a step: a 128-bit point cost 4,288 nodes and the shape 518,445.
Equality and inequality are now the conjunction of the bits'
agreements, and those conjunctions grow from the deepest literal up,
one node a step: 382 and 22,581 (`TestReservedShapeBlast`, which pins
both bounds). The decisions' budgets are unchanged; what they buy is.
With that, `ident`'s proof reached the premise's other construct, and
the probe's descent (`blastCulprits`) named it: `le.state_at + 9 ==
le.strs_at + (ew[k] << 1)`, an adder equality whose one operand is a
read's value. A read's block of variables interleaves with the
parameters' bits only while the read is among the first `selectSlots`
distinct reads of the decision — eight — and `ident`'s premise reads
`ew` and the loop's memory at nine addresses, so the ninth block
trailed every parameter and the adder across them was exponential
under every order (a million nodes against 13,626 interleaved,
`TestSelectSlotInterleaving`). A proof's diagrams now interleave
sixty-four reads (`proofSelectSlots`); the CNF export keeps eight, the
numbering the Lean replay pins. Tallied at 1e47c540, the equality alone:
598 proven, 228 evidence, 125 trusted (593, 233, 125 before) — `ap_lits`,
`args_finish`, `cnf_variable`, `pool_push_pool`, and `px_intern` cross.
The interleaving leaves the tally where the equality put it (598, 228,
125 at a0e387d3). `ident` itself still stops where it did: the probe's dump reconstructed
in `TestIdentShapeBlast` puts its premise's conditional at 754,007 nodes
with every read interleaved — the adder equality `le.state_at + 9 ==
le.strs_at + (v << 1)` where `v` is a read selected by the lookup's
outcome `b` (`found == NONE`, the name not empty) costs 223,269 alone,
`b`'s condition carried into every carry, and the conditional over the
whole multiplies it. Under `b` and under its negation each side is a
plain read and the equality is the 13,626-node adder: a case split on
the condition the premise's reads select by, before the diagram, is the
step the coupling-search bucket's bodies want next.

**Premise-selected reads split before the diagram (2026-10-06).** The
implication decider now recognizes that narrow shape: the same condition
selects two or more wide values whose complete leaves are symbolic memory
reads. Before the arm, congruence, or bit-level rules can build a diagram,
it proves the implication once with the condition and once with its
negation. Each case structurally prunes the premise and both equality sides
under that direct fact first; both cases must decide and hold, under the
existing bounded split depth and shared proof-node allowance. Boolean lookup
trees, a single selected value, and choices with a constant or computed
alternative do not enter the eager rule. The old post-budget split remains
the fallback for branches in the equality sides. `TestIdentShapeBlast`
reconstructs the production guard and pins both the selected condition and
the exclusions; its implication reaches the split before recursive proof
rules and decides in about 0.4 s on the development host (about 1.5 s when
the split followed those rules). A fresh whole-`ident` native probe still did
not return inside an eight-minute diagnostic window, so this closes the
measured conditional blow-up but does not claim that `ident` or the package
tally changed tier; the next probe must name the work remaining after this
split.

That probe now names the next first failure precisely: the coupling asks
whether `0 <= bound`, where `bound` is the 23,862-node conditional result of
the reserved-name loop. All orders spent their million-node allowance on the
bound even though unsigned zero is the least value. Comparison normalization
now folds `0 <= x` and `x >= 0` to true and `0 > x` and `x < 0` to false
(`ls`/`hs` and the `cs`/`cc` aliases): immediately when zero is already
literal, and again after canonicalization exposes a zero such as `v & 0`,
before any decision diagram. Signed conditions and conditions over `add:`
flags are deliberately excluded. The fold removes that whole decision tree
from the obligation; `TestUnsignedZeroComparisonFoldsBeforeItsBound` pins the
four laws, both exclusions, and the canonicalized-zero production path. This
is the first post-split obstruction, not yet a claim that the whole `ident`
coupling proves.

The corrected fold moves the production probe past that obstruction. Its next
failed branch has already discarded two independent selectors and presents a
third useful guard; allowing three nested exhaustive splits instead of two
shrinks the final `ident` proof attempt from 29.99 s to 10.75 s on the same
development host. The proof-wide 16-million-node allowance, the one-million
nodes per loop implication, and the implication-call bound are unchanged, and
the complete assembler suite remains at its baseline (88.6 s in the confirming
run). This is a proof-search reduction, not a tier change: `ident` still ends as
evidence. The smallest remaining child asks for `k + 1 <= limit` while the
premise supplies only `k <= limit`; that implication is not valid at equality.
The surrounding continue conditions may still agree, but proving them requires
retaining the selecting context or avoiding that over-strong congruence child,
not an unsigned-successor rewrite.

The next proof-search step retains that context directly. When both sides of a
failed equality are nonconstant Boolean predicates with a large conditional,
the fallback split now chooses the smaller whole predicate before an internal
`ite`: one branch assumes the source guard and the other its negation. Value
equalities and Boolean-to-constant children keep the old largest-internal-arm
choice. This removes no case and changes no budget. On the same production
`ident` probe it cuts the final verifier attempt again, from 10.75 s to 5.48 s;
the full assembler suite took 80.3 s, below the preceding 88--96 s runs.
`ident` still remains evidence. Its new final leaf is `true = (k < 904)` under
a 17,074-node premise: the equivalent source guard is retained, but earlier
selector facts have not simplified that fact's conditional bound to `904`.
The next seam is therefore propagation among accumulated premise facts, not
more split depth or a larger diagram budget.

**One-sided arms, premise hygiene, components apart (2026-10-06).** The
whole-`ident` probe after that split still left loop 3's continue
conditions undecided (about seven seconds a form). The obligation, dumped
in full (`OAK_VERIFY_OBLIGATION_DUMP=<path>` writes the terms and a
replayable DAG at `<path>.dag`; `OAK_VERIFY_REPLAY=<path>.dag go test
./asm/ -run TestReplayObligation` decides it again in seconds), is a
machine condition settled branch by branch — `c1 ? k < n1 : (c2 ? k < n2
: k < n3)`, the loop's guard under each path the code generator split —
against the source's one comparison over the merged value, `k < (c ? n :
m)`, under a premise of sixteen thousand nodes. Five rules came out of
the replay, each sound on its own. (1) The one-sided arm rule
(`impliesEqualOneSidedArms`): when one side is a conditional and the other
is not, each arm is proven under the premise strengthened by its
condition, the other side rewritten by that direct fact first; it recurses
at the same depth as the arm rule, since the conditional's spine shrinks by
one branch per step, and proves but never refutes. (2) Canonical forms the
premise exposed: a term compared with itself folds (a write log's read at
the index of its own last write asked `i = i` before yielding the value,
and the reads it fell through to were dead); `complementary` recognizes a
conditional pointwise (`p ? x = 0 : y = z` against the path fact `p ? x ≠ 0
: y ≠ z`); and `sameTerm` compares declared widths, so a parameter's narrow
view is not its full value. Three more forms helped the replay and were
withdrawn by the stage2 pilot's gate (`OAK_VERIFY_OFF=<rule,...>` bisects
the decider's rules on a body): a zero test of a difference as the
operands' equality cost `unmap_page` its straight-line proof, and the
distribution of an equality test over a conditional value past sixteen
bits together with the spelling of a Boolean conditional with a constant
arm as a connective cost `map_page` its trap-domain obligation — each a
shape the arm and congruence rules matched before and not after. (3)
Premise hygiene: each large conjunct is rewritten under the facts its
other conjuncts state (`premiseUnderItself`; the earlier ones as already
rewritten, so two copies of one fact leave one), and the relevant premise
(the conjuncts reaching the sides' symbols) and the premise-free attempt
for small sides are bounded shortcuts (`nodeBudget.bounded`, 250,000
nodes) whose failure costs the proof the bound rather than a decision's
allowance, and whose undecided results are not cached; the premise-free
attempt had spent a million nodes refuting nothing. Two finer readings of
the premise — the conjuncts within the sides' own symbols, those reaching
them outside memory indices — were tried and withdrawn: the literals
scanner's `step_count` spent thirty times its proof's time (392 s against
9 s) refuting them under small premises, and `ident` did not decide under
them. (4) A sixth variable
order, "components apart" (`componentBlaster`, `newComponentBlaster`):
parameters and reads one comparison relates, or one index computes from,
or the equality's sides join, interleave in a block; the blocks stand in
the order of a walk of the Boolean connectives from the sides' block,
reversed, and each block carries select slots of its own, so two parts of
a premise over disjoint variables occupy disjoint ranges of the order. The
keyword table over the name's two words and its length beside the arena
facts over the offsets was the product of their diagrams under every
earlier order (a million nodes where each part was tens of thousands); apart
they are a sum. The per-conjunct premise probe now blasts under the failing
order (`blaster.fresh`), and `OAK_VERIFY_CONJUNCT_DUMP` with
`TestReplayBlast` descends into one conjunct's diagram. (5) The traces
name every implication's depth, sizes, and remaining budget, the premise's
conjunct count, the shortcuts' cost, and a refuting valuation
(`OAK_VERIFY_REFUTATION_TRACE`). After all five the replay decides the
first polarity of the top split and still exhausts the proof's sixteen
million nodes in the second: the remaining cost is named. The arena
facts resolve reads through the write log by alias checks between
offsets — `le.state_at + 9 = le.strs_at + (ew[le.state_at + 8] << 1)` is
13,600 nodes under the interleaved order, a shifted read against two
offsets — and each resolved value's thirty-two bits replicate the chain of
those checks, so one premise conjunct of eighty-four term nodes is 300,000
diagram nodes and the arena-only premise of a goal over two cells exceeds a
decision's allowance by itself. `ident` stays witness-checked; the next
step is either an algebraic normal form for those offset equalities (one
linear form, decided once per pair of offsets) or the decision of the
write-log reads at the term level, where the aliasing between arena regions
is the same question on both sides.

**Trap guards get their own budget; pruning in one pass (2026-09-16).**
The OS pilot filed that `reset` — two nested counted loops over module
constants (24 pages of 2048 entries), a guarded store each iteration —
regressed from proven at its pin (949ff50c) to "more paths than the
verifier's budget" since 3ba8b5ae. The cause was the path budget
counting every trap guard as a path (the set_clear fix of the same
week): a guard forks nothing, but the unrolled iterations meet one each.
Guards now draw on `guardBudget`, sixteen paths' worth, since a counted
loop past `countedTripLimit` trips is inducted rather than unrolled and
the loops that do unroll meet at most 64 guards a level; `reset` proves
on both walkers again (stage2 and addr_space: three nested loops
coupled inductively under `i < 24`, `j < 2048`), and
`TestE2ENativeNestedZeroingLoopProven` holds the shape at the scale
that unrolls (four pages of sixty-four). The optimizer's rotated-loop
candidates of `reset` still exceed the guard budget and are declined,
which keeps the plain form. Alongside, `pruneWritesUnder` prunes a
log's guards in one pass with one canonical memo (a pass per guard
canonicalized the guards' shared subgraph once per write):
`ap_certificate_after_proven` fits in 2.4 GB where it exceeded ten
gigabytes; with the significant-bits count memoized on the term (a
walk per comparison over shared operands was quadratic) and one visited
set across the parameter walks of a pruning pass and an implication,
it takes 4.6 s a candidate, under the 5.6 s of the morning's binary.
 Prover build (per body, the optimizer's
candidates aside): proven 565 → 577, evidence 141 → 147, trusted
266 → 253, no disagreement.

Still to come in this lane:
the sail-riscv bridge's export side (the Lean export as the semantics the
transliteration is checked against). Retried 2026-09-14 with Sail built
from git master (`dba5f00`, still versioned 0.20.2) against sail-riscv
master (`22fad38`): the export generates, and its `Defs.lean` fails as
before — `k_v` unbound at `root_level`, `PTW_Output` out of scope — a
Sail Lean-backend matter, not ours; the theorems stay checked against the
verbatim copies (`Oak.SailRiscVBridge`). The term language and the BDD
blaster carry over unchanged.

§5 named the roadmap: shrink the trust in an asm unit from "the author's
algorithm" to "a stated postcondition". With Oak fallback bodies landed
(§7), the design has a natural anchor — **the Oak body is the
specification** — and three layers:

1. **Differential witness (landed).** A function with both an asm unit
   and an Oak fallback executes both realizations under the test harness
   (`-DOAK_PORTABLE_INTRINSICS` selects the fallback), the SIMD convention
   of `93-simd.md`. This is evidence, not proof: it covers the inputs the
   tests reach.

2. **Instruction semantics (next).** Each data-processing entry of the
   instruction table (`mov add sub adds subs and orr eor lsl lsr`, later
   `cmp` and the conditional branches) carries a semantic definition as a
   function on machine state — general registers as `w`/`x` bitvectors with
   the `wN`/`xN` aliasing law of `Oak.Assembler`, the flags as the ARM
   `NZCV` computation — written once in Lean (`Oak.Assembler.Semantics`,
   compatible with `Oak.Intrinsics`/`Oak.Simd` so `arm64.*` instruction
   functions and asm table entries cite the same semantics) and
   transliterated into a Go symbolic executor.

3. **Postcondition discharge.** For a body the executor can unfold
   (straight-line, conditional selects, forward branches, span loads,
   counted loops, and coupled data-dependent loops all landed), the symbolic executor produces
   the result register's value as a bitvector term over the bound
   parameters. The Oak fallback body, when it is a pure expression over the
   same parameters (the `add_asm: ... = left + right` shape), lowers to a
   bitvector term too. The obligation is term equality, decided by
   normalization over the total fixed-width semantics of `20-types.md`
   §11.1 (wrapping arithmetic), with bounded exhaustive evaluation at
   8-bit width as the executable cross-check of the normalizer itself.
   Bodies the executor cannot reduce (memory, calls, system registers,
   loops) keep §5's trust boundary and say so in diagnostics — the same
   fail-closed shape as every other checker here.

What this buys: the pilot's hot leaf functions (bitfield extraction,
counter reads wrapped in arithmetic, saturating adds) become *proven equal*
to their Oak specification, not tested equal; register-allocation-critical
inner loops remain trusted until the acyclic extension lands. What it does
not claim: liveness, timing, or anything about the frame beyond the §7
seam checks, which remain the frame's only guarantee.

Dependencies: the semantics table is independent work; the normalizer can
reuse the total-arithmetic helpers' definitions; the executor needs the
checker's binding and clobber facts, already computed. Acceptance: the
spec's `add_asm` and a shift/mask extractor verify; a deliberately wrong
body (`sub` for `add`) is rejected with the differing term printed; a body
with memory or a call reports "not verified: trusted per §5".

### 9.x Vectors on the native lane (2026-09-13)

The native backend lowers the fixed vectors (`93-simd.md` §1.4 "The native
backend"): values in the vector register file, one NEON instruction per
operation, loads and stores under the slack guard of §7 — over lanes wider
than a byte through the element address `add xE, xB, wI, uxtw #s`, which
the checker records under the slack guard `wI + K ≤ len` (and `len ≥ K`)
as a region of `K` elements (`elementRegion`, `index_access_lanes`), so
the sixteen-byte `ldr`/`str q` through `xE` is a region access proven
inside the span; the floating-point vectors landed 2026-09-14 (§1.4 of
`93-simd.md`). A function whose
signature carries a vector follows the vector register contract this
chapter's `contractClass` already assigns to `simd.*` (v0–v7), which the C
backend's lane-array struct does not (AAPCS64 passes a sixteen-byte
struct of bytes in two general registers). So such a function's native
entry is encoded under its name suffixed `_neon_abi`, native callers
reach it there, and the C emitter defines the Oak name as a converting
shim over the entry (`vld1q`/`vst1q` around the call) that the C compiler
inlines. A natively lowered function that passes vectors to a callee the
C backend realizes is itself left to the C backend, to a fixpoint
(`compiler/native_bodies.go`), so no call crosses the two contracts
unconverted. The suffix is reserved the way `__` is: no Oak identifier
ends in it. `asm.ResolveNativeCallee` is the single fail-closed identity
decision used by call summarization, loop discovery, outgoing-area analysis,
and verdict-cache dependency collection. It accepts an ordinary entry only
when the map key, declaration name, and unsuffixed machine symbol are equal;
it accepts a suffixed entry only for a declaration whose signature actually
carries a fixed vector and only under the active lane's suffix. Aliased or
malformed bindings, an unsuffixed vector entry, a suffixed scalar entry, the
other lane's suffix, and ambiguous exact/base spellings remain opaque. This
ensures that the Oak body summarized by the verifier is the body named by the
machine call and hashed into the verdict cache.

### 9.y Vector helpers expanded, locals released at their last use (2026-09-13)

A SIMD kernel in Oak is a tree of small functions whose signatures carry
vectors — the UTF-8 validator's `check_blocks` → `check_block` →
`special_cases` — which the C compiler flattens into one loop with every
vector in a register. Through native calls the same tree spills its
arguments at every call and crosses the vector register contract, and
measured that way it ran five times slower than the C backend. Two
changes close most of that gap, and both are meaning-preserving
rewrites the verifier still checks against the original body:

- **Expansion (`nativegen/inline.go`).** Before lowering, every call to a
  function whose signature carries a fixed vector is replaced by a block
  binding the parameters to the arguments in order — an identifier
  argument the callee never assigns substitutes directly — and running the
  callee's body with its bound names renamed apart; a call in statement
  position splices the block. A call is exactly that binding, so the
  expansion changes nothing the verifier compares. Recursion, receivers,
  type parameters, variadic parameters, extern or asm bodies, and matches
  that bind payloads are left as calls, and an expansion the lowering
  refuses falls back to the body as written. The source-level inliner
  (`compiler/inline.go`, `90-backend.md` §12) covers scalar leaf helpers for
  both backends; this expansion covers the vector helpers its rule
  excludes, on the native lane only.
- **Liveness (`nativegen/liveness.go`).** A variable is dead after the
  statement of its list that mentions it last (a mention inside a nested
  loop or arm belongs to the enclosing statement, so a loop-carried
  variable lives to the loop's end, and a block's result keeps its locals
  alive), and its register or slot returns to the pool for the
  declarations that follow; closed scopes return theirs. A function without
  calls keeps vector locals in the caller-saved vector registers too,
  leaving four to expression temporaries.

Scalar-replaced arrays share that lifetime with their hidden element homes
(`nativegen/scalar_arrays.go`). At the parent's last source mention,
`releaseDead` returns each actual element home in the declaring scope to
its pool and marks it freed, so scope exit cannot return it twice. The
synthetic array binding owns no storage: its offset/register must never
enter either pool. Enclosing-loop/branch and trailing-result mentions
retain every element just as they retain an ordinary scalar. This releases
short-lived inlined quarter-round results before the next group is declared,
instead of keeping every group's homes until the enclosing block ends.
Tests require both the direct lowering and selected bodies of sequential,
loop and branch fixtures to be `proven`, check native/C execution agreement,
and pin repeated release, scope ownership and spill-slot reuse. These are
translation-validation results for the fixtures, not a universal refinement
theorem for the Go liveness implementation or a proof of the whole BLAKE3
body; its existing verifier refusal remains explicit.

Measured (`benchmarks/native/`): the flattened validator has no call and
runs at 0.28 ns/byte where the call tree ran at 0.85 and the C backend at
0.17, in one run on a loaded machine; twenty vector spills remain of a
kernel that declares some forty vector locals over its expansions. What
would take the rest: an allocator with liveness across the whole body
instead of declaration order within it.

### 9.ya The region rules refined (2026-09-14)

The seam checker's derived-base rules — `elementRegion` (what
`xE = xB + wI·size` addresses under the index guard: one element of a frame
array, a span of records, or a constant table, or `K` elements under a
slack guard), `regionAccess` (an access inside such a region), and
`frameArrayAccess` (an access through a frame address) — were the checker
facts STATUS listed as proof debt. `spec/lean/Oak/CheckerRefinement.lean`
transliterates the three decisions (`elementRegion`, `regionAdmits`,
`frameArrayAdmits`; the Go is factored onto the same pure functions,
`asm.elementRegionOf`, `asm.regionAdmits`, `asm.frameArrayAdmits`) and
proves them sound against new laws in `Oak.Assembler` — `frame_element`,
`span_element`, `span_element_lanes`, `region_element`,
`region_offset_bytes` — with the guard's meaning stated once
(`GuardMeans`: an immediate bound is `i < bound`; a register bound holding
the length is `i < len`, or `i + bound ≤ len` with `bound ≥ 1` for the
slack form, which is what `sub wT, wL, #K` records only for `K > 0`).
`frameElement_sound`, `spanElement_sound`, `regionElement_sound`,
`regionAdmits_offset_sound`/`_index_sound`, `frameArrayAdmits_offset_sound`
/`_index_sound`, the fail-closed corollaries, and the compositions
`frame_element_then_access` / `span_element_then_access` (a derived region,
then an access inside it, lands inside the frame or the span). The pin:
`asm/checker_refinement_test.go` renders the Go decisions on a corpus as
the `example … := by decide` lines the Lean file states, so a change on
either side fails the other. Still debt: `aliasSpan` (a base or length
copied between registers) and the composite layout facts.

### 9.z The argument layout refined (2026-09-14)

Both lanes place integer-class arguments by one rule (`asm/abi.go`,
`LayoutArguments`): the eight argument registers in order while each
argument's words fit, then the stack at increasing offsets, every
argument after the first that spilled going to the stack too, each
rounded to its alignment — 8 bytes under the standard convention, its
natural size and alignment under Apple's packed one — and the area rounded
to 16. The checker's record-parameter class is a second rule
(`compositeChunks`, `asm/abi.go`): up to 16 bytes in `⌈size/8⌉`
registers, larger by reference in one. `spec/lean/Oak/ArgumentLayout.lean`
transliterates both, maintained line for line with the Go, and proves what
the checkers and the lowering rely on: every register place lies inside
x0–x7 and no two overlap (`regs_within`, `places_ordered`); every stack
place is aligned as its class asks, no two overlap, and the rounded area
covers them all (`stack_within`, `stack_area_covers`); no register place
follows a stack place (`places_ordered`); and a record's chunks cover its
bytes with none empty, a larger record going by reference
(`composite_chunks_cover`, `composite_indirect`). The Go is pinned to the
model the same way as the lowering and the checker's region rules:
`TestArgumentLayoutMatchesLeanTransliteration` (`asm/abi_refinement_test.go`)
renders six layouts — words only, spans and two-chunk records, a ninth
word on the stack, a span that does not fit taking what follows with it,
packed and standard narrow scalars — and seven record sizes as the
`example … := by decide` lines the Lean file states, and Lean's kernel
evaluates each; a layout the Go changes fails the test until the Lean
states the new one. Register widths (the 32-bit `w` forms of narrow
arguments, §7) and the floating-point class are outside the model; the
psABI layout on the RV64 lane shares the fold with `a0–a7` for `x0–x7`.

### 9.aa Span aliases refined (2026-09-14)

The AArch64 checker's facts about general registers — a span's base and
the `w` registers holding its length, a record's region, an index's guard
— are maintained across register moves by two rules (`asm/check.go`):
`forgetRegisterFacts` at every write drops what the register's old value
supported (the span it based, its place among every span's length
registers with the proven minimum lapsing at the last one, an index fact
on it or bounded by it, a region in it), and `aliasSpan` at a `mov` copies
what the source supports (`mov xD, xB`: xD bases xB's span and addresses
xB's region; `mov wD, wL`: wD holds the length of every span wL measures
and carries wL's guard). `spec/lean/Oak/SpanAlias.lean` transliterates
both over the fact maps as association lists, maintained line for line
with the Go, and proves them sound against a register file: whatever the
facts said of the registers before the move, the maintained facts say of
the registers after it. Facts mean something relative to a world that
says which addresses carry a span of which length and which a region,
fixed across a move since no memory changes; a `w` read is the low 32 bits
and `mov wD, wL` zero-extends. `forget_sound` covers any write to the
register; `movX_sound` and `movW_sound` cover the two moves, including
the corner where the destination was itself a length register or the
source (the write forgets first, so `mov x0, x0` loses x0's span exactly
as the Go does). `TestSpanAliasMatchesLeanTransliteration`
(`asm/span_alias_refinement_test.go`) builds two fact states, runs the
Go's forgetting and aliasing for eight moves, and renders what every named
register then holds as the `example … := by decide` lines the Lean file
states, so a change to either side fails the test until the other follows.
Outside the model: the RV64 checker's move rule (`rv64_check.go`, the same
shape over its normalized-length facts), the constant and frame-address
facts a move also carries, and the derived facts `deriveSpan` and
`deriveElement` add after the alias.

### 9.ab The RV64 checker's register moves refined (2026-09-14)

The RV64 checker's facts about integer registers — a span's base naming
the raw length register it was bound with, a normalized copy of a length,
a parked raw length, a constant, a region, and the raw length registers
written since binding — are maintained across `addi rd, rs, 0` by two
rules (`asm/rv64_check.go`): `forgetRegister` at every write drops the
register's own facts, marks it dead as a raw length, and lets the proven
minimum of the spans it measured lapse while the copies that name it stay
(the length of a span never changes); `deriveShift` then copies what the
source held, read from the snapshot taken before the write — a normalized
length, a constant, a span base, a raw length canonicalized through its
alias, a region. `spec/lean/Oak/RiscVSpanAlias.lean` transliterates both
over the fact maps, maintained line for line with the Go, and proves them
sound (`forget_sound`, `mv_sound`) against a register file and a fixed
world of spans and regions with one length per raw name: a base
addresses its span, a normalized copy holds the length, a parked raw copy
holds it in its low 32 bits, a bound raw register not yet dead still
holds it, constants and regions as stated. The corner the by-name design
buys is checked: when the raw length register itself is overwritten by a
base copy, the parked and normalized copies keep naming it, the span's
minimum lapses, and the copied base keeps the snapshot's minimum, which
the world's length by name justifies. `TestRV64SpanAliasMatchesLeanTransliteration`
(`asm/rv64_span_alias_refinement_test.go`) runs the checker's rules for
eleven moves over two fact states and renders what every named register
then holds as the `example … := by decide` lines the Lean file states.
Outside the model, as on the AArch64 lane: the index, scaled, half,
remaining-count, and difference facts the write also forgets, which `mv`
copies none of, and the frame-address and widened facts.

### 9.ac Strength reduction of constant arithmetic (2026-09-15)

The first increment of the optimization system (`90-backend.md` §16). On
the AArch64 lane a multiplication, division, or remainder whose right
operand is a constant lowers to the instruction the constant licenses:
`x * 2^k` to `lsl #k` (signed or unsigned — a wrapping product is a
shift in two's complement); unsigned `x / 2^k` to `lsr #k` and unsigned
`x % 2^k` to `and #(2^k-1)` (`x / 1` to nothing, `x % 1` to zero); and a
division or remainder by any other nonzero constant to `udiv`/`sdiv`
(with `msub` for `%`) without the zero test, since a constant cannot be
zero at run time. A signed division by a power of two keeps `sdiv`: the
round-toward-zero bias is a later idiom. A variable divisor keeps its
`cbz` to the trap and its division; a constant zero divisor keeps the
test, which traps as the language says.

A scalar integer product with a constant of the form `1 + 2^k` on either
side can use `add dst, x, x, lsl #k`. Both reads use the same evaluated
operand. Narrow results retain their usual normalization. The modular
identity holds for every word width (`Oak.StrengthReduction.mul_one_add_twoPow`).

The verifier is the gate. The Oak-side model already lowers an unsigned
division or remainder by a constant power of two to `shr` and `and`
(§8, `Oak.IntegerDivision`), a multiplication by a constant to a linear
scaling, and any other division to the uninterpreted quotient with the
zero divisor as a trap obligation — which a constant nonzero divisor
discharges. So each reduced body proves equal to its Oak body by the
same canonical forms as before, and the compiler reports it: `N constant
operation(s) strength-reduced, proven`. The laws the models rest on are
`Oak.StrengthReduction`: at 8, 16, and 32 bits, for every shift count
`k` — at or past the width included — `x * (1 << k) = x << k`,
`x / (1 << k) = x >> k`, and `x % (1 << k) = x & ((1 << k) - 1)`, by
`bv_decide`; the 64-bit case exceeds the tactic's budget and is carried
by the verifier per body. Should the seam checker refuse a
reduced body, or the verifier return less than proven for it, the
compiler lowers the body again without the reduction and keeps the plain
form when that one proves (`compiler/native_bodies.go`; the diagnostic
names which). The RV64 lane is untouched: its division and shift
emitters are its own, and `Lane.Strength` is set for AArch64 only.

Read off `benchmarks/kernels` through `benchmarks/native/emit`: nine
bodies of the package reduce and prove; `bench_search`'s inner loop, a
`/ u32(2)` that lowered to `movz; cbz; udiv` on the path from the
midpoint to its load, reads one `lsr #1`, and `bench_page_probe` loses
its three `udiv`, two `mul`, and three zero tests. The timing rows wait
for a quiet host (`benchmarks/native/README.md`). The end-to-end test is
`compiler/e2e_native_strength_test.go`.

**On the RV64 lane too (2026-09-15).** The same reduction in the RV64
lowering (`rvGenerator.infix`): a multiplication by a power of two is
`slliw` for a 32-bit type (the W form keeps the canonical
sign-extension) or `slli` with the narrow type re-normalized, an unsigned
division by one `srliw`/`srli`, a remainder `andi` when the mask fits the
12-bit immediate and `li; and` otherwise, and a nonzero constant divisor
its `divu`/`rem`/… without the `beqz` to the trap. The transform runs on
both lanes in the candidate search (`nativegen/opt.go`, `bothLanes`), the
verifier judging each candidate as on AArch64
(`TestE2ENativeRV64StrengthReduction`: the four reduced bodies proven,
the variable divisor keeping its test). Doing this by hand a second time
is the case for the shared item-level layer below.

**Exact local-view extent quotients (2026-09-17).** Under the same
`Strength` candidate, both emitters share a recognizer for u32
`len(named_view) / constant` and `% constant`. The local view's recorded
extent must equal its owned-array/table extent and fit u32. The divisor
must be a positive u32 literal (optionally its literal constructor) or an
unshadowed immutable u32 constant. This folds, for example, the grapheme
table's `4893 / 3` to `1631` before machine emission. The view declaration
still evaluates its address; no call or conversion is silently skipped.
Dynamic spans, subslices, nested conversions and zero divisors are not
folded. Native span rebindings remain unsupported.

RV64 now separates source rewriting from body emission, as AArch64 does,
so a Layer-A rewrite no longer disables emitter strength reductions. The
source theorem and final seam/semantic checks are unchanged; materialization
identity advances to v18. Tests cover both lanes' proven quotient/remainder
bodies, composition with source rewriting, C/native execution and retained
traps. The actual stdlib grapheme candidate must prove and contain no `udiv`.
Runtime evidence belongs to `benchmarks/native/table_views`, not the static
instruction count; there is no floating-point relaxation in this transform.

**Where the optimizer's layers should live (decision, 2026-09-15).** Three
layers, split by where the proofs live rather than by the textbook line
between machine-independent and machine-dependent. The AST, shared, for
anything a proof licenses (inlining, reduction unrolling, the elision
decision, no-alias reordering to come): the typechecker's facts are keyed
to source positions and a rewrite below this point carries provenance by
hand. The emitted item list, shared over a per-ISA instruction table
(defs, uses, kills, memory effect, purity, the move, branch and label
predicates, the trap symbol): copy propagation, dead moves, address CSE,
liveness and a global allocator, loop-invariant motion — one pass, two
tables; today these are written per lane (`licm.go` names AArch64
mnemonics throughout) or gated to one (this reduction was, until the
paragraph above). Per ISA and per core, below that: selection and fusion
(`madd`, `csel`; `sh2add` and `zext.w` under Zba), addressing modes, the
RV64 canonical-form rewrites, and scheduling against the `--cpu` model's
latencies. Across all three the seam checker and the verifier stay the
gate, and the checker reads ISA-specific idioms (`cmp; b.hs`, `bgeu z,
norm`): a shared pass must treat a guard idiom as one unit or the checker
must be taught the rewritten form with its law — the cost that favors few
well-understood shared transforms over a catalog. The candidate-search
substrate (`docs/notes/optimizer-search-2026-09.md`) is the item-level
layer's home; the instruction table is its next piece, and the allocator
that note plans should be built over it.
### 9.ad Proof-guided elision: the guards the checker carries (2026-09-15)

The native lowering elides an element guard the typechecker proved
(`IndexProven`, §9 "Check elision under the checker's own facts") only
where the seam checker admits the guardless access from the facts on the
path; where it refuses, the body is lowered again with every guard. On the
stdlib-bearing program the checker refused 22 of the 58 bodies the
typechecker had proven something in, for four reasons the lowered text
makes exact. Three are closed:

- **A copy carries its guard.** `add wJ, wI, #0` (the lowering's spelling of
  an index at offset zero) now carries wI's guard to wJ as a `mov` does
  (`Oak.SpanAlias.idxMeans_preserved`).
- **The exclusive slack guard.** `sub wT, wL, #K; cmp wI, wT; b.hs trap`
  — the wrap-free remaining guard `i < len(v) - K` before reads at
  `i + k`, `k < K` — records the slack fact `wI + K ≤ len`, one element
  weaker than the guard (`Oak.Assembler.slack_guard_strict`), which
  `add wJ, wI, #k` then lowers to `wJ + (K - k) ≤ len` as before.
- **Guards survive a call in callee-saved registers.** A call forgot every
  guard. An index guard whose index register is callee-saved and whose
  bound is an immediate or a length some callee-saved register still holds
  after the call now survives, rebound to that register; so does a slack
  register in callee-saved registers, and the proven minimum of a span
  whose base survives. The callee preserves x19–x28 under AAPCS64 (every
  Oak callee's save and restore is checked), so the guard's registers hold
  their values and what it says of them still holds
  (`Oak.SpanAlias.idxMeans_preserved`); the length is a fact about memory
  no call changes. Loop bodies that call between the exit test and the
  access (`random_fill`, the json scanners) are the beneficiaries.
- **A condition materialized, then tested.** The lowering spells `a && b`
  and `a || b` through a boolean: `cmp wI, wL; cset wB, lo; cbz wB, skip`
  and the access follows. The checker read guards only off `cmp; b.cond`.
  It now records the compare's condition on wB at the `cset` (a
  `condFact`, dying with a write to wB or to either compared register,
  at labels, and at calls) and reads `cbz wB` as `b.<not cond>` and
  `cbnz wB` as `b.cond` on that compare — the same facts, the same
  laws (`Oak.Assembler.cset_cbz`, `cset_cbnz`). A boolean tested after a
  label proves nothing: the join's other predecessors may have written
  it, and the fact is not part of the label fixpoint's meet. The
  conjunction's second stage (`short: mov w9, w10; cbz w9`) therefore
  stays unread; a meet of "wB ≠ 0 implies these conditions", vacuous on
  the predecessor that wrote zero, would read it.

Closing them found a hole. A slack fact is exact only under `len ≥ K`
(`Oak.Assembler.slack_guard`'s hypothesis: below it the subtraction
wrapped and the compare proves nothing), and the checker required the
minimum only for vector accesses, and there against the fact's current
bound rather than the `K` it came from — `add wJ, wI, #3` under `K = 4`
left a fact of bound 1 that a minimum of 1 satisfied. A scalar read under
a slack fact with no minimum proven was admitted. The fact now carries
`need`, the `K` of its subtraction, unchanged by offsets, and every
admission — the element region (`elementRegionOf`, refined in
`Oak.CheckerRefinement.spanElement`), the vector access, and the scalar
access — requires `need ≤ minLen`; a plain register bound admits nothing
for a slack fact. The refinement's pinned examples carry the field
(`TestCheckerDecisionsMatchLeanTransliteration`), and
`TestCheckerGuardFacts` states the accepted shapes and the refused ones,
the wrap among them. No emitted body relied on the hole: the lowering
emits the slack idiom only under the minimum guard.

Measured on the stdlib-bearing program (AArch64), like for like on the
head these admissions merged onto (the per-line fallback and the
condition selection of §9 "Check elision" already in place): 48 bodies
elide 134 guards where 41 elided 74, one body keeps the guards of one
line where four did, one keeps them all as before, 250 bodies stay
proven and none mismatch. Against the whole-body fallback they were
developed on, the checker refused 10 elided bodies where it refused 22
and 136 guards went where 58 went. `OAK_NATIVE_DUMP=1` prints each
refused elided form under a `// refused elided form of` header, which is
how the shapes were read. What remains, by shape: an
index reloaded from a frame slot after its guard (`append_byte`: the
guard is on the register the compare read, the store indexes a fresh load
of the same field — a fact about the slot would carry it); a bound through
another register (`bytes_compare`'s `limit = min(len(a), len(b))`,
`uuid_compare`, `text_equal_ascii_fold`: the guard is against a register
the checker cannot relate to the span's length across the select's join —
`leFacts` through the label fixpoint — on the optimization program's list
as "a bound copied to another register, a decreasing bound below a
length", `docs/notes/native-optimization-2026-09.md`); the conjunction's second stage
above (`json_value_boundary`, `url_parse`); and index arithmetic the
typechecker discharges by `scaled_under_bound` (`unicode_lookup`,
`normalize_find`: `at = low * 5` under `low < len / 5`), which the
checker has no fact for. The RV64 lane elides too, since §9.ae.

**Where optimizing passes live (decision, 2026-09-15).** Two levels carry
proofs and admit passes: the AST, where the typechecker's facts are keyed
by position (a rewrite keeps provenance, as the inliner does — the home of
proof-preserving inlining), and the emitted item list, a linear register
program the verifier re-proves whatever is rewritten (the home of the
peephole and a liveness allocator, with def-use chains computed on demand).
A mid-level IR is not introduced: it would re-derive how the facts reach
the lowering across ten thousand lines for what the item list can carry
until an allocator shows otherwise.

### 9.ao Vector homes across calls (2026-09-15)

The second increment of the optimization system (`90-backend.md` §16).
A function that makes calls keeps its vector locals in the caller-saved
vector registers v16–v31 rather than in sixteen-byte frame slots reloaded
at every use (`Lane.VectorHomes`). The pool is what the deepest
expression (`vecTempReserve`) and the widest call's vector and float
arguments leave of the sixteen; a local takes the next home, and a home
released at its last use returns to the pool. A home is saved before a
call and reloaded after it only when its variable is live after the call
(`callerHomesLive`, the liveness pre-pass of the scalar homes), as a
whole q register in a sixteen-aligned spill slot; a home dead after the
call costs nothing. Past the pool, locals take slots as before. Scalar
locals already lived in x19–x28 across calls; leaves keep their vector
locals in v8–v15 and the scratch registers, unchanged.

Two seams learned the shape. The seam checker forgets every vector
register but the low halves of v8–v15 at a `bl` — it forgot v0–v7 alone
before, so a value read from v16–v31 after a call without a reload went
unrefused, a gap the increment closes whether or not homes are on. The
verifier models a whole q-register store as its two sixty-four-bit
halves; a reload gave the halves back as a two-lane value, and a
sixteen-lane vector saved around a call lost its lane structure to the
proof, exceeding the diagram budget. The low half's frame slot now
remembers the vector value stored and the term written to the high half,
and a whole reload returns the value lane for lane while both halves
still stand — sound because the halves are the value's, and exact.

The compiler reports `N vector local(s) kept in registers across calls`
when the body proves; a body the checker refuses is lowered again with
slots (`keeps its vector slots`); a body that proves less than the slot
form keeps the slot form, and one where neither form proves keeps the
homes and says so (`compiler/native_bodies.go`). Read off the fixture
(`compiler/e2e_native_vector_homes_test.go`): a vector dead before its
function's call goes from one store and one load to none; a loop-carried
vector across a call from three and three to two and two; fourteen
locals across a call from sixteen and sixteen to fifteen and fifteen,
twelve of them in homes; a vector used once after a call is one store
and one load either way. The kernel package has no calling vector body
left — the helper expansion (§9.y) flattens them — so the increment moves
no kernel row today; it stands for bodies the expansion refuses and for
the allocator the flattened kernels need next, where forty vector locals
meet thirty-two registers and only liveness among them decides who spills.

### 9.ah Masked and narrow indices into tables and arrays (2026-09-15)

The candidate search's report on the stdlib-bearing program showed 65
AArch64 bodies with a guard-elision candidate and 52 selecting it; of the
13 that did not, ten were constant-table lookups — `hex_digit`,
`base64_symbol`, `base32_symbol`, the grapheme and normalization classes —
whose index the typechecker proves by `masked_under_length` (`SYMBOLS[value
& u32(63)]` over 64 entries) or by the width of a loaded byte
(`VALUES[u32(unit)]` for a `u8` over 256), yet whose lowering kept the
constant guard: the owned-array and table path (`arrayAddress`) had no
elision hook, and the checker no fact to admit the access without the
compare. Both are in place:

- The lowering elides the constant guard of a proven access to an owned
  array or a constant table as it does a span's (`arrayAddress`,
  `IndexProven`, the per-line fallback), the address forming directly.
- The checker records a constant bound from the instructions that make a
  narrow value: `and wD, wS, #M` (or a mask in a register it knows as a
  constant) leaves `wD < M + 1` (`Oak.Assembler.masked_index_bound`);
  `ldrb`, `ldrh`, `uxtb`, `uxth` leave their destination below 2⁸ or 2¹⁶
  (`Oak.Assembler.narrow_value_bound`). A frame array or table region of
  at least that many elements then admits the access through the rules it
  already had (`frameArrayAdmits`, `regionAdmits`), and a wider mask or a
  halfword into a byte-sized table is refused (`TestCheckerGuardFacts`).

Measured on the stdlib-bearing program, like for like with the verdict
cache off: 57 bodies elide 136 guards where 52 elided 110, the bodies'
`b.hs` trap branches fall from 950 to 896, one body moves from trusted to
proven and none regress. The whole gain is the mask rule's — the symbol
tables of the encoders and the class tables of the text passes; the
byte-load and extension rules fired on no body here (a `u8` widened to
`u32` is spelled without an instruction where the lowering knows the
value narrow, so no fact arises) and stand for the units that spell them.
Candidates the report still shows losing: an index reloaded from a frame
slot (`append_byte`) and a bound through another register
(`json_key_decoded_equal`, `text_equal_ascii_fold`), as §9.ad lists.


**Constant span indices (2026-09-15).** The typechecker's new facts from
`assert`, exact lengths, and length aliases (`50-borrowing.md`) prove
constant reads such as `state[0]` under `assert(len(state) == u32(1))` and
`src[3]` under `n >= u32(4)`, but the lane still guarded them: the
elision hook read the index's inferred type, which a bare literal fails.
A proven constant index is now the constant in a register with no guard
(`guardedIndexAt`), and the checker admits the read from two facts it
now records: a register that `movz` fills with `k` is an index below
`k + 1` (`Oak.Assembler.constant_index_bound`), and `cmp wL, #K; b.ne`
— the compare an assert or a `len(v) == u32(K)` test spells — leaves the
span's proven minimum at `K` (`Oak.Extents.exact_length_min`), beside the
`b.lo` form it already read. The proven minimum then admits the read
(`TestCheckerGuardFacts`, `TestE2ENativeConstantIndexElision`). Finding
it took a detour worth recording: the lowering spells the constant zero
as `mov wD, wzr`, and the checker's constant rule read only an immediate
operand, so a proven `state[0]` carried no bound, the elided read was
refused, and the per-line fallback put the guard back — the zero register
is now read as the constant it is. On the stdlib-bearing program the rule
elides 15 more guards, all of them in `text_bom`, whose five byte-order
tests read `src[0]` through `src[3]` under `n >= u32(4)`: that body drops
from 15 trap branches to none and from 125 instructions to 94, and no
other body changes.

**An index reloaded from a frame slot (2026-09-15).** The remaining
refusal the optimizer's report named was the standard library's builders:
`storage[state.length] = value` under `state.length < len(storage)`, where
`state.length` is a record field the lowering loads from its frame slot
once for the guard and again for the index, leaving the store's index
register with no fact. The checker now carries an index guard through the
slot, both ways: a 4-byte `w` load records the slot it came from
(`loadedFrom`), and a guard on such a register records the fact on the
slot as well (`slotIdx`, `recordIdxFact`) — the value is the one the guard
tested, so it bounds the reload (`Oak.Assembler.guard_through_slot`); a
store to the slot carries a guarded value's fact into it, and any store
the checker cannot place by slot address — through a span, a region, a
frame array, or a global, since a span over an owned array aliases the
frame — drops every slot fact, as a write to a fact's bound register and
a call do. The facts join the label fixpoint's meet, so a slot guarded on
every path into a label stays guarded after it
(`TestCheckerGuardFacts`: the spill-and-reload shape accepted, a slot
overwritten with an unguarded value and a bound register rewritten
refused; `TestE2ENativeSlotIndexElision` end to end).

Measured on the stdlib-bearing program against the exact commit this work
merged (the head moves hourly; pinning the base is what makes the diff
this change and nothing else, with the verdict cache off): 56 bodies
elide 129 guards where 54 elided 113, the bodies' `b.hs trap` branches
fall from 746 to 730, their instructions from 28,733 to 28,700, and
**exactly two bodies change** — `text_bom` by the constant-index rule and
`append_byte` by the slot rule (1 trap branch and 2 instructions). No
verdict moves in either direction (280 proven). The slot rule's reach is
small here because slot forwarding (§9 "Slot forwarding") already removes
most reloads before the checker sees them; it pays where the reload
survives, as the builders' store does.

An earlier reading of this change credited it with 203 changed bodies and
285 more instructions, and a lost proof in `json_copy_run`. That was the
stale-base confound: the branch had been measured against a head carrying
work the branch did not have, so the diff showed their improvements as
regressions. The rule is to pin the base to the commit the branch merged.
### 9.ae Check elision on the RV64 lane (2026-09-15)

The RV64 lane kept every guard: its values are canonical (a u32
sign-extended from bit 31) and the loop's exit test compared them so —
`sext.w t, norm; bgeu i, t` — while the checker's index fact wants the
zero-extended index compared with the normalized length, so the exit test
proved nothing the element access could use. The lane now lowers the
guard `i < len(v)` at the head of a `while`, an `if`, or a statement
conditional — `i` a u32 variable in a register, `v` a span — as `slli z,
i, 32; srli z, z, 32; bgeu z, norm, exit` (`indexLengthTest`): the index
zero-extended into a register the construct's body keeps, compared with
the normalized length, which is the u32 comparison exactly (both operands
are the 32-bit values as 64-bit numbers). The checker reads `bgeu z, norm`
as its index fact on `z` (Oak.RiscV.index_guard). An element access in
the body that the typechecker proved (`IndexProven`) and that indexes by
that variable then reads `z` scaled through the base — `slli t, z, s; add
t, base, t` or `add t, base, z` for bytes — with no guard of its own
(`guardedAddress`), and the checker admits it from the fact through the
scaled-index and element-region rules it already had for GCC's shape
(`deriveRegion`). Where it refuses, the compiler's per-line fallback keeps
that line's guards. Outside the mechanism, and still guarded: a bound that is not `len(v)`
and an index that is not the tested variable.

**Guard facts through labels on the RV64 lane (2026-09-15).** The RV64
checker forgot every guard fact where paths meet — index, scaled, upper,
difference, count, remaining-count, and slack facts, and the spans' proven
minimums — so an access after an arm inside a loop body (`v[i]` after a
`?`) was refused however plainly the head had guarded `i`, and stayed
guarded under the per-line fallback. The checker now runs to the same
dataflow fixpoint as the AArch64 one (`checkRV64`, `rvGuardState`,
`rvMeetGuards`): each pass assumes a guard state at every label, records
the meet of the states that arrive there — by fall-through and by every
branch, the arrival taken before the branch's own fall-through fact —
and the passes repeat until the assumptions are the arrivals; the first
pass carries facts over optimistically, facts only shrink, and past the
cap the conservative pass forgets them all as before. The facts a stable
register carries (constants, normalized lengths, aliases, frame addresses,
regions written once) keep their own rules. A label reached from one path
keeps that path's facts; one another path skips to loses what that path
lacks (`TestRV64SpanMemoryChecker`, the two label cases). Measured on the
stdlib-bearing program, like for like with the verdict cache off: 31
guards elided where 29 were, the one body under the per-line fallback
fully elided, the bodies' `bgeu` guards 542 → 536, and no verdict
changes (237 proven) — a small step here, since after the short-circuit
heads few elided bodies were being refused at a label; its value is what
it removes as a reason, so that the capture at the head is now the only
limit on the lane's elision (a bound other than `len(v)`; an index other
than the tested variable, `v[i + 1]` under `i + 1 < len(v)`).

**Short-circuit conditions (2026-09-15).** Of the standard library's 473
`while` loops, 44 test a bare `i < len(v)` and 175 a conjunction, most
with such a test as one conjunct (`while i < len(src) && valid`). The
lane spelled `a && b` through a Bool in a register (`short_N` labels, a
`beqz` at the end), which no guard rule reads. A condition that holds an
`i < len(v)` conjunct a body access can use (`hasIndexLengthTest`) now
lowers as its conjuncts' branches in order, each leaving to the target as
soon as it decides — `a && b` branching when false is `a` false → target
then `b` false → target; the other senses skip the second test through a
label — with a negation flipping the branch's sense
(`conditionBranch`). Evaluation order and short-circuiting are the Bool
form's; the register and its final test go; and the `i < len(v)`
conjunct meets `indexLengthTest` as a plain guard, so its body elides. The
verifier already reads a header of several compare-and-branch exits
(`loopShape.exits`). The form is not taken for every conjunction: each
branch is a fork for the verifier's path enumeration where the Bool form
was one path, and taking it everywhere sent two proven bodies past the
path budget (`url_scheme_end`, `grapheme_breaks`) — so it is taken only
where it buys an elision. Measured on the stdlib-bearing program, like
for like with the verdict cache off: 20 bodies elide 29 guards where 8
elided 8, the bodies' `bgeu` guards fall from 561 to 542, and no verdict
changes (237 proven before and after). Taking the form for every
conjunction had cut the lane's instruction count by 3.7% with the
verdict cost above; the gated form's count is flat, the zero-extension
at each captured head paying for itself only in the bodies that elide.

Two verifier gaps opened by the new shape were closed, and both pay on the
AArch64 lane too. First, a header temporary the body reads — here `z` —
started the body as a fresh symbol: the loop's iteration ran from the
fresh header state, not from the state after the exit test's setup
instructions, so the body's address was unrelated to the index and no
pairing of the accumulator survived. When the header falls through on one
path, the body now starts from that path's values for the registers the
header wrote (`headerCondition` returns the fall-through states;
`loopEvent` carries them over). Second, the model of `(x << 32) >> 32`
folded it to `x`'s own term for any symbol, right when the symbol is
declared 32 bits wide (the length as bound, a normalized copy) and wrong
for a loop's fresh 64-bit symbol holding a canonical u32 with its upper
half set; the fold now asks `upperClear` and otherwise masks. The old
lowering had hidden this behind its guard, whose fall-through premise
excluded the offending values.

Measured on the stdlib-bearing program, like for like against the head
this merged onto and with the verdict cache off: on the RV64 lane 8 bodies
elide 8 guards where none did (the mechanism's reach today: a plain `i <
len(v)` head), and no verdict changes on either lane — the two verifier
fixes are what the new shape needs to prove, and they alter no existing
body's verdict. An earlier reading of this change credited it with 34
bodies moving from trusted to proven; those came from the verifier work
that landed upstream between the two snapshots compared, not from this.

### 9.af A leaf's vector locals in the argument registers (2026-09-15)

The third increment of the optimization system (`90-backend.md` §16),
read off the flattened UTF-8 validator (`benchmarks/native/utf8_valid.oak`):
its sixty-four-byte loop stored and reloaded five vector temporaries of
the expanded `check_blocks` on every step — forty q-register frame
accesses an iteration — because declaration order had spent the leaf's
twenty vector homes (v8–v15 and the twelve scratch registers past
`vecTempReserve`) on the locals declared before them. A leaf now homes
its vector locals in the argument registers no parameter occupies as
well, v1–v7 past the vector and float parameters, which arrive in v0
upward — the scalar leaf homes in x2–x7 (§9, the twenty-second
increment) for the vector file; v0 is left for the result. Nothing is
saved: a leaf makes no call. A home released at a local's last use
returns to its pool. The registers taken are declared as clobbers and
`Lane.VectorHomes` gates the shape with the same fallback as §9.ao.

As of 2026-09-25, these existing unused argument homes are preferred before
callee-saved and scratch homes, avoiding unnecessary d8–d15 save/restore
traffic in small leaf functions. The pool still excludes every incoming
float/vector argument and v0, and calling functions retain their existing
policy. No frame layout or proof-admission rule changes: the existing checked
callee-save trimming and empty-frame elision handle frames that become empty.
Free-input vector-result/mixed-parameter proofs, exhausted-pool and nested-scope
reuse tests cover the allocation priority in `nativegen/leaf_vector_homes_test.go`.

An ARM64 leaf can also keep each register-passed SIMD parameter in its
incoming register. Once unused argument registers run out, the allocator
can give a local a caller-saved vector register from v16–v31 while leaving
the expression scratch reserve available. This avoids saving and restoring
d8–d15 just to hold the inputs and intermediate masks of the literal
classifier. A function that sets up a sibling call still stages its
incoming parameters for the outgoing moves.

The validator's loop goes from forty q-register frame accesses to none,
its whole body from forty-one to one, and both bodies still prove (the
three data-dependent loops coupled inductively as before). The fixture
(`compiler/e2e_native_vector_homes_test.go`, `wide_leaf`) holds
twenty-four vector locals live at once and reports the ones the argument
registers took. The timing row waits for a quiet host
(`benchmarks/native/README.md`); the instruction count is the result.

### 9.ag Layer A: verified body rewrites (2026-09-15)

The rewrites of the checked Oak body that every lane shares
(`90-backend.md` §16, `nativegen/rewrite.go`), applied before the
lowering. The bodies to lower are tried most rewritten first, the source
last, so a shape the lowering does not support falls back to the shape
before it. Three rewrites today:

- **Helper expansion**, law-backed as substitution: the callee's body in
  place of the call with its parameters bound to the arguments (§9.y).
- **Reduction unrolling**, law-backed by `Oak.Reduction.unrolled4_eq`
  (§9 "Reductions"), instantiated by its matcher.
- **Strength reduction of constant arithmetic**, decided per site: a
  multiplication by a constant power of two above one becomes the shift,
  an unsigned division the right shift, an unsigned remainder the mask,
  each after the bit-level decider proves the theorem `old == new` over
  the site's free variables (their declared scalar types as parameters,
  `asm.DecideTheoremWith`). The decider's own model reads the constant
  division as the shift, so the sites prove as the same term on both
  sides; a site with a free variable of no scalar type, or one the
  decider does not prove, is left as written and reported so. The
  rewrite serves both lanes: the RV64 lowering of the same body carries
  shifts and a mask where it lowered divides
  (`compiler/e2e_native_rv64_rewrites_test.go`), and the AArch64 emitter's
  own reduction (§9.ac) selects a shifted add for products by `1 + 2^k`
  and drops the zero test for a nonzero constant divisor.

The strength reduction is proposed by the candidate search's
`strength-reduce` transform on both lanes (`nativegen/opt.go`): the
identity candidate is the plain body, and a body the search sets aside
keeps its plain arithmetic, as §16's fallback rule asks. An operand that
reads an element (`v[i] / u32(2)`) is abstracted in the site's theorem as
a fresh parameter of the element type — the read is the same value on
both sides — so the equality is of the arithmetic alone. The stages are
computed once per body and switch setting, not once per candidate.

A stage that rewrote more than substitution marks its body as the one
the verifier judges (`asm.Function.Body`), so layer B's proof is against
layer A's output; an expansion alone leaves the source as the reference,
the verifier taking callees at their bodies. The compiler reports every body's sites by rewrite
and obligation: `layer A — strength reduction ×2 decided at the bit
level; reduction unrolling ×1 under Oak.Reduction.unrolled4_eq`.

### 9.ap The vector class of the argument layout (2026-09-15)

A function with more than eight floating-point or vector parameters
stayed with the C backend: the register contract passes eight, in v0–v7,
and the ninth's place — the caller's outgoing area — was not spelled.
The literal scanner's `classify` takes ten vectors, and `step_count` and
`step_first` thirteen beside their spans, so the scanner's entry points
were C-backend functions calling a native kernel. The layout now spells
it. `asm.LayoutArguments` takes the vector class alongside the integer
one (`ArgClass.Vector`: a float or a fixed vector, one v register): each
class fills its own eight registers in order, and once an argument of a
class does not fit, it and every later argument of that class go to the
stack — one cursor shared by both classes, in declaration order, AAPCS64's
NSAA — at the argument's natural size and alignment under Apple's packed
convention, and under the standard one an integer-class argument its
registers' worth in 8-byte slots and a vector-class one its natural size
and alignment, at least 8 (a 128-bit vector sixteen bytes, sixteen-aligned
under both). The Lean transliteration (`Oak.ArgumentLayout`) follows the
Go line for line: the fold carries both classes' first free register and
both flags, and the theorems are restated per class — every register
place inside its class's eight registers, the stack places aligned,
disjoint, and covered by the area, once on the stack so is every later
argument of that class — with the Go layouts of nine cases stated as
`decide` examples, three of them over vectors (ten vectors, the ninth and
tenth on the stack; four spans, a word, and ten vectors overflowing
together; a float past the vector registers under the standard
convention). The shared classification (`classifyArguments`) gives the
vector class its bytes from the type, so the checker, the backend, and the
call summary place a vector argument alike.

The backend (`nativegen`) places a vector or float parameter by the
layout: its v register, or, on the stack, a `bind [sp, #off]` and a
prologue that loads it whole into a scratch vector register (`ldr q16`,
`ldr d16`, `ldr s16`) and homes it as one that arrived in a register; a
call stores a stack vector argument whole (`str qN, [sp, #off]`, the q
view — the `.16b` arrangement is no store operand) into the outgoing area
the callee's layout sized. The checker binds a stack vector parameter as
a sixteen-byte stack parameter and admits exactly the whole load of it
into a vector register (`stackParam.vector`, `incomingRead`); the
verifier holds it as two eight-byte frame slots, the lanes packed as the
register would hold them, which the body's q load reads (the vector's
lanes stay the leaves `p[k]`), and a call summary reads a stack vector
argument from the two words the caller stored. With these, `classify` is
**proven** on both halves of its vector result, and the scanner's entry
points `step_count`, `step_first`, `count`, and `find_from` are lowered
natively — trusted for now, their group loop forking on four `classify`
results into eight conditional calls past the path budget — so the
literals module is taken whole by the native backend
(`TestE2ENativeLiteralsVerdicts`). `TestE2ENativeVectorStackArgs` runs a
ten-vector function and a nineteen-parameter one whose ninth word and
last two vectors share the stack, from a native caller and from the C
shim, against the C build; `TestE2ENativeSimd`'s `nine` and `ninth`, left
to C the day before, are proven. The nineteen-parameter body itself is
witnessed, not proven: its nine-word sum beside a call summary over ten
vectors exceeds the diagram budget under every order.

### 9.ai Block versioning by fact context (2026-09-15)

Every guard the checker reads is a fact about a register at a program
point, and every fact dies where control merges: the label fixpoint keeps
at a label exactly what all of its predecessors carry (`meetGuards`), so a
fact that holds on one path into a join is not available after it. That
single limitation is what four of this month's elision increments each
worked around — the fixpoint built for the RV64 lane, the condition
materialized into a boolean whose provenance is lost at the join, the
per-line guard fallback that exists because one refused access costs a
body its elision, and the frame address that differs between two paths so
the meet holds neither.

The remedy is the one basic block versioning uses for types (Chevalier-
Boisvert and Feeley; `docs/notes/implementation-literature-2026-09.md`
§5), applied to facts and moved into the checker rather than the lowering:
check a region once per incoming fact context instead of once against
their meet. Nothing is duplicated in the emitted code, so the verifier
sees the same body it saw before and no program grows.

- Each label keeps the distinct states that reach it, up to
  `maxLabelVersions`, beside the meet the fixpoint iterates on (`arrive`).
  The meet still decides the fixpoint, so a body the checker admits today
  is checked exactly as it was and keeps its verdict.
- A body the meet refuses gets a second chance (`dischargeByVersion`).
  For each label more than one state reaches, the body is checked again
  once per state, entering that label with it (`runVersionPass`), up to
  `maxVersionPasses` extra passes for the body.
- A version pass prunes what its context cannot reach: where the context
  knows the register a `cbz` or `cbnz` tests, the branch is decided, and
  the items after it on the not-taken side are not checked until the next
  label (`contextDead`). The taken edge of a `cbz` also records that the
  register is zero, which is how the boolean of a short-circuit reaches
  the join as a fact rather than as an unknown.
- A finding that no version pass reports **at the same place** is
  discharged. The place, not the wording, is what counts: a context with
  more facts may refuse the same access for a more specific reason, and
  that is still a refusal. A surviving finding keeps the meet's wording,
  which is also what the per-line fallback reads.

Soundness is the conjunction. A finding is discharged only when every
state that actually arrives at the label either admits the access or
cannot reach it, and every path through that label arrives with one of
those states. The other labels in a version pass keep their meets, which
are weaker than any of their own arrivals, so an admission under a version
pass is an admission under a weaker assumption than the path really
provides. Findings are only ever removed, never added, so no body that
passes today can begin to fail, and the caps cost reach rather than
soundness. `OAK_CHECK_TRACE=1` prints the meet's findings, the versions
per label, and each version pass's findings.

Measured on the stdlib-bearing program against the commit this work
merged, with the verdict cache off: **nothing changed** — the same 55
bodies elide the same 126 guards, the same 743 trap branches remain, and
all 283 proven bodies keep their verdicts. The trace says why, and the
answer corrects the premise this increment was built on. Of the 89 bodies
the checker refuses there, the findings are 218 writes to an undeclared
register, 198 reads of an uninitialized one, and 101 memory operands
through a base the checker cannot place — bodies outside the subset, whose
refusal no context changes. The elision-relevant findings number about 85,
and for every one of them each arriving state reports the same refusal:
the fact is missing on every path, not lost at the join. The largest
single class, 50 findings of `without a dominating constant index guard`,
is one shape in three bodies — `normalize_compose_pair`, `grapheme_class`,
`normalize_props`, each a binary search over a three-word table read
through `view(&table)`, indexing `mid * 3 + j` and `low * 3 + j` under
`mid < high <= entries` and `low < entries` where `entries = len(table) /
3`. The typechecker discharges those by `Oak.Extents.div_bound_scaled`,
and the checker has no fact for them: it sees `udiv wE, wLen, wK` with
`wK` a known constant and draws nothing from it. That, not the meet, is
the limit on elision reach here.

So the mechanism lands gated: the extra passes run only for a body whose
findings are ones a lost guard could explain (`anyJoinSensitive`), which
is a small minority, and never for the structural refusals above. What it
buys today is the shapes its tests state — a frame address that differs
between two paths, and a guard whose join the other path cannot reach —
and a place to stand when the missing fact rules arrive, since each new
rule is worth more once a fact that holds on one path is no longer lost
at the next label.

What versioning does not do: it does not invent facts, so a path that
genuinely reaches an access without a guard is still refused
(`TestCheckerFrameArrays`, `TestCheckerGuardFacts`, and the index cases
each carry the accepted and the refused shape). It is also not the
multi-versioning of implementations that
`docs/notes/mojo-futhark-optimization-2026-09.md` §8 records: that chooses
between whole implementations of one operation and may defer the choice to
run time, while this chooses nothing at all — it only checks the one
implementation more carefully.


**Loops that never ran keep the entry memory (2026-09-16).** A peeled,
rotated, or conditionally reached machine loop makes its memory marker
conditional where the Oak side's is not — `(0 < n) ? loop1.m : m`, or
`(dom < len(s)) ? loop1.m : m` for a loop inside a domain check, against
the Oak side's `loop1.m` — and the hoisted forms of `zero_page`
(`TestE2ENativeLoopInvariants`) and of the page-zeroing `z`
(`TestE2ENativeFarField`) stayed witnessed for it while their plain
forms proved. A loop that never ran leaves memory as it found it, so
when the direct comparison of two span memories closes as unequal, the
decision splits on whether each marking loop ran — its condition over
the header values and the machine's condition for reaching it: entered
and reached, both sides keep the marker; otherwise the loop's unknown
memory is rewritten to the entry memory on both sides
(`renameLoopMemory`, `spanEqualSplitting`), up to two loops at once, at
the three comparisons: the top-level loops after the loops, a loop's
earlier siblings at its entry, its children within one iteration. The
split runs only after a closed unequal decision, never past a budget,
so it adds nothing to a body that proves directly or exhausts its
budget. `zero_page` and `z` are **proven** in their hoisted, rotated
forms.

**A record copy reads its padding as unknown bytes (2026-10-06).** A
record element passed by value is copied a word at a time, and a word
may cover padding: the WM's `Surface { id: u32, tags: u32, alive: u8,
hue: u32 }` loads `alive`, three padding bytes, and `hue` as the word at
8. The wide read required its fields to tile the word exactly, so that
load was "no field" and every accessor taking a `Surface` was trusted.
A byte no leaf's cell covers is now padding, read as a fresh value per
load (zero in a witness run), so the proof must hold whatever the bytes
are; a range that starts or ends inside a field's cell is still
refused, and wide writes still require an exact tiling. `visible_count`,
`visible_neighbor`, `focus_next`, and `focus_prev` are proven;
`switch_workspace` and `move_to_workspace` move from trusted to
witness-checked.

**A one-bit truncation keeps its operands' sharing (2026-10-06).** The
canonicalizer reads a wide combination of 1/0 values at one bit as the
combination of its operands' one-bit truncations, and canonicalizes that.
Each truncation was a fresh node, so its canonical form was never in the
memo and the rule fired again on the operands' operands: a shared subgraph
was walked once per path through it. A guarded scan's unrolled selection
(the OS's `virq.next_pending` with its enable test as a branch, read by
`ack_highest` to store through the result) is such a graph, and the trap
domain decision for the caller's stores ran for hours. The canonical memo
now carries each term's one-bit truncation, built once per term, so the
rule meets its own earlier work: the guarded `virq` builds in seconds with
the flat scan's verdicts (15 proven, 3 witness-checked), and
`take_highest` in the four-variant repro is proven in a quarter second.

**Covering masks and packed pairs canonicalize away (2026-09-18).** The
machine spells a 32-bit word it widened as `h and 0xffffffff`, and the
low word of a pair it packed as `(lo or (hi shl 32)) and 0xffffffff`;
the Oak side spells the word. Through a hash round the two spellings
made the coupling's preservation obligations differ at every leaf, so
they went to the bit level and past its budget. The canonicalizer now
drops a low-ones mask that covers every significant bit of its operand
and reads the low word of a packed pair as its low operand (the high
word's rule existed), so the sides meet syntactically:
`sha256_compress_view` is proven where it was witnessed, and the first
loop of `sha256_update` preserves its state words. Among a slot's
coupling candidates an equality whose header is not a constant now ranks
first and an image with a symbolic offset last.
A narrow view of a parameter under a covering mask (`byte and 0xff` at
32 bits) becomes the view zero-extended, the form its widened counterpart
reduces to, so declared-width equality still meets the two views of one
byte (2026-10-05).

**Probing a body that calls (2026-09-17).** The slots a store at a
data-dependent index reaches (`strb w12, [x11, w23, uxtw]` under its
guard) are found by running the body once on the fresh register state
(the probe of `summarizeLoop`); a body with a call was not probed, since
the probe would have summarized the call — its loops, its cells — a
second time. `sha256_update`'s byte loop calls the block compression
when the block fills, so its 64-byte block was never loop-carried on the
machine side, the Oak chunks `next.block[0..7]…` had no image, and the
coupling search spent its budget on affine pairings. The probe now runs
in a probing mode where a call clobbers the caller-saved registers and
binds its results afresh, summarizing nothing (`pathExecutor.probing`);
bodies with inner loops are still not probed. The slots a callee writes
through an address it was handed are not discovered by the probe — the
summary proper lists them — so the discovery is conservative. The probe
also leaves no loop events and no call-site records behind (2026-09-23):
a call the body run reached was still summarized by the probe, before the
loop's index was on the stack, so the callee's loops stood at the top
level beside the body run's own, and the prover's `add_carry` was refused
with 41 machine events against the Oak side's 21 — 28 of the prover's
bodies were refused this way. The events the probe records are dropped
and the call-site records restored when it returns.

**Header values spelled apart (2026-09-17).** A coupling candidate is an
equality when the two sides' header values are one term, else an affine
image with the headers' difference as its offset, tried after every
equality. A frame slot holding two 32-bit words reads `h0 or (h1 shl 32)`
on the machine and `(h0 and 0xffffffff) or ((h1 and 0xffffffff) shl 32)`
as the Oak pack of the two lanes — one value, two terms — so
`sha256_update`'s slots were offered only as images with a symbolic
offset, behind every wrong pairing's refutation, and the search spent its
budget. Two headers are now one value when they are the same term, the
same canonical term, or — for terms under 192 nodes — equal at
the bit level (`headersEqual`); the pairing is then the equality it is,
first in line.

**The carried leaves of a record (2026-09-17).** A loop that assigned
into a record local carried every leaf of the record as a loop variable,
the fields it never wrote included: `sha256_update`'s whole-block loop
writes `next.h` and reads `next.filled` in its condition, and the
coupling, finding no register the loop writes as an image of
`next.filled`, left the unit witnessed. The Oak side now lists the field
paths the body assigns (`next.h`; `next.block` for `next.block[i] = …`;
the local itself for a whole assignment; a view's owner whole) and
carries only the leaves under one (`assignedFieldPaths`,
`underAssignedPath`); a leaf the loop never writes keeps its header
value, as the machine's unwritten slot or register does, and the event
fails closed if the body left it changed after all.

A literal subscript selects the assigned element, including in a nested
field. A dynamic subscript carries the entire indexed array. In the tail
of a lane-wise reduction, only `acc[0]` changes. Its floating-point type
allows the induction to pair an `f32` element with the low 32 bits of a
SIMD register and prove that a scalar write clears the upper bits. The
other elements retain the values established by the packed loop.

**The bound a conditional gives (2026-09-17).** A store into a frame
array at a data-dependent index stays a write to the array's slots only
under a bound on the index: the checker's trap guard (`cmp wI, #K; b.hs
trap`) gave it (`noteTrapGuard`), and a loop body with such a store keeps
the slots as loop-carried state. Once the guard is elided under the
source conditional that proves it (`a.filled < 64 ? { a.block[a.filled]
= … }`, §9 "Check elision"), the store had no bound and forgot the
region, so the elided, hoisted forms of the byte-absorber (`feed`,
`TestNativeShapesForwarding*`) fell to witnessed while the plain form
proved, and the search kept the plain form. The fork on a conditional
now records the bound its compare establishes on the side that holds it
— `cmp wI, #K; b.hs L` bounds wI below K on the fall-through side, `b.lo`
on the taken side, `b.hi`/`b.ls` below K+1, `bgeu`/`bltu` alike on the
RV64 lane (`noteBranchBound`) — in straight-line bodies and in loop
bodies, so the elided form is proven and taken.

The same fact is available inside a loop whose continuing condition
bounds the index (`while i < n && i < 16`). The indexed-store inventory
replays a linear, comparison-only header on its private probe state and
on the iteration state; recognized rotated loops use their matching
entry/tail test. Each changed slot joins the loop-carried frame before
the usual coupling proof. Bounds on replaced entry registers are cleared
when those registers become fresh iteration symbols. Continuing-side
facts do not escape to the state after the loop. Headers with setup,
loads, calls or internal forks keep the existing conservative handling,
as do bodies with calls or inner loops that cannot use the store probe
(`noteLoopBodyBounds`, `TestVerifyLoopConditionFrameStore`).

A conditional's register fact applies only while the register still
holds the compared value. Conditional, floating or unknown flags do not
establish it; a W comparison cannot constrain an X value with unknown
upper bits. Inclusive bounds never wrap at the operand-width boundary,
and a later weaker comparison retains the tighter fact. RV64 keeps the
bound on the original index term when address scaling rewrites its
register (`TestBranchIndexBound*`, `TestRV64BranchIndexBound`).
Calls clear bounds on caller-saved registers, including scalar and
aggregate result registers whose values the summary replaces directly;
callee-saved facts still hold (`TestCallClearsRegisterBounds`).

**A field's address as an aggregate argument (2026-09-16).** A callee
taking an owned array or record by reference may receive the address of
a field inside the caller's own record parameter (`state.cv`, an `[8]u32`,
handed to the compression function) or of a record of another type. The
call summary bound such an argument as the caller's whole record by name,
so the callee's leaves were spelled `state[k]` while the caller's own
reads were `state.cv[k]` — the same words as two symbols — and the
verifier refuted `hash.blake3_chunk_cv` on a state where the machine and
the C oracle print the same eight words. The summary now lists the
parameter type's leaves at their relative offsets and binds each to the
caller's leaf at the argument's offset plus that, of the same width, under
the caller leaf's union guards (`aggregateAtOffset`); a gap or a width
that differs leaves the call trusted.
**The coupling search's work meter (2026-09-16).** The search over
pairings is bounded by the pairings it visits (`couplingSearchBudget`)
and each valuation refutation by the term visits of its pass
(`witnessVisitBudget`), but a body whose obligations are large DAGs — a
callee's reach condition conjoined with the machine's path to the call,
a summarized call — spent hours in a thousand such passes
(`TestE2ENativeLiteralsVerdicts` ran past a ninety-minute suite). One
search now charges every refutation's visits to a shared meter
(`couplingWorkBudget`, sixteen passes' worth); a spent meter ends the
search as an exhausted visit budget does, "the coupling search exceeded
its budget", an evidence verdict rather than a proof that never comes.

**Reaching a rotated loop (2026-09-16).** The coupling compares the two
sides' conditions for reaching each loop before it compares their
iterations. A bottom-tested machine loop is reached only where its
first test passes (`0 < n`), while the Oak loop is reached on every path
and runs no iteration where that test fails, so the direct comparison
(`1` against `0 < n`) closed as unequal and the hoisted, rotated
`zero_page` fell back to witnessed. The two select the same iterations
when one side's reach condition equals the other's conjoined with its
own entry condition (`entryCondition`: the continue test at the header
values): a loop that does not run leaves every variable and memory at
its header, as the unreached loop does. The rule is tried in both
directions after the direct comparison fails, under the same premise.
When the machine enters a header the source skips, the checker also proves
that the machine's first header cannot trap on that path. A zero body count
still permits a header assertion to fail. The phase rule on the remaining
paths composes with this check in
`Oak.TrapDomainAdmission.admit_extra_machine_entry`.

**Loops that never ran keep their variables (2026-09-16).** The scalar
counterpart: the Oak side's summary of a loop leaves each variable at
the loop's symbol (`loop1.i`) whether the loop ran or not, and the
machine that skips the loop under a hoisted guard — `len(a) < 4` peeled
around a vector main loop — carries the header value (`0`) into the next
loop instead. The two are one only under the fact that a loop which
never ran leaves its variables at their header values, which no premise
stated. A loop's body premise now carries it for the earlier siblings
whose symbols the loop's header values or continue condition mention,
and the exit comparison for the top-level loops whose symbols the two
results mention: the loop ran (its guard held at the header and the
machine's path reached it), or each such symbol equals its header value
(`notRunPins`, `asm/loops.go`). Only scalars whose header value is a
constant or a symbol are pinned — a vector kernel's sixteen lane
variables, each pinned to a lane of the loop before, took the UTF-8
validator's exit comparison past the node budget for nothing. The
vectorized map's hoisted form — the form the search prices lowest — is
proven with it where it was witnessed before ("loop 2's continue
conditions were not proven equal").

**Reads as unknowns (2026-11-30).** A page probe — an outer loop over the
probes, a binary search over the page heads `keys[mid * 512]`, then a
binary search inside the page, `subslice(keys, (lo - 1) * 512, 512)` —
was never proven, in its plain lowering or any other: both were
witness-checked ("the coupling search exceeded its budget", "the loop
proof's implication budget ran out in the coupling search"), and the
guard-elided body was selected on evidence until only a proven verdict
selected a body (`opt.Search.RequireProven`), after which the plain
lowering stood with its three element guards
(`TestNativeShapesSearchElidesGuards`). The coupling itself is the plain
one (`a↔r14, b↔r23, found↔r26`); what did not decide was one iteration of
the innermost loop preserving it, the body's `k == target ? a : (k <
target ? m + 1 : a)` against the machine's `k >= target ? a : m + 1`,
with `k` the one read `keys[(lo - 1) * 512 + m]` on both sides. The two
are equal whatever `k` and the target are, but the decider tells reads
apart by their index bits and so builds the index first (`selectBits`),
and this index adds a word shifted by nine to a midpoint: under an
interleaved order the adder carries nine bits of `lo` past every bit of
the other operand, under a blocked one all of them, and every order
exceeded its allowance — a shortcut's 250,000 nodes, then what the proof
had left — on the index alone, before any comparison
(`asm/read_abstraction_test.go` pins the index's cost). Each undecided implication cost the proof a
sixteenth of its nodes and sent the search to the other pairings, which
is where the two budgets went.

The rule (`abstractReads`, `impliesEqualReadsAbstracted`;
`asm/read_abstraction.go`): after the structural rules (arm, one-sided
arm, congruence) and before any diagram, a loop proof's implication is
tried with every element read replaced by an unknown of the read's width
— one unknown for each span, width and index term, the index compared
structurally (`equalTerms`). The implication over the unknowns
generalizes the one over the reads: each valuation of the original's
parameters and memory is the valuation of the abstraction in which each
unknown takes its read's value, so an abstraction that holds for every
valuation holds for those. Two reads at structurally different indices
are two unknowns, which only forgets that they may be one element; two
reads share an unknown only when they are one term. The rule therefore
proves and never refutes: an abstraction that does not hold, or does not
decide, leaves the implication to the diagrams exactly as before (`i = j
→ keys[i] = keys[j]` is not proven by it and is still proven). It is
taken only under a loop proof's budget, and it refuses terms with a
quantifier (a read beneath one may mention the bound parameter and has no
single value), reads wider than a word, and terms that already hold a
parameter spelled like an unknown (`read#k`). `OAK_VERIFY_OFF=reads`
turns the rule off.

The rule spends an allowance of its own and none of the proof's. Each
attempt is bounded like a shortcut (250,000 nodes, undecided results not
cached) and charged to a meter the proof's budget and every shortcut
under it share: two implications' worth, 2,000,000 nodes a loop proof
(`readAbstractionNodeBudget`, `nodeBudget.readAllowance`); a spent meter
ends the attempts. The proof's own nodes and its implication count are
left as they were whatever an attempt comes to, so an implication the
rule does not prove is decided afterwards under exactly the budget it
would have had without the rule, and one it does prove costs the proof
its terms and no diagram: no proof that fit its allowance before is
pushed out of it by the rule's failures, and the diagrams a proof builds
grow by at most the meter, an eighth of its allowance. No other budget
changed, and the search's policy did not: the candidates, their order,
and the rule that only a proven body is selected are as they were.

The rule is tried on small sides only — the two sides together within
400 term nodes, the bound of the premise-free shortcut (`smallSides`).
The bound is measured on the standard library's string functions
(`examples/stdlib_strings.oak`, 43 native bodies). Tried on every
implication with a read, about two hundred attempts were made and half
ran to their bound undecided: charged to the proof as ordinary shortcuts
the build ran one to two percent longer, and charged to the meter, where
a failing proof no longer ends sooner for them, five to seven. In a
sample of those attempts nearly all that proved had sides within the
bound (31 of 33), and nearly all that ran out undecided had sides past a
thousand nodes (38 of 40). Under the bound the same build makes 107 attempts, 58 of which
prove and 8 of which do not decide, and paired builds of two string
programs — the compiler before and after, started together — differ by
−0.6 to +1.9 percent, inside what the machine's load moves them; their
verdicts are the same body for body.

`page_probe` is proven with it in its lowest-priced form — strength
reduction, guard elision, hoisting, rotation, fusion, scheduling — on the
first candidate verified, "3 nested data-dependent loops coupled
inductively", under the reach abstraction's sixteenth of the allowance
and with three uses of the rule; the loop proof takes 0.1 to 0.3 seconds
where each failed attempt took 0.8 to 3, and the search verifies one
candidate where it verified three. The verdict is pinned
(`TestNativeShapesSearchVerdictsProven`, which also proves the selected
body five times over), and the bodies obtained from it by taking any one
conditional branch the other way are each refused a proof
(`TestNativeShapesSearchWrongBranchIsNotProven`), as a step whose machine
arm is taken under any other condition is
(`TestReadAbstractionDoesNotProveAWrongStep`).

A limit that stands: the variable orders of one decision race, and the
decision is charged the largest diagram among them when the first
answers, so what a decision costs is not one number from run to run (one
of this proof's three attempts was charged 120,000 nodes in one run and
its whole bound in another). No budget is a clock, and whether an
attempt proves does not depend on the race — an order's diagram is the
same every time, and the attempt proves when one of them fits its bound.
This proof is inside its budgets whatever the races do: its three
attempts cost the meter at most three bounds, 750,000 of 2,000,000, and
the proof's own allowance, a million nodes under the reach abstraction,
was spent to under a thousand when traced, with the full attempt's
sixteen million behind it. A proof at the edge of its allowance may
still be found in one run and not in another, as `utf16_to_utf8` is.
### 9.aj The divided bound (2026-09-16)

The class §9.ai measured as the largest remaining refusal, closed. Three
stdlib bodies — `grapheme_class`, `normalize_props`,
`normalize_compose_pair` — binary search a table of three-word entries,
and every read of an entry was refused for want of a constant index
guard. The typechecker discharges those indices by
`Oak.Extents.div_bound_scaled` and `scaled_under_bound`. The checker had
no fact for a length divided by anything but a power of two, and none at
all for an index multiplied back by one.

Three rules close it, each a generalization of one already there.

- **The divisor replaces the shift.** An upper fact was `reg <= ref >>
  shift`; it is now `reg <= ref / div` with `div >= 1`, and a chain
  multiplies the divisors where it summed the shifts
  (`Oak.Assembler.upper_chain_div`). `lsr wP, wL, #s` records the divisor
  `2^s` as before; `udiv wP, wL, wK` with `wK` holding a constant records
  that constant (`divided_upper`); and `mul wD, wI, wK` under `wI < wB`
  with `wB <= wL / d` and `k <= d` proves the slack fact `wD + k <= len`
  (`scaled_index_slack`), which `add wJ, wD, #j` carries down to the
  element `wD + j` for `j < k` (`scaled_index_element`). The `lsl` rule
  of §7 is this one with `k` and `d` powers of two. Capping the divisor
  weakens the fact rather than breaking it, so the cap costs reach only.
- **A constant table has no length register.** These tables are globals:
  the generator spells the entry count as a literal, so both operands of
  the division are constants and the quotient is one too. The checker
  folds it, and a compare against a register holding a constant already
  guards as the immediate would.
- **A constant bound scales and offsets.** `wI < U` scaled by a constant
  `k` leaves `wI · k < (U - 1) · k + 1` (`Oak.Extents.scaled_under_bound`),
  and an offset raises the bound: `wI < B` leaves `wI + j < B + j`. Both
  cap below 2^31, so neither 32-bit result wraps.

**A precedence bug found on the way, and the reason this section is worth
reading twice.** The typechecker's own proof for an indexed operand
(`checkedIndexBound`) was consulted only when the checker held no fact of
its own. That was invisible while the checker had few facts to offer. Give
a scaled table index a bound of its own and the proof stops being read,
the weaker local bound is what the access is judged against, and three
binary searches keep a guard they had been eliding. The fix is that the
proof is consulted exactly when the checker's own fact does not admit the
access, so a fact derived from the machine code can never displace a
stronger one proved upstream (`provenIndexBound`). Being present is not
enough to be preferred — the first attempt at this fix kept the local
fact whenever it was a slack fact, and that was still wrong, because the
rule above produces exactly such a fact where the array paths cannot use
one at all.

Measured on the stdlib-bearing program against the commit this branch
merged (`9893f1d5`), with the verdict cache off. Counted over the emitted
bodies, not over the whole dump, which also holds the refused candidate
forms:

| | base | rule alone | rule and fix |
|---|---|---|---|
| trap branches emitted | 780 | 781 | **777** |
| instructions emitted | 33366 | 33371 | **33358** |
| element guards elided | 157 | 156 | **160** |
| refused candidate forms | 300 | 298 | **292** |
| units proven equal | 337 | 338 | **338** |

The middle column is why the fix belongs in the same change: the rule on
its own made the program slightly worse. With both, no body anywhere
gains a trap branch, two lose them — `normalize_find` from two to none
and `unicode_lookup` from five to four — and all 314 units keep their
verdicts.

Where the gain actually falls is worth stating plainly. The three bodies
this rule was written for elide the same guards they did before: their
indices were already admitted through the typechecker's proof, and what
this rule adds there is a second, independent route to the same
admission. The new elisions are in `normalize_find` and `unicode_lookup`,
and the eight candidate forms no longer refused are forms the search no
longer has to work around. The RV64 lane is unchanged on every count, as
its checker shares none of this machinery.

What stays refused is the read inside the search loop. There the bound
register is rewritten on the back edge by a conditional select, so no
constant bound survives the loop header, and the midpoint's fact names a
register the meet can say nothing about. Admitting it needs a bound that
survives a select — the transitive reading of `wI < wB` under `wB < K` as
`wI < K - 1` — which is the next increment rather than this one.

### 9.ak A ceiling that survives a loop (2026-09-17)

What §9.aj left refused: the table read *inside* the binary search, where
§9.aj closed only the reads after it. The loop rewrites its bound register
on the back edge (`csel wHi, wMid, wHi, hs`), so at the loop header the
register holds no constant of its own, and the meet keeps only a fact both
predecessors state. Nothing did.

Four additions carry the ceiling across it, each a generalization of a
rule already there, and each only ever adding a fact.

- **The midpoint through a division.** `sub wT, wHi, wLo` under `wLo < wHi`
  then `lsr wT, wT, #k` already marked the difference halved, which is
  what makes `add wMid, wLo, wT` prove `wMid < wHi`. The generator spells
  `(hi - lo) / 2` as `udiv` against a register holding two, so the same
  reading now applies to a `udiv` by any constant `d >= 2`
  (`Oak.Assembler.midpoint_below_div`). This is why the searches'
  midpoints carried no fact at all: not a missing bound, a missing
  spelling.
- **A transitive ceiling** (`checker.constBound`). A register is below `K`
  when its fact says so, when it holds the constant `K - 1`, or — the new
  step — when it is guarded below another register that is itself below
  `K`, which leaves it below `K - 1`
  (`Oak.Assembler.transitive_const_bound`). The walk is depth-bounded and
  the chains are acyclic, since a fact on a register is recorded only
  after the write that dropped every fact naming it.
- **A select of two ceilings.** `csel wD, wA, wB, cond` leaves the result
  below the larger of the arms' ceilings
  (`Oak.Assembler.select_const_bound`). This is what survives the back
  edge.
- **A copy of a constant register** carries the bound as the immediate
  form does. `hi = entries` is spelled `mov wHi, wE`, and without the
  bound on that edge the meet has nothing to intersect with what the back
  edge states.

`Oak.Assembler.search_midpoint_in_table` states the chain end to end: for
`lo < hi <= entries` with `entries · k <= len`, `d >= 2` and `j < k`, the
scaled midpoint `(lo + (hi - lo) / d) · k + j` is inside the table.

Measured on the stdlib-bearing program against the commit this branch
started from (`3b5b2577`), with the verdict cache off, counted over the
emitted bodies:

| | base | after |
|---|---|---|
| trap branches emitted | 772 | 772 |
| instructions emitted | 33338 | 33338 |
| element guards elided | 175 | 175 |
| refused candidate forms | 281 | **278** |

**The emitted code does not change.** Not one body differs, and the
reason is §9.aj's companion fix: with the typechecker's proof consulted
whenever the checker's own fact does not admit an access, these reads were
already being admitted through the proof. What this section adds is a
second, independent route to the same admission — one the checker walks
from the machine code alone, with no reliance on the lowering having
emitted a proof reference for the operand — and three candidate forms the
search no longer has to work around.

That is worth stating plainly rather than dressing up. The rules are
sound, laws and all, and they close the shape §9.aj named as remaining;
they buy no instruction today. The independence is the argument for
keeping them: a proof reference is metadata the lowering must choose to
attach, and a checker that can only decide an access when that metadata is
present is a checker that stops deciding the moment a new lowering path
forgets it.


What the tests pin, beside the three accepted reads: a fourth word runs
past the entry the divisor leaves; a midpoint divided by one is not below
the bound, since `lo + (hi - lo)` is `hi` itself; and a bound register the
back edge leaves unbounded carries no ceiling at all
(`TestCheckerSearchLoopCeiling`).

### 9.al A slack fact outlives its length register (2026-09-17)

The largest elision-relevant refusal left after §9.ak, found by
histogramming the refused candidate forms rather than by guessing: fifteen
span reads across the UTF-8, JSON and URL decoders, refused for want of a
dominating index guard. The cause is not a missing law. It is that the
fact was keyed to a register the allocator was entitled to reuse.

`json_hex4` is the clearest case. Its Oak body guards `len(src) >= 4 &&
at <= len(src) - 4` and then reads `src[at]` through `src[at + 3]`, all
four proven. That lowers to `cmp w20, #4; b.lo exit; sub w10, w20, #4;
cmp w21, w10; b.hi exit`, which the checker reads as the slack fact `w21 +
4 <= len` with the length in w20 and the span's minimum at four. The
program has no further use for the length, so the allocator reuses w20,
and a later call clobbers the caller-saved copy in w1. Every register
holding the length is then gone, `forgetRegisterFacts` drops the index
fact that named one, `dropLen` lapsed the minimum with the last of them,
and the three reads after the first were refused. Deleting that one
register reuse from the body admits all four, which is how the cause was
pinned.

The length is not a register. It is a property of the span, which its
base register still identifies, and `Oak.SpanAlias.SpanMeans` already
states it that way: the proven minimum is a conjunct about the world, with
no register in it. So:

- An index fact whose bound register is written is re-keyed to the span
  rather than dropped, when no other register holds the length and exactly
  one span measured by that register remains (`lenOfSpan`, `spanBase`).
  Exactly one, because a register measuring two spans names no single
  length.
- The same re-keying happens at a call, where a caller-saved length
  register dies and the span's callee-saved base survives.
- `dropLen` keeps the proven minimum when the last length register goes.
  The Lean model made this obviously sound and the proof went through
  unchanged: `SpanMeans` never mentions a register in that conjunct.
- A re-keyed fact dies with the base register that named its span, so a
  span later bound at the same register cannot inherit it.
- At the access the fact bounds the length only when its span is the one
  being addressed, and the slack guard's side condition is restated
  explicitly for it: the subtraction that made the slack register wrapped
  unless the span's proven minimum covers the run
  (`Oak.Assembler.slack_survives_len`). That condition is the whole
  soundness of the re-keying and the reject cases exist to hold it.

Measured on the stdlib-bearing program against the commit this branch
started from (`af3167e8`), with the verdict cache off, counted over the
emitted bodies:

| | base | after |
|---|---|---|
| trap branches emitted | 772 | **768** |
| instructions emitted | 33338 | **33328** |
| element guards elided | 175 | **179** |
| refused candidate forms | 280 | **271** |

No body anywhere gains a trap branch and all 313 units keep their
verdicts. `json_hex4` goes from three trap branches to none, eliding four
guards where it elided one; `percent_encode` from five to four. This is
the largest movement in emitted code of the four increments from §9.ai to
here, and it came from reading the histogram instead of guessing which
law was missing.

The reject cases are the point (`TestCheckerSlackOutlivesLengthRegister`):
without the proven minimum the subtraction may have wrapped, so the read
is refused; an element past the run the slack leaves is refused; and the
fact dies with the base register that named the span.

### 9.am Promotion declares the registers it takes (2026-09-17)

Not a checker gap. The checker was right every time, and the histogram of
refused candidate forms had been saying so for a while: of 269 refusals,
130 were `write to undeclared register`, every one of them in a form
containing the register-reallocation transform, and the registers were
callee-saved — x22 through x28, and w19, w20.

The chain, read off the emitted body of `percent_encoded_size`. Its
prologue saves seven callee-saved registers, x19 through x25, and its
epilogue restores them. Its declaration names six, x19 through x24: the
save of the seventh is emitted for a register the lowering reserved but
whose declaration never followed. That alone costs nothing, since nothing
writes x25. Then slot promotion looks for a register to hold a frame
slot's value across a call and takes a callee-saved one only when the
body already writes it, reading "writes it" as "the prologue saves it"
(`slotRegister`). The epilogue's `ldr x25, [sp, #64]` **is** a write of
x25, so x25 passes that test. Promotion takes it, moves the slot into it,
and does not declare it, because the declaration step exempted
callee-saved registers on the assumption that any it could take had come
from the lowering already declared. The checker then refuses the whole
form, the search falls back, and the body keeps its frame traffic.

So promotion now declares the callee-saved registers it takes, on the
AArch64 lane. It takes such a register only when the prologue saves it,
so the declaration is the truth about the body and the checker's other
rule — save before writing — is met. The RV64 checker takes the opposite
convention and refuses a callee-saved clobber outright, so that lane
keeps the exemption (`machine/machine_test.go` pins it).

Measured on the stdlib-bearing program against the commit this branch
started from (`33e4adb5`), with the verdict cache off, counted over the
emitted bodies:

| | base | after |
|---|---|---|
| instructions emitted | 32883 | **32617** |
| refused candidate forms | 269 | **144** |
| undeclared-write refusals | 130 | **0** |
| trap branches emitted | 770 | 770 |

Thirty-seven bodies are shorter and one is a single instruction longer
(`url_empty`, 81 to 82), for 266 instructions net. The largest are
`url_with_authority` 256 to 212, `url_failure` 82 to 55,
`latin1_to_utf8` 98 to 83. No body gains a trap branch and all 322 units
keep their verdicts. This is the largest single change in emitted code of
this series, and it is not new optimization: it is optimization the
compiler was already doing and then throwing away, because a declaration
did not match the frame it described.

The general lesson, worth more than the instructions: a refusal class
this large sat unexamined because it reads as "bodies outside the
checker's subset", the same phrase §9.ai used to dismiss 250 of them. It
was not that. It was one missing declaration, and the way to find it was
to group the refusals by the transform that produced them, which pointed
at reallocation immediately.

**And the same grouping, run again afterwards, says the other two classes
are the same shape.** Of the 144 refusals that remain, 73 are a memory
operand through a base the checker cannot place and 49 are a read before
any write, and in both classes every form that refuses contains
`reallocate`: 15 plain `reallocate` and 12 `elide-guards+reallocate` lead
the first, 11 and 6 the second. The bodies are the string and URL
walkers — `utf8_decode`, `utf8_step`, `path_next_component` for the
first; `json_scan_integer`, `url_parse`, `url_remove_dots_into` for the
second.

That is worth stating as a finding rather than a fix, because the two
readings have opposite consequences and this section does not settle
which holds. Either reallocation renames a web in a way that leaves the
body's `bind` declarations behind, so the checker loses the span a base
register carried and sees a register read before it is written — in which
case these bodies are **wrong**, not merely unverifiable, and the checker
is stopping a miscompile — or the renaming is sound and the checker
cannot follow it, in which case the facts need to follow the rename. The
first would be a bug of the same family as this section's, the second a
gap of the §9.al family. Deciding it needs the reallocated body of one
case read against its original, which is the next piece of work, and it
should be done before either class is called out of subset.

One hypothesis is already ruled out, which narrows that work. The obvious
candidate was that reallocation renames the web holding a parameter and
leaves the body's `bind` behind, so the entry register is never written.
It does not: `Web.pin` pins any web with a def whose instruction is nil —
"holds a value at entry" — and pins a call's arguments, results and
clobbers besides, so the registers the ABI delivers keep their colours
(`machine/webs.go`). Whatever loses the written set, it is not the entry
binding.

The case to start from, read off the dump of `buffer_read_into`: the
refusal is a `cmp w10, #1` at a label whose only visible predecessor is a
branch two instructions after `ldr w10, [sp, #104]` writes it. Either
that label has a second predecessor arriving without the write, in which
case the checker is right and the renaming has moved a read above its
def, or the written set is lost at that label for another reason.
Reading the label's arrivals in the reallocated body against the original
settles it in one pass.

### 9.an The initialized registers are a label fact (2026-10-05)

§9.am left a question: both remaining refusal classes were dominated by
forms containing the register-reallocation transform, and either those
bodies were wrong — reading registers never written, with the checker
stopping a miscompile — or the checker could not follow the renaming.
The answer is the second, and the way to it was to stop reasoning about
the transform and measure the body.

Take the refused body of `buffer_read_into` from the dump, build its
control-flow graph, and ask whether the register the checker objects to
is written on every path into the label where the read sits. It is. The
label has exactly one predecessor and that predecessor writes the
register two instructions earlier. The body is correct; the refusal is
not.

The cause is that `c.written` — and `writtenV`, `writtenP` — were not in
`guardState`. Every other fact the checker carries is snapshotted at a
label and met across that label's predecessors; the initialized set was
updated linearly as `walk` visited items in **textual** order. In this
body a call sits textually between the branch to the label and the label
itself, on a path that does not reach it. `clobberCallerSaved` deletes
the caller-saved registers from the set, and the walk then falls into the
label with it already cleared.

So the three sets join the label state, snapshotted with the rest and met
by intersection: a register counts as initialized after a label only when
every path into it initialized the register.

**This was a soundness hole, not only a precision one, and that is the
part worth reading twice.** Textual order fails in both directions. A
write on a path that does not reach a label was also credited to it:
`TestCheckerWrittenSetMeetsAtLabels` includes a body whose second arrival
at a label comes from before the write, and the checker admitted it
before this change — a read of a register uninitialized on that path,
passed as verified. The intersection closes that at the same time as it
stops the spurious refusals, which is what a meet should have been doing
from the start.

Measured on the stdlib-bearing program against the commit this branch
started from (`68b3b6d9`), with the verdict cache off, counted over the
emitted bodies:

| | base | after |
|---|---|---|
| instructions emitted | 32289 | **32219** |
| refused candidate forms | 146 | **107** |
| uninitialized-read refusals | 52 | **12** |
| trap branches emitted | 717 | **716** |

Four bodies are shorter and one is three instructions longer
(`normalize_push`), for 70 net. `buffer_read_into`, the case this section
was read from, goes from 72 instructions to 50. No body gains a trap
branch, none stops being lowered natively, and all 335 units keep their
verdicts. The twelve uninitialized-read refusals that remain are a
smaller question for another day; the base-not-placed class, 73 of them,
is untouched by this and is now the largest left.

The repository's own test suite supplied the first casualty, and it is
the best evidence for the change. `TestCheckIndexUnderEqualLength` builds
a body that compares two spans' lengths, branches to the exit when they
differ, then zeroes a counter and loops; the exit returns the counter.
The inequality branch reaches that return before the counter is ever
written, so that path returned an uninitialized register, and the
checker admitted it because the write appears earlier in the text than
the label. The fixture now zeroes the counter before the comparison,
which is what it meant to do, and still tests the length-equality fact it
was written for.

The method is the same one §9.am recorded and is now two for two: group
the refusals by the transform that produced them to find where to look,
then compute the property over the body's own graph rather than arguing
about the transform. Both times the transform was innocent and the thing
it exposed was a declaration or a fact that did not travel.

### 9.aq A label is seeded from its predecessors (2026-10-06)

The last two refusal classes, and the end of the series §9.ai opened.
§9.am found a missing declaration and §9.an found a fact that was not
carried at labels; this is the same shape once more, in the seeding of
the dataflow itself.

The fixpoint runs passes until the state assumed at each label equals
the arrivals. On the first pass there is no assumption to apply, and
`enterLabel` kept whatever state the textual walk was holding. The
comment called that the optimistic carry-over. It is pessimistic whenever
the instructions sitting textually before a label belong to a path that
does not reach it: the label begins with facts already killed. A loop
then makes the loss permanent, because the back edge records an arrival
carrying it and the meet only ever shrinks. Without a loop the next
forward pass repairs it, which is exactly why only looping bodies were
affected and why the class read as a property of the reallocation
transform, which produces loops with rearranged blocks.

The reproduction is 23 lines: a span base in a register, a conditional
branch to a label, the not-taken path overwriting that base and jumping
away, and the taken path running a loop that indexes through it. The
loop's access is refused although nothing on any reaching path touches
the base. Three checks separate this from every other explanation —
removing the overwrite admits it, the same shape without a loop is
admitted, and raising `maxGuardPasses` from 16 to 64 changes nothing, so
it is not non-convergence.

The first pass now applies the meet of the predecessors already recorded,
which `enterLabel` has just gathered through `arrive`, and falls back to
the carry-over only for a label no arrival has reached yet. Later passes
are untouched.

Measured on the stdlib-bearing program against the commit this branch
merged (`0c544b24`), with the verdict cache off, counted over the emitted
bodies:

| | base | after |
|---|---|---|
| instructions emitted | 32108 | **31982** |
| refused candidate forms | 106 | **18** |
| base-not-placed refusals | 73 | **0** |
| uninitialized-read refusals | 12 | **0** |
| trap branches emitted | 716 | 716 |

Both classes go to nothing. Fifteen bodies are shorter by 207
instructions and three are longer by 81, for 126 net; the largest are
`utf8_decode` 459 to 406, `utf8_step` 317 to 282, `utf8_decode_previous`
158 to 124. No body gains a trap branch, none stops being lowered
natively, and all 338 units keep their verdicts. The three that grow —
`id_pool_allocate`, `path_match_chunk`, `url_parse_authority` — are
bodies whose candidates are now admitted at all, so the search selects
among forms it previously had to reject; they trade instructions for the
frame traffic and guards those forms remove.

What the series leaves behind, over §9.ai to here: 18 refused candidate
forms where there were 280, and every one of the three large classes
turned out to be one defect rather than a missing capability — a
declaration that did not match the frame it described, a fact that was
not carried at labels, and a dataflow seeded from walk order. None was
found by reasoning about the transforms the refusals pointed at. Each
was found by grouping the refusals by their cause and then computing the
property over the body's own control-flow graph.

### RV64 local branch encoding closure (2026-10-06)

`Oak.RiscVBranchEncoding` proves the next local encoding slice for all six
32-bit B forms (`beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu`) and `jal`:

- Decoding the permuted immediate recovers every signed halfword displacement.
- B encoding preserves both source registers and its fixed opcode bits; J
  encoding preserves its destination register and fixed opcode bits.
- Accepted local offsets have exactly the even signed byte range: B admits
  `[-4096, 4094]`, J admits `[-1048576, 1048574]`. Decoding an accepted word
  and adding its displacement to the place reaches the mathematical target.
- Little-endian serialization and reconstruction preserve every 32-bit word.

The B encoding definitions reuse the thirty-row table already pinned to
`riscv-opcodes` and bridged to Sail. The J row is separately pinned to the
production table. Its new packing/decoding proof is internal; this increment
does not add an external Sail JAL execution theorem. The immediate layout is
specified by the [RISC-V unprivileged ISA, control-transfer instructions](https://docs.riscv.org/reference/isa/unpriv/rv32.html).

`asm/rv64_branch_encoding_lean_test.go` decodes actual production words across
every B offset for every register number and branch condition, and every J
offset. The bounded Lean correspondence corpus covers all seven mnemonics,
register boundaries, forward/backward/zero offsets, both signed endpoints,
refusals just beyond them, odd offsets, near-int64 endpoints, and subtraction
overflow. It also checks actual function-writer bytes against `wordBytes`.
The formal workflow sets `OAK_REQUIRE_RV64_LEAN=1`, making absence of the
kernel oracle a failure. The old placement test now calls the actual encoder
instead of checking only a second table-placement computation.

Both base and compressed encoders use checked int64 subtraction before
range admission. This prevents an out-of-range mathematical displacement
from wrapping to a small encodable one. Compressed encodings get regression
coverage for this refusal, but their bit-permutation proofs remain open.

These are universal proofs of the Lean encoding model plus bounded/exhaustive
input-domain tests of production Go. They are not a universal Go refinement
proof. Offset admission does not establish instruction-address alignment or
executable mappings: individual addresses, branch conditions, JAL's link
register effect, source CFG/layout correspondence, compression/layout,
relocations, ELF loading, and end-to-end executable correctness remain
separate obligations. In particular, two odd model addresses with an even
difference satisfy the offset predicate; no executability claim follows.

The new bitvector theorems use Lean 4.33.1's standard `bv_decide` path.
Its native certificate evaluation remains in the trusted base: `#print axioms`
reports the generated `_native.bv_decide` dependencies, alongside the usual
Lean logical axioms. Eliminating native evaluation from the proof trust
boundary remains a separate closure obligation; these proofs do not claim it.
### 9.ar A saved register may be used (RV64, 2026-10-06)

With the AArch64 classes closed by §9.aq, the two lanes compare directly
for the first time: arm64 refuses 18 candidate forms and elides 240
guards over 72 bodies; RV64 refuses 219 and elides 20 over 15. The lanes
share no fact machinery — `asm/rv64_check.go` is its own checker — so the
gap is where the work is, and its largest class is not a missing fact at
all.

123 of those refusals read `sN is restored from entry-relative -X, but
was saved at -Y`. In `binary_result_ok` the prologue saves `s1` with `sd
s1, 0(sp)` and the epilogue restores it with `ld s1, 0(sp)`; the two
agree exactly. What the checker objected to is `lw s1, 92(sp)` in the
middle of the body — four bytes, another slot — which is the register
allocator using `s1` to hold a working value.

The rule accepted only an exact restore, eight bytes from the register's
own slot, and called every other frame load into a saved callee-saved
register a mis-matched restore. That is narrower than the ABI contract.
A callee-saved register may be used freely once it has been saved; what
must hold is that it is saved before its first write and restored before
return. So any other frame load now falls through to the ordinary write
handling, in the integer and the float path alike.

Nothing is loosened by this. The write handling already refuses a write
to a callee-saved register that was never saved, and `ret` already
refuses a register written and not restored from its own slot. That is
where the contract lives, and it is checked rather than assumed here:
deleting the restore from the body above produces exactly `ret with s1
written but not restored from its frame slot`. A load from another slot
is indistinguishable from a legitimate use, so the checker should not
guess at the body's intent — it should hold the body to the property
that matters, at the point where the property must hold.

Measured on the stdlib-bearing program, verdict cache off, counted over
the emitted bodies:

| | base | after |
|---|---|---|
| instructions emitted (RV64) | 33248 | **32305** |
| refused candidate forms (RV64) | 219 | **104** |
| instructions emitted (arm64) | 32108 | 32108 |

42 RV64 bodies are shorter and none is longer, 943 instructions in all —
`path_match_chunk` 423 to 336, `grapheme_next` 201 to 134,
`path_match_code` 307 to 241. No verdict moves, all 268 units keep
theirs, and the AArch64 lane is untouched, as it must be.

`TestRV64CalleeSavedMayBeUsedOnceSaved` carries the three refusals that
still have to hold: a saved register used and never restored, a register
restored and then written again, and a write before the save.
`TestRV64CheckerRejects` had a case pinning the old message for a body
that loads from the wrong slot and never restores; that body is still
refused, at the `ret` rather than at the load, which is the more accurate
diagnosis, and the case now says so.

What remains on the lane says where to go next: of the 104 refusals left,
72 are a memory operand whose base the checker cannot place and 32 a read
it believes uninitialized. Those are §9.an and §9.aq exactly — the
initialized set carried at labels, and labels seeded from predecessors
rather than from walk order — now owed to the second checker.

### 9.as Instruction realizations (2026-11-29)

**The rule (`compiler/native_realize.go`, `nativegen/realize.go`,
`nativegen/inline.go`; AArch64 lane).** A straight-line function over
fixed-width unsigned integers may compute what one instruction computes —
the SWAR population count is `CNT`, the swap network `RBIT`, the masked
shift pair `RORV`, the product by 32-bit halves `UMULH`. The portable body
is the function's definition (`75-standard-library.md` §11, §18), so the
lane may emit the instruction only under a machine-checked equality with
it. The equality is established here by the verifier, per function, and
never by a rule about the body's shape.

*The search.* A candidate is a function of one or two fixed-width unsigned
parameters whose body is pure and straight-line: no loop, no element
access, no match, no effect row, calls only to functions of the same kind
(`RealizationCandidate`; the gate bounds the search's cost and is not what
makes a result sound). From the signature alone the lane lists the
instruction expressions such a function could be, as Oak source over the
`arm64` instruction functions (`RealizationTemplates`, `92-ffi.md` §3.2):

| Signature | Expressions tried |
| --- | --- |
| `(x: uN) -> uM` | `cnt`, `clz`, `clz(rbit)`, `rbit`, `rev` of the operand at 32 or 64 bits; for a narrow `N`, the count less the widening's zeros, the reversal shifted back down, and the trailing count under a sentinel bit at bit `N` |
| `(x: u32/u64, n: u32/u64)` to `x`'s type | `rorv(x, n)`, `rorv(x, 0 - n)`, and for two `u64` the two orders of `umulh` |
| `(x: u8/u16, n: u32)` to `x`'s type | `rorv32` of `x` repeated across the word, by `n` and by `0 - n`, truncated |
| `(a: u64, b: u64)` to a record of two `u64` | `umulh` and `a * b` in either field order, `umulh` in either operand order |

For each expression `R` in turn the lane lowers `R` under the function's
signature to a body `A` and asks the verifier two questions:

```
A = the Oak body as written      (every operand; traps included)
A = R                            (the same comparison, R as the body)
```

Both proven give `R` equal to the Oak body, through `A`. The first proven
expression is the function's *realization*; a function with none is
untouched. Callees are searched before callers, and a callee already
realized is taken at its realization while its caller is judged.

*What a realization changes.* (1) The function's own native body is
lowered from `R`, through the candidate search like any body, and held to
the Oak body **as written**: its verdict is the ordinary one, "proven equal
to its Oak body", and a lowering of `R` that went through a body rewrite
(whose result would become the verifier's reference, §9.ag) is not judged
at all. (2) In every other function of the pass, the callee map the
lowering and the verifier share holds `R` as the function's body. The
verifier takes a call at its callee's body on both sides (§8, call
summaries), so a caller is compared against `R` where it calls the
function; substituting `R` for the body there is an instance of the
equality just proven. (3) A scalar function whose body is one expression
over its parameters, literals, operators, conversions, the scalar `arm64`
instruction functions, and calls to other such functions is expanded at
its calls on the native lane (`instructionHelper`), as an aggregate helper
is (§9 "Aggregate helpers"): the instruction stands where the `bl` was,
and a wrapper such as `bit_len_u32(x) = 32 - leading_zeros_u32(x)` becomes
`movz`, `clz`, `sub` in its caller. The source-level inliner leaves a
`pub` helper alone, so without (3) every use paid a call for one
instruction.

*The invariant.* A function f stands as R in the pass only when two
verdicts exist about one lowered body A, both of kind proven — never
witness-checked, however many inputs agree
(`TestNativeWitnessedEqualityDoesNotRealize`) — and both for every operand,
traps included: A against f's body as written, and A against R. Each is
decided in this compilation or read from the verdict cache. The cache key
of a verdict is a hash of the compiler executable's SHA-256, the cache
namespace, the lane, the lowered assembly as the checker sees it, the full
text of the function it was judged against (so f's body for the first
question and R for the second), the program's declarations, the globals
and composites the body uses, the decider's budget setting, and the text
of every function that body can reach, each as it stands in the pass: a
realized callee is spelled there as its realization, so a verdict reached
with a realization in force is not read where the realization is absent
or another. The verdict of a realized function's own body is keyed on its
body as written and on its realization both. Target features reach the
key only through the lane and the assembly. A change to f's body is
therefore a different key for the first question, and nothing in the cache
answers it (`TestNativeRealizationCacheFollowsTheBody`). The substitution
itself is about 250 lines of compiler code (`compiler/native_realize.go`)
that no proof covers: it is trusted to ask these two questions and to
substitute only on these two answers.

*Where the search runs.* The bodies of a program are lowered and verified
on several workers (`lowerNativeBodies`: preparation in declaration
order, a parallel phase, a merge in declaration order). The realization
search runs before any body is prepared, on one goroutine and to
completion; the workers read its result and add nothing to it. A verdict
names the spelling rules of its own run whatever runs beside it
(`asm/rules.go`: the record is kept per verifying goroutine, on which
every rule fires; `TestVerdictRulesAreItsOwnUnderConcurrency`,
`TestRulesFireOnTheVerifyingGoroutine`).

*What is trusted.* The verifier, as for every native body: its term
semantics of `clz`, `rbit`, `rev`, `cnt`, `ror`, and `umulh`
(`Oak.AssemblerSemantics`, `Oak.Intrinsics`, the QEMU and Sail
differentials), its decisions, and the spelling rules a verdict names
(§8 "Spelling rules"): a realization proved under a rule passes the rule
on to every body compared against it. Beyond that, the orchestration
above. Nothing else: no table says which body
is which instruction, the realization of a function is recomputed (or read
from the verdict cache under the cache's key: the lowered assembly, the
body judged against, the reachable callees, the compiler) in every
compilation, and a body one constant away from an idiom is refuted by the
first question — on a witness input, before any diagram is built
(`TestNativeShapesIdiomsAndNearMisses`: a wrong mask in the population
count, the byte swap, the bit reversal, the rotation, and the by-parts
product each lower as written). The search compares values, so a different
spelling of an idiom — operands commuted, masks on the other side, locals
renamed — is realized like the standard library's.

**The by-parts product (`asm/high_product.go`).** The counts, reversals,
and rotations are decided at the bit level. A 64-bit multiplier is not:
the diagrams leave `umulh` to the witnesses, so `umulh x9, x0, x1` and a
body that computes the high word over 32-bit halves were two terms no
decision related, and such a body lowered *as written* with its operands
in another order was already only witness-checked. The comparison's
canonical form (`canonical`, §8) now spells the by-parts sum

```
middle = aH·bL + ((aL·bL) >> 32)
cross  = (middle & 0xFFFFFFFF) + aL·bH
high   = aH·bH + (middle >> 32) + (cross >> 32)
```

as `a umulh b`, for arbitrary 64-bit terms `a` and `b`, under the
commutations of its sums, products, and masks and either grouping of the
three addends, exact in the constants and in which half meets which. This
is a rule in the verifier and so part of its trust base, on the footing of
the other canonical spellings (`asm/canonical_bitwise.go`): the algebra is
proved in Lean — `Oak.Stdlib.Bits.mul_wide_u64_high_is_umulh` and
`by_parts_high_is_umulh`, over the naturals, Lean's standard axioms only —
and the Go implementation is tested against `math/bits.Mul64` on every
commutation (`TestHighProductFoldsToUmulh`) and against five near misses
(`TestHighProductNearMissesStay`); it is not proved to refine the theorem.
With it, `mul_wide_u64` lowered as `umulh`, `mul` is "the same term on both
sides" as its Oak body.

**The lane-summed count (`asm/verify_vector.go`).** A population count is
`fmov`, `cnt`, `addv`, `umov`, which the executor read lane by lane as a
sum of eight byte counts: the value of the word's `cnt` term, and another
term. The executor now records that a vector value is a word `fmov` moved
in, then that its byte lanes are that word's byte counts, then that its
low lane is their sum, and spells the last move as the word's `cnt`; each
fact is set by the one instruction that establishes it and belongs to that
value alone. The equality with the lane-by-lane term is decided at the bit
level at 32 and 64 bits (`TestPopcountOfWordIsTheLaneSum`), and a count of
the wrong word or a move of another lane is still a mismatch.

**A realization never costs a caller its proof.** A caller holding a
callee's instruction is compared with its Oak body term for term, and term
equality is finer than value equality: a narrow operand's masks, for one,
are spelled differently by the machine's `and` on a W register and by the
Oak side's truncation. Where nothing else stands in the way the diagrams
settle that; beside arithmetic they cannot decide (a product of two
unknown words) they do not, and the caller would fall from proven to
witness-checked. So a body the verifier does not prove with realizations
in place is lowered again as it would be without any — its callees at
their bodies as written, and a call to an instruction helper left a call,
summarized at the written body on both sides as any call is — and that
form is the one kept, whatever its verdict
(`nativegen.KeepInstructionCalls`; the report says "keeps its calls").
This is the lane's rule that only a proven verdict ships a body other
than the plain lowering of what was written (`opt.Search.RequireProven`,
`90-backend.md` §16 rule 3) applied to realizations: a realization's
instructions stand in a body only under a proof of that body. It holds
for the realized function too: were the lowering of its realization not
proven against its body as written, the function would be lowered as
written (the report says "is lowered as written"); its callers' verdicts
stand either way, resting on the two proofs of the search and not on how
the function itself is emitted. The second lowering runs inside the body's
own job in the parallel phase: it reads that job's first verdict and
inputs fixed before the phase, so its result does not depend on the
schedule. Of 32 callers written to try this, one realized
operation each beside a 64-bit product, 15 hold the instruction and are
proven, nine keep the call and are proven, one (the product read through
`.high`, which the lane never expanded) calls as it did, proven, and seven
— the narrow-result operations — are witness-checked as they were before
any realization
(`TestNativeRealizationKeepsCallersProven` pins one of each of the first
two kinds).

**Also.** `arm64.rorv32`, `arm64.rorv64`, and `arm64.umulh` are new
instruction functions (`92-ffi.md` §3.2); `arm64.cnt32`/`cnt64`, which the
lane left to the C backend, lower to `fmov`, `cnt`, `addv`, `umov`; a
subtraction from zero lowers to `neg`.

**Compiler-known portable operations.** Should the library come to call
compiler-known portable operations (a `count_ones` builtin, say) where it
now spells the shift-and-mask sequence, the lane needs nothing new of this
mechanism. Such an operation would arrive as one row per name and width:
its signature; its *definition*, an Oak body in the portable subset, which
is what the interpreter runs and what the verifier lowers a call to; and
its *native expression* over the instruction functions, one of the forms
in the table above. The lane lowers a call from the expression, the
verifier takes the operation at its definition, and the obligation is the
two questions above, asked once per operation in a compilation (or held as
an `oak prove` theorem `operation(x) == expression(x)`, the form
`spec/oak/stdlib_bits` already has). An operation whose expression is not
proven lowers from its definition. A library function whose body is one
call to such an operation is then an instruction helper, as one over
`arm64` functions is today.

**Measured** (verdict cache off):

| | before | after |
| --- | ---: | ---: |
| instructions in the 45 `bits` bodies | 726 | 446 |
| `bits` bodies emitted as their instruction | 0 | 32 |
| `bits` verdicts weaker than "proven" | 0 | 0 |
| instructions in the six `benchmarks/stdlib` bits loops, lowered natively | 243 | 170 |
| calls in those loops to an operation that is now realized | 8 | 0 |

"Before" is the same compiler with the search off. The timings are
`benchmarks/native/README.md` ("Bits: instruction realizations"), taken on
a loaded machine and secondary to the counts above: four of the six
workloads now run at the C backend's `-O2` speed or Go's; `mul_wide` is
1.3 to 1.8 times faster and still behind, the record's trip through the
frame being most of its loop; `carry` is unchanged.

Other programs change only where they hold such a function. In
`benchmarks/kernels/oak`, lowered whole (54 bodies), two bodies differ:
`hash__rotr32`, sixteen instructions as written, is realized as
`arm64.rorv32(x, n)` and is six; and `bench_bitmap`, which calls
`arm64.cnt64` and so stayed with the C backend, is lowered natively for the
first time, proven. No verdict moved down.

In the standard-library prelude lowered whole
(`examples/stdlib_builder.oak`, 591 bodies, against the parent revision
with the verdict cache off, the two compilers run side by side) the
verdicts are 447 proven, 47 witness-checked, 95 trusted, and 2 mismatches
the parent revision has itself (`unicode_is_cased`,
`unicode_is_case_ignorable`), before and after; none moved, and the pass
took the same time (3,432 s each on a loaded machine; 3,380 s with the
search off). Thirty bodies differ. Six functions are realized: `rotl64`
and `uuid_rotl32` as `RORV` (17 and 16 instructions to 7), `uuid_swap32`
as `REV` (13 to 5), `bitset_popcount_byte` as the population count (20 to
9), and the float formatter's `float_mul_hi` and `float_mul_wide` as
`UMULH`, the second with `MUL` (17 to 6, 23 to 11); their callers hold the
instruction (`random_next`, `random_below`, `uuid_sha1_block`, `uuid_v3`,
`bitset_count`), and `uuid_md5_block`, whose rotation is now one
instruction in the loop, is selected in a 131-instruction form where it
was 419, proven in both. The other bodies hold a subtraction from zero,
now a `neg`, and are one to three instructions shorter. No body fell back
to its as-written form. Four proofs in that program rest on
`high_product`, the rule the decider does not confirm: the two realized
products and `float_format` and `float_format_f32`, which reach them; they
name it with the search off as well, the by-parts sum being spelled
`umulh` on both sides of their comparison. 273 of the 447 proofs name a
spelling rule.

Two differences between runs are the parent compiler's and not this
change's, each seen between two runs of the parent alone:
`utf16_to_utf8` is proven in some runs and witness-checked in others, and
`text_parse_result` (as `url_empty` before it) is selected in either of
two bodies one instruction apart.

**Limits.** `ADCS`/`SBCS` have no instruction function (they read and
write a flag), so a carry chain is not realized. A population count is
NEON: on a lane without SIMD (freestanding/arm64) a body that would hold
one is not lowered natively, so nothing is realized as a count there
(`TestScalarCountNeedsSIMD`). A realized function of
two words returned in a record keeps the record's lowering around its two
instructions. The search runs on the AArch64 lane only: the expressions
are `arm64` functions, and the RV64 lane's assembler has no Zbb, only
`mulhu`. The RV64 verifier shares the by-parts spelling. Setting
`OAK_NATIVE_REALIZE=0` turns the search off and lowers every body as
written.
