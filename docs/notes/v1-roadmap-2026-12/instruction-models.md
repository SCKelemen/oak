# Instruction models (workstream E, gate G17): what remains

Stream `instruction-models`, 2026-12-01. Tree: `specification` @ `98c4b0fb3`
(the snapshot copy). Compiler for probes: `oak-perf2`. Scratch, with the
probes and a notes file: `roadmap/instruction-models-work/`. Two inputs from
other sessions are used as witnesses and named where they are:
`roadmap-2026-12/the prover session's input` (the prover session) and
the native-validation session's input (the session working in `asm/verify.go`,
which states it knows nothing of G17; every statement about instruction
descriptions here is from the tree).

## 1. Finish line

Gate G17, in the road map's words: "The instructions the compiler emits have
one description in Oak source from which the validator's semantics are taken.
Sail is not run by any workflow." And from "What v1.0 will claim": "No claim
rests on an external prover, model checker or instruction-set model."

Made checkable, four conditions on the release commit:

1. **Coverage.** Every instruction form the native lane puts into a body for
   darwin/arm64 or linux/arm64, the forms chosen by proof (`74-bits.md` §3.3)
   and the Linux start stub (`bl`, `movz`, `svc`) included, has an entry in
   the Oak description. Check: a census test lowers the standard library and
   the regression corpus for both targets, lists each mnemonic with its
   operand shape, and fails on one the description lacks. No such test exists
   (row N1).
2. **One source for the validator.** For those forms the term the path
   executor uses is obtained by lowering the Oak description. Check: no
   modeled mnemonic is a `case` label in `step`, `stepISA`, `stepFloat` or
   `stepVector`; a test changes one flag bit in a model function and a body
   that was `proven` is not.
3. **No Sail in CI.** `grep -ril sail .github/workflows` prints nothing.
   Today it prints `formal-sail.yml`, whose three jobs include the RV64 one,
   so the condition is wider than row E6 ("the Arm-side Sail material");
   see decision D2.
4. **No claim cites Sail.** The eight `STATUS.md` rows that mention Sail,
   `README.md:290` and `125-verification.md`'s "proved against Arm's ASL"
   say what holds without it (decision D1).

Smallest instruction set that conditions 1 and 2 cover (section 4, step 3,
has the list): about 100 A64 mnemonics in about 190 operand shapes, user
state only (`X0`–`X30`, `SP`, `PC`, `NZCV`, `V0`–`V31`).

**WebAssembly needs nothing from this stream at 1.0.** The tier-1 Wasm
target is `wasip1/wasm32` through the C lane (Q10), so every Wasm instruction
in a shipped module is the C compiler's. The direct emitter (`core/wasm32`)
is outside the promise; if Q10 were answered the other way it would need its
own description, for which `asm/selfhost/wasm.oak` (131 lines) and the 31
`Oak.Wasm*` Lean modules are the starting point.

**Explicitly after 1.0** (the road map's note under E, and Q11): RV64 (model,
bridge and the retirement of its Sail export); system-level state (exception
levels, `PSTATE` beyond `NZCV`, system registers, exceptions, translation);
IEEE floating point inside the model; a native check of the memory-model
litmus tests. Also after 1.0, from the report: the vector extensions the lane
does not emit itself (SVE, SME, RVV: 549 of the assembler's 1,127 A64
mnemonics); a validator written wholly in Oak; bit-vector notation in the
language; a disassembler. NEON forms the lane emits for `simd.*` are inside
1.0.

## 2. Where it stands at `98c4b0fb3`

Nothing of workstream E has landed and nobody is assigned to it (the landed
log has no E row; the fix ledger names none; the prover session lists "E3:
`isa/arm64` in Oak" under "missing, with nobody on it"). No commit since the
review touches `spec/sail`, the three `lean-sail` trees, `spec/litmus` or
`formal-sail.yml`. The other side of the gate moved away: 64 commits touched
`asm/`, the hand-written verifier grew (`verify.go` 12,512 to 14,006 lines,
twelve new files), and Lean gained 319 files, five of them about A64. Three
things moved toward the gate without being aimed at it. The prover now decides
most of what an Oak model needs (scalar constant tables, `match`-bodied
theorems with refined parameters, `u128` products, and straight-line bodies
by a word-level normal form in 0.13 s where they took 248,988 diagram nodes).
The native lane now selects six instructions by proof against an Oak body
(`stdlib/bits.oak`, #1060), which is the bridge of row E4 in miniature. And
system instructions are compared as an ordered list of uninterpreted events
(#1146), so chapters 95–101 need encodings from a model but no semantics.
One thing regressed for this stream: register-file and byte-memory laws that
the prover decided at the review are `open` at the tip (row P3).

**Counts.** 29 work items (23 of the report, RH-02 and RH-03 cited by E2,
four that are in neither list) and the report's 8 open questions.

| | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Work items (29) | 0 | 2 | 24 | 3 | 0 | 0 |
| Open questions (8) | 1 (adopted as E5) | | | 7 | | |

Of the 24 open items, 8 are after 1.0 (ISA-14 and ISA-17 to ISA-23), 2 sit
in other streams' rows (ISA-04 in B4, ISA-09 in B10) and 2 wait on D4
(ISA-12, ISA-13); that leaves 12 open on this stream's own path. The two
partly done are ISA-03 (the prover stream's row C1) and RH-02. Section 8
lists six facts that were not determined; none is the state of an item.

**G17: not held.** No Oak file describes an instruction's encoding or its
effect on state; the validator's semantics are Go; Sail runs in one workflow
on every pull request.

**Instruction descriptions by language** (the coordinator's count):

| Language | At the review (`6152059b`) | At the tip (`98c4b0fb3`) |
| --- | --- | --- |
| Go, generated tables | 3,110 A64 encodings (1,132 mnemonics), 240 RV64, 1,232 system registers | unchanged; the headers still name Arm's XML release |
| Go, operand forms | 1,127 A64 mnemonics, 240 RV64 and 22 pseudo-instructions | unchanged (`arm64.go`, `isa*.go`, `rv64.go`, `encode.go` untouched) |
| Go, symbolic semantics | 180 A64 mnemonics named in four step functions, 110 RV64 | 181 and 110; plus `system_effects.go` (event identities), `rules.go` (nine spelling rules), `high_product.go`, `wordlevel.go` |
| Go, functions whose `case` labels name three or more mnemonics | 162 (`asm` 101, `machine` 9, `nativegen` 52) | 178 (116, 9, 53) |
| Go, emit sites | 68 A64 mnemonics constructed, 61 RV64 | 71 and 61 |
| Lean | 901 files; 27 `AArch64*`/`Arm*` entries, 16 `RiscV*`/`RV*`; 442 generated decoder files | 1,220 files; 29, 16; the 442 unchanged; new `SystemEffects`, `BitsInstructions`, `BitsRealization`, `AArch64NestedCall`, `AArch64ScalarLeaf` |
| Sail | 22 `.sail` files, 27,079 lines; 104 + 66 retained functions; 87 files in the `lean-sail` trees | unchanged, byte for byte |
| Oak | none (`asm/selfhost/native.oak`: five relocation patches, no semantics) | none with an encoding or a state change. New: `stdlib/bits.oak`, whose bodies state what `cnt`, `clz`, `rbit`, `rev`, `ror` and `umulh` compute, held to the instruction functions by 80 theorems (`spec/oak/stdlib_bits`) and to the emitted instruction by the verifier in every build |

**Workflows that run Sail:** one, `formal-sail.yml`, three jobs (`sail`,
`lem-ram-traces`, `rv64-bridge`), on a nightly schedule, on pushes that touch
listed paths, and on every pull request (no path filter, lines 117–119).
herd runs in one job of `ci.yml`.

**Tests that compare against a Sail contract:** 63 test functions named
`Test…Sail…`, all in package `asm` (42 files; 38 named `*sail*_test.go`,
7,840 lines). 55 test files mention Sail (45 in `asm`, 9 in `compiler`, one
documentation test). 43 test files skip without an oracle unless
`OAK_REQUIRE_ORACLES` is set, and 14 need the RV64 Lean export. The
workflow's `-run` lists name 45 tests, 34 of them `…Sail…`.

## 3. Remaining work

Probes named below are in `R/probes/replace-sail-isa/`
(`probes/pN`, `repro/rN`); each was re-run with `oak-perf2`. `p10b`, `p10c`,
`p13` and `p14` are new and are in `roadmap/instruction-models-work/probes/`.
Rows N1 to N4 are in neither the road map nor the report; each says why the
finish line needs it.

### 3.1 This stream's rows

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| E1 | Reserve `u<N>` and `i<N>` as type names; decide `bits` | ISA-01; also row L1 | OPEN | `u5: type = struct { v: u8 }`, `u24: type = …` and `bits: type = …` pass `oak vet` at the tip (`p6/k_names.oak`: "no recorded assumptions"). The other half of the reproduction is fixed: an undeclared `u1` is `OAK-T1002` (#853). `bits` is now a standard package (#922, `stdlib/bits.oak`), so it cannot simply be reserved as a type name (D3). | S | D3; stream L owns the reserved-word list (L1) | For every N in 1…128 that is not already a type, `uN: type = …` and `iN: type = …` are rejected with a diagnostic naming the reservation; a test pins it | none |
| E2a | A source for the encoding and system-register tables that may be redistributed, or the basis recorded | ISA-02, RH-03 | DECISION (Q18) | `asm/encodings_gen.go` and `asm/sysregs_gen.go` still say "generated … from Arm's A64 ISA XML (ISA_A64_xml_A_profile-2026-06)" and "SysReg XML"; `94-assembler.md:1880` and `asm/isa_xml_test.go:25` still say nothing from that release is committed; no note records a basis. | S to record, M to regenerate | Q18 | The headers name a source whose notice permits redistribution, or the recorded basis; the specification sentence matches what is committed; `TestEncoderAgainstLLVM` and `TestEncoderFuzzAgainstLLVM` pass on the new tables | none |
| E2b | Upstream notices retained in derived source | RH-02 (also FE-9) | PARTLY | Done: `stdlib/math.oak` carries the Sun notice; `stdlib/notices/fdlibm.txt` and `musl-math.txt` exist; the Lean extraction and the archives carry them (#856, `6c84be104`). Left: `spec/sail/arm_primitives.sail` has no licence text (0 lines of "Redistribution and use"; the three execution slices and the decoder source have it); `spec/sail/lean/Out.lean` and the 442 generated decoder files have no notice; `asm/rv64_encodings_gen.go` names a commit and no licence; no file lists each upstream with its pin and terms; no test. | S | none (stream R's item) | As RH-02: the files carry their notices, regeneration is byte-identical, and a test fails when a listed file lacks its notice | none |
| N1 | A census of emitted instruction forms, as a test | new: condition 1 of the finish line cannot be checked without it | OPEN | The review's measurement (67 mnemonics, 187 operand shapes over 49,009 instructions) was linux/arm64 at `6152059b`. Not measured: darwin/arm64; the forms added since (`umulh` and the other proof-selected instructions of #1060, tail transfers, the span-cell atomics `ldar`, `stlr`, `ldxr`, `ldaxr`, `stxr`, `stlxr`, `dmb`). | S–M | none | A test lowers the standard library and the regression corpus for both tier-1 targets without validating, and fails when the sorted list of (mnemonic, operand shape) differs from a committed list. The committed list is E3's scope | none |
| E3 | `isa/arm64` in Oak: state, `encode`, `decode`, `step` and a law file for the census's forms | ISA-05 | OPEN | All of it. In the tree to start from: `stdlib/bits.oak` (value functions for `cnt`, `clz`, `rbit`, `rev`, `ror`, `umulh`, with 80 decided theorems), `spec/oak/intrinsics.oak`, and the probes (`p1`, `p2`, `p4`, `p5`, `p8c`, `p11`), all of which decide at the tip except the laws of row P3. Until B4 lands the bodies have to be written with the pseudocode inline (`p12b`), not through record-returning helpers (`p12`). | L | N1 (scope); E2a (where the table comes from); P3 for the register-file and memory laws; P2 only if the index is a table of records | Per table row, fixed-bits and round-trip theorems decided; rows disjoint; the law file decided cold in 60 s (G18's budget); the compiled model agrees with hardware on the bodies of `TestSiliconDifferential` | none; the prover session lists it as unowned |
| N3 | The `arm64.*` instruction functions take their meaning from the model | new: "one description" otherwise leaves the 15 value-level instruction functions (`arm64Intrinsics` in `typechecker/ffi.go:343`: eight scalar, `rorv32`/`rorv64`, `umulh`, four NEON reductions) described in the type checker, the interpreter, the C lane, the native lane and the verifier | OPEN | `spec/oak/intrinsics.oak` and `spec/oak/stdlib_bits` already state the equalities for `cnt`, `clz`, `rbit`, `rev` and the rotations; the model has to be the other side of them. | M | E3 | A decided theorem `arm64.f(x) == isa.f(x)` for each instruction function; the verifier's own cases for them go with E5 | none |
| E4a | Bridge suite: every modeled form as a one-instruction unit held to today's verifier | ISA-06 | OPEN | Not started. The pattern holds at the tip: the ten units of `p12b` are `proven` in one build, and `spec/oak/stdlib_bits` is the same idea for six instructions. | M | E3; B4 if model bodies use helpers | Every modeled form `proven` in CI against its model function; a model function with one flag bit changed is not `proven`; the commit at which the suite first passes is recorded (it is where the model takes over today's evidence) | none |
| E4b | Validation of the encoded bytes, decoded by the model | ISA-07 | OPEN | `asm.Verify` takes the instruction list (`asm/verify.go:11480`). Unsettled: bodies are validated before relocation, so `decode` must take a word with its relocation (`bl`, `adrp`+`add`, `b.cond`), or validation moves after layout. | M | E3 | For every body proven today the verdict from the decoded bytes is `proven`; one flipped bit in an encoded body changes the verdict | none |
| E5 | The path executor takes each instruction's term from the model; the hand-written semantics are deleted | ISA-08 | OPEN | The code to delete grew: 181 mnemonics named in the step functions; `high_product.go`, `tail_step.go`, `loop_word.go`, `system_effects.go` are new. The model's lowered terms must be what the arms build today, term for term, or structural identity, the linear normal form and the nine spelling rules stop firing and tallies move. | L | E3, E4a; B4 (the lowering that turns a model function into a term); B7 (the verdict cache's key must include the model) | No modeled mnemonic is a `case` label in `step`, `stepISA`, `stepFloat` or `stepVector`; the verdict tallies of the standard library and of the prover's own bodies are unchanged; cold validation time within 10% | none. The session working in `asm/verify.go` is adding to what this row deletes (two-way trap domain in progress, #1181 and #1182 after the tip) |
| N4 | A rule that no instruction gets Go semantics without a model entry | new: without it E5's target moves (three days added 1,494 lines to `verify.go`) | OPEN | From the first class E5 switches, a new instruction's value function is written in the model and reaches the verifier through the bridge. | S | E3; the agreement of the native-validation session | A test fails when a mnemonic gains a `case` in a step function without a model function and a bridge unit | none |
| E6a | Retire decoder classification, partition and the generated Lean batches | ISA-15 (also RL-13, FE-12) | OPEN | Unchanged since the review: 442 generated Lean files (5.3 MB), the 833 KB copy of Arm's decoder source, 30 of the job's 36 minutes. | S | E3's table theorems; E4b; the Lean stream's deletion rule (C0) | The directories are gone; what is left of the job runs under 10 minutes | none |
| E6b | Archive the Arm Sail bridge and reword the claims | ISA-16 | OPEN | Unchanged. The claims to reword: `STATUS.md` (eight rows mention Sail), `README.md:290`, `125-verification.md` ("proved against Arm's ASL"), and `94-assembler.md:1003`, which gives the hardware differential as 181 bodies where the test ran 565 at the review. | S | E4a recorded, E5; D1; C0 (rewording `STATUS.md` is its item) | A tag with a recorded passing run of the bridge; `spec/sail/lean`, `arm_primitives.sail` and `Oak.ArmASL` out of CI; no row of `STATUS.md` and no sentence of the evidence statement cites Sail | none |
| N2 | The rest of `formal-sail.yml`: the RV64 bridge and Sail emulator differential, the Lem traces, the STR, return and syndrome slices | new: G17 says "Sail is not run by any workflow"; E6 retires the Arm-side bridge only | DECISION (D2) | The RV64 job (27 minutes with caches warm at the review) and the system-level slices belong to RV64 and to the freestanding profile, both after 1.0 by Q11. Since #1146 the validator claims nothing about what a system instruction does, so the system slices support no verdict. | S | D2 | `grep -ril sail .github/workflows` prints nothing; `TestRV64QEMUDifferential` still runs | none |

### 3.2 Items of the report that sit in other streams' rows

Named so the dependency is visible; the work is the other stream's.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C1 (part) | Top-level constant arrays in bit-level theorems | ISA-03 | PARTLY | Done: scalar tables decide (#1129, #1149): `repro/r2` `global_table` (99 nodes), both theorems of `p8b`. Left: a table of records (`p8` `rows_disjoint`: "an index that is not into a span parameter") and a table of sum values (`p4` `body_program`: "PROGRAM is not an aggregate local") are `open`. | S–M left | the prover stream | `p8` and `p4` decide; no existing verdict changes | The prover session has Oak parity for constant tables in its queue; the Go side is done for scalars |
| B4 (part) | One Oak-to-term lowering for `oak prove` and the unit verifier | ISA-04 | OPEN | Reproduces: `repro/r1` `same` is decided (now at the word level) while the unit `m_add` is "not verified (the Oak body contains an index that is not into a span parameter) — trusted" and the build succeeds; 7 of the 10 units of `p12` are `trusted`. | M | the prover stream | `repro/r1` prints "proven equal"; all ten units of `p12` are proven; tallies unchanged | none; the ledger says of rows A15 and B4 "nobody is assigned" |
| B10 (part) | A record of body verdicts and a stated policy | ISA-09 | OPEN | `oak prove --json` and `--timeout` exist for theorems. `oak build` has no flag that emits body verdicts as records, and no chapter says which verdict kinds a default build accepts. A proven verdict now names the spelling rules it used. | S | B10; D4 | One record a body with kind, method and size; the specification says which kinds a default build and a `--verified` build accept; a test builds a unit with `crc32cx` and checks the stated outcome | none |

### 3.3 Items of the report with no road map row

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| ISA-10 | Filter `formal-sail.yml` by path on pull requests; decoder steps nightly | ISA-10, CIR-04 | OPEN | Unchanged: `pull_request` has no `paths` (lines 117–119). Moot once N2 deletes the workflow. | S | none (stream R) | A pull request that touches only `docs/` starts no job of this workflow | none |
| ISA-11 | Hardware single-step fuzzing for A64 | ISA-11 | OPEN | No fuzz target in `asm`. The only hardware check is `TestSiliconDifferential`, gated to arm64 hosts, whose workflow has no green run on `specification` (G1). After E5 it is the standing check on the model. | M | E3; R1 | As the report: 10^6 words a table row on both tier-1 hosts with no disagreement; an injected model bug found in a minute | none |
| ISA-12 | SHA-2 and CRC semantics, lane views, and a lemma rung, so the hash units are proven | ISA-12 (also crypto C13) | OPEN | The units are still `trusted` (`stdlib/hash.arm64.oakasm:8-9`), CRC is still refused (`asm/isa_semantics.go:258`), the dispatch check still exempts span-writing realizations (`93-simd.md:741`). Moved at the tip: the two schedule theorems decide on the default rungs at the word level; one round decides by certificate (145,682 steps, 4 s); four rounds do not. | L | E3, E5; C2 (a proved theorem as a hypothesis); D4 | `sha256_block_asm` and `crc32c_step7_asm` are `proven` against the dispatcher's body | none |
| ISA-13 | Observations in `step` (branch, address, timing class) and relational theorems | ISA-13 (also crypto C10) | OPEN | Nothing exists. | M–L | E3 | As the report | none |
| ISA-14 | The eleven scalar litmus cases as Oak theorems | ISA-14 (also CS-10, CS-11) | OPEN; after 1.0 by Q11 | No law file states a litmus case; `p9` still decides at the tip (3 theorems). | S–M | none | As the report | none |
| ISA-17 | `isa/rv64`; retire the RV64 Sail export and emulator test | ISA-17 (also targets T15) | OPEN; after 1.0 | Nothing. Per the native-validation session RV64 also has no table of atomic ordering strengths. | L | E3's pattern; N2 decides what runs meanwhile | As the report | none |
| ISA-18 | System-level state for chapters 95–101 | ISA-18 | OPEN; after 1.0 | #1146 chose the other route for 1.0: order and operands proven, meaning trusted. A model of what the instructions do is still this item. | XL | E3 | As the report | none |
| ISA-19 | The full memory model natively; retire herd | ISA-19 | OPEN; after 1.0 | Nothing. | L–XL | ISA-14 | As the report | none |
| ISA-20 | The validator wholly in the prover | ISA-20 | OPEN; after 1.0 | Needs induction (C3). | XL | C3 | As the report | none |
| ISA-21 | IEEE-754 semantics in Oak | ISA-21 | OPEN; after 1.0 | Float arithmetic stays an uninterpreted operation in the model as in the verifier. | XL | none | As the report | none |
| ISA-22 | Bit-vector notation | ISA-22 | OPEN; after 1.0 | Possible later only if E1 lands before the freeze. | L | E1 | As the report | none |
| ISA-23 | A disassembler from the model | ISA-23 | OPEN; after 1.0 | Nothing. | M | E3 | As the report | none |

### 3.4 What this stream needs from the prover stream

Named and left there.

| ID | Need | For | State at the tip |
| --- | --- | --- | --- |
| P1 | Row B4: one lowering (= ISA-04) | E4a with idiomatic bodies; E5, where it is the mechanism | OPEN (3.2) |
| P2 | Row C1: tables of records and of sum values (= the rest of ISA-03) | E3 if the encoding index is one record table; parallel scalar arrays work today | PARTLY (3.2) |
| P3 | A callee that writes an array element is refused under a refined parameter or a short-circuit guard: "sequential writes or iteration under a quantifier or short-circuit guard" (`asm/verify.go:8571, 8665, 8716`, from #845) | E3's register-file laws and byte-memory laws | REGRESSED since the review: `p10` has 4 of 5 theorems `open` and `p11` 2 of 10, all decided at `6152059b` and `40d236d3`. `p10b`: a strict helper or a local bound before the guard does not help. `p10c`: the same law with an unrefined masked index and no guard decides (7,236 nodes). The requests note's D13 records the same refusal for six law files and its repair for those 82 theorems (`8d0d4466`); these shapes are not among them |
| P4 | Rows B10 and C2: certificates for diagram and word-level verdicts | The model's law file and every body verdict that E4 and E5 produce are settled by rungs with no certificate today | OPEN there. The prover session: native body equivalence has certificates "in some cases" only; `asm/native_certificate.go` covers closed scalar functions without calls, loops, memory or traps, and `125-verification.md:1619` still carries the September tally (193 evidence, 198 trusted of 964 bodies) |
| P5 | Row C2: a proved theorem usable as a hypothesis; user functions held uninterpreted | ISA-12 only | OPEN there |
| P6 | The Oak twin of the word-level rung | The law file under `--solver self`: the rows the tip decides "by word-level normalization" are Go only | In the prover session's queue (item 4) |
| P7 | Row B7: cache keys | E5: the verdict cache must be keyed by the model's source as well | OPEN there |
| P8 | `u128` at the bit level, or not at all | `umulh`: the product through `u128` decides at the word level (`p13`), but its equality with the by-parts form the verifier's `high_product` rule matches is `open` (`p14`: "a call to u128"); that equality rests on a Lean theorem today | The prover session lists `u128` locals under "neither lowering" |

### 3.5 What this stream needs from the Lean stream

| ID | Need | For |
| --- | --- | --- |
| LN1 | The porting ledger of C0 classifies the machine-model modules: `Oak.ArmASL`, the 442 `ArmDecoder*` files and `spec/sail/lean` go with E6; `Oak.AssemblerSemantics`, the other `AArch64*` modules, `SystemEffects`, `BitsInstructions` and `BitsRealization` are stage C5 ("machine models after workstream E") and fall under Q1 | E6a, E6b |
| LN2 | What becomes of the 75 test files that pin Go decisions to Lean examples (`*_lean_test.go`: 27 in `asm`, 42 in `compiler`, 6 in `machine`) once the Go decisions are the model's | E5 |
| LN3 | C0's rule "no new Lean without a native twin" applied to machine models: five were added since the review. The twin for this stream is a theorem in the model's law file | E3 onward |
| LN4 | `STATUS.md` reworded (C0) for the eight rows that cite Sail | E6b |
| LN5 | The algebra of the nine spelling rules is checked in Lean only (`Oak.BitwiseCanonical.*`, `by_parts_high_is_umulh`); eight of them the bit-level decider can confirm, `high_product` it cannot (P8) | G15 as Q1 scopes it, not G17 |

## 4. Order

### 4.1 The smallest instruction set to describe in Oak

What the native lane emits for the two arm64 targets. The measured part is
the review's (linux/arm64); the rest is read from the emitters at the tip
(71 mnemonics constructed at emit sites, more chosen through tables). N1
turns this into a committed list.

| Class | Forms | State needed |
| --- | --- | --- |
| Integer arithmetic and logic | `add`, `sub`, `and`, `orr`, `eor`, `mvn`, `neg`, `mov`, `movz`, `movk`, `lsl`, `lsr`, `asr`, `ror`, `sxtb`, `sxth`, `sxtw`, `uxtb`, `uxth`, `mul`, `madd`, `msub`, `umaddl`, `umulh`, `udiv`, `sdiv`, `clz`, `rbit`, `rev`; immediate, shifted-register and `uxtw`-extended operands | `X0`–`X30`, `SP` |
| Flags and selection | `cmp` (and the `adds`/`subs` behind it), `ccmp`, `csel`, `cset`, `csinc`, `cinc`; the ten conditions seen | `NZCV` |
| Control | `b`, `b.cond`, `cbz`, `cbnz`, `tbz`, `bl`, `ret`, `brk` with its immediate as the trap kind, `adrp` with `add` (spelled `adrl`); `svc` in the Linux start stub only | `PC` |
| Memory | `ldr`, `str` at 32 and 64 bits and for `d` and `q` registers, `ldrb`, `strb`, `ldrh`, `strh`, `ldp`, `stp`; base plus immediate, base plus `uxtw`-scaled register | a read and write footprint; the path executor keeps the regions |
| Ordered access, for cells reached through spans | `ldar`, `stlr`, `ldxr`, `ldaxr`, `stxr`, `stlxr`, `dmb` | the sequential value, an ordering class, the exclusive status as an unknown |
| Scalar float | `fmov`, `fadd`, `fsub`, `fmul`, `fdiv`, `fneg`, `fabs`, `fsqrt`, `fcmp`, `fcvt`, `fcvtzs`, `fcvtzu`, `scvtf`, `ucvtf`, `fmla`, `faddp` | `V0`–`V31` low halves; arithmetic as uninterpreted operations, as the verifier has it |
| NEON for `simd.*` and reductions | `movi`, `dup`, `add`, `cmeq`, `umin`, `umaxv`, `addv`, `umov`, `ext`, `tbl`, `sshr`, `ushr`, `cnt`, and the rest of the 30 forms `stepVector` names | `V0`–`V31` as lanes |
| System instructions, freestanding profile | identity only: the encodings of `msr`, `dmb`/`dsb`/`isb`, `tlbi`, `eret`, `wfi`/`wfe`/`sev` | none (ordered events since #1146) |

Not needed for 1.0: the carry instructions (`adc`, `sbc`, `adcs`, `sbcs`;
the native-validation session reports the lane has none); SVE, SME and
everything else only an `.oakasm` unit uses; RV64; anything for WebAssembly.
The SHA-2 and CRC forms (`sha256h`, `sha256h2`, `sha256su0`, `sha256su1`,
`crc32cx`, vector `rev32`) join only if D4 says the hash units must be
proven for 1.0.

### 4.2 The sequence that takes the validator's semantics from Oak source

1. **Decide** Q11, Q18, D1 to D4, and who owns the stream (D5). Days.
2. **Protect and bound** (parallel, small): E1 with L1; E2b with stream R;
   E2a as Q18 decides; N1, which fixes E3's scope.
3. **Describe** (E3), in three slices that can run in parallel once N1 has
   landed: (i) integer, flags, control and memory, which are 89% of what is
   emitted; (ii) float and NEON; (iii) the encoding index with `encode` and
   `decode`. Bodies stay in the subset both lowerings take until B4 lands.
   N3 goes with slice (i). The prover stream's P2 and P3 run beside it; the
   law file is complete only when P3 is fixed or the laws are stated with
   unrefined, masked operands (`p10c`).
4. **Bridge** (E4a), slice by slice as each lands: every form proven by
   today's verifier against its model function. The commit where the suite
   first passes is recorded; it is the point at which the model inherits
   what the Sail and Lean chain and the hardware differential established
   for the Go semantics. E4b beside it.
5. **Switch** (E5), class by class, integer first: the path executor asks
   the shared lowering (B4) for the term of a model function, caches it
   under the model's digest (B7), substitutes operand terms, and the
   hand-written arm for that class is deleted when the verdict tallies are
   unchanged. N4 applies from the first class switched. ISA-11 beside it:
   after the switch the bridge compares the model with itself, so the
   hardware differential is the standing check.
6. **Retire** (E6a, E6b, N2): decoder batches, the Arm bridge at a tag, the
   rest of the workflow as D2 decides; claims reworded.

Critical path: decisions → N1 → E3 → E4a → E5 → E6b, with B4 (the prover
stream's) required before step 5 and P3 before step 3 is complete.

Not on G17's path, before 1.0 if their decisions say so: ISA-09 (with B10),
ISA-12 and ISA-13 (D4), ISA-10 (moot after N2).

### 4.3 Releases

| Release | Road map says | This stream's rows | Comment |
| --- | --- | --- | --- |
| v0.1.0 | notices and Q18 "before the first tag" (§7, R4) | E2a's decision, E2b | E2b is one to two days; Q18 is the owner's |
| v0.3 | E1–E4 | E1, N1, E3, N3, E4a, E4b | Needs an owner now: E3 is L and nothing has started |
| v0.4 | E5, E6; G17 holds | E5, N4, E6a, E6b, N2, ISA-11 | E5 needs B4, which is a v0.2 row (B1–B9) |
| v0.5 | the cut | ISA-12, ISA-13 if D4 requires them; ISA-09 | ISA-12 needs C2 |
| after 1.0 | RV64, system state, IEEE floats, litmus | ISA-14, ISA-17 to ISA-23 | |

### 4.4 Total by size

Before 1.0, this stream's own rows: 7 S (E1, E2b, N4, E6a, E6b, N2, ISA-10),
5 M (N1, N3, E4a, E4b, ISA-11), 2 L (E3, E5), and E2a at S or M by Q18.
Conditional on D4: ISA-12 (L), ISA-13 (M–L). In other streams' rows on this
stream's path: B4 (M), the rest of C1, P3.
After 1.0: ISA-14 (S–M), ISA-23 (M), ISA-17 and ISA-22 (L), ISA-19 (L–XL),
ISA-18, ISA-20 and ISA-21 (XL).

The critical path is L + M + L + S in sequence. Worked by one person that is
four to five months after the decisions; with E3's three slices in parallel,
about three.

## 5. Decisions needed

Road map numbers where they exist; D1 to D5 are this stream's. The report's
eight questions map as: 1 → D1; 2 → Q18; 3 → row E1 (adopted) and D3;
4, 7 and 8 → Q11; 5 → D4; 6 → adopted by the road map as row E5, no longer a
question.

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| Q11 | The scope of the instruction-set model at 1.0 | (a) the A64 forms the compiler emits, with RV64, system state, IEEE floats and the litmus check after 1.0; (b) more | N1 and E3 (what to describe), N2, the place of ISA-14 and ISA-17 to ISA-21 | (a), as the road map recommends. #1146 already treats system instructions as events with no meaning, which fits it |
| Q18 | The basis for the tables generated from Arm's XML | (a) record a basis and keep them; (b) regenerate from Arm's open-source machine-readable package, after its notice is read; (c) ask Arm for permission | E2a; the first tag (road map §7); where E3's encoding index comes from | (b). It also supplies the vendor's feature names |
| Q10 | Is `core/wasm32` in the promise? | no / yes | Whether WebAssembly needs an instruction description at all | No, as the road map recommends; then this stream owes Wasm nothing |
| D1 | What replaces "proved equal to Arm's ASL through Sail's generated Lean" in `STATUS.md` and `125-verification.md` | (a) "validated against hardware, and bridged once to the semantics that were proved against Arm's ASL", with the Sail bridge archived at a tag; (b) keep the bridge running beside the model; (c) a differential against Arm's pseudocode under a reference interpreter | E6b; the wording of eight `STATUS.md` rows; G15's count of rows that cite Lean | (a) for 1.0; (c) later. (b) keeps Lean and Sail in the gate |
| D2 | Does "Sail is not run by any workflow" cover the RV64 bridge and the system-level slices, which Q11 puts after 1.0? | (a) yes: archive them at a tag and delete `formal-sail.yml` at v0.4; RV64 keeps QEMU and GNU `as`; (b) reword G17 to tier-1 claims and keep the RV64 job on the nightly schedule | N2; whether G17 can be checked by one `grep` | (a). A nightly job is still a workflow, and the evidence statement says no claim rests on an external instruction-set model |
| D3 | `bits` as a reserved type name, now that `bits` is a standard package | (a) reserve only `u<N>` and `i<N>`; (b) also reserve another word for a general bit-vector type; (c) rename the package | E1 | (a). The width names are all the model needs |
| D4 | May the standard library carry a `trusted` unit on a tier-1 target? The SHA-256 and CRC units are; `hash` digests are in the cut Q7 recommends | (a) no: prove them (ISA-12, needs C2) or put them behind an opt-in with the portable bodies as the default; (b) yes, named in the evidence statement | ISA-12's release; ISA-09's policy; the crypto report's C13 | (a), with the opt-in if C2 is not there by v0.5 |
| D5 | Who owns workstream E, and does the native-validation session accept row N4? | assign it; or move G17 out of 1.0 | Every row of 3.1. Nothing has started and the code E5 deletes is growing | Assign it now. E3 can start today in the subset `p12b` uses, without waiting for the prover |

## 6. Risks and unknowns

1. **A moving target.** The semantics E5 deletes are being extended every
   day by another session (64 commits in `asm/` in three days; the two-way
   trap domain is in progress; #1181 and #1182 landed after the tip). Each
   addition is one more thing the model must reproduce. N4 is the control;
   it needs that session's agreement.
2. **Term identity at the switch.** Many verdicts are "the same term on both
   sides", a linear normal form, or a spelling rule. A model function
   lowered by the shared lowering must produce the shape the hand-written
   arm produced, or those shortcuts stop firing and bodies fall from proven
   to witness-checked. The mitigation is the class-by-class switch with the
   tallies as the gate; how many bodies move is unknown until slice (i) is
   tried.
3. **The prover regressed on the model's laws** (P3). Six theorems that the
   review decided are `open`. There is a way around (unrefined, masked
   operands), at the price of laws that say less.
4. **Uncertified rungs.** The law file and the body verdicts would be
   settled by diagrams and by the word-level rung, which is Go only and has
   no certificate (the prover session's sections 1 and 2). G17 can hold
   while G14 does not for the same rows.
5. **The standing authority does not run on every commit.** After the
   switch the check on the model is the hardware differential, which runs
   only on arm64 hosts, and that workflow has no green run on
   `specification` (G1). I did not run it at the tip.
6. **Cost.** The native-validation session reports 90% of validation time
   spent on functions that are never proven and no bound on
   canonicalization (one CI shard five hours); the prover session puts
   native validation at escalated budgets among its three slowest things
   (14.6 GB peak before #827). E5's "within 10%" needs a baseline that is
   stable; before and after the compositional summaries (`211de423e`) has
   not been measured.
7. **Third-party basis undecided** (Q18), with the road map asking for it
   before the first tag.
8. **Bytes and relocations** (E4b): where validation sits relative to
   layout is a design choice not yet made.
9. **`umulh`.** Its equality with the 128-bit product is beyond both rungs
   (`p14`), and the verifier's `high_product` rule rests on a Lean theorem
   and an unproved matcher. The model can define it by the by-parts form;
   the authority is then the hardware.
10. **Floats.** "One description" for the float forms is a signature and an
    uninterpreted operation until ISA-21; the gate's sentence holds only in
    that sense.
11. **darwin/arm64 is unmeasured.** The emitted set was measured for
    linux/arm64 only; Mach-O relocation forms and anything the darwin lane
    lowers differently are not in the review's list until N1 runs.

## 7. Done since the review

No work item of this stream is done. These changes, made for other reasons,
closed parts of the report's findings or moved toward the gate. Each "tip
run" is `oak-perf2` on the named probe.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| ISA-01 (half of its reproduction) | An undeclared type name (`f: (x: u1): u1 = x`) is an error | #853 (`98e5cad8b`); landed-log row A9 | tip run of `p6/b_u1.oak`: `OAK-T1002 … unknown type u1` |
| ISA-03 (scalar part) | A top-level constant array of scalars can be indexed in a bit-level theorem | #1129 (`41803510e`), #1149 (`dac1bc65d`) | tip run: `repro/r2` 2 decided; `p8b` 2 decided |
| report F5b | `u128` values in theorems | the word-level rung, #888 (`70361c90f`) and `3173fbd0c` | tip run: `p6/j_u128.oak` and the three theorems of `p13` decided "by word-level normalization". Not at the bit level (`p14`) |
| report F5c | A theorem whose body is a `match`, with a refined parameter | #902 (`ac89732a5`) is the one commit since `40d236d3` that changes how the lowering takes a `match` condition; not bisected | tip run: `repro/r4` 2 decided; `p1` 4 decided (3 at the review) |
| report F5d (part) | The SHA-256 schedule theorems decide on the default rungs | the word-level rung | tip run: `p3b` `schedule_word`, `p3` `schedule_is_fips`. One round still needs the certificate rung; four rounds are `open` |
| report F9 | A straight-line body run through an Oak `decode` and `step` is decided without diagrams | the word-level rung | tip run: `p5` `body_words` and `body_max_words`, and `p4` `body_max` and `body_mix`, "by word-level normalization", 0.13 s for `p5` |
| RH-02 (math part) | fdlibm and musl notices in the library, the Lean extraction and the archives | #856 (`556cda11d`), `6c84be104`; landed-log row R | `stdlib/notices/fdlibm.txt`, `musl-math.txt`; the header of `stdlib/math.oak`; `docs/RELEASING.md` §"Third-party notices" |
| toward E4a | Six instructions selected by proof against an Oak body, with 80 theorems tying the bodies to the instruction functions | #922 (`14b96d089`), #1060 (`6b1e15235`) | `stdlib/bits.oak`, `compiler/native_realize.go`, `spec/oak/stdlib_bits/main.oak`, `74-bits.md` §3.3. Read, not run |
| toward Q11 | System instructions compared as ordered events; their meaning stated as trusted | #1146 (`2fa6c3db0`) | `asm/system_effects.go`, `94-assembler.md` §8 "System effects"; the native-validation session's note |
| report question 6 | Keep the Go path executor and feed it the model's terms | the road map, row E5 | `v1-roadmap-2026-11.md:264` |

## 8. Not determined

1. **The emitted forms for darwin/arm64, and for either target at the tip.**
   Not measured: tonight's instructions rule out native lowering runs. The
   static count of emit sites (71 A64 mnemonics) is a lower bound on the
   vocabulary, not a measurement.
2. **Whether `TestSiliconDifferential` passes at the tip, and whether the
   arm64 host inventory runs it.** No test was run. It passed at the review
   on this machine (565 bodies × 60 inputs).
3. **Four SHA-256 rounds under the certificate rung at the tip.** Not
   re-run (80 s of solver at the review, one of the two halves without a
   verdict then).
4. **The notice in Arm's open-source machine-readable package.** Not read;
   Q18's option (b) depends on it.
5. **What #1170, #1175, #1181 and #1182 change.** They are after
   `98c4b0fb3`; the counts above are the tip's.
6. **Today's duration of `formal-sail.yml`.** Not re-measured; the file is
   unchanged since the review, when a warm run took 66 runner-minutes.
