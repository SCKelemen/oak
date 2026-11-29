# replace-sail-isa: replacing Sail and the CAT/herd material with Oak-native instruction-set and memory models (v1.0.0 readiness)

Reviewer `replace-sail-isa`. Snapshot `specification` @ `6152059b`; every reproduction was re-run with `$OAK_HEAD` (`40d236d3`) and behaves identically unless stated.

## Bottom line

- **Sail is a narrow dependency with a large footprint.** It grounds about 170 retained Arm function bodies and 83 RV64 theorems, not the instruction set. The 126 A64 mnemonics the verifier gives value semantics to are tied to it only through a hand transliteration (`Oak.ArmASL`) and a hardware differential that does not use Sail. The cost is 50k lines under `spec/sail`, three Lean bridge trees, two Lean toolchains, two Sail builds and about 66 runner-minutes on every pull request.
- **Nothing native exists yet.** No `.oak` file describes an instruction. One instruction is described in about a dozen places (Go tables, Go switches, Lean, Sail), keyed by mnemonic strings in 162 Go functions.
- **A native description is feasible with today's language and prover for the part that matters first.** I wrote small models in Oak (encode, decode, a `step` function over a state record, flags, memory, branch targets, the SHA-256 instructions, an axiomatic litmus check) and `oak prove` decided 46 of 54 theorems: 42 on the default rungs in about ten seconds in total, four more through the certificate rung. A body given as machine words, run through an Oak `decode` and `step`, is proven equal to its Oak meaning with exactly the BDD size the production verifier reports for the same function (25,139 nodes). The same model compiled as an emulator runs about 55 million instructions per second.
- **Nine specific gaps block deriving the validator from such a model** (findings F4–F6): no arbitrary-width integers; top-level tables unusable in theorems; `u128` outside the decider; `match`-bodied theorems refused with refined parameters; diagram blow-up on SHA-2 sums that only the certificate rung gets past; no lemma reuse; class theorems over the whole register file out of reach; no induction; and two different Oak-to-term lowerings.
- **The compiler emits very little of the instruction set.** Measured over 49,009 emitted A64 instructions: 67 mnemonics, 187 operand shapes; the top 15 mnemonics are 89%. That, plus the nine instructions of the SHA-256 unit, is the v1 model.
- **Recommended v1 scope:** an Oak model of that A64 subset, validated against the current Go semantics (one-instruction units, which the existing verifier already proves) and against hardware; the Go path executor keeps loops and memory regions but takes its per-instruction terms from the model. RV64, the system-level state (chapters 95–101), IEEE floating point and the full CAT model are 1.x.

---

## 1. Scope covered

**Read:** `.github/workflows/formal-sail.yml` (all 607 lines) and the herd job in `ci.yml`; `spec/sail` (file inventory, headers, `arm_primitives.sail` function list, the three execution slices, `SCALAR_EXECUTION.md`, `DECODER_CLASSIFICATION.md`, `DECODER_PARTITION.md`, `SAIL-LICENSE`); file lists and toolchain pins of `spec/lean-sail`, `spec/lean-sail429`, `spec/lean-sail433`; `spec/litmus`; `../external` (inventory, the Arm XML `notice.xml`, the `sail-arm` licence); `asm/arm64.go`, `isa.go`, `isa_semantics.go` (all), `verify.go` (`step`, `Verify`, the term type, load/store helpers), `rv64.go`, `rv64_verify.go` (`stepRV64`), `encoding_types.go`, the generated tables' headers, `internal/isagen` header, `silicon_test.go`, `sail_coverage_test.go`, `rv64_sail_test.go`, `rv64_qemu_test.go`; `machine/target.go`; `nativegen` emit sites; `asm/selfhost/README.md` and `native.oak`; all five `.oakasm` units; `stdlib/hash.oak` (SHA-256); Lean `Oak.AssemblerSemantics`, `Oak.ArmASL` (definitions), `Oak.RiscV` (shape); `docs/notes/verification-chain-2026-09.md`, `native-encoding-targets-2026-10.md`, `native-target-interface-a03.md`; `docs/targets.md`; `STATUS.md` and `STABILITY.md` rows for this area; `94-assembler.md` §1–§7 and selected passages of §8–§9; `69-aarch64-memory-refinement.md` §1, §7, §9–§11; `92-ffi.md` §3; `20-types.md` §11–§12; `30-adts-patterns.md` §4–§7; `60-effects-allocation.md` §2; the crypto reviewer's report (F5–F7, §9); the OAK-80 digest.

**Ran:**
- 14 Oak probe packages under `probes/replace-sail-isa/probes` (`p1`–`p12b`) with `oak prove`, `oak build`, `oak vet`; three minimal reproductions under `.../replace-sail-isa/repro`.
- Table counts through a private copy of the `asm` package and its dependencies (`.../replace-sail-isa/mod`), plus two small Go AST tools (`.../replace-sail-isa/tools`).
- `TestSiliconDifferential` in that private copy (passes: "silicon agrees with the model on 565 instruction bodies × 60 inputs", 4.6 s).
- Native dumps (`OAK_NATIVE_DUMP=1`, verification skipped with `OAK_VERIFY_ONLY=__none__`, object output so every function is lowered) of the `import(std)` prelude and of a second program importing `hash`, `crypto/*`, `math`, `random`, `varint`, `endian` with float, SIMD and atomic code, for `linux/arm64` and `linux/riscv64`.
- Read-only `gh run list` / `gh run view` for CI durations.

**Machine load** was 200–250 on 16 cores throughout, so every timing below is an upper bound.

**Not done:** I built no Lean or Sail artifact and ran no Sail- or herd-dependent test (relied on the workflow and on CI step timings). I did not read `94-assembler.md` end to end (11,185 lines), nor the contents of the `lean-sail429`/`433` proofs, nor chapters 95–101 past their openings. The emitted-instruction measurement is two corpora, not every program. I did not read the licence notice inside Arm's open-source machine-readable package (web search and the mirror's README only).

## 2. What is solid

- **The hardware differential is real, fast and independent of Sail.** `TestSiliconDifferential` executes each modeled body symbolically and natively on the host core: 565 bodies × 60 inputs, 4.6 s, passing on this machine.
- **Oracles are pinned and required in CI.** Sail 0.20.2 and the sail-riscv emulator by SHA-256, `sail-arm`, `sail-riscv`, Sail-from-git and herdtools7 by commit; `OAK_REQUIRE_ORACLES=1` and `OAK_REQUIRE_HERD7=1` turn a missing oracle into a failure (`formal-sail.yml:126-140, 227-257`; `ci.yml:231, 301-304`).
- **Unmodeled instructions fail closed.** `stepISA` names 45 mnemonics only to refuse them (`asm/isa_semantics.go:257-276`): CRC, exclusive and ordered accesses, indirect transfers, maintenance operations. A body using one is `trusted`, never `proven`.
- **Everything the native lane emitted in my corpora has verifier semantics on A64.** Of 67 emitted mnemonics, 50 have value semantics in a step function and 17 are control or memory forms the path executor handles; none is unmodeled.
- **The prover and the production verifier pose the same decision problem.** For `max`, the verifier reports "64-bit result, 25139 BDD nodes" on the compiler's `cmp`/branch/`mov` body; my Oak `step`-based theorem for the same function as `cmp` then `csel` reports 25,139 nodes.
- **Encode/decode properties over all 2^32 words decide in milliseconds** (`add_imm_decode_encode`: 143 nodes; row disjointness and decode-inverts-encode over a 10-row table: 0.3 s).

---

## 3. Findings

Severity follows the brief. "High" here mostly means "blocks the maintainer's v1 direction (replace Sail natively, fast)".

### F1. One instruction has about a dozen independent descriptions and no authoritative one

Severity **high**. Status **CONFIRMED** (counted).

| Description | Where | A64 | RV64 | Origin |
| --- | --- | --- | --- | --- |
| Encoding rows | `asm/encodings_gen.go`, `asm/rv64_encodings_gen.go` | 3,110 encodings, 1,132 mnemonics | 240 | generated from Arm's ISA XML / riscv-opcodes |
| System registers | `asm/sysregs_gen.go` | 1,232 | none | generated from Arm's SysReg XML |
| Operand forms and effect class (assembler, seam checker) | `instructionTable` in `asm/arm64.go`, `isa.go`, `isa_fp.go`, `isa_sme.go`, `isa_m_series.go`; shape maps in `asm/rv64.go` | 1,127 mnemonics (549 SVE/SME by table, 261 memory, 25 branch, 15 system) | 240 + 22 pseudo | hand-written |
| Operand-to-field encoding | `asm/encode.go` (2,823 lines), `rv64_encode.go`, `rv64_rvc.go` | per operand kind | per format | hand-written |
| Seam rules (definedness, regions, clobbers) | `asm/check.go` (4,149), `rv64_check.go` (2,363) | per mnemonic | per mnemonic | hand-written |
| Symbolic semantics | `asm/verify.go` `step`, `isa_semantics.go`, `verify_float.go`, `verify_vector.go`; `rv64_verify*.go` | 180 named: 126 with value semantics, 9 no-op hints, 45 refused; 17 more control/memory forms in the path executor | 110 named, plus map-driven float forms | hand-written "transliteration" of the Lean model |
| Concrete evaluation and bit-blasting of term operators | `verify.go` `evalBinary`, `isa_semantics.go` `evalUnary`, `floats_ops.go`, `blast.go`, `cnf.go` (and the Oak twin `prove/solver/cnf.oak`) | per term operator | shared | hand-written |
| Machine-optimizer shapes (defs, uses, purity, latency) | `machine/ir.go`, `machine/target.go` (934 lines) | hand tables | hand tables | hand-written |
| Emission | `nativegen/*.go` | 67 mnemonics measured | 83 measured | hand-written |
| Instruction functions (`arm64.rev32` …) | `typechecker/ffi.go`, `codegen/ffi.go` (inline asm and portable C), `evaluator/ffi.go`, `nativegen`, `asm/verify.go:9472` | 8 scalar plus SIMD | none | hand-written, five places each |
| Lean | `Oak.AssemblerSemantics` (9 operators, 14 conditions, 63 theorems), `Oak.ArmASL` (18 definitions, 35 theorems), 27 `AArch64*`/`Arm*` modules | `Oak.RiscV` (93 definitions, 83 theorems), 16 modules | hand-written |
| Sail | `spec/sail/arm_primitives.sail` (104 functions) and three execution slices (66 functions) | sail-riscv export (53 + 30 theorems) and its C emulator | vendor text, copied |
| Oak source | `asm/selfhost/native.oak` | relocation patches for B, BL, ADRP+ADD | AUIPC+JALR/ADDI | hand-rolled masks, no semantics |

Evidence of the spread: the string `"udiv"` occurs in 14 non-test Go files across `asm`, `machine` and `nativegen`; `"csel"` in 12; `"ldrsw"` in 8. Functions whose `case` labels or comparisons name three or more mnemonics: 101 in `asm`, 9 in `machine`, 52 in `nativegen` (AST count; a few are term-operator switches whose names coincide with mnemonics).

Agreement between descriptions is checked by tests, not by construction: the silicon differential, `llvm-mc` and GNU `as` for encodings, QEMU and the Sail emulator for RV64, Lean "transliteration pin" tests, and an XML operand audit that runs only where the XML is present.

Why it matters: the direction is that the assembler, disassembler, emulator, validator obligations and proofs are derived from one description. Today adding one instruction means editing five to eight Go files and a Lean file, and nothing forces them to agree except the tests someone remembers to extend. `asm/selfhost` (841 lines of Oak) and the `.oakasm` surface (5 units, 358 lines) contain no instruction description; `Oak.Target` is a target registry.

### F2. What Sail grounds is a primitive set, the claim built on it is wider, and the chain costs 66 runner-minutes per pull request

Severity **medium**. Status **CONFIRMED**.

- AArch64: `spec/sail/arm_primitives.sail` holds 104 functions copied from `sail-arm` (`AddWithCarry`, `ConditionHolds`, `HighestSetBit`, 25 vector and float primitives, and "pure" projections of single decode clauses for barriers, TLBI, ten system-register writes, RET, B, BL, CBZ, BRK, STR64, STP64). Sail's Lean backend turns them into `spec/sail/lean/Out.lean`; about 738 theorems in `spec/sail/lean/*.lean` relate them to `Oak.ArmASL`, which is proved equal to `Oak.AssemblerSemantics`. The Go verifier is then "a transliteration of the Lean, checked on the silicon, not extracted" (`verification-chain-2026-09.md` §1).
- RV64: 53 semantics and 30 encoding theorems against the sail-riscv Lean export (`spec/lean-sail`), further fetch/step/entry theorems on Lean 4.29 and 4.33 (`lean-sail429`, `lean-sail433`), and the Sail C emulator as a second execution oracle on the same units QEMU runs.
- Claims resting on it: `STATUS.md` rows 65, 191, 240, 246, 247 ("held to `Oak.AssemblerSemantics`, proved equal to Arm's ASL through `Oak.ArmASL` and Sail's generated Lean"), `README.md:277`, and `125-verification.md:246` ("the term semantics are those of `Oak.AssemblerSemantics`, proved against Arm's ASL and checked against the silicon"), which is the stated ground of every `decided` theorem.
- Cost, from run `46196252791` (push to `specification`, caches warm):

| Job | Minutes | Dominant steps |
| --- | --- | --- |
| Sail bridges and oracles | 36.2 | 17.9 decoder source classification, 12.2 source byte partition |
| RV64 bridge against the Sail export | 27.3 | 11.1 compiler bytes pinned to fetched/stepped theorems, 8.4 composition build, 3.7 Lean 4.29 checks |
| Arm Lem RAM request traces | 2.4 | |

  Thirty of the 36 minutes in the first job prove that an 833 KB copy of Arm's `aarch_decode.sail` is exactly a prefix plus 917 clauses separated by single line feeds. That is a property of Sail source text, which a native decoder does not need.
- `pull_request` has no `paths` filter (`formal-sail.yml:117-119`), so all three jobs run on every pull request; recent runs took 38–57 minutes of wall time and several were still queued when I looked.
- Fragility: Sail 0.20.2 for Arm and Sail built from git for RISC-V; a patched generator rebuilt in CI because the release's Lean backend miscompiles guarded mutation (`spec/sail/repros/guarded_mutation`); `patch-export.py` for an upstream bug (rems-project/sail#1729); Lean 4.29.0 for `lean-sail` and `lean-sail429`, 4.33.1 for the rest; 57 Go files mention Sail, and 65 `asm` test files are Sail or Lean pins (the `sail*_test.go` files alone are 7,660 lines).

Why it matters: retiring Sail loses less proof than the documents suggest, and more CI time than any other single workflow in this area. The claim wording has to change whichever way it is retired (open question Q1).

### F3. The validator checks the instruction list, not the bytes, and no general decoder exists

Severity **high**. Status **CONFIRMED** by reading; already acknowledged in the tree, restated because the native model closes it at no extra cost.

- `asm.Verify(fn *Function, sig, oakBody)` (`asm/verify.go:10653`) takes mnemonics and operands before encoding.
- "The encoder is tested, not proved" (`verification-chain-2026-09.md` §4.3); decode theorems exist for RET, B, BL, six barrier words and STP64 on A64 and 30 mnemonics on RV64; "no general production decoder interface exists" (`native-target-interface-a03.md`).
- Probe `p5`: the body as four hexadecimal words, run through an Oak `decode` and `step`, is decided with the same 248,988 nodes as the same body given as instruction values (`p4`). Decoding constant words costs the prover nothing.

Why it matters: an encoder defect today is a miscompile the verifier cannot see. A model with `decode` lets the validator consume the encoded function, which removes the encoder from the trusted base for every proven body.

### F4. The language lacks the notation an instruction-set description wants, and the names it would need are not reserved

Severity **medium** for the gaps (each has a workable spelling today), **high** for the reservation (freeze). Status **CONFIRMED**.

| Wanted | Today | Evidence |
| --- | --- | --- |
| Bit-vectors of any width (`u5`, `bits(26)`) | Only `u8`…`u64`, `u128`, `i8`…`i64`. `u5` is an ordinary free identifier | `f: (x: u1): u1 = x` passes `oak vet`; `u5: type = struct { v: u8 }` and `bits: type = struct { … }` are accepted; `x: u5 = 3` reports "expected type u5, got int" |
| Bounded fields | Refinement types work and reach the prover as hypotheses | `Reg: type = u32 where value < u32(32)`; `add_imm_fixed_bits` decided |
| Slices and concatenation (`w[21:10]`, `a : b`) | Shifts and masks | `field(w, lo, width)` helper in `p1` |
| Bit patterns in `match` (`0b1x0…`), guards, ranges, alternatives | Literal patterns only (binary literals accepted) | `| x when …`, `| 0..3`, `| 0 | 1` are parse errors; decoders are `(w & MASK) == VALUE` chains |
| Bidirectional mappings | Separate `encode` and `decode` with a round-trip theorem | `decode_inverts_encode` decided |
| Width-generic semantics | Const parameters work | `add_n[32]`, `carry_n[32]` decided (`p11`) |
| Arithmetic shift right, sign extension | No signed `>>` (`OAK-T1103`); spelled by hand | `branch_target` in `p11` |
| Undefined, unpredictable, trap | Sum types work | `Outcome: type = Next: u64 | Trap: u32 | Undefined` decided |
| Register and memory effects | State-passing over a record; effect clauses are `Namespace.Name` classes, not state footprints | register-file and byte-memory laws decided (`p10`, `p11`) |

Reproduction (identical at head):

```
$ printf '%s\n' 'f: (x: u1): u1 = x' 'main: (): i32 = 0' > b_u1.oak && $OAK vet b_u1.oak
b_u1.oak: no recorded assumptions
$ printf '%s\n' 'u5: type = struct { v: u8 }' 'bits: type = struct { w: u32, v: u64 }' \
    'f: (x: u5, z: bits): u8 = x.v' 'main: (): i32 = 0' > k.oak && $OAK vet k.oak
k.oak: no recorded assumptions
```

Why it matters: none of these has to exist for v1, and all can be added compatibly later except one. If `u1`…`u128`, `i1`…`i128` and `bits` are left as free identifiers through the freeze, arbitrary-width integers cannot take those names in 1.x without breaking programs. (That an undeclared `u1` is accepted at all is the known open decision (b); this is its consequence for this area.)

### F5. Seven prover limits stop a validator from being derived from an Oak model

Severity **high** (for the direction). Status **CONFIRMED** except (e), which is SUSPECTED.

(a) **A top-level constant array cannot be indexed in a bit-level theorem.** Arrays of records or sums are refused too ("PROGRAM is not an aggregate local", `p4`). The same table as a function-local array decides.

```oak
// repro/r2/main.oak
MASK: [2]u32 = [2]u32{ 0xff800000, 0xff200000 }
global_table: theorem (w: u32, i: u8) { i >= u8(2) || (w & MASK[u32(i)]) <= MASK[u32(i)] }
mask_of: (k: u32): u32 {
  t: [2]u32 = [2]u32{ 0xff800000, 0xff200000 }
  k < u32(2) ? { t[k] } | { u32(0) }
}
local_table: theorem (w: u32, i: u8) { i >= u8(2) || (w & mask_of(u32(i))) <= mask_of(u32(i)) }
main: (): i32 = 0
```
```
$ $OAK prove .
open      global_table: … (bit-level: the body contains an index into MASK (not a span parameter))
decided   local_table: at the bit level (816 BDD nodes; lowered and decided in Oak); the Go lowering and decider agree (816 nodes)
```

(b) **`u128` is outside the decider.** `cat: (hi: u64, lo: u64): u128 = (u128(hi) << u128(64)) | u128(lo)` with `th: theorem (hi: u64, lo: u64) { u64_trunc_u128(cat(hi, lo)) == lo }` is `open`: "the body contains a call to cat returning u128 in scalar position". Vector registers and 128-bit products must be modeled as lanes or halves.

(c) **A theorem whose body is a `match` is not lowered when a parameter has a refinement type**; the same claim through a `Bool` helper decides.

```oak
// repro/r4/main.oak
Reg: type = u32 where value < u32(32)
Instr: type = Unallocated | Mov: u32
decode: (w: u32): Instr = (w & u32(0xffffffe0)) == u32(0xd2800000) ? { Instr.Mov(w & u32(31)) } | { Instr.Unallocated }
is_mov: (i: Instr, rd: u32): Bool = i ? | .Mov(d) => d == rd | .Unallocated => false
match_body: theorem (rd: Reg) { decode(u32(0xd2800000) | rd) ? | .Mov(d) => d == rd | .Unallocated => false }
helper_body: theorem (rd: Reg) { is_mov(decode(u32(0xd2800000) | rd), rd) }
main: (): i32 = 0
```
```
open      match_body: … (bit-level: the body contains a condition that is not a comparison (*ast.MatchExpression))
decided   helper_body: at the bit level (1498 BDD nodes; the Oak solver); the Go decider agrees
```

(d) **The diagram rung cannot decide SHA-2 arithmetic, even one schedule word.** `wm16 + small0(wm15) + wm7 + small1(wm2)` against the same four terms added in another order exceeds the node budget; so does one round. The certificate rung decides both (F8 has the numbers).

(e) **No lemma reuse.** I found no way to use a decided theorem as a rewrite rule or to treat a user function as uninterpreted with congruence; the only uninterpreted operations are built in (division, float arithmetic; `125-verification.md:975`). SUSPECTED: confirmed only by searching `125-verification.md` for "lemma", "rewrite", "uninterpreted". Without it a 64-round equivalence cannot be composed from a one-round theorem.

(f) **A class theorem over a symbolic instruction word and the whole register file is out of reach of both rungs.** `add_class` in `p5` (every word the ADD class owns adds, for all 32 × 64 state bits) exceeds the diagram budget; under `--solver sat` the Oak clause engine ran about 12 CPU-minutes (19 minutes of wall time) without producing the formula and I stopped it ("the certificate rung gave no verdict (oak clause engine: signal: terminated)"). Stated instead as value-level semantics plus register-file laws, the same content decides in about a second (`p2`, `p10`; `read_write_other` uses 659,262 of the 2,000,000-node budget).

(g) **No induction.** `oak prove` unrolls counted loops; the verifier's data-dependent loop coupling lives only in Go (`asm/loops.go`, 9,244 lines). The `sum` body in my tiny program is "3 data-dependent loops coupled inductively"; no theorem can say that today (`125-verification.md:1368`: the unbounded laws need "an inductive prover").

Why it matters: (a), (b), (c) are small and make an Oak model awkward on day one; (d), (e) decide whether cryptographic units can ever be proven; (f) dictates how the model must be factored; (g) is why the Go path executor has to stay for v1 (work item ISA-08 rather than ISA-21).

### F6. `oak prove` and the assembler verifier lower Oak bodies differently, so an idiomatic model function becomes a `trusted` unit and the build succeeds

Severity **medium**. Status **CONFIRMED**, identical at head.

```oak
// repro/r1/main.oak
Pair: type = struct { value: u64, carry: Bool }
adc: (x: u64, y: u64): Pair = Pair { value: x + y, carry: (x + y) < x }
m_add: (a, b: u64) -> u64 = adc(a, b).value
same: theorem (a: u64, b: u64) { adc(a, b).value == a + b }
main: (): i32 = m_add(u64(1), u64(2)) == u64(3) ? { i32(0) } | { i32(1) }
```
```oakasm
// repro/r1/model.arm64.oakasm
m_add: (a, b: u64) -> u64 = {
  bind x0 = a
  bind x1 = b
  add x0, x0, x1
  ret
}
```
```
$ $OAK prove .
decided   same: at the bit level (18275 BDD nodes; lowered and decided in Oak); the Go lowering and decider agree (18275 nodes)
$ $OAK build -o out .
asm: asm unit m_add: not verified (the Oak body contains an index that is not into a span parameter) — trusted per docs/spec/94-assembler.md §5
Built . -> …/repro/r1/out
```

The prover reads a field of a record-valued call; the unit verifier's lowering (`oakLowering` in `asm/verify.go`) does not, and also refuses a call to a helper taking a `Bool` ("the Oak body contains call to bit", `p12`). With the pseudocode inlined into each body, the verifier proves all ten one-instruction units of `p12b` in 1.3 s:

```
asm unit m_adds_cs: proven equal to its Oak body at the bit level (64-bit result, 25136 BDD nodes)
asm unit m_subs_lt: proven equal to its Oak body at the bit level (64-bit result, 30935 BDD nodes)
asm unit m_csinc: proven equal to its Oak body at the bit level (64-bit result, 38496 BDD nodes)
asm unit m_madd: proven equal to its Oak body (the same term on both sides)
```

Why it matters twice over. First, it is a duplicated lowering with different subsets. Second, `p12b` is the cheapest bridge available: the existing verifier, whose term semantics carry the Sail/Lean pedigree and the silicon differential, proves an Oak transliteration of Arm's `AddWithCarry` (carry, overflow, signed less-than, unsigned higher) equal to `adds`/`cmp`/`cset`, with no Lean in the loop. That works today only for bodies written in the narrower subset.

### F7. The committed encoding and system-register tables are generated from Arm XML whose notice forbids reproduction, and the specification says nothing from it is committed

Severity **medium**. Status **CONFIRMED** for the facts; the legal reading is the maintainer's.

- `asm/encodings_gen.go:1`: "Code generated by asm/internal/isagen from Arm's A64 ISA XML (ISA_A64_xml_A_profile-2026-06)". It carries Arm's encoding names, field names, fixed bits and assembler templates for 3,110 encodings. `asm/sysregs_gen.go` is generated from the SysReg XML (1,232 registers).
- `../external/isa-a64/ISA_A64_xml_A_profile-2026-06/notice.xml`: "No part of this document may be reproduced in any form by any means without the express prior written permission of Arm Limited".
- `docs/spec/94-assembler.md:1636` and `asm/isa_xml_test.go:25`: "Arm's notice forbids redistribution, so nothing from it is committed". The generator's own comment takes the narrower position ("Only these derived facts are written; none of Arm's prose is reproduced").
- The repository is public (`gh repo view`: `"visibility":"PUBLIC"`).
- By contrast `spec/sail/decoder_classification_source.sail` and the copied function bodies are BSD-3-Clause-Clear with their notices kept, and riscv-opcodes is redistributable.
- Arm also publishes an open-source machine-readable package (`AARCHMRS_OPENSOURCE_A_profile`; its README says it "contains a subset of the information provided in the packages with Arm proprietary licenses", with `Instructions.json` covering A64, A32 and T32; third parties describe it as BSD-3-Clause). I did not read its notice. Sources: the mirror's README at https://kernel.googlesource.com/pub/scm/linux/kernel/git/maz/AARCHMRS/+/HEAD and Arm's post https://developer.arm.com/community/arm-community-blogs/b/architectures-and-processors-blog/posts/working-with-mrs-data .

Why it matters: a native instruction-set description would be generated from the same source and shipped inside the compiler and, if written in Oak, inside the standard distribution. The source has to be one that can be redistributed, and the sentence in the specification has to match what is committed.

### F8. The tier-1 SHA-256 unit cannot be proven today; the instruction semantics are easy, the composition is what is missing

Severity **medium**. Status **CONFIRMED** (probes `p3`, `p3b`); builds on the crypto reviewer's F6/F7.

The unit (`stdlib/hash.arm64.oakasm`, `sha256_block_asm`) uses nine instruction forms: `ldr q` (22), vector `mov` (18), vector `add .4s` (18), `sha256h` (16), `sha256h2` (16), `sha256su0` (12), `sha256su1` (12), `rev32 .16b` (4), `str q` (2), plus three `cmp`/`b.lo` guards. I transliterated `SHA256hash`, `SHA256SU0` and `SHA256SU1` from the Arm ARM pseudocode into Oak over four 32-bit lanes and stated them against the FIPS 180-4 round and schedule as `stdlib/hash.oak` spells them.

| Theorem | Default rungs | `--solver sat` (certificate checked in Go and in Oak) |
| --- | --- | --- |
| `choose`/`majority` equal the stdlib spellings | decided, 257 and 385 nodes | |
| one `SHA256hash` iteration equals one FIPS round (`iteration_is_round`) | node budget exceeded | decided, 129,267 LRAT steps; 1.8 s with the next row |
| one schedule word through `su0`+`su1` (`schedule_word`) | node budget exceeded | decided, 91,312 steps |
| all four schedule lanes (`schedule_is_fips`) | node budget exceeded | decided, 793,406 steps |
| `sha256h2` equals four rounds (efgh half) | node budget exceeded | decided, 1,574,709 steps |
| `sha256h` equals four rounds (abcd half) | node budget exceeded | no verdict: "the solver gave up (s UNKNOWN 5 1295569)"; the three four-round theorems took 80 s together |

What a native model needs to turn this unit's `trusted` into `proven`:

1. **Semantics for the nine forms** as Oak functions. The four SHA forms are 60 lines (`p3`). The rest need a 128-bit register as lanes with proven view laws (16 × `u8`, 4 × `u32`, 2 × `u64`), since `u128` is outside the decider (F5b), and little-endian 16-byte loads and stores.
2. **A span-memory model at byte level** under the unit's own guards. The Go path executor already has one; the model only has to supply the instruction's read and write footprint.
3. **Composition.** The whole compression is 64 rounds and 48 schedule words; no rung will blast that. The proof is: one-round and one-word lemmas (decided above), then both sides rewritten with `round` and the schedule functions held uninterpreted, after which the unit and `sha256_rounds` are the same term. That needs F5(e) and constant-trip unrolling of the Oak body's two loops.
4. **A statement to prove.** The unit is body-less on the Oak side ("trusted: no Oak fallback body"); its meaning is the body of the dispatching function `sha256_block_hw`. The verifier has to compare a `dispatch` realization with the dispatcher's body, which is also what removes the on-processor check's exemption for span-writing realizations (`93-simd.md:728-730`).
5. **Leakage as part of the semantics.** `step` should return an observation beside the state: branch outcomes, addresses accessed, and whether the instruction's timing is data-independent (Arm's `PSTATE.DIT` class; on RISC-V the Zkt list). Constant time is then an ordinary relational theorem: two runs that agree on public inputs produce equal observations. For this unit it would be immediate (the only branches test lengths, every address is a base plus a constant, every data instruction is in the DIT class), provided the runtime sets `DIT`, which nothing does today (crypto F5).

### F9. Derived validation works for straight-line bodies today but has none of the production verifier's fast paths

Severity **medium**. Status **CONFIRMED** (probes `p4`, `p5`, `dyn/tiny`).

Same two functions, compiled by the native lane and validated both ways:

| Body | Production verifier | Oak `step` model in `oak prove` |
| --- | --- | --- |
| `max` (compiler: `cmp x0, x1; b.lo …; mov x0, x1`; model: `cmp; csel`) | "proven … at the bit level (64-bit result, 25139 BDD nodes)", 0.01 s | decided, 25,139 nodes |
| `mix` (`add …, lsl #3; and; sub; eor`, the same four instructions on both sides) | "proven equal to its Oak body (the same term on both sides)", 0.00 s | decided, 248,988 nodes |
| `sum` (vectorized reduction, three loops) | "3 data-dependent loops coupled inductively", 0.8 s | not expressible (F5g) |
| frame property (no register but `x0` changes) | seam checker rule | decided, 40,101 nodes |

The decision problem is the same where both decide by diagrams. The verifier's term-identity and linear-normal-form shortcuts are what keep ordinary bodies at zero cost, and the general prover does not apply them to a `step`-shaped claim.

### F10. The CAT/herd dependency is small; a native stand-in for the scalar cases is cheap

Severity **low**. Status **CONFIRMED**.

- herd runs 13 litmus programs (`spec/litmus/aarch64`, 160 lines; 11 scalar, 2 byte-pinned VMSA cases) against the official `aarch64.cat` in `ci.yml`'s "AArch64 Memory Refinement" job: 1.2 minutes with the cache warm. `semir/aarch64_cat_projection_test.go` (1,850 lines) byte-pins 156 CAT library files and a projection certificate. RISC-V has no herd run.
- The language-level model already has native validators in Go (`semir.MemoryExecution`: happens-before, modification order, sequential-consistency witnesses) with exhaustive small-state tests.
- Probe `p9`: store buffering as Oak theorems over a four-event execution, relations as adjacency rows, Warshall closure, irreflexivity, quantified over the reads-from choices: three theorems decided in 0.34 s (ordered: never; plain: sometimes; the other outcomes reachable).
- My wide corpus's atomic functions on a global cell were "left to the C backend … a local cell is outside the native subset", so on tier 1 the ordering instructions are mostly the C compiler's, checked by instruction-family admission on its assembly.

### F11. `formal-sail.yml` runs in full on every pull request

Severity **low**. Status **CONFIRMED** (`formal-sail.yml:117-119`; durations in F2). The `push` trigger has a path list of about sixty entries; `pull_request` has none.

---

## 4. Freeze risks

| # | Surface | Why it is hard to change later | Recommendation |
| --- | --- | --- | --- |
| 1 | The identifiers `u<N>`, `i<N>` for widths other than the built-in ones, and `bits` | Free today (F4). Arbitrary-width integers, the single most useful feature for instruction-set and wire-format code, cannot take these names after the freeze | Reserve `u1`…`u128`, `i1`…`i128` and `bits` as type names before the freeze, with a diagnostic that says the width is not available yet |
| 2 | Which instructions an `.oakasm` unit may use | The assembler accepts 1,127 A64 mnemonics; 126 have semantics. If acceptance is frozen at the table, every unmodeled instruction stays acceptable forever with a `trusted` verdict | Freeze acceptance for the modeled subset only; mark the rest "direction" and require a per-unit directive (as `system` does for system registers) to use an unmodeled instruction |
| 3 | Pseudo-instruction names (`adrl` on A64; the 22 RV64 ones in `rv64Pseudo`: `li`, `la`, `call`, `mv`, …) | `adrl` is Oak's own spelling, in the table but not in Arm's encodings, and it already leaks into inline assembly (outside-scope note O2) | List the pseudo-instructions in `94-assembler.md` as part of the surface, or rename before the freeze |
| 4 | The verdict contract: `proven` / `witnessed` / `trusted`, what a default build accepts, and the text of the lines | Tools and users will key on them; a default build today accepts `trusted` units and prints one line | Define a machine-readable verdict record and state the policy: the standard library carries no `trusted` body on a tier-1 target, `--verified` refuses any |
| 5 | Feature names in `dispatch { sha2: … }` (`sve`, `sve2`, `rvv`, `crc`, `sha2`) | They are Oak's abbreviations; a description generated from the vendor's feature list would call them `FEAT_SHA256`, `FEAT_CRC32`, `Zvkb` … | Decide the vocabulary before the freeze; keeping the short names is fine if they are documented as the stable ones and mapped once |
| 6 | The `arm64` namespace | It is the instruction-function library today. A model package needs a home that does not collide | Reserve an import path for instruction-set models (for example `isa/arm64`) now |
| 7 | Unit file suffixes `.arm64.oakasm`, `.rv64.oakasm` and the `arch` directive | Target spellings in file names are forever | Confirm the two spellings and that no alias (`aarch64`, `riscv64`) will be accepted |

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Can it wait until after 1.0? |
| --- | --- |
| No disassembler or decoder in the toolchain (`oak` cannot show what bytes mean) | Yes; it falls out of the model |
| No way to ask which instructions are modeled, or why a unit is `trusted`, short of reading verdict lines | Yes |
| A unit with an unmodeled instruction builds with one informational line | The policy must be decided before (risk 4); the behaviour can tighten only if 1.0 says it may |
| No instruction-function library for RV64 (`92-ffi.md` §3.1 reserves it) | Yes |
| The SHA-256 path that runs on both arm64 tier-1 targets is trusted, not proven | No, if "verification is the point of v1" is to hold for the standard library; otherwise ship the portable body by default |
| No constant-time statement for any code path | The model hook (observations) should be designed now; the theorems can follow |
| No x86-64 native lane | Yes (already deferred) |

## 6. Debt and maintainability

- **Mnemonic-string switches**: 162 functions (F1). `asm/verify.go` is 12,512 lines and `asm/loops.go` 9,244; the per-instruction semantics are interleaved with frame, span and record modeling, so they cannot be lifted out without ISA-08's split.
- **Two Oak-to-term lowerings** with different subsets (F6), and a third reading of the same operators in the evaluator.
- **Vendored and generated bulk**: `spec/sail` 50,386 lines (21,464 of them one copied Arm file); `Oak.ArmDecoderClassification` and `Oak.ArmDecoderPartition` 442 files, 22,271 lines, 5.3 MB of generated Lean; `spec/lean-sail*` 87 files, 10,165 lines; `asm/encodings_gen.go` and `sysregs_gen.go` 4,360 lines. Outside the repository, `../external` holds 750 MB of Arm XML and Sail checkouts that tests read when present.
- **The XML operand audit never runs in CI** (the XML cannot be fetched there), so the hand-written operand forms are audited only on the maintainer's machine.
- **The silicon differential is host-gated** (`runtime.GOARCH != "arm64"` skips). `arm64-hosts.yml` runs host-gated tests through `tools/hosttests`; I did not check that this test is in its inventory.
- **Slow or queue-bound checks**: F2, F11.
- **Stale sentences**: `94-assembler.md:1636` (F7); `94-assembler.md:1003` and the chain note give the silicon differential as 181 bodies, while the test reports 565.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| ISA-01 | Reserve `u<N>`, `i<N>` (1…128) and `bits` as type names | Freeze risk 1 | `u5: type = struct { v: u8 }` and `f: (x: u1): u1 = x` are rejected with a diagnostic naming the reservation; a test pins both | S | P0 | open decision (b) |
| ISA-02 | Choose a redistributable source for encodings and system registers; make the specification match | F7 | `asm/encodings_gen.go` header names a source whose notice permits redistribution (or written permission is recorded); `94-assembler.md:1636` and `isa_xml_test.go:25` state what is committed; `TestEncoderAgainstLLVM` and `TestEncoderFuzzAgainstLLVM` still pass | S–M | P0 | Q2 |
| ISA-03 | Top-level constant arrays (scalars, records, sums) in bit-level theorems | F5a; the encoding index is a table | `repro/r2` `global_table` and `p4` `body_program` are `decided`; no existing verdict changes | M | P0 | prover owner |
| ISA-04 | One Oak-to-term lowering for `oak prove` and the unit verifier | F6; needed for the bridge | `repro/r1` prints "proven equal"; all ten units of `p12` are proven; the 964-body tally is unchanged | M | P0 | |
| ISA-05 | `isa/arm64`: the model in Oak for the measured subset (about 100 mnemonics, 190 operand shapes): state record, `Instr`, `encode`, `decode`, value-level semantics named after the vendor pseudocode with section links | F1 | Per row: round trip and fixed-bits theorems decided; table disjointness decided; register-file and flag laws decided; the whole law file in ≤ 60 s on a quiet 8-core machine; the compiled model agrees with hardware on the 565 silicon bodies × 60 inputs | L | P0 | ISA-03 |
| ISA-06 | Bridge suite: every modeled instruction form as a one-instruction unit whose Oak body is the model function | Carries the present pedigree across; F6 shows it works | 100% of ISA-05's forms `proven` by the existing verifier in CI; a mutated model function (one flag bit) is `refuted` | M | P0 | ISA-04, ISA-05 |
| ISA-07 | Validate bytes: the validator's input is the encoded function, decoded by the model | F3 | For every body proven today, the verdict from the decoded bytes is `proven`; a test flips one bit of an encoded body and the verdict is not `proven` | M | P0 | ISA-05 |
| ISA-08 | The Go path executor takes each instruction's term from the model (lowered once and cached); delete the hand-written arms | Removes the second semantics without rewriting loops and regions | `asm/isa_semantics.go` and the data-processing arms of `step`/`stepRV64` for modeled forms are gone; verdict tallies on the standard library and the solver corpus are unchanged; cold verification time within 10% of today | L | P0 | ISA-05, ISA-06 |
| ISA-09 | Verdict record and policy | Freeze risk 4 | `oak build --verdicts=json` (or equivalent) emits one record per body with kind, method and size; the specification states which kinds a default and a `--verified` build accept; a test builds a unit with `crc32cx` and checks the documented outcome | S | P0 | Q5 |
| ISA-10 | Path-filter `formal-sail.yml` on pull requests; move decoder classification and partition to the nightly schedule | F2, F11 | A pull request touching only `docs/` starts no `formal-sail` job; the nightly run still executes all three jobs | S | P1 | |
| ISA-11 | Hardware single-step fuzzing for A64: random words per table row and random states, executed natively and by the compiled model | Authority without Sail (§D) | 10^6 words per modeled row on darwin/arm64 and linux/arm64 with zero disagreement; an injected model bug is found in under a minute | M | P1 | ISA-05 |
| ISA-12 | SHA-2, CRC and lane-view semantics; a lemma rung (decided theorems usable as rewrites, user functions held uninterpreted) | F8, F5d, F5e | `sha256_block_asm` and `crc32c_step7_asm` are `proven` against the dispatcher's body; `oak build --verified` on the crypto reviewer's F7 program no longer lists them | L | P1 | ISA-08, prover owner |
| ISA-13 | Observations in `step` (branch, address, timing class) and relational theorems | F8.5; crypto F5 | A theorem states that `subtle.equal`'s and the SHA unit's observations do not depend on the bytes compared or hashed and is `decided`; a variant with an early exit is `refuted` | M–L | P1 | ISA-05 |
| ISA-14 | The eleven scalar litmus cases as Oak theorems | F10 | A law file decides the same Never/Sometimes verdicts as `semir/aarch64_herd_test.go` for the scalar cases; herd moves to the nightly schedule | S–M | P1 | |
| ISA-15 | Retire decoder classification, partition and the `ArmDecoder*` Lean batches | 30 CI minutes prove facts about Sail text | Directories removed; `formal-sail` "Sail bridges and oracles" under 10 minutes; ISA-05's table theorems and the `llvm-mc` differential are the encoding evidence | S | P0 | ISA-05, ISA-07 |
| ISA-16 | Archive the Arm Sail bridge (`spec/sail/lean`, `arm_primitives.sail`, `Oak.ArmASL`) at a tag and drop it from CI | Its subject (the Go semantics) is gone after ISA-08; this is the visible replacement on tier 1 | Tag with a recorded passing run; the silicon differential runs against model-derived terms; `STATUS.md` rows 65, 240, 246, 247 and `125-verification.md:246` reworded per Q1 | S | P0 | ISA-06, ISA-08 (ISA-11 recommended first) |
| ISA-17 | `isa/rv64` (about 110 mnemonics), riscv-arch-test through the compiled model, QEMU differential; retire `spec/lean-sail*` and the Sail emulator test | RV64 is not tier 1 | Compliance signatures match for RV64IMAFDC; `TestRV64QEMUDifferential` passes against the model; the 27-minute RV64 job is gone | L | P2 | ISA-05 pattern |
| ISA-18 | System-level state (exception level, `PSTATE`, system registers, exceptions, translation) for chapters 95–101; retire the STR, return and syndrome Sail slices | Needed only by the freestanding profile | The EL2 cold-entry sequence is validated against the model; `spec/sail` is empty | XL | P2 | ISA-05 |
| ISA-19 | Full axiomatic memory model natively (Arm's model including VMSA; RVWMO); retire herd and the CAT pins | F10 | The two VMSA catalogue cases decide natively; `spec/litmus` and the herd job removed | L–XL | P2 | ISA-14 |
| ISA-20 | Validator fully in the prover (loops and regions in Oak) | F5g | `asm/verify.go` and `loops.go` deleted; tallies unchanged | XL | P2 | prover owner |
| ISA-21 | IEEE-754 semantics in Oak for the float instructions | Float arithmetic is uninterpreted today | `fadd`/`fmul`/`fdiv`/`fsqrt` laws decided against a soft-float model; hardware differential passes | XL | P2 | |
| ISA-22 | Bit-vector notation: `u<N>`, slices, bit-pattern arms, mappings | F4 | The `isa/arm64` source shrinks and its law file's verdicts are unchanged | L | P2 | ISA-01 |
| ISA-23 | Disassembler and `oak` decode command from the model | User expectation | `oak` prints the instructions of a built object; round trip with the assembler on the corpus | M | P2 | ISA-05 |

## 8. Open questions for the maintainer

1. **What replaces "proved equal to Arm's ASL through Sail's generated Lean"?** Options: (a) "validated against hardware and QEMU, and bridged once to the semantics that were proved against Arm's ASL" (archive the Sail bridge at a tag); (b) keep the Sail bridge alive beside the native model; (c) differential against Arm's ASL through a reference interpreter. *Recommended: (a) for the v1 user-level subset, (c) as a P2 strengthening.* (b) keeps Lean and Sail in the release gate, which is what the direction rules out.
2. **Encoding source.** Regenerate from Arm's open-source machine-readable package (after reading its notice), or seek permission for the XML? *Recommended: regenerate; it also gives the feature names for freeze risk 5.*
3. **Reserve the width names now?** *Recommended: yes (ISA-01); it costs a day and keeps ISA-22 possible.*
4. **Is RV64 in the v1 native-model scope?** *Recommended: no. Tier 1 is arm64 and Wasm; do A64 first, keep QEMU on RV64, run the Sail RV64 job nightly until ISA-17.*
5. **May the standard library ship a `trusted` unit on a tier-1 target?** *Recommended: no. Either ISA-12 lands before 1.0 or the SHA-256 and CRC units sit behind an opt-in and the portable bodies are the default.*
6. **Keep the Go path executor for v1 with model-derived terms (ISA-08), or wait for a fully native validator (ISA-20)?** *Recommended: ISA-08. It deletes the duplicate semantics, keeps today's verdicts and speed, and leaves ISA-20 to the prover's induction work.*
7. **Are chapters 95–101 inside the 1.0 promise?** *Recommended: no (they are "stabilizing" and belong to the freestanding profile). Then the system-state model and the last Sail slices are 1.x work, archived rather than replaced.*
8. **Memory model.** *Recommended: port the scalar litmus cases now (ISA-14), run herd nightly, leave the full model to 1.x.*

---

# Answers to the assignment's questions

## A. Dependency map (question 1)

| Provider | Architecture | What it supplies | Bridge | Where it runs | Size |
| --- | --- | --- | --- | --- | --- |
| Sail 0.20.2 + `sail-arm` (Armv8.5-A, commit `1bf2e557`) | A64 | 104 copied function bodies (flags, conditions, bit counts, vector/float primitives, single-clause decode projections); three "execution" slices (scalar logical + RET, STR64 with `MemSingle`, RET with BTI) | Sail → generated Lean (`spec/sail/lean/Out*`) ≡ `Oak.ArmASL` ≡ `Oak.AssemblerSemantics`; Go tests pin the generated Lean and the copied text | `formal-sail.yml` job "Sail bridges and oracles" | `spec/sail`: 22 `.sail` files, 27,079 lines; tree 50,386 lines; `spec/sail/lean` about 11,450 lines, about 738 theorems |
| `sail-arm` decode tree | A64 | The decode clauses, as an audit of the mnemonic table (`TestSailDecodeCoverage`, with `llvm-mc`) and as text to classify | Go test; Python + generated Lean (`ArmDecoderClassification`, `ArmDecoderPartition`) | same job (30 of its 36 minutes) | 833 KB vendored copy; 442 generated Lean files |
| Arm's Lem wrapper + Sail prompt runtime | A64 | Memory request traces for `__WriteMemory` (explicitly "not CAT effects") | OCaml harness, Lean projector | job "Arm Lem RAM request traces" (2.4 min) | `spec/sail/lem`, 5 files |
| Sail from git + `sail-riscv` (`497209b9`) Lean export | RV64 | 53 semantics theorems (ALU, shifts, comparisons, branches, multiplies, divisions, load/store address and extension), 30 encoding theorems against `encdec`; fetch/step/clock/image/entry/exit theorems | `spec/lean-sail` (Lean 4.29), `lean-sail429`, `lean-sail433`; `patch-export.py` | job "RV64 bridge against the Sail export" (27.3 min warm; 300-minute budget cold) | 87 files, 10,165 lines |
| `sail_riscv_sim` 0.14 | RV64 | Second execution oracle on the differential units | `TestRV64SailDifferential` | job 1 | binary, fetched |
| herdtools7 (`76d5bd25`) + official `aarch64.cat` | A64 | Never/Sometimes verdicts for 11 scalar and 2 VMSA litmus programs; 156 CAT files byte-pinned and a projection certificate | `semir/aarch64_herd_test.go`, `aarch64_cat_projection_test.go`; Lean `Oak.AArch64WeakMemory` restates the `ob` fragment | `ci.yml` "AArch64 Memory Refinement" (1.2 min) | `spec/litmus`, 14 files, 160 lines |
| Arm ISA and SysReg XML (2026-06) | A64 | The encoding and system-register tables (generated, committed); the operand-form audit (local only) | `asm/internal/isagen`, `sysreggen`; `asm/isa_xml_test.go` | generation by hand; audit not in CI | `../external`, 750 MB, outside the repository |
| riscv-opcodes (`f5befa2`) | RV64 | The encoding table (generated, committed) | `asm/internal/riscvgen` | generation by hand | 247 lines |

Checks in this area that do **not** depend on Sail: the silicon differential; `llvm-mc` (encodings and disassembly) and GNU `as`; `TestRV64QEMUDifferential`; the Lean models themselves (`formal.yml`).

Claims that rest on Sail or herd: `STATUS.md` rows 65, 191, 240, 246, 247 (and the preamble at lines 27–52); `README.md:277, 319, 339`; `125-verification.md:246`; `docs/targets.md` only indirectly ("many models and partial implementation refinements").

## B. The native side today (question 2)

The authoritative semantics of an instruction live in Go: `step` (`asm/verify.go:5040`), `stepISA`, `stepFloat`, `stepVector`, `stepRV64` and its float and vector companions, as functions from an `asm.Instruction` and a symbolic state to terms. Lean holds a model of the term operators that the Go is said to transliterate; Sail holds the vendor text for a primitive subset. The table in F1 lists every description with counts. No description is derived from another except the encoding tables (generated from vendor data).

## C. What a native replacement is (question 3)

**Nothing like it exists.** `asm/selfhost/native.oak` assembles five relocation forms with hand-written masks; `.oakasm` is assembly text; the `arm64.*` instruction functions are eight compiler-known scalars plus SIMD with their meaning in Go and Lean; `prove/solver/*.oak` is the nearest precedent for the method (an Oak twin of a Go engine, cross-checked).

**Proposed shape**, one package per instruction set (`isa/arm64`), all ordinary Oak:

1. **State**: a record (`x: [32]u64`, `v` as lanes, `pc`, flags; later the system state). Memory is an interface: a byte array for the emulator, the path executor's regions for validation.
2. **Encoding index**: rows of mask, value and field positions, generated from the vendor's machine-readable release and committed.
3. **`Instr`**: a sum type with one operand record per class; `decode: (u32): Instr` returning `Unallocated` or `Unpredictable` for words the model does not own, so validation fails closed; `encode` as its inverse.
4. **Semantics**: `step: (State, Instr): Outcome` built from value-level functions named after the vendor pseudocode (`add_with_carry`, `condition_holds`, `shift_reg`, `extend_reg`, `decode_bit_masks`), each with a link to the manual section. Value-level first: F5(f) shows the register file must stay out of the per-class theorems.
5. **Observations** beside the state (F8.5).
6. **Law file**: round trip and fixed bits per row, row disjointness, register-file laws, flag laws, frame properties. All of these kinds decide today (`p1`, `p2`, `p8c`, `p10`, `p11`).

**Derived from it:**

| Artifact | How | Evidence it can work |
| --- | --- | --- |
| Assembler and disassembler | table rows and operand records | `decode_inverts_encode`, `rows_disjoint` decided |
| Emulator | compile `step` | 40,000,000 decode+step in 0.73 s user (`p7`) |
| Optimizer facts (defs, uses, purity, flags) | frame theorems over `step`, or a syntactic footprint of the Oak function | `body_max_frame` decided |
| Validator obligation | decode the encoded body, compose `step`, compare with the Oak body | `body_words`, `body_max_words` decided with the production node counts |
| Certificates | the certificate rung's LRAT records | already checked in Go and in Oak |

**Language features**: the table in F4. Probes and results:

| Probe | Shows | Result (snapshot and head) | Wall time |
| --- | --- | --- | --- |
| `p1` | encode/decode, refined fields, sum-typed instruction | 3 decided, 1 open (F5c) | 0.18 s (20 s the first time, building the Oak solver) |
| `p2` | `AddWithCarry` flags against Oak's comparisons; state record with a 32 × 64 register file | 11 decided | 0.25 s |
| `p3` / `p3b` | SHA-256 instructions against FIPS | F8 | 1.8 s to 80 s with `--solver sat` |
| `p4` | `step` over instruction values; frame property; program as a top-level table | 3 decided, 1 open (F5a) | 0.37 s |
| `p5` | body as machine words; symbolic-word class theorem | 2 decided, 1 open (F5f) | 1.25 s |
| `p6` | `u5`, `bits(5)`, pattern forms, const parameters, `u128` | F4, F5b | |
| `p7` | the model as an emulator | about 55 M instructions/s | |
| `p8`, `p8b`, `p8c` | encoding table as records, as scalar arrays, as local arrays | open, open, 2 decided | 0.3 s |
| `p9` | axiomatic litmus check | 3 decided | 0.34 s |
| `p10` | register-file laws | 5 decided | 1.0 s |
| `p11` | width generics, round trip with refined operands, byte-memory laws, outcome sum, branch target | 10 decided | 0.3 s user |
| `p12`, `p12b` | the existing verifier against model functions | F6 | 1.3 s |

## D. Authority (question 4)

A native model is the project's own reading of the manual. What it can be held to, strongest first for the user-level subset:

1. **Hardware, single-stepped.** Generalize the silicon differential from hand-written bodies to random words drawn from each table row with random states (ISA-11). It is the only oracle that is the definition of correct for defined behaviour; it cannot check `UNPREDICTABLE` or `UNDEFINED` words, which the model must therefore refuse to decode.
2. **The current Go semantics, during the transition** (ISA-06): each model function proven equal to its one-instruction unit by the existing verifier. This transfers what the Sail/Lean chain and the silicon differential established to the Oak model at a recorded commit. After ISA-08 the check would compare the model with itself, so it has to be archived at that point, not kept as if it were evidence.
3. **Independent implementations**: QEMU (single-step traces), `llvm-mc` and GNU `as` for encodings and disassembly (already wired: 2,471 fuzzed encodings per the chain note).
4. **Vendor suites**: for RISC-V, `riscv-arch-test` signatures through the compiled model, and the Sail emulator until that passes. Arm publishes no free conformance suite; its machine-readable pseudocode run under a reference interpreter is the nearest thing (question Q1, option c).
5. **The existing Sail bridge**, frozen at a tag, as the historical proof for the primitive set.

Licensing constraints: Arm's XML notice forbids reproduction (F7); `sail-arm` is BSD-3-Clause-Clear (notices must stay, no patent grant), and the pinned model is Armv8.5-A while the encoding table is generated for Apple M-series features up to SME2, so the Sail pin does not cover everything the table encodes; Sail itself and `sail-riscv` are BSD-2-Clause; riscv-opcodes is redistributable; the two byte-pinned VMSA litmus files are copies from herdtools7's catalogue, whose licence terms should be checked for the attribution it requires (SUSPECTED; I did not read that licence).

## E. Coverage needed for v1 (question 5)

Measured on two corpora built as objects for `linux/arm64` and `linux/riscv64` (every function lowered; verification skipped; 664 and 645 bodies):

| | A64 | RV64 |
| --- | --- | --- |
| Instructions emitted | 49,009 | 56,265 |
| Distinct mnemonics (conditional branches folded) | 67 | 83 (including the pseudo-instructions `mv`, `li`, `j`, `call`, `ret`, `beqz`, `bnez`, `sext.w`, `la`, `not`, `neg`, `negw`) |
| Distinct mnemonic + operand-shape forms | 187 | not normalized |
| Share of the top 15 mnemonics | 89% (`mov`, `str`, `ldr`, `cmp`, `b.cond`, `movz`, `add`, `stp`, `b`, `ldp`, `sub`, `bl`, `movk`, `ldrb`, `and`) | 85% |
| Emitted but without verifier semantics | none | none (the float forms are matched after stripping the `.s`/`.d` suffix, `rv64_verify_float.go:60, 91`, which my static count missed) |

The emitters can produce more than these corpora exercised (`ccmp`, `tbl`, `cnt`, `fmla`, `faddp`, `ucvtf`, the span-cell atomics, the system forms): the static count of mnemonics constructed at emit sites is 68 for A64 and 61 for RV64, with others chosen through tables.

**A64 model, first cut (tier 1):**
- Integer: add/sub (immediate, shifted, extended) with and without flags, logical (immediate, shifted, negated), wide moves, shifts and rotates, bit-field moves and their aliases, multiply-add family and high halves, divisions, conditional select family, conditional compare, `clz`/`rbit`/`rev`.
- Control: `b`, `b.cond`, `cbz`/`cbnz`, `tbz`/`tbnz`, `bl`, `ret`, `brk`, `adr`/`adrp` (and the `adrl` pair).
- Memory: `ldr`/`str` at 8/16/32/64 bits with unsigned offset and register offset, sign-extending loads, `ldp`/`stp`, unscaled forms, 64- and 128-bit vector loads and stores.
- Scalar float: moves, the four operations, negate/abs/sqrt, compare, conversions, fused multiply-add (arithmetic uninterpreted, as now).
- Vector: the 29 forms `stepVector` has (lane arithmetic, compares, min/max, reductions, moves, `ext`, `tbl`, shifts, `cnt`, saturating add/sub).
- For the standard library's units: `sha256h`, `sha256h2`, `sha256su0`, `sha256su1`, `crc32c*`, vector `rev32`.
- State: `X0`–`X30`, `SP`, `PC`, `NZCV`, `V0`–`V31`, the rounding mode held at its default. No system state.

That is about 100 mnemonics and 190 operand shapes against 1,127 and 3,110 in the tables.

**System-level surfaces (95–101)** use `dmb`/`dsb`/`isb`, typed MMIO loads and stores, `mrs`/`msr` for ten named registers, `daifset`/`daifclr`, `wfi`/`wfe`/`sev`, `eret`, one `tlbi`. They need exception levels, `PSTATE`, system registers and exceptions in the state. They belong to `freestanding/arm64`, which is not tier 1; in v1 they keep proven encodings and declared, trusted effects.

## F. The memory model (question 6)

Replacing CAT/herd natively means an axiomatic model as Oak functions over a bounded execution record (events with thread, kind, location, order class; relations as bit rows; closure; irreflexivity and acyclicity), with each litmus test a theorem quantified over the reads-from and coherence choices. `p9` shows the mechanics decide instantly for four events. The scalar cases (message passing, store buffering with STLR/LDAR and each barrier, load buffering, IRIW) need about a dozen relations of Arm's ordered-before definition and at most six events: small (ISA-14). The whole of `aarch64.cat` with translation, break-before-make and TLBI is some hundreds of lines of relation algebra and needs event generation from instruction semantics, which only exists once the system-state model does (ISA-18, ISA-19).

**It does not belong in v1.** The herd job is 1.2 minutes and 13 cases; tier-1 atomics are mostly emitted by the C compiler; the VMSA cases serve the freestanding profile. Port the scalar cases, run herd nightly, and say so in `69-aarch64-memory-refinement.md`.

## G. Performance (question 7)

**Today** (documented, `94-assembler.md:8826-8836`): 964 bodies of the Oak-written prover verified in 43 minutes with the optimizer's candidates skipped, 9.6 GB peak (over 20 GB with candidates); mean 2.7 s per body, worst 162 s and 58 s. The unrestricted native build of the solver does not finish in 45 minutes (`production-arm64-wasm-2026-11.md`). The crypto reviewer measured 82 s for `--verified` on a 20-line hash program. Measured here: straight-line bodies 0.00–0.01 s, a three-loop vectorized reduction 0.8 s.

**The Sail-side checks** cost 66 runner-minutes per run and are not per-body.

**What the derived approach must achieve** to be called fast:

| Measure | Target | Basis |
| --- | --- | --- |
| Straight-line body, typical | ≤ 10 ms, no diagram built when both sides lower to the same term | the production verifier does this today (`mix`); the generic prover spends 248,988 nodes |
| Decode and dispatch | zero added decision size | measured: identical node counts with and without `decode` |
| Any single body | ≤ 5 s at the 99th percentile, with a stated budget and an honest `witnessed` beyond it | today's worst cases are 58 s and 162 s |
| Standard library, cold | ≤ 5 minutes on 8 cores | 964 bodies in 43 minutes today, single run |
| Standard library, warm | ≤ 10 s, verdicts keyed by body bytes, Oak body digest and model digest | the verdict cache exists; the model digest is the new key |
| Model law file | ≤ 60 s | probes: 42 theorems on the default rungs in about 10 s in total, under load |
| Emulator | ≥ 10 M instructions/s | measured 55 M on a six-instruction subset |
| Certificate rung | one SHA-256 round ≤ 2 s (measured); composition, not a 64-round blast | F8 |

The two things that would make it slow are diagram blow-up on rotate-and-add and multiply (use the certificate rung and lemmas) and a symbolic register file in every obligation (keep theorems value-level).

## H. Staged plan (question 8)

| Stage | Content | Items | Size | Exit test |
| --- | --- | --- | --- | --- |
| 0 | Decisions and cheap protections: reserve names, pick the encoding source, verdict policy, CI trigger | ISA-01, 02, 09, 10 | S each | F4 reproductions rejected; pull requests on docs start no Sail job |
| 1 | Prover prerequisites | ISA-03, 04 | M + M | `repro/r1`, `r2`, `p4` decide or prove |
| 2 | The A64 model and its law file; compiled model against hardware | ISA-05 | L | law file ≤ 60 s; 565 × 60 silicon agreement |
| 3 | Bridge to the current semantics; byte-level validation | ISA-06, 07, 11 | M each | every form proven by the existing verifier; bit-flip test |
| 4 | The Go path executor consumes model terms; hand-written semantics deleted | ISA-08 | L | tallies and time unchanged |
| 5 | Retire Arm-side Sail material from the gate | ISA-15, 16 | S + S | "Sail bridges" job gone or under 10 minutes; claims reworded |
| 6 | Cryptographic units, lemma rung, observations | ISA-12, 13 | L + M–L | SHA-256 and CRC units proven; leakage theorem decided |
| 7 (1.x) | RV64 model; litmus port; then system state, full memory model, native validator, IEEE floats, notation | ISA-14, 17–23 | S to XL | per item |

Stages 0–5 are the v1 cut for this area: two L items, five M items and the small ones. ISA-10 and ISA-11 are P1 within them; everything else in those stages is P0.

**Retirement order for the Sail trees:**

| Order | What | Precondition |
| --- | --- | --- |
| 1 | `spec/sail` decoder classification and partition (`decoder_*`, `copy_decoder_source_pages.py`, the 833 KB source) and `spec/lean/Oak/ArmDecoder*` | ISA-05 table theorems and ISA-07; can leave the per-PR gate immediately (ISA-10) |
| 2 | `spec/sail/repros`, the guarded-generator rebuild, `return_execution*` regeneration | with 1, or archived with 4 |
| 3 | `spec/sail/lean` bridges, `arm_primitives.sail`, `scalar_execution*`, `Oak.ArmASL` | ISA-06 green at a recorded commit, ISA-08, ISA-11 |
| 4 | `spec/lean-sail433`, `spec/lean-sail429` (RV64 fetch/step/entry on two Lean versions) | ISA-17, or earlier by declaring RV64 evidence nightly-only (Q4) |
| 5 | `spec/lean-sail` and `TestRV64SailDifferential` | ISA-17 (`riscv-arch-test` and QEMU agree with the model) |
| 6 | `spec/sail` STR, `MemSingle`, syndrome and Lem trace material | ISA-18 (system state), or archived under Q7 |
| 7 | `spec/litmus`, the herd job, the CAT pins | ISA-14 for the scalar cases; ISA-19 for the two VMSA cases |

**Risks**

1. **Prover capacity.** Rotate-and-add and multipliers exceed the diagram budget; the certificate rung was at its limit on four SHA-256 rounds. Mitigation: lemma rung, value-level theorems, term-level shortcuts first.
2. **Weaker stated ground.** Without Sail the claim is "validated against hardware", not "proved against Arm's text". The maintainer has to accept the wording (Q1).
3. **Circular evidence.** After ISA-08 the bridge theorems compare the model with itself; they must be archived at the commit where they last meant something. The standing check from then on is the silicon differential (565 bodies today, widened by ISA-11).
4. **Scope creep.** The full A64 table is thirty times the emitted subset. Everything outside the model stays encodable and `trusted`, or refused under `--verified`; the model grows by demand.
5. **Floating point.** IEEE semantics in Oak is an XL item; v1 keeps arithmetic uninterpreted with the hardware differential.
6. **`UNPREDICTABLE` and implementation-defined behaviour.** Hardware cannot arbitrate it; the decoder must exclude it and the law file must say which words are excluded.
7. **Trusted base shift.** The model is compiled through the C lane to build the emulator and is lowered by the prover; both become part of the trusted base in place of Lean and Sail. State it in `126-verification-chain.md`.
8. **Licensing** of the generated tables (F7).
9. **Speed regressions** if the derived terms are larger than the hand-written ones; ISA-08's acceptance test bounds it at 10%.

---

## Outside my scope

- **O1. `oak build --native --target linux/riscv64` fails on a program that calls `math.log`.** CONFIRMED, reproduces at head; the C lane for RV64 and the native lane for arm64 build the same program.

  ```oak
  package main
  import("math")
  main: (): i32 = math.log(2.0) > 0.5 ? { i32(0) } | { i32(1) }
  ```
  ```
  $ $OAK build --native --target linux/riscv64 -o out.rv64 .
  native failed:
  error[OAK-0000]: native backend: the checker refuses the lowering of math.log: math.log:127: write to a0, which is neither bound, the result register a0, nor a declared clobber
  ```
  Building my wider program as an object showed the same refusal for `math.log2`, `math.pow` and `math.sinh`. It fails closed, but the message names `a0` as both the offender and the result register for a function returning a float.

- **O2. `oak build --native --target linux/arm64 -o x.o` fails for any program with a constant table.** CONFIRMED, reproduces at head; the executable build of the same program succeeds.

  ```oak
  TABLE: [8]u32 = [8]u32{ 3, 1, 4, 1, 5, 9, 2, 6 }
  pick: (i: u32): u32 = TABLE[i & u32(7)]
  main: (): i32 = pick(u32(4)) == u32(5) ? { i32(0) } | { i32(1) }
  ```
  ```
  $ $OAK build --native --target linux/arm64 -o out.o .
  <inline asm>:17:3: error: unrecognized instruction mnemonic, did you mean: adr, adrp?
     17 |   adrl x9, oak_data_TABLE
  oak build: C compilation for linux/arm64 failed (/opt/homebrew/bin/zig cc --target=aarch64-linux-musl): exit status 1
  ```
  Oak's `adrl` pseudo-instruction is passed to the C compiler's assembler unexpanded on the object path. The `import(std)` prelude built this way fails with 20 such errors.

- **O3.** Building my wider program as an arm64 object also ended in `program.c:22729:45: error: expected expression`. SUSPECTED: seen once with `OAK_VERIFY_ONLY=__none__` set and not reduced; it may be the known catch-all-arm C backend bug.

- **O4.** The parse error for a type written `bits(5)` includes "unknown REPL command: bits (valid: exit, quit, help, …)" in a file compilation. CONFIRMED at snapshot and head (`printf 'f: (x: bits(5)): bits(5) = x\nmain: (): i32 = 0\n' > c.oak && $OAK vet c.oak`).
