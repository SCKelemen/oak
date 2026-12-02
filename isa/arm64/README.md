# `isa/arm64` — Native AArch64 (ARMv8-A A64) Instruction Model in Oak

`isa/arm64` is the foundational pure-Oak instruction model for Stream E
(`E3`, `E4a`, `E4b`, Gate G17; see `docs/notes/v1-roadmap-2026-12/instruction-models.md`
and `asm/census/README.md`). Every encoding bit layout and semantic rule is
written cleanly from first principles against the public ARMv8-A A64
architecture — no restricted vendor XML is copied here.

## Package Layout

| File | Role |
| --- | --- |
| `oak.mod` | Oak module manifest (`module github.com/sckelemen/oak/isa/arm64`). |
| `state.oak` | Architectural user state (`Flags`, `Cond`, `Reg`, `State`), `AddWithCarry` (64/32-bit), `cond_holds`, extension helpers, branchless register-file accessors, the 27-class algebraic `Insn` ADT, `DecodeResult`, `StepResult`, and named per-mnemonic constructors. |
| `encode.oak` | Pure, total per-class encoders (`encode_*`) and unified `encode(insn: Insn): u32`. |
| `decode.oak` | Pure, total per-class fixed-bit predicates (`is_*`) and unified `decode(word: u32): DecodeResult` with strictly pairwise-disjoint class masks. |
| `step.oak` | Direct pure scalar value functions (`eval_*`) for E4a verifier bridging, `DecodeBitMasks` and `UBFM`/`SBFM`/`BFM` bitfield semantics, effective memory address calculation (`effective_addr`), full architectural state transition `step_scalar(st: State, insn: Insn): State`, and encoded-word step `step_word(st: State, word: u32): StepResult` (E4b). |
| `laws.oak` | 49 native Oak `theorem` declarations discharged cold by `oak prove`: universal pairwise disjointness across all 27 classes (`2^32` words), symbolic encode-decode round-trip theorems for every class, condition-code/NZCV/register-file algebraic laws, and decoded-word E4b semantic equivalence theorems (`max_u64`, `abs_i64`, `clamp_u32`, `mix4_u64`, `popcount_step`). |
| `bridge_test.go` | Automated Go verification suite: `oak prove` law check, 255-instance assembler encoding equivalence, 71-unit E4a production verifier bridge (+ negative mutation checks), E4b encoded-word equivalence (+ 1-bit flip refutation), census coverage report, and `darwin/arm64` hardware differential testing against real silicon (`x0..x3` + `NZCV`). |

## Census Coverage (`asm/census`)

Measured against the committed native-lane census lists (`#1298`):

- **`darwin/arm64` (`asm/census/darwin-arm64.txt`)**: **61 / 88 mnemonics**, **192 / 260 forms** (**98.24%** of 2,497,211 emitted instruction occurrences)
- **`linux/arm64` (`asm/census/linux-arm64.txt`)**: **62 / 89 mnemonics**, **193 / 261 forms** (**98.24%** of 2,498,534 emitted instruction occurrences)

Modeled classes cover 100% of scalar integer arithmetic, logical (shifted register and bitmask immediate), extended register, shifts/bitfields/extract, multiply/divide/high-multiply, bit-manipulation (`rbit`/`rev`/`rev32`/`rev16`/`clz`/`cls`), conditional select/compare (`csel`/`csinc`/`csinv`/`csneg`/`ccmp`/`ccmn`), branches/control (`b`/`bl`/`b.cond`/`cbz`/`cbnz`/`tbz`/`tbnz`/`br`/`blr`/`ret`/`nop`/`brk`/`svc`/`dmb`/`adr`/`adrp`), and integer load/store/pair/ordered-exclusive encodings (`ldr`/`str`/`ldrb`/`strb`/`ldrh`/`strh`/`ldrsw`/`ldrsb`/`ldrsh`/`ldur`/`stur`/pre/post/reg-offset/`stp`/`ldp`/`ldar`/`stlr`/`ldxr`/`ldaxr`/`stxr`/`stlxr`).

Remaining scope for the next slice: the 27 scalar floating-point and NEON vector mnemonics (`addp`, `addv`, `cmeq`, `cnt`, `dup`, `ext`, `fabs`, `fadd`, `fcmp`, `fcvt`, `fcvtzs`, `fcvtzu`, `fdiv`, `fmov`, `fmul`, `fneg`, `fsqrt`, `fsub`, `movi`, `sshr`, `tbl`, `ucvtf`, `umaxv`, `umin`, `umov`, `uqsub`, `ushr`) and FP/SIMD variants of `add`/`and`/`eor`/`orr`/`ldr`/`str`/`ldp`/`stp` (68 forms).

## Running Verification

```sh
go vet ./isa/arm64/...
go test -v -count=1 ./isa/arm64/...
```
