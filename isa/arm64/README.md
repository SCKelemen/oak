# `isa/arm64` — Native AArch64 (ARMv8-A A64) Instruction Model in Oak

`isa/arm64` is the pure-Oak instruction model for Stream E (`E3` 100% census
closure, `N3`, `E4a`, `E4b`, and the `E5` decoder-driven single-source bridge
prototype; Gate G17 — see `docs/notes/v1-roadmap-2026-12/instruction-models.md`
and `asm/census/README.md`). Every encoding bit layout and semantic rule is
written cleanly from first principles against the public ARMv8-A A64
architecture — no restricted vendor XML is copied here.

## Package Layout

| File | Role |
| --- | --- |
| `oak.mod` | Oak module manifest (`module github.com/sckelemen/oak/isa/arm64`). |
| `state.oak` | Full user-level architectural state (`Flags`, `Vec128`, `Cond`, `Reg`, `State` covering `X0`–`X30`, `SP`, `PC`, `NZCV`, and `V0`–`V31`), `AddWithCarry` (64/32-bit), `cond_holds`, extension helpers, branchless GP & SIMD register-file accessors, the 43-class algebraic `Insn` ADT, `DecodeResult`, `StepResult`, and named per-mnemonic constructors. |
| `encode.oak` | Pure, total per-class encoders (`encode_*`) across all 43 integer, control, memory, NEON, and scalar FP classes, plus unified `encode(insn: Insn): u32`. |
| `decode.oak` | Pure, total per-class fixed-bit predicates (`is_*`) and unified `decode(word: u32): DecodeResult` with strictly pairwise-disjoint class masks across all 43 classes. |
| `step.oak` | Direct pure scalar integer value functions (`eval_*`), `DecodeBitMasks` and `UBFM`/`SBFM`/`BFM` bitfield semantics, effective memory address calculation (`effective_addr` including FP/SIMD loads & stores), full architectural state transition `step_scalar(st: State, insn: Insn): State`, and encoded-word step `step_word(st: State, word: u32): StepResult` (E4b). |
| `fp_neon.oak` | Bit-precise 128-bit NEON vector semantics (`cnt`, `addv`, `addp`, `cmeq`, `dup`, `ext`, `movi`, `sshr`, `tbl`, `umaxv`, `uminv`, `uaddlv`, `umin`, `umax`, `umov`, `uqsub`, `uqadd`, `ushr`, vector `add`/`sub`/`and`/`bic`/`orr`/`orn`/`eor`), scalar IEEE-754 floating-point semantics (`fmov`, `fabs`, `fneg`, `fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`, bit-exact `fcmp`, `fcvt`, `fcvtzs`, `fcvtzu`, `ucvtf`, `scvtf`), and architectural state step functions for all 13 computational FP/NEON classes. |
| `laws.oak` | Native Oak `theorem` declarations discharged cold by `oak prove`: universal pairwise disjointness across all 43 classes (903 class pairs over all `2^32` words), symbolic encode-decode round-trip theorems for all 43 classes, condition-code/NZCV/GP & vector register-file laws, NEON & FP algebraic identities, and decoded-word E4b semantic equivalence theorems. |
| `intrinsics_laws.oak` | `N3` native Oak `theorem` declarations tying Oak's `arm64.*` scalar intrinsics (`rev32`, `rev64`, `rbit32`, `rbit64`, `clz32`, `clz64`, `cnt32`, `cnt64`, `rorv32`, `rorv64`, `umulh`), scalar `simd.*` helpers, and NEON reductions (`cnt`, `uaddlv`, `umaxv`, `uminv`, `addv`, `addp`) directly to `isa/arm64` value and decoded-word semantics. |
| `model.go` | Reusable production Go API (`Model()`, `ParseSpec()`, `DecodeWord()`, `EncodeInsn()`, `ModeledMnemonics()`) embedding `state.oak`, `encode.oak`, `decode.oak`, `step.oak`, and `fp_neon.oak` via `//go:embed` (parsed once with `sync.Once`) with all 43 pairwise-disjoint instruction classes. |
| `verify_bytes.go` | Production E4b/E5 encoded-bytes verifier (`ExtractSemantics()`, `VerifyEncodedWords()`, `VerifyEncodedWordsWith()`) decoding raw 32-bit A64 machine words through `isa/arm64`, instantiating semantics directly from `isa/arm64`'s Oak AST (including GP/FP stack frames, callee-saved preservation, acyclic branches, scalar FP, and NEON), and deciding full-domain equivalence against Oak bodies without hand-coded Go instruction semantics. |
| `bridge_test.go` | Automated Go verification suite: `oak prove` law check (99/99 decided), 365-instance assembler encoding equivalence across all 43 classes, mechanical 100% census coverage verification over all 260 darwin / 261 linux forms, E4a production verifier bridge (71 integer + 6 direct unguarded UDIV/SDIV edge units + 36 FP/NEON units + 4 NEON `arm64.*` & 11 `simd.*` runtime checks + negative mutations), E4b encoded-word equivalence (+ 1-bit flip refutation), and real `darwin/arm64` hardware differential suites (91 integer + 71 NEON/FP sequences). |
| `div_edge_test.go` | Dedicated `#1317` `UDIV`/`SDIV` edge-case suite across all 3 layers (64-bit & 32-bit `divisor == 0 -> 0` and `INT_MIN / -1 -> INT_MIN`): real `darwin/arm64` hardware silicon differential, E4a production `asm.Verify` + E4b/E5 `VerifyEncodedWords` over unrestricted full domains (+ negative edge-case mutations rejected as `VerdictMismatch`), and universal `oak prove` theorems on encoded `step_word`. |
| `e5_bridge_test.go` | Production `DecodeWord` vs compiled `decode.oak` agreement test (1,152 words), E5 single-instruction (84/84) & multi-instruction (6/6) decoder-driven AST extraction (+ 8 negative single-source AST mutations), and `VerifyEncodedWords` over 49 real compiler-lowered `darwin/arm64` functions from `stdlib/bits`, `stdlib/endian` helpers, and scalar/branchless/FP code with 1,118/1,118 exhaustive single-bit flip rejections. |
| `n4_guard_test.go` | `N4` enforcement guard (`instruction-models.md` row N4): parses `asm/{verify,isa_semantics,verify_float,verify_vector}.go` via `go/parser` + `go/ast` (read-only), cross-references against `asm/census/{darwin,linux}-arm64.txt`, and asserts 100% of census-emitted mnemonics handled by `asm`'s verifier have decode + encode + semantics in `isa/arm64/`. |

## Census Coverage (`asm/census`)

Mechanically verified against the committed native-lane census lists (`#1298`) by
assembling every census form via `asm.EncodeInstruction` and round-tripping every
machine word through `isa/arm64.decode` and `isa/arm64.encode`:

- **`darwin/arm64` (`asm/census/darwin-arm64.txt`)**: **88 / 88 mnemonics (100.00%)**, **260 / 260 forms (100.00%, 100.00% of 2,497,211 emitted occurrences)**
- **`linux/arm64` (`asm/census/linux-arm64.txt`)**: **89 / 89 mnemonics (100.00%)**, **261 / 261 forms (100.00%, 100.00% of 2,498,534 emitted occurrences)**

## Running Verification

```sh
gofmt -s -w isa/arm64/
go vet ./isa/arm64/...
go test -v -count=1 ./isa/arm64/...
```
