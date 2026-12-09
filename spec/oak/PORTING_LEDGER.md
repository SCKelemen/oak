# Lean-to-Oak Porting Ledger (Stream C0 / Gate G15)

Machine-parseable inventory of the Lean proof categories under `spec/lean/Oak/`
and their native Oak theorem suites under `spec/oak/` and `isa/arm64/`,
verified by `spec_porting_ledger_test.go`.

## Live Inventory Summary

| Corpus | Modules / Suites | Theorems |
| --- | ---: | ---: |
| `spec/lean/Oak/Stdlib/` (stdlib extracted & law modules) | 281 | 5976 |
| `spec/lean/Oak/*.lean` (core language, native backend, prover/SAT/LRAT) | 504 | 5608 |
| `spec/lean/Oak/ArmDecoder*/` (generated ARM decoder batches) | 442 | 4756 |
| **Total `spec/lean/Oak/`** | **1227** | **16340** |
| `spec/oak/stdlib_*/` (native stdlib law packages) | 14 | 295 |
| `spec/oak/*.oak` (native core & language law suites) | 22 | 312 |
| `isa/arm64/*laws.oak` (native AArch64 ISA & N3 intrinsic laws) | 2 | 99 |
| **Total native Oak suites** | **38** | **706** |

## 1. Standard Library Laws (`spec/lean/Oak/Stdlib/`)

| Area | Lean Modules | Native Oak Suite | Native Theorems | State | Notes |
| --- | --- | --- | ---: | --- | --- |
| `stdlib/bits` | `Stdlib/BitsLaws.lean`, `Stdlib/BitsInstructions.lean`, `Stdlib/BitsRealization.lean`, `Stdlib/BitsExtracted.lean` | `spec/oak/stdlib_bits` | 80 | partial | 4 Lean modules (162 theorems); portable bodies vs AArch64 instructions, rotations, popcount, bit-len, multiword add/sub decided natively; 64-bit `umulh` general proof remains in Lean. |
| `stdlib/endian` | `Stdlib/EndianLaws.lean`, `Stdlib/EndianExtracted.lean` | `spec/oak/stdlib_endian` | 18 | ported | 2 Lean modules (12 theorems); full-width u16/u32/u64 LE/BE round trips, cross-endian swap involutions, byte placement, and non-wrapping OOB failure atomicity all decided natively. |
| `stdlib/bitset` | `Stdlib/BitsetLaws.lean`, `Stdlib/BitsetExtracted.lean` | `spec/oak/stdlib_bitset` | 16 | partial | 2 Lean modules (14 theorems); full-u32 `storage_bytes` bounds/monotonicity, bounded `set`/`contains`/`clear` algebra, disjointness, tail-bit `count_ones`, error precedence, failure atomicity, and `bitset_algebra` FlagBits decided natively; unbounded-array `count_exact` remains in Lean. |
| `stdlib/bytes` | `Stdlib/BytesLaws.lean`, `Stdlib/BytesOrderLaws.lean`, `Stdlib/BytesOrderWords.lean`, `Stdlib/BytesExtracted.lean` | `spec/oak/stdlib_bytes` | 18 | partial | 4 Lean modules (52 theorems); full-u32 `range_fits` exactness, bounded `equal`, `copy_into`/`copy_at`/`move_within` round-trip and failure atomicity, `fill`, `find`/`find_last`, and `order` laws decided natively; unbounded-view SIMD loops remain in Lean. |
| `stdlib/buffer` & `bufio` | `Stdlib/BufferLaws.lean`, `Stdlib/BufferExtracted.lean`, `Stdlib/BufioLaws.lean`, `Stdlib/BufioExtracted.lean` | `spec/oak/stdlib_buffer` | 11 | partial | 4 Lean modules (35 theorems); full-u32 cursor accounting, FIFO `append`/`peek_into`/`read_into`/`compact`/`reset`, failure atomicity, and sticky `Builder` laws decided natively; `bufio` streaming laws remain in Lean. |
| `stdlib/cmp` | `Stdlib/CmpLaws.lean`, `Stdlib/CmpExtracted.lean`, `Stdlib/ComparatorCheckLaws.lean`, `Stdlib/ComparatorCheckExtracted.lean` | `spec/oak/stdlib_cmp` | 56 | ported | 4 Lean modules (96 theorems); integer total order, `Ordering` algebra, `min`/`max`/`clamp` lattice, and IEEE `total_f32`/`total_f64` order decided natively. |
| `stdlib/rings` | `Rings.lean` | `spec/oak/stdlib_rings` | 7 | ported | Concurrent MPSC/MPMC/SPSC capacity and wrap-around handshake laws decided natively over `stdlib/rings.oak`. |
| `stdlib/varint` & `protobuf` | `Stdlib/VarintLaws.lean`, `Stdlib/VarintExtracted.lean`, `Stdlib/ProtobufLaws.lean`, `Stdlib/ProtobufExtracted.lean` | `spec/oak/stdlib_varint` | 7 | partial | 4 Lean modules (83 theorems); u16 varint round trip and full-width i32/u32/i64/u64 ZigZag inverses decided natively; protobuf wire codec laws remain in Lean. |
| `stdlib/strconv` | `Stdlib/StrconvRoundtripLaws.lean`, `Stdlib/StrconvParseLaws.lean`, `Stdlib/StrconvDecimalLaws.lean`, `Stdlib/StrconvHexLaws.lean`, `Stdlib/StrconvSignedLaws.lean` | `spec/oak/stdlib_strconv` | 10 | partial | 10 Lean modules (133 theorems); exhaustive u8/i8/u16/i16 decimal/hex/binary round trips and short-buffer atomicity decided natively; 32/64-bit parsing loops remain in Lean. |
| `stdlib/encoding` | `Stdlib/EncodingLaws.lean`, `Stdlib/Base64Laws.lean`, `Stdlib/Base32Laws.lean`, `Stdlib/PercentLaws.lean` | `spec/oak/stdlib_encoding` | 3 | partial | 8 Lean modules (297 theorems); hex and base64 1- and 2-byte round trips decided natively; base32, strict decoders, and percent-encoding remain in Lean. |
| `stdlib/sort` & `pdqsort` | `Stdlib/SortLaws.lean`, `Stdlib/PdqsortLaws.lean`, `Stdlib/SortStableLaws.lean`, `Stdlib/SortSearchLaws.lean` | `spec/oak/stdlib_sort` | 2 | partial | 19 Lean modules (293 theorems); pair sort and binary search laws decided natively; general-length permutation and stability proofs remain in Lean. |
| `stdlib/strings`, `utf8`, `unicode`, `grapheme`, `normalize` | `Stdlib/Utf8Laws.lean`, `Stdlib/Utf8SequenceLaws.lean`, `Stdlib/StringsUtf8Laws.lean`, `Stdlib/Normalize17.lean`, `Stdlib/GraphemeExtracted.lean` | `spec/oak/stdlib_utf8` | 24 | partial | 21 Lean modules (218 theorems); full-u32 `is_scalar`/surrogate exclusion, `scalar_width` partition/monotonicity, full-u32 UTF-8/UTF-16/UTF-32 encode/decode round trips, Table 3-7 invalid/overlong/surrogate/above-max rejections, short-buffer atomicity, and ASCII case folding decided natively; unbounded SIMD stream validation and Unicode 17 tables remain in Lean. |
| `stdlib/slices`, `array_list`, `strided`, `tensor`, `stream` | `Stdlib/SlicesLaws.lean`, `Stdlib/ArrayListLaws.lean`, `Stdlib/StridedLaws.lean`, `Stdlib/TensorLaws.lean`, `Stdlib/StreamLaws.lean` | `spec/oak/stdlib_array_list` | 21 | partial | 15 Lean modules (182 theorems); bounded `ArrayList` push/pop LIFO, get/set, generic u32 elements, ordered insert/remove shifting, O(1) `swap_remove`, `clear`, and atomic Full/Empty/OutOfBounds rejection frames decided natively; unbounded slice/tensor/stream laws remain in Lean. |
| `stdlib/hash`, `blake3`, `sha256`, `random` | `Stdlib/HashLaws.lean`, `Stdlib/Sha256Laws.lean`, `Stdlib/Blake3AbsorbLaws.lean`, `Stdlib/RandomLaws.lean` | `spec/oak/stdlib_hash` | 22 | partial | 7 Lean modules (149 theorems); CRC-32C streaming concatenation, empty/zero vectors, GF(2) affine linearity, bit-serial Castagnoli polynomial table agreement, RFC 3720 check vector, SHA-256 `ch`/`maj`/`sigma0`/`sigma1`/`Sigma0`/`Sigma1` + short-output atomicity, and BLAKE3 ARX step bijectivity + order-8 message permutation decided natively; unbounded streaming hash and PRNG laws remain in Lean. |
| `stdlib/time` | `Stdlib/TimeCalendarLaws.lean`, `Stdlib/TimeRFC3339Laws.lean`, `Stdlib/TimeRoundtripLaws.lean`, `Stdlib/TimePeriodLaws.lean` | — | 0 | lean-only | 40 Lean modules (210 theorems); calendar arithmetic and RFC 3339 parser/formatter laws remain in Lean. |
| `stdlib/net`, `url`, `path`, `uuid` | `Stdlib/NetAddressByteLaws.lean`, `Stdlib/UrlLaws.lean`, `Stdlib/PathNameLaws.lean`, `Stdlib/UuidLaws.lean` | — | 0 | lean-only | 19 Lean modules (341 theorems); address, URL, path, and UUID codec/text laws remain in Lean. |
| `stdlib/crdt` | `Stdlib/CrdtLaws.lean`, `Stdlib/CrdtLattice.lean`, `Stdlib/CrdtSyncLaws.lean`, `Stdlib/CrdtSeqLaws.lean` | — | 0 | lean-only | 51 Lean modules (1611 theorems); refinement proofs over extracted CRDT state machines remain in Lean. |
| `stdlib/intrusive` | `Stdlib/IntrusiveListLaws.lean`, `Stdlib/IntrusiveTreeLaws.lean`, `Stdlib/IntrusiveHeap.lean`, `Stdlib/IntrusiveWheel.lean` | — | 0 | lean-only | 35 Lean modules (1176 theorems); intrusive data structure refinement proofs remain in Lean. |
| `stdlib/probabilistic_filters` | `Stdlib/ProbabilisticFiltersLaws.lean`, `Stdlib/ProbabilisticFiltersCuckooLaws.lean`, `Stdlib/ProbabilisticFiltersXorLaws.lean` | — | 0 | lean-only | 15 Lean modules (780 theorems); Bloom/Cuckoo/Xor/Fuse/Quotient filter proofs remain in Lean. |
| `stdlib/sync`, `atomic`, `canon`, `float`, `math`, `testing`, `io`, `regex` | `Stdlib/AtomicLaws.lean`, `Stdlib/SyncWordLaws.lean`, `Stdlib/CanonLaws.lean`, `Stdlib/MathLogReduction.lean`, `Stdlib/TestingPropertyLaws.lean` | — | 0 | lean-only | 17 Lean modules (132 theorems); synchronization, canonicalization, math, and testing helper laws remain in Lean. |

## 2. Core Language, Type System, Borrowing, Protocols & Effects

| Area | Lean Modules | Native Oak Suite | Native Theorems | State | Notes |
| --- | --- | --- | ---: | --- | --- |
| Machine arithmetic & shifts | `ArithmeticRefinement.lean`, `CheckedArithmeticRefinement.lean`, `Shifts.lean`, `IntegerDivision.lean` | `spec/oak/arithmetic.oak`, `spec/oak/constants.oak` | 33 | partial | Wrapping/checked arithmetic, shift bounds, and constant folding decided natively. |
| Floating-point semantics | `Floats.lean`, `FloatBits.lean`, `FloatBounds.lean`, `FloatOps.lean`, `FloatLoweringRefinement.lean` | `spec/oak/floats.oak` | 60 | partial | IEEE binary32/binary64 bit-level laws, NaN propagation, and total order decided natively. |
| Type lattice, shapes & generalization | `TypeLattice.lean`, `TypeLatticeRefinement.lean`, `RecordShape.lean`, `GeneralizationSafety.lean`, `Monomorphization.lean` | `spec/oak/lattice.oak`, `spec/oak/shapes.oak`, `spec/oak/generalization.oak`, `spec/oak/mono.oak` | 63 | partial | Finite lattice laws, structural shape checks, generalization, and monomorphization laws decided natively; meta-theoretic soundness remains in Lean. The order in which a variant's payload takes an instance's arguments under a constructor result (five laws of `mono.oak`) is stated in Oak alone: the Lean model's template has no result clause. |
| ADTs, sums, aggregate equality & patterns | `ADTSemantics.lean`, `AggregateEquality.lean`, `PatternAnalysis.lean`, `Exhaustiveness.lean` | `spec/oak/adts.oak`, `spec/oak/sums.oak`, `spec/oak/aggregate_equality.oak`, `spec/oak/patterns.oak` | 42 | partial | Exhaustiveness, sum/record equality, and pattern matching laws decided natively. |
| Extents, bounds, loops & quantifiers | `Extents.lean`, `ExtentsRefinement.lean`, `IndexBounds.lean`, `BoundedLoop.lean`, `Loops.lean` | `spec/oak/extents.oak`, `spec/oak/extents_lean.oak`, `spec/oak/loops.oak`, `spec/oak/quantifiers.oak`, `spec/oak/witnesses.oak` | 53 | partial | Finite extent guards, unrolled loops, bounded quantifiers, and witness checks decided natively; 4 linear-arithmetic extent laws remain in `extents_lean.oak`. |
| Effects, discharge & layout | `Effects.lean`, `EffectRows.lean`, `Discharge.lean`, `Layout.lean`, `RecordLayout.lean` | `spec/oak/effects.oak`, `spec/oak/discharge.oak`, `spec/oak/layout.oak` | 33 | partial | Effect-row discipline, discharge obligations, and layout alignment laws decided natively. |
| Protocols & state machines | `Protocol.lean`, `ProtocolClasses.lean`, `ProtocolConformance.lean`, `ProtocolQuorum.lean` | `spec/oak/protocols.oak`, `spec/oak/machines.oak` | 7 | partial | Seven protocol theorems decided natively via induction and reachable closure. The `paid`, `bounded`, and `never_stuck` declarations are invariants, verified separately by the protocol/machine invariant checker rather than counted as theorems. |
| Borrowing, regions & memory models | `Borrowing.lean`, `BorrowRegions.lean`, `RegionLifetime.lean`, `HappensBefore.lean`, `MemoryOrder.lean`, `SequentialConsistency.lean` | — | 0 | lean-only | Borrow-checker soundness and weak memory models remain in Lean (borrow certificates planned in C4). |

## 3. Native Backend, Assembler, Intrinsics & Target Encodings

| Area | Lean Modules | Native Oak Suite | Native Theorems | State | Notes |
| --- | --- | --- | ---: | --- | --- |
| AArch64 ISA encoding & semantics | `AArch64Encoding.lean`, `AArch64BitwiseFunction.lean`, `AArch64ControlFlow.lean`, `AArch64Memory.lean`, `ArmASL.lean` | `isa/arm64/laws.oak`, `isa/arm64/intrinsics_laws.oak`, `spec/oak/intrinsics.oak` | 120 | partial | 83 AArch64 ISA decode/encode/step laws in `isa/arm64/laws.oak` + 16 N3 intrinsic laws in `isa/arm64/intrinsics_laws.oak` (100% of darwin/linux `asm/census`) plus 21 intrinsic laws in `spec/oak/intrinsics.oak` decided natively; 146 backend Lean modules (1706 theorems) cover full assembler and ABI refinement. |
| ARM decoder classification & partition batches | `ArmDecoderClassification`, `ArmDecoderPartition` | — | 0 | lean-only | 442 generated batch modules (4756 theorems) verifying Sail/ASL decoder partition tables. |
| RISC-V & WebAssembly backends | `RiscV.lean`, `RiscVBitwiseFunction.lean`, `SailRiscVBridge.lean`, `WasmEncoding.lean`, `WasmExecution.lean`, `WasmCoreModule.lean` | — | 0 | lean-only | RV64 and Wasm assembler/module refinement proofs remain in Lean (C5). |
| Native ABI, layout, ELF & optimization passes | `Assembler.lean`, `AssemblerSemantics.lean`, `MinimalELF.lean`, `ObjectLayout.lean`, `StrengthReduction.lean` | — | 0 | lean-only | Linker, ELF, call-state ABI, and optimizer proofs remain in Lean (C5). |

## 4. Prover, SAT, LRAT, CNF & BDD Models

| Area | Lean Modules | Native Oak Suite | Native Theorems | State | Notes |
| --- | --- | --- | ---: | --- | --- |
| LRAT checker soundness & native kernels | `RupCheck.lean`, `LRATRUPSoundness.lean`, `LRATFormulaBinding.lean`, `LRATCheckerExtracted.lean`, `LRATNativeRefinement.lean` | — | 0 | lean-only | 36+ LRAT Lean modules anchor `prove/solver/lrat.oak` and `internal/lrat` soundness (kept as offline kernel anchor per Q1/D1). |
| SAT solver internals | `SATModelSoundness.lean`, `SATWatchSemantics.lean`, `SATPropagationExtracted.lean`, `SATBacktrack.lean` | — | 0 | lean-only | Untrusted CDCL search internals; SAT verdicts are independently certified by LRAT checkers (Gate G14). |
| CNF & Tseitin translation | `TseitinCNF.lean`, `CNFEmission.lean`, `CNFReplayCertificate.lean`, `ScalarTranslation.lean` | — | 0 | lean-only | Clause encoding and scalar translation proofs (201 total prover/SAT/LRAT/CNF/BDD Lean modules, 1964 theorems). |
| BDD unique table & apply internals | `BDDUnique.lean`, `BddApplyReturn.lean`, `BddCache.lean`, `BddComplement.lean` | — | 0 | lean-only | Diagram engine internals; diagram verdicts are independently certified by Bryant-Heule ER-LRAT certificates (`prove/cert_diagram.go`, Gate G14). |
