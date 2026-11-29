# Standard library: verification and performance status

One row per package. Every cell was derived from the tree on the date in the
footer, not from prose: test names come from `grep '^func Test'` over
`compiler/*_test.go`, Oak test names from the `Property*`/`Test*`/`Sim*`
declarations under `examples/`, theorem names from the Lean files, and the
ratios from the tables in `benchmarks/stdlib/RESULTS.md` and
`benchmarks/kernels/RESULTS.md`. When this file and a README paragraph
disagree, the file that was checked against the tree more recently wins;
fix the other.

## Legend

- **Go e2e**: files under `compiler/` whose tests compile the package through
  the C backend (and, where noted, the interpreter) and execute the result.
- **Oak tests**: `oak test` targets under `examples/` — choice-tape
  properties (`Property*`), deterministic simulations (`Sim*`), unit
  tests (`Test*`), fuzz entries (`Fuzz*`).
- **Oracle**: what the tests compare against beyond hand-written
  expectations — a Go standard-library package, a published conformance
  file, a reference implementation written for the test, or a Go
  transliteration of the same rules.
- **Extraction**: the package's Lean image produced by `oak build --lean`
  and committed under `spec/lean/Oak/Stdlib/` with the drift test
  `compiler/lean_stdlib_extract_test.go`; "—" means the package uses
  constructs the extractor still fails closed on (`docs/spec/95-extraction.md`
  section 4).
- **Universal**: theorems proved for every input (of the stated shape)
  about the extraction, or about a hand-written model where the row says so.
- **Decided**: facts the Lean kernel evaluates on specific inputs (vectors,
  adversarial cases); evidence, not a proof of the general law.
- **Remaining**: laws stated in the docs but not proved, and known gaps.
- **Faithful**: covered by `compiler/lean_stdlib_faithful_test.go`, which
  runs the committed extraction and the compiled program on one corpus and
  compares them byte for byte (the executable complement of the drift test),
  or by a separately named scoped correspondence test in the package row.
- **Benchmarks**: workload names from `benchmarks/stdlib/` and the Oak / Go
  time ratio from the most recent table in `RESULTS.md` (below 1× is faster
  than Go); `kernels:` refers to `benchmarks/kernels/RESULTS.md`, which
  compares against Rust as well.

## The table

The new experimental crypto foundation is tracked separately in
[CRYPTO.md](CRYPTO.md): HMAC-SHA-256 and HKDF-SHA-256 have RFC vectors and
Go differential tests (`compiler/e2e_crypto_test.go`), and `crypto/subtle`
has byte-equality tests. None yet has extraction/refinement, constant-time,
secure-erasure, or ARM64/RV64 machine proof closure. The independent Tamarin
DH/ACME models under `spec/tamarin/crypto` do not prove those implementations.

| Package | Go e2e | Oak tests | Oracle | Extraction | Universal | Decided | Remaining | Faithful | Benchmarks (Oak / Go) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `std` prelude (`Option`/`Result`, ring, intrusive lists/queues, splice, min-heap, deque, ID pool) | `e2e_stdlib_test.go`, `e2e_stdlib_collections_test.go`, `e2e_stdlib_splice_test.go`, `e2e_stdlib_heap_test.go`, `e2e_stdlib_deque_id_test.go` | — | sequence/array/occupancy models written in the tests | — | — | — | no laws stated; ring and remaining collection contracts are model-tested only | as callees only | — |
| `bits` (counts, rotation, reversal, powers of two, carry/borrow/wide product on `u8`..`u64`) | `e2e_stdlib_bits_package_test.go` (`TestE2EStdlibBitsPackage`, `…Exhaustive`, `…Native`, `…Freestanding32`, `…Namespace`; compiled at `-O0`/`-O1`/`-O2` and interpreted), `TestStdlibBitsArm64InstructionSelection` | — | Go `math/bits`: located boundary assertions, every `u8` and `u16` operand, 100,000 structured random samples by checksum | `BitsExtracted.lean` | `BitsLaws.lean` (133 theorems): `*_spec` equalities with `BitVec.cpop`/`clz`/`ctz`/`reverse`/`rotateLeft`/`rotateRight` at all four widths; `count_ones_*_complement`, `*_bounds`, `*_zero`; `rotate_*_left_right`, `_multiple`, `_add`, `_eq_left_neg`; `reverse_*_involutive` and count exchanges; `is_power_of_two_*_spec`, `next_power_of_two_*_least`/`_overflow`/`_fixed`; `add_carry_*_exact`, `sub_borrow_*_exact`, `mul_wide_*_exact` over `Nat`. `spec/oak/stdlib_bits`: 61 theorems decided by `oak prove`, including the `CNT`/`CLZ`/`RBIT`/`REV` instruction equalities | — | population-count invariance under rotation at 32 and 64 bits and additive composition of right rotations (SAT budget); no proof of the C backend path or of the C compiler's instruction selection; no `umulh` realization; RV64 native lane not exercised | `TestLeanStdlibBitsFaithful` (148 cases, extraction against `math/bits`); native AArch64 lane proves all 45 units equal to their Oak bodies | `bits/count_ones` 0.33×, `bits/zeros` 0.61×, `bits/reverse` 1.09×, `bits/rotate` 1.09×, `bits/carry` 1.24×, `bits/mul_wide` 1.96× (Apple clang 21 `-O2`; `bits/mul_wide` 0.92× with LLVM 23, which selects `umulh`) |
| `bytes` (ranges, copy/move/fill, equality, ordering, search) | `e2e_stdlib_bytes_package_test.go` (`TestE2EStdlibBytesPackage`, `…AgreesWithFlatPrelude`), `lean_stdlib_bytes_copy_test.go` (`TestE2EStdlibBytesCopyFrames`; compiled and interpreted) | — | independent Go copy/range oracle, direct boundary expectations, and agreement with the compatibility surface | `BytesExtracted.lean` | `BytesLaws.lean`: range edges and exact nonwrapping range guard; atomic short/offset-copy rejection and move rejection when the destination starts past the logical end over arbitrary arrays; successful `copy_into`/`copy_at` contents, size, and full destination frames for in-domain lengths and sufficient fuel; length mismatch, first mismatch/match or exhaustion with fuel through the stopping position, and empty copy/search/compare; `order_at_stop` (lexicographic `Ordering` at the first differing index), `order_reflexive`, `order_empty`, and `compare_eq_order` | — | successful-move contents/frames, other move-rejection cases, antisymmetry and transitivity of `order` over arbitrary arrays, and implementation refinement remain open | scoped copy correspondence: `lean_stdlib_bytes_copy_test.go` | [ARM64 scan timings](../benchmarks/native/README.md#byte-search-and-equality-on-arm64) (before/after) |
| `bitset` (bounded logical bits over caller bytes) | `e2e_stdlib_bitset_package_test.go` (`TestE2EStdlibBitsetPackage`, `…AgreesWithFlatPrelude`; compiled and interpreted), `e2e_stdlib_bits_endian_test.go` (`TestE2EStdlibBitset`, `…Bounds`) | — | generated byte-array model over logical sizes 0, 1, 7, 8, 9, 63, 64, 65; direct boundary expectations | `BitsetExtracted.lean` | `BitsetLaws.lean`: `storage_bytes_zero`, `storage_bytes_max`, `set_short_atomic`, `contains_short`, `count_short`, `set_out_of_range_atomic`, `count_zero` | — | successful read-after-set, preservation of every other bit, and exact logical counting are not yet universally proved; no implementation refinement | no | — |
| `endian` (fixed-width LE/BE integer codecs) | `e2e_stdlib_endian_package_test.go` (all twelve qualified functions, compiled and interpreted; flat agreement and namespace isolation), `e2e_stdlib_bits_endian_test.go` (Go `encoding/binary` differential) | — | exact Go encoding fixtures and direct boundary/storage-frame expectations | `EndianExtracted.lean` | `EndianLaws.lean`: all six rejected-write variants preserve arbitrary storage; rejected read; representative LE/BE results | — | universal round trips and successful destination frames; scalar-to-target-load/store refinement | no | — |
| `strconv` (integer text: decimal, hex, binary; format, parse, scan) | `e2e_stdlib_strconv_package_test.go` (`TestE2EStdlibStrconvPackageParse`, `…Format`, `…Exhaustive`, `…AgreesWithFlatPrelude`; compiled and interpreted) | `testing/strconv_test.oak`: `PropertyStrconvU64RoundTrip`, `PropertyStrconvI64RoundTrip`, `FuzzStrconvParse`; `spec/oak/stdlib_strconv`: ten theorems decided over all 8- or 16-bit cases | Go `strconv` (rendering of every formatted value; parse results wherever the grammars coincide) and an arbitrary-precision statement of the parse contract held to it; a division-per-digit reference in the fuzz target | `StrconvExtracted.lean` | `StrconvDecimalLaws.lean`: `decimal_len_u64_spec`, `format_u64_exact`, `format_u64_written`, maxima; `StrconvScanLaws.lean`: `scan_decimal_spec`; `StrconvParseLaws.lean`: `parse_u64/u32/u16/u8_spec`; `StrconvRoundtripLaws.lean`: `format_parse_u64/u32/u16/u8`; `StrconvSignedLaws.lean`: `format_i64_negative`, `format_i64_nonneg`, `parse_i64/i32/i16/i8_spec`, `magnitude_toInt_neg`; `StrconvSignedRoundtripLaws.lean`: `format_parse_i64/i32/i16/i8`; `StrconvRadixLaws.lean`: `radix_len_spec`, `format_radix_exact`; `StrconvHexLaws.lean`: `scan_hex_spec`, `parse_hex_uN_spec`, `format_hex_uN_parse`, `format_hex_upper_uN_parse`; `StrconvEntryLaws.lean`: `scan_uN_spec`, `scan_iN_spec`, `scan_hex_uN_spec` | — | trap freedom of the emitted code is implied, not stated; no binary parser; padded forms; `bv_decide` in the signed round trips and the hex scan step | no | `strconv/format_u64` 0.91–0.94×, `strconv/format_i64` 0.89×, `strconv/parse_u64` 0.65–0.69×, `strconv/parse_i64` 0.54–0.56× (minima on a loaded machine; see RESULTS.md) |
| `buffer` (contiguous byte queue and value-state builder) | `e2e_stdlib_buffer_package_test.go` (qualified compiled/interpreted paths, failure frames, fluent builder, flat agreement and namespace isolation), `e2e_stdlib_buffer_test.go` (generated traces and builder optimization) | — | independent byte-queue model over 120 operations at capacities 1, 4, and 9 | `BufferExtracted.lean` | `BufferLaws.lean`: live/tail arithmetic, atomic full/short failures, reset, sticky append fixed points, finish outcomes | — | successful copy/compact frames, borrow-returning observation, and implementation refinement | no | builder single-byte constant chain compiles to the direct constant return on Linux amd64 |
| `array_list` (bounded generic vector over caller storage) | `e2e_stdlib_array_list_package_test.go` (qualified compiled/interpreted paths, all failure frames, generic `u8`/`u32`, flat agreement and namespace isolation), `e2e_stdlib_collections_test.go` (generated trace) | — | independent sequence model over 100 operations at capacities 1, 4, and 9 | `ArrayListExtracted.lean` (the `u8` instantiation) | `ArrayListLaws.lean`: cursor validation, atomic full/empty/OOB failures, clear | — | successful shift contents, other instantiations, resource-valued elements, and implementation refinement | no | — |
| `cmp` and the core `Ordering` (three-way comparison, minimum/maximum/clamp, the `Ordering` algebra, total and partial float orders) | `e2e_stdlib_cmp_package_test.go` (`TestE2EStdlibCmpPackage`, compiled and interpreted; `…OrderingIdentity`, `…RejectsFloatOperands`, `…InterpreterQuietsSignalingF32`), `e2e_stdlib_cmp_codegen_test.go` (branch-free instruction shapes on AArch64 with clang) | — | Go `cmp.Compare`, `min`, `max`, and `bytes.Compare`; an independent sign-magnitude totalOrder; IEEE comparison of Go floats; the `total_order` intrinsic | `CmpExtracted.lean` (integer templates at `u8`..`u64`, `i8`..`i64`) | `CmpLaws.lean`: for each integer type `compare` reflexive, `Equal`/`Less`/`Greater` exactly `=`/`<`/`>`, converse, antisymmetric, transitive, total; `minimum`/`maximum` commutative, associative, idempotent, operand bounds, ordered, absorbing; `clamp` as min-of-max, in range, fixing, idempotent, inverted bounds; `reverse` involution, `then` associative with `Equal` identity, `sign`, predicates; float total order over 32- and 64-bit patterns: key injective, equals key order, reflexive, `Equal` iff identical pattern, antisymmetric, transitive, total, lifted to `total_f32`/`total_f64`; binary32 agreement with `Oak.FloatBits.totalOrder` and refinement of IEEE `<` | `spec/oak/stdlib_cmp`: 56 theorems decided (bit level, or all 65,536 cases witnessed in the compiled program), including the 64-bit float order, agreement with `total_order`, and refinement of `<` | `partial_f32`/`partial_f64` (tested only), `u128` (tested only), binary64 refinement of `<` in Lean, native-backend branch-free three-way comparison, implementation refinement | no | [`cmp/*`](../benchmarks/stdlib/RESULTS.md) |
| `strings` (UTF-8, UTF-16/32 views, Latin-1, BOMs, search, split, builder, number text) | `e2e_stdlib_text_test.go`, `e2e_stdlib_text_encoding_test.go`, `e2e_stdlib_utf8_diff_test.go` | `testing/text_encoding_test.oak`: `PropertyLatin1RoundTrip`, `PropertyUtf16BytesRoundTrip`, `PropertyNumberRoundTrip`; `testing/arithmetic_test.oak`: `FuzzUtf8` | Go `unicode/utf8` (validity, count, first ill-formed offset, every decoded scalar on 1,440 inputs), `strconv`, `encoding/json` | `StringsExtracted.lean` (2,540 lines; the UTF-8 codec, folding, cursors; `is_valid_utf8` through `Oak.Utf8Exec`) | hand models, not the package: `Oak/Utf8Validity.lean` (`seq_yields_scalar`, `seq_length_canonical`, `seq_length_bounds`, `ascii_valid`, `valid_pieces_are_scalars`) states the UTF-8 validity the source gate and `utf8_validate` implement; `Oak/StrEncoding.lean` (`retag_preserves_units`, `retag_utf8_wf_iff`, `ascii_retag_utf8_wf`, `utf8_retag_ascii_needs_ascii`) the encoding retags | — | the package's own functions are unproved; extraction of strings is the blocker | yes (utf8_validate, utf8_count, decode scan on 36 valid/damaged/random inputs) | `strings/utf8_validate` 1.11×, `strings/utf8_scan` 1.63×, `strings/parse_u64` 0.71–0.75×, `strings/append_u64` 0.95–0.98× (derived from `strconv` since 2026-11-29; 1.09× before on the same loaded machine) |
| `unicode` (case mapping, folding, cased/case-ignorable tables; Unicode 17.0.0) | `e2e_stdlib_text_test.go` (`TestE2EStdlibTextUnicodeCase`, `TestE2EStdlibTextUnicodeTables`) | — | generated-table check in CI (`stdlib/generate_unicode.py`) | `UnicodeExtracted.lean` | — | — | no laws | through `strings` (case folding is reached by the fold cursor) | — |
| `json` (strict string codecs; derived record codecs live in the compiler) | `e2e_json_codec_test.go`, `e2e_json_decode_test.go`, `e2e_derived_json_test.go` | — | Go `encoding/json` in the text tests; simdjson in `benchmarks/json/` | — | — | — | codec fusion witnesses are generated-C checks (`e2e_codec_fusion_test.go`), not proofs | no | `benchmarks/json/RESULTS.md`: 1.13× simdjson (Apple M1 virtual), 1.40× (EPYC 7763) |
| `filters`, `hash_table`, `bitset_algebra` (collection ports) | `e2e_oak_libraries_test.go` | — | models written in the tests | — | — | — | no laws | no | — |
| `causal_frontier` | `e2e_causal_frontier_test.go` | — | — | — | hand model `Oak/CausalFrontier.lean` (lattice laws: `le_refl`, `le_trans`, `le_antisymm`, `bottom_le`, `le_join_left`, `le_join_right`, `join_least`, `join_idempotent`, `join_commutative`, `join_associative`, `join_bottom_left`, `join_bottom_right`, `join_monotone`, `join_preserves_left_cover`, `join_preserves_right_cover`) and `Oak/CausalFrontierRefinement.lean` (`execJoin_refines_join`, `execLe_refines_LE`, `execCovers_refines_covers`, `execObserveComponent_*`) | — | the Oak package is related to the model by the refinement file's transliteration, not by extraction | no | — |
| `math` (transcendentals) | `e2e_math_test.go` (`TestMathLibraryFourthWitness`, seeded) | — | reference evaluations in the test against Go `math`, ulp-bounded | `MathExtracted.lean` (1,883 lines: every function of the package, with `fma`/`copysign`/`round_even` through `Oak/FloatOps.lean`) | `Oak/Floats.lean` models the float discipline, not these functions | — | no laws about the functions themselves; `Float` is opaque to the kernel, so the extraction is an executable model rather than a decidable one | yes — `exp`, `exp2`, `log`, `log2`, `expm1`, `log1p`, `sin`, `cos`, `tan`, `tanh`, `atan` on 58 f64 bit patterns, `pow`/`atan2` on 16 pairs, `exp_f32`/`sin_f32` on 40 f32 patterns, all bit-exact | — |
| `hash` (SHA-256, BLAKE3, CRC-32C) | `e2e_hash_test.go` (`TestE2EHashKnownAnswers`, `TestE2EHashDifferential`, `TestE2EHashBlake3`, `TestBlake3ReferenceAnchors`) | — | FIPS 180-4 vectors, RFC 3720 check value, Go `crypto/sha256` and `hash/crc32` on random input, an in-test BLAKE3 reference | `HashExtracted.lean` (the portable Oak bodies, including the fallbacks of the AArch64 units `crc32c_step7`/`sha256_block_hw`) | `HashLaws.lean`: `crc32c_update_append`/`crc32c_append` (continuing a CRC-32C through a second piece equals one pass over the concatenation, every pair below 2^32 bytes); `Sha256Laws.lean`: `sha256_update_append` (feeding `a` then `b` reaches a state equivalent to feeding `a ++ b`), `final_congr` (`sha256_final` cannot tell equivalent states apart), `sha256_append` (the one-shot digest of `a ++ b` is the streamed digest) — the compression is used only as a total, fuel-insensitive function of the first sixty-four block bytes | — | the compression and the CRC table against reference definitions (FIPS 180-4 rounds; the table equals the bit-serial polynomial); BLAKE3 laws; no laws yet (the natural first ones: CRC table equals the bit-serial definition; SHA-256 against a reference compression); the CRC/SHA-2 instruction semantics are not in the asm verifier, so the AArch64 units are "trusted" and tied to the portable bodies by `e2e_stdlib_crc_sha_hw_test.go` (both builds vs Go on one corpus) and by the faithfulness harness (compiled hardware path vs the Lean image) | yes (`crc32c`, `sha256`; on AArch64 the compiled side is the hardware path) | `hash/crc32c` 0.97×, `hash/sha256` 1.26× with the AArch64 units (were 20.0× and 7.31× portable); `kernels:` see RESULTS.md |
| `mx` (MXFP4 blocks) | `e2e_mx_test.go` (`TestE2EMxBlocks`, `TestMxReferenceProperties`) | — | reference properties in the test | — | — | — | no laws | no | — |
| `sort` | `e2e_stdlib_sort_varint_random_test.go` (`TestE2EStdlibSortAndSearch`), `e2e_stdlib_sort_pdq_test.go` (`TestE2EStdlibSortMatchesGo`) | `testing/sort_varint_random_test.oak`: `PropertySortPermutes`, `PropertySortAdversarial` | Go `slices.Sort` (seven shapes, fourteen lengths, both depth-budget fallbacks) | `SortU32Extracted.lean` (the `u32` instantiation) | `SortLaws.lean`: `sort_insertion_spec`, `sort_insertion_sorted`, `sort_heap_spec`, `sort_heap_sorted`, `writeback_perm`, `sort_span_small`, `sort_span_budget_small`, `sort_span_budget_zero`; `PdqsortLaws.lean`: `sort_span_perm`, `sort_span_budget_perm`, `sort_u32_span_perm` (the pattern-defeating quicksort returns a permutation of its input for every array below `2^31` elements, every depth budget and every fuel, through the range-stack invariant `StackInv` and the in-bounds laws of every helper: `break_patterns_perm`, `choose_pivot_spec`, `reverse_perm`, `partial_insertion_perm`, `partition_equal_spec`, `partition_spec`, `bit_length_spec`); `PdqsortWindows.lean`, `PdqsortHelpers.lean`, `PdqsortSorted.lean`: `sort_u32_span_sorted`, `sort_span_sorted`, `sort_span_budget_sorted`, `sort_u32_span_correct` (the same sort returns a *sorted* permutation under the same hypotheses: every helper is a window permutation `WinPerm` of its range, `partition_post` puts the pivot in final position with the low side at most and the high side at least it, `partition_equal_post` leaves the low side at most the pivot and the high side above it, `partial_insertion_spec` sorts the range whenever it reports it sorted, and the main loop carries the ordered-stack invariant `Ord`/`Disj` — positions not sharing a pending range are in order, pending ranges are disjoint — through every step in `span_loop_sorted`) | `span_sorts_sorted24`, `span_sorts_reversed24`, `span_sorts_equal24`, `span_sorts_organ_pipe24`, `span_sorts_few_distinct24`, `span_sorts_sawtooth24`, `span_budget_one_reversed16`, `heap_sorts_example`, `span_sorts_example`, `span_sorts_reversed` | the laws are about the `u32` instantiation the extractor emits; other element types rely on the generic template being the same code (the adversarial decided facts are now corollaries and stay as fast regression checks) | yes (`sort_insertion`, `sort_heap`, `sort_span`) | `sort/random` 1.02×, `sort/reversed` 1.18×, `sort/sorted` 1.12× |
| `varint` (LEB128, ZigZag) | `e2e_stdlib_sort_varint_random_test.go` (`TestE2EStdlibVarint`) | `PropertyVarintRoundTrip` | — (round trip and the protobuf `300 = AC 02` example in the tests) | `VarintExtracted.lean` | `VarintLaws.lean`: `round_trip`, `round_trip_all`, `size_le_ten`, `varint_size_spec`, `canonical` (whatever `varint_decode` accepts, the encoder writes back byte for byte) | `encode_300`, `round_trip_0` … `round_trip_len10`, `round_trip_max`, `round_trip_one_byte`, `overlong_tenth_byte_rejected`, `truncated_rejected`, `decode_stops_at_terminator`, `zero_padding_rejected`, `padded_one_rejected`, `plain_zero_accepted` | ZigZag and the signed composites are not stated | yes (encode, decode) | `varint/decode` 0.75×, `varint/encode` 1.08× |
| `random` (xoshiro256\*\*) | `e2e_stdlib_sort_varint_random_test.go` (`TestE2EStdlibRandom`) | `PropertyShuffleIsPermutation` | — | `RandomExtracted.lean` | `RandomLaws.lean`: `random_next_spec` (equals the xoshiro256\*\* reference step), `random_below_lt`, `random_range_mem` | — | `random_fill` and `random_shuffle` (a permutation) are not stated | yes (`random_next` sequences) | `random/xoshiro` 0.31× (against a Go xoshiro256\*\* written for the harness; Go's PCG shown alongside) |
| `encoding` (hex, base64, base32, percent) | `e2e_stdlib_encoding_test.go` (`TestE2EStdlibEncodingVectors`, `…Rejections`, `…QualifiedImport`), `e2e_stdlib_encoding_diff_test.go` | `testing/encoding_test.oak`: `PropertyEncodingRoundTrip` | RFC 4648 section 10 vectors; Go `encoding/base64`, `encoding/base32`, `encoding/hex` on 28 lengths × 9 codec/alphabet/padding combinations | `EncodingExtracted.lean` | `EncodingLaws.lean`: `hex_round_trip` (both cases, every source below 2^31−2 bytes), `hex_decode_ok_iff` (accepted iff even length and all digits, sources below 2^32−4), `hex_decode_encode` (an accepted string re-encodes to its lowercase form); `Base64Laws.lean`: `base64_round_trip` (both alphabets, padded or not, sources below 2^31−8); `PercentLaws.lean`: `percent_round_trip` (every source below the size limit, every keep set without `%`, and without `+` when `+` decodes as a space); `Base32Laws.lean`: `base32_round_trip` (both alphabets, padded or not, every source up to the 2684354555-byte limit); `Base64StrictLaws.lean`: `base64_decode_ok_iff` (accepted iff the text is an encoding of a source the destination holds; `base64_decode_strict` names the witness, the decoded bytes); `PercentStrictLaws.lean`: `percent_decode_ok_iff` (accepted iff every `%` starts two hexadecimal digits, the reference decoder `pdec`; `percent_decode_strict` gives the error, the short-destination, and the written-bytes outcomes); `Base32StrictLaws.lean`: `base32_decode_ok_iff` (accepted iff the text, letters uppercased, is an encoding of a source the destination holds — the decoder folds case; `base32_decode_strict` names the witness, the decoded bytes) | `base32_foobar` (the RFC vector) | — (every codec has its round trip and its strictness) | yes (hex, base64) | `encoding/base64_decode` 1.19×, `base64_encode` 1.10×, `hex_decode` 1.22×, `hex_encode` 0.93×, `percent_encode` 1.03× |
| `url` (RFC 3986) | `e2e_stdlib_url_test.go` (`TestE2EStdlibUrlParse`, `…Resolve`, `…Qualified`) | `testing/url_test.oak`: `PropertyUrlRangesPartition`, `PropertyDotSegmentsIdempotent` | RFC 3986 Appendix C reference-resolution examples (all 42) | `UrlExtracted.lean` | `NetTextLaws.lean` bounds every returned numeric port | — | full parsing and resolution semantics | yes (`url_parse` ranges on 14 references) | — |
| `uuid` (RFC 9562 v4, v7) | `e2e_stdlib_uuid_test.go` (`TestE2EStdlibUuid`, `…Qualified`) | `testing/uuid_test.oak`: `PropertyUuidTextRoundTrip`, `PropertyUuidV7Order` | RFC 9562 Appendix A.6 vector | `UuidExtracted.lean` | `UuidLaws.lean`: `uuid_v4_spec` (version 4, RFC variant, for every generator state), `uuid_v7_spec` (version 7, variant, `uuid_v7_millis` recovers the timestamp below 2^48), `uuid_format_parse` (`uuid_parse ∘ uuid_format` is the identity in either case; `uuid_format` writes exactly the text) | — | — | no | `uuid/v7_format` 0.85× |
| `path` (Go `path` semantics, glob with `**`) | `e2e_stdlib_path_test.go` (`TestE2EStdlibPath`, `…Qualified`) | `testing/path_test.oak`: `PropertyPathCleanIdempotent`, `PropertyPathEscapedSelfMatch`, `PropertyPathDoubleStarSubsumesStar` | Go `path` and `path.Match` test tables | `PathExtracted.lean` (closes over the `strings` functions it calls) | `NetTextLaws.lean` proves adjacent split ranges and checks recursive glob examples | — | full cleaning and matching semantics | yes (`path_clean` on 12 paths) | — |
| `float` (shortest and correctly rounded decimal text) | `e2e_stdlib_float_test.go` (`TestE2EStdlibFloatHardCases`, `…Differential`, `…QualifiedImport`) | `testing/float_test.oak`: `PropertyFloatShortestRoundTrip`, `PropertyFloatFixedNearby`, `PropertyFloat32RoundTrip` | Go `strconv` (`FormatFloat`, `ParseFloat`) on thousands of random bit patterns and spellings, exact midpoints via `math/big` | `FloatExtracted.lean`; `FloatKernelsExtracted.lean` (an ml-shaped dot product / sums / axpy / quantize program) | — | — | Lean's `Float` is opaque to the kernel, so nothing about the extraction is decidable; float theorems stay against `Oak/Floats.lean`; the extraction is an executable model for differential comparison | yes — `float_format`, `float_format_fixed`, `float_format_f32` on 58 + 40 bit patterns, `float_parse`/`float_parse_f32` on 51 spellings; the kernels (`dot_f32`, `sum_f32`, `sum_f64`, `axpy_f32`, `max_abs_f32`, `widen_mean`, `quantize_u8`) on 12 vectors | stub only (workload not yet in the harness) |
| `grapheme` (UAX #29 extended grapheme clusters, Unicode 17.0.0) | `e2e_stdlib_grapheme_test.go` (`TestE2EStdlibGrapheme`, `…Conformance`, `…Qualified`), `e2e_stdlib_grapheme_laws_test.go` | `testing/grapheme_test.oak`: `PropertyGraphemeChainPartitions`, `PropertyGraphemeAscii` | `GraphemeBreakTest-17.0.0.txt` (all 766 lines exact); a Go transliteration of the rule relation over every class sequence up to length 5 (18^5) | `GraphemeExtracted.lean` (rules and the range table) | hand model `Oak/GraphemeBreak.lean`: `machine_agrees` (the state machine equals the rule relation on every history of well-formed symbols), with `run_prev`, `run_riRun`, `run_pict`, `run_conjunct`, `conjScan_seen`, `pictState_eq_one`, `pictState_eq_two`, `conjState_eq_two` | — | the Oak state machine is related to the Lean machine by the Go law test, not by extraction; the well-formedness side condition is checked against the table by the Go test | yes (`grapheme_next` chains on 16 inputs) | — |
| `normalize` (UAX #15 NFD/NFKD/NFC/NFKC, quick checks; Unicode 17.0.0) | `e2e_stdlib_normalize_test.go` (`TestE2EStdlibNormalize`, `…Conformance`, `…Qualified`), `e2e_stdlib_normalize_laws_test.go` | `testing/normalize_test.oak`: `PropertyNormalizeLaws`, `PropertyNormalizeAsciiFixedPoint` | `NormalizationTest-17.0.0.txt` (all 20,034 lines, five-column invariants and quick checks); a Go transliteration on 400 random sequences × 4 forms | `NormalizeExtracted.lean` (800 lines; the tables are read through `view`) | hand model `Oak/Normalization.lean`: `order_perm`, `order_sorted`, `order_stable`, `order_idem`, `nfd_idem`; NFC laws `nfd_nfc`, `nfc_idem`, `nfc_of_nfd` under the table hypotheses `UCD.Closed`/`UCD.Inverse`, **discharged for Unicode 17.0.0** in `Oak/Stdlib/Normalize17.lean` (`u17_closed`, `u17_inverse`: kernel-decided over the generated key trees `NormalizeTables.lean` plus the Hangul arithmetic), giving `nfd_idem_u17`, `nfd_nfc_u17`, `nfc_idem_u17` | `decompTree_closed`, `pairTree_inverse`, `jamo_lookup_none` (every table entry, in the kernel) | relate `normalize.oak` to the model beyond the Go law test (the package is not extracted); Part 1 completeness sweep, stream-safe text, NFKC_Casefold not provided | yes (`normalize_nfc`, `normalize_nfd`, `normalize_is_nfc` on 9 inputs) | `normalize/nfc` 0.40×, `normalize/nfd` 0.57× (against a naive allocating Go transliteration — Go's standard library has no normalizer), `normalize/is_nfc_ascii` 0.91× |
| `time` (instants, durations, calendar, RFC 3339, `TimeSource`, interval readings) | `e2e_stdlib_time_test.go` (`TestE2EStdlibTimeCalendar`, `…Duration`, `…Rfc3339`, `…Overflow`, `…Differential`), `e2e_stdlib_timesim_test.go` (`TestE2EStdlibTimeSource`, `…UnrefreshedTraps`) | `time/time_test.oak`: `TestEpoch`, `TestLeapSecondRejected`, `TestLowercaseAccepted`, `PropertyCivilDaysRoundTrip`, `PropertyInstantCivilRoundTrip`, `PropertyFormatParseRoundTrip`, `PropertyDurationTextRoundTrip`, `PropertyCheckedAdd` | Go `time` (3000 instants at seven offsets, 1000 durations, 400 duration spellings, every expectation computed by Go) | — (library-only package; not among the committed extractions) | hand model `Oak/TimeInterval.lean` for interval readings under an attested bound: `honest_iff`, `bound_break_dishonest`, `before_sound`, `overlap_unordered`, `refusal_claims_nothing`, `order_sound` | — | calendar and RFC 3339 functions are differentially tested only | no | `time/format_rfc3339` 0.45×, `time/parse_rfc3339` 0.59× |
| `timesim`, `timenative` (simulated clocks with faults, host clocks) | `e2e_stdlib_timesim_test.go` (`TestE2EStdlibTimeNative`) | `timesim/lease_test.oak`: `TestLeaseFixedClock`, `PropertyLeaseUnderClockFaults`, `SimLeaseTwoClients`, `PropertyLeaseCommands`, `PropertyGenerators` | the lease consumer's laws under every fault mask (monotonic never decreases; a timer fires once and never early; at most one holder) | — | (`Oak/TimeInterval.lean` covers the skew/bound semantics `timesim` drives) | — | the fault ledger and generators are property-tested only | no | — |
| `testing`, `sim_storage`, `sim_sched` (choice tapes, simulated disk, crashes, scheduling) | runner tests under `testrunner/`; `compiler/e2e_protocol*_test.go` for protocol declarations | `testing/sim_storage_test.oak`: `TestSimDiskCrashContract`, `TestSimDiskTornWriteIsLedgered`, `TestSimDiskLostFsyncIsLedgered`, `PropertySimDiskExact`, `SimWalRecovery`, `TestSimDiskCleanUnderFaultMask`; `testing/sim_sched_test.oak`: `TestSimSchedForcedPick`, `TestSimProcessCrashThenRestart`, `PropertySimSchedFair`, `SimWalEvents`; `testing/irq_test.oak`, `testing/protocol_test.oak`, `testing/protocol_data_test.oak` | protocol declarations render to TLA+ and are model-checked (`docs/spec/112-protocols.md`) | — | `Oak/Protocol.lean`, `Oak/ProtocolQuorum.lean` cover protocol declarations, not the simulation packages | — | no laws about the simulation packages themselves | no | — |
| `iosim`, `ionative` (the IO port) | `e2e_io_port_test.go` (`TestE2EIoPortSimulated`, `…Native`, `…NativeRejectedInSimulation`) | — | — | — | hand model `Oak/IoPort.lean`: `chain_all_ok`, `chain_canceled_rest`, `chain_cancels_rest`, `fsync_covers`, `fsync_keeps`, `fsync_claims_nothing_else`, `read_sees_write`, `write_elsewhere` | — | the Oak port is related to the model by the spec (`docs/spec/120-io.md`), not by extraction | no | — |
| `reduce` (`tree`: the balanced binary-counter tree, `simd.reduce_add`'s grouping for four; `left`: the sequential fold) | `e2e_reduce_laws_test.go` (`TestE2EReduceTreeGrouping`: a non-associative combine and an `f32` sum whose tree and sequential results differ in bits) | — | groupings computed by hand in the test | — (function-typed parameters fail closed) | hand model `Oak/Reduce.lean`: `tree_assoc` (under associativity the tree equals the left fold from the first element), `tree_nil`, `tree_singleton` | `tree_two` … `tree_five`, `tree_eight` (the concrete groupings) | refinement of `stdlib/reduce.oak` to the model | no | — |
| `tensor` (rank-2 tensors over views: strides, transpose, row, matmul, relu, sum) | `e2e_stdlib_tensor_test.go` (`TestE2EStdlibTensor`, `TestStdlibTensorShapeTraps`) | — | expected matrices computed by hand in the test | `TensorExtracted.lean` | `TensorLaws.lean`: `at_transpose` (reading the transpose is reading the original with the indices swapped), `transpose_transpose`, `at_row`, `flat_index` (in a contiguous tensor the element `(gid / cols, gid % cols)` sits at `gid`, the kernel store idiom), `tensor_sum_spec` (the extracted loops compute the row-major left fold from zero, `tensorFold`, given fuel for the rows and columns) , `set_get` (read after write through a record's span field, now threaded by the extractor) | — | the matmul specification against the inner-product definition over a contiguous output | no | — |
| `arena` (reservations over an owner) | `e2e_buffers_test.go` (`TestE2EOwnedBuffers`, `TestOwnedBufferRejections`), `e2e_ffi_inbound_test.go` | — | — | — | — | — | no laws | no | — |
| `objc` (Objective-C runtime lookups; `c.msg_send`) | `e2e_ffi_objc_test.go` (`TestE2EMessageSendFoundation`, `TestMessageSendEmission`, `TestMessageSendRejections`, `TestMessageSendForbidsFailsClosed`, `TestMessageSendRecordsAssumptionAndStrictAdmits`, `TestMessageSendInterpreterRejects`) | — | Foundation (`NSString`, `NSNumber`, `NSValue`) on an arm64 Darwin host | — | — | — | no laws: each send is a recorded `OAK-B0122` assumption about the selector's signature; the `_stret`/`_fpret` targets are not supported | no | — |

## Scoped BLAKE3 additions, 2026-09-17

The `hash` row's BLAKE3 gap now has two local extraction-level refinements:
`Blake3UpdateLaws.lean` proves guarded interior byte batching and deferred
length writeback equal the original byte transitions;
`Blake3AbsorbLaws.lean` proves the narrowed full-block helper plus caller
updates equal the prior whole-state transition, and pins this equality to
the actual generated ordinary-full-block branch at the same fuel.
Neither introduces axioms or `sorry`.

`compiler/e2e_blake3_update_test.go` compares every state field in C and the
interpreter against frozen prior transitions, including streaming boundaries,
counter wrapping, source immutability and malformed-state traps. These are
not full BLAKE3 digest/streaming laws, source-trap refinement, or whole-update
native proofs: the extraction still totalizes array accesses. The compiler's
separate compression proof/negative tests and
[measured performance records](../benchmarks/native/README.md#blake3-avoid-copying-the-tree-stack-per-block-2026-09-17)
retain that distinction. Other rows remain at their recorded snapshot.

## Scoped buffer observation addition, 2026-10-06

`buffer.peek` returns the live interval as a region-indexed read-only view in
O(1), without allocation or payload copying. Compiled/interpreted tests in
`compiler/e2e_stdlib_buffer_views_test.go` cover shifted, compacted, and empty
intervals and cursor independence. Compile-time negatives cover owner writes,
append/compaction during an observation, and escape from local storage;
invalid cursors trap before returning a view. `buffer_peek` is the derived
bootstrap spelling.

The regenerated extraction includes `peek` and a call driver. `BufferLaws.lean`
proves `peek_valid` (exact extracted contents and unchanged cursor),
`peek_reversed`, and `peek_past_end`. These are extraction-level theorems:
Lean's arrays model contents, not runtime pointer aliasing, borrow lifetimes,
or constant-time execution. The package row's borrow-returning observation
implementation gap is closed; its implementation-refinement gap remains open.

## Scoped byte-copy addition, 2026-10-19

`BytesLaws.lean` proves `copy_into_spec` and `copy_at_spec` directly against
both existing extracted loops. They report the copied source length, preserve
the destination size, and give every output byte: the source byte inside the
written interval and the original destination byte everywhere else. The
source and destination are array values; runtime aliasing is not modeled.

The destination length is below `2^32`, the source must fit the destination
interval, and the fuel is strictly greater than the source length. These are
the representable-length domain, the successful range guard, and one step per
copied byte plus the final guard step. `range_fits_success_iff` proves that the
extracted guard is exactly `offset.toNat + width.toNat ≤ length.toNat`, with
the sum in natural numbers; the copy proof establishes no write index or loop
increment wraps. No generated extraction or production code was changed.

`compiler/lean_stdlib_bytes_copy_test.go` shares 174 cases between compiled
and interpreted Oak and kernel-decided Lean results, all checked against Go's
independent `copy` operation and nonwrapping range arithmetic. It checks full
destination frames and unchanged sources, zero-length and exact-fit ranges,
short destinations, offsets at/past the end, and maximum-`u32` offsets. The
extraction is checked at minimum/surplus fuel and at the insufficient-fuel or
zero-fuel rejection boundary. Its Lean build targets only `BytesLaws` and its
extracted dependency. The unchanged bytes extraction also passes its drift
test. This is corpus correspondence evidence, not a universal compiler or
runtime implementation refinement. Overlap-safe move laws remain open.

## How to read the gaps

Three tiers of evidence appear in the table, and they are not
interchangeable:

1. **Proved on the extraction** (`sort`, `varint`, `random`, `encoding`'s hex
   path). The theorem is about the Lean image of the Oak code that the C
   backend also compiles; the drift test keeps the image current and the
   faithfulness test keeps its meaning equal to the compiled program on a
   corpus. The remaining assumptions are the extractor and the compiler
   themselves (`docs/spec/95-extraction.md` section 3 states the modeling
   choices: out-of-range reads yield zero, dropped stores, division by zero
   yields zero, clamped `subslice`, masked shift counts).
2. **Proved on a hand-written model** (`grapheme`, `normalize`,
   `causal_frontier`, `time`'s interval readings, the IO port, UTF-8
   validity). The theorem is about the rules; a Go law test or a
   transliteration relates the Oak code to the model on enumerated or random
   inputs. Extracting these packages would replace that test with a proof
   obligation.
3. **Differential and conformance tests only** (everything else). The
   oracle column says what the code was compared against and how many
   inputs; "models written in the tests" means a sequence or array model in
   Go, not an external reference.

## How to extend

- **Extraction**: add a row to the table in
  `compiler/lean_stdlib_extract_test.go` (package name, file, namespace,
  dependencies or a driver source), run
  `OAK_LEAN_EXTRACT_UPDATE=1 go test ./compiler -run TestLeanStdlibExtract -count=1`
  to write `spec/lean/Oak/Stdlib/<Name>Extracted.lean`, import it from
  `spec/lean/Oak.lean`, and confirm `lake build` in `spec/lean` elaborates it.
  The test without the variable fails on drift; CI runs it in the
  standard-library workflow.
- **Faithfulness**: extend the corpus and the Oak driver in
  `compiler/lean_stdlib_faithful_test.go` so the new package prints one line
  per case from both the extraction (`lake env lean --run`) and the compiled
  module; the Formal Verification workflow runs it after the Lean build. It
  skips without a Lean toolchain.
- **Laws**: one file per package under `spec/lean/Oak/Stdlib/<Name>Laws.lean`
  (or a rule model under `spec/lean/Oak/` when the package implements a
  published specification), imported from `Oak.lean`; CI builds with
  warnings as errors, so no `sorry` and no unused-simp-argument warnings.
  Record what is universal versus decided in this table and in
  `docs/spec/95-extraction.md` section 6.
- **Benchmarks**: `benchmarks/stdlib/README.md` "Adding a package": an Oak
  program under `benchmarks/stdlib/oak/<pkg>/`, a C bridge, a Go twin in
  `goref/`, matching corpus generators and checksums, and a row in
  `RESULTS.md` from a run at scale 1 on a named machine.

Snapshot taken 2026-09-14 against `specification` at 8d6b6a8 plus this
worktree.
