# Standard-library foundation integration, 2026-11-29

Status: record of an integration experiment. Branch
`sam/stdlib-foundation-integration`, not pushed.

Six branches each added or restructured one standard-library package on
`specification` at `da15f551`. This note records what it took to combine them
on the current `specification`, what was verified on the combined tree, and
what each branch needs to land alone.

**Result: the six compose.** No branch contradicts another. Every conflict was
in a shared inventory or a pinned digest, the layer guard found no real
violation, the whole Lean library builds, and the one cross-branch test
written here passes. Two tests outside every branch's targeted set failed
because of the branches and were repaired (section 4, last two rows). The
failures that remain on the combined tree all reproduce on plain
`origin/specification` at `28922ab9` and come from the four upstream commits
`22df3437..28922ab9`; section 7 lists them.

## 1. Inputs

| Branch | Tip | Adds |
| --- | --- | --- |
| `sam/stdlib-layering` | `a233d955` | `utf8` and `endian` as zero-import leaves, `index_range_fits` in the core prelude, `stdlib/layering_test.go` |
| `sam/stdlib-cmp` | `bea33a7c` | core `Ordering`, `cmp`, `bytes.order` |
| `sam/stdlib-bits` | `99c47f6e` | `bits` |
| `sam/stdlib-strconv` | `921bddf0` | `strconv`; `strings` derives its decimal and hexadecimal integer text from it |
| `sam/stdlib-atomic` | `ce4f79dc` | `atomic` namespace, 20 fetch builtins, fetch-max/fetch-min |
| `sam/stdlib-io-contract` | `476543fa` | `stream` and its use by `streamnative` and `streamsim` |

All six fork from `da15f551`. The branches were not modified.

`origin/specification` moved twice. The integration started from `b0137e6d`
(15 commits past `da15f551`). During the work it advanced four more commits to
`28922ab9`, and that tip was merged in as well (`6b3f7f97`). The second merge
is where every remaining test failure comes from.

## 2. Merge order

Plain `git merge --no-ff`, in the order of the table: layering, cmp, bits,
strconv, atomic, io-contract, then `origin/specification` again. The order was
kept because layering introduces `stdlib.FlatText` and the guard that the
others must satisfy, and cmp and layering are the two that edit `std.oak` and
`bytes.oak`.

The six merge commits are not individually green: pinned digests and the
STATUS hash were left at the value of the side already merged and re-pinned
once afterwards (section 4). Bisecting through them will hit those pins.

## 3. Conflicts

No conflict was in program logic. `stdlib/std.oak`, `stdlib/bytes.oak`,
`stdlib/strings.oak`, `spec/lean/Oak/Stdlib/BytesLaws.lean` and
`BytesExtracted.lean` merged textually and the results were checked
(sections 5 and 6).

| Merge | File | Resolution |
| --- | --- | --- |
| layering | none | clean against `b0137e6d` |
| cmp | `compiler/stateful_copy_contract_test.go`, `tools/stateful_copy_proof/check.py`, `docs/notes/stateful-copy-contract-2026-10.md` | both sides re-pinned the same digests; neither is right for the combined text. Kept the standing values and cmp's rationale paragraph, re-pinned in `d3cb4741` |
| cmp, bits, strconv, atomic, io-contract | `compiler/status_inventory_test.go` | every branch says 192 rows with its own hash; kept the standing value, regenerated in `c389b592` |
| bits | `benchmarks/stdlib/run.py` | union of `PACKAGES` |
| bits | `compiler/lean_stdlib_extract_test.go` | `endian` without `deps` (layering made it a leaf) plus the new `bits` entry |
| bits | `docs/spec/75-standard-library.md` | layering's expanded "dependencies point downward" paragraph and the bits leaf paragraph |
| bits | `docs/spec/README.md`, `docs/spec/STATUS.md`, `stdlib/VERIFICATION.md` | both rows; the `bytes` row is the combined (layering, cmp) one |
| strconv | `benchmarks/stdlib/RESULTS.md`, `run.py` | both sections; union of `PACKAGES` |
| strconv | `compiler/lean_stdlib_extract_test.go` | `strconv` entry added; `strings`, `path`, `grapheme`, `normalize` take `deps` `bytes, strconv, unicode, utf8` (strconv's and layering's lists joined) |
| strconv | `docs/spec/75-standard-library.md`, `83-modules.md`, `README.md` | lists joined; `83-modules.md` now says `bytes`, `endian`, `utf8` and `strconv` import nothing and `strings` imports `bytes`, `strconv`, `unicode`, `utf8` |
| strconv | `spec/lean/Oak.lean` | both imports |
| strconv | `spec/lean/Oak/Stdlib/StringsExtracted.lean` | not merged by hand; regenerated (section 4) |
| strconv | `stdlib/VERIFICATION.md` | cmp's row and strconv's updated `strings` row |
| strconv | `stdlib/source.go` | both embeds; flat order `... flattenEndian, flattenUtf8, flattenStrconv, flattenBuffer ...`; `qualification` gains `strconv`; `bytesFlatName` keeps cmp's `order`; both sets of flat-name helpers; both `Packages` entries |
| atomic | `compiler/lean_stdlib_extract_test.go` | `atomic` entry added after `strconv`; `endian` stays without `deps` |
| atomic | `compiler/source_surface_contract_test.go` | both evidence entries |
| atomic | `docs/spec/75-standard-library.md`, `README.md`, `spec/lean/Oak.lean` | lists joined |
| io-contract | only the STATUS hash | the widened `excludeRoots` loop merged cleanly with layering's `FlatText` change and with atomic's `rootsFile` entry |
| `origin/specification` at `28922ab9` | none | clean |

## 4. Reconciliation after the merges

| Commit | What | How |
| --- | --- | --- |
| `743a458d` | Layer guard placements | `bits`, `cmp`, `strconv`, `atomic` placed in the pure foundation, freestanding, and added to `foundationLeaves`. `stream` placed as a freestanding service contract with a new `contractLeaves` assertion: it imports nothing and `streamnative` and `streamsim` import it. Three packages that upstream added or made importable since the guard was written were also unplaced: `glob` (text and data, freestanding, imports `path`), `regex` and `net` (realizations, target: both bind extern symbols). No `knownExceptions` entry was added. `strings -> utf8` and `strings -> strconv` are downward edges (text to foundation). |
| `c389b592` | STATUS inventory | 191 upstream rows plus six, one per branch, no state change in any existing row (checked by diffing the feature and state columns against upstream). Count set to 197; the hash `0x5eb78275148c146a` is the value `TestStatusFeatureInventoryIsClosed` computes (FNV-64a over the feature name and six state columns of every row) and was taken from the test's own output. |
| `f501b708` | Chapter number | `74-strconv.md` renamed `73-strconv.md`; `bits` keeps 74. Updated in `docs/spec/README.md` (index order 72, 73, 74), `STATUS.md`, `STABILITY.md`, `stdlib/README.md`, `stdlib/STRINGS.md`, `benchmarks/stdlib/RESULTS.md`, `stdlib/source.go`, `stdlib/strconv.oak` and `compiler/e2e_stdlib_strconv_package_test.go`. |
| `2bc1fd68` | Lean extractions | `OAK_LEAN_EXTRACT_UPDATE=1 go test ./compiler -run 'TestLeanStdlibExtract$' -count=1`. Only `StringsExtracted.lean` changed: it is the one extraction two branches regenerated differently. `Bytes`, `Endian`, `Varint`, `Normalize` and the new extractions were already byte-identical to the generator's output after the textual merge. The drift test passes without the flag. No Laws file needed changes: the merged `BytesLaws.lean` (cmp's and layering's edits) builds. |
| `d3cb4741` | Stateful-copy custody | Digests of `stdlib/std.oak`, `stdlib/bytes.oak`, `BytesExtracted.lean` and the contract test re-pinned for the combined texts in the contract test, `check.py` and the 2026-10 note, with the rationale for both changes. `copy_into`, `CopyError` and `Result[T, E]` are textually identical to `da15f551`; in the extraction `copy_into`, `copy_into.loop1`, `CopyError` and `Result_u32_CopyError` are identical, and the only differences are the added `Ordering`, `index_range_fits`, `order`, `order.loop1` and the two forwards `compare` and `range_fits`. |
| `667668f5` | Cross-branch test | `compiler/e2e_stdlib_foundation_compose_test.go` (section 5). |
| `0f30e154` | Chapter 75 section 6 | The leaves paragraph names all seven foundation leaves and the `stream` contract leaf. |
| (this commit) | `NetExtracted.lean` | `OAK_LEAN_EXTRACT_UPDATE=1 go test ./compiler -run TestLeanNetTextExtract -count=1`. `net` imports `bytes`, and its extraction is checked by its own test, not by `TestLeanStdlibExtract`. With `bytes.range_fits` a forward, the extraction gains `index_range_fits` and `bytes__range_ufits` becomes a call to it. `NetTextLaws.lean` builds unchanged. Only the whole suite showed this; it is an interaction between layering and a package upstream added. |
| (this commit) | `TestJsonCodecLowering` | Fails on `sam/stdlib-cmp` alone. The test requires the fluent and the free-call spelling of a JSON encoder to emit byte-identical C. Every declaration's `// @source:` comment is formatted as a position in the user's file, including core prelude declarations, whose byte offset is read against the user's text (`codegen.formatSourceRange`). Putting `Ordering` near the top of `std.oak` moved a prelude declaration's offset past the first column at which the two spellings differ, so two comments differ (`5:81` against `5:82`); the code is identical. The test now compares the emitted C without the `// @source:` lines and says why. The misattribution itself is an existing code generator defect and was left alone. |

Inventories that needed no further work after the merges, each checked:
`sourceSurfaceEvidence` (six entries, `SourceSurface` tests pass),
`leanStdlibPackages`, `stdlib.Packages` and `BuiltinNamespaces`,
`spec/lean/Oak.lean` (every new module is imported directly or through
`StrconvEntryLaws`, which reaches the other nine strconv law modules),
`benchmarks/stdlib/run.py` `PACKAGES` and `goref/workloads.go` (bits, cmp,
strconv workloads all registered; `go vet ./benchmarks/...` clean; the
benchmarks were not rerun), `.github/workflows/stdlib.yml` (steps for bits,
strconv and cmp; there is no dedicated step for the layer guard or the `utf8`,
`atomic` and `stream` package tests, which run only in the general Go lanes).

## 5. Semantic interactions

Checked by running, unless marked otherwise.

- **`bytes.order` and the `range_fits` forward.** Both edits sit in
  `bytes.oak` without touching each other. `bytes.order` returns the prelude
  `Ordering` that `cmp` consumes, `bytes.compare` is its integer, and
  `bytes.range_fits` and `index_range_fits` agree. Covered by the new test.
- **`strings.oak`.** Layering's forwards to `utf8` and strconv's derivation of
  `append_u64` and `text_parse_u64` merged textually and agree: `strings`
  imports `bytes`, `strconv`, `unicode`, `utf8`, and its results match the two
  leaves. Covered by the new test and the existing text tests.
- **Prelude names.** The union of new prelude names is `Ordering`, `Less`,
  `Equal`, `Greater` and `index_range_fits`. No Oak source added by another
  branch or by upstream since `da15f551` declares or uses any of them
  (searched the added lines of every diff).
- **Flat names.** With `import(std)`, `strconv_format_u64`, `bytes_order`,
  `bytes_compare`, `utf8_pkg_first_error`, `utf8_first_error` and
  `bytes_range_fits` each name the same operation as the qualified form. A
  program that imports the packages can declare its own `count`, `valid`,
  `compare`, `order`, `minimum`, `read`, `write`, `format_u64`, `ready` and
  `reverse`.
- **Unqualified capture: one case, inside the cmp branch.** A library
  package's exports are callable unqualified. With `bytes` imported alone,
  `compare(view, view)` reaches `bytes.compare`. With `cmp` also imported, the
  same call fails to check: `cannot instantiate cmp.compare: type arguments
  must be mangleable concrete types`. `cmp.compare` captures the name. It is a
  refusal, not a wrong answer, and it does not need a second branch to occur.
  `count` does not resolve unqualified with `utf8` imported, and unqualified
  `order` reaches `bytes.order`. Export names shared between a new package and
  an existing one: `compare` (`cmp`, `bytes`); `read` and `close` (`stream`
  and several `net` packages, `protobuf`, `regex`); `Transfer` (`stream`,
  `net/http`); `count` (`utf8`, `literals`, `net/status`). The unqualified
  behavior is the defect; these names are where it will show.
- **Atomic catalogue.** `Oak.MemoryOrderRefinement.catalogue_size` and
  `semir/memory_refinement_test.go` both say 49, the test passes, and upstream
  did not touch either file.
- **Atomic and upstream, a real break.** After `28922ab9` the native backend
  refuses `atomic.fetch_max_*` and `fetch_min_*` in their `acq_rel` and
  `seq_cst` forms. The cause is upstream: a compare-exchange whose desired
  operand is a call (`umax32(seen, value)`) no longer lowers. It reproduces on
  plain `origin/specification` with the builtins and no `atomic` package:

  ```
  umax32: (a: u32, b: u32): u32 = a < b ? b | a
  fetch_max: (cells: [*]Atomic[u32], index: u32, value: u32): u32 {
    seen: u32 = atomic_load_relaxed(cells[index])
    done: Bool = false
    while !done {
      prior: u32 = atomic_compare_exchange_acq_rel_acquire(cells[index], seen, umax32(seen, value))
      done = prior == seen
      seen = prior
    }
    seen
  }
  ```

  `EmitNative` reports `memory operands go through the declared sp frame or a
  bound span base; x10 is neither`, `read of w12 before any write or binding`
  and `stlxr through x10`. The checker fails closed, so nothing is
  miscompiled. The same program lowers at `b0137e6d`. Not fixed here.
- **Two more upstream defects found on the way**, neither caused by the
  branches: a parenthesized match whose scrutinee is a call, used as the left
  operand of `&&`, emits an empty C expression (`( /* match expression */ )`);
  and the interpreter regression of section 7.

## 6. Lean

Whole-library build, `lake build Oak` in `spec/lean`, cache seeded from an
older checkout.

| Run | Tree | Result | Wall time |
| --- | --- | --- | --- |
| 1 | six branches on `b0137e6d` | 455 jobs, success, no failed module | 584 s (274 modules rebuilt, including every new extraction and Laws module; `BitsLaws` 397 s, `StringsExtracted` 263 s, `Utf8Laws` 162 s) |
| 2 | after merging `28922ab9` | 466 jobs, success | 14 s (17 modules rebuilt) |
| 3 | after regenerating `NetExtracted.lean` | 466 jobs, success | not timed |

The wall time is short because the seeded cache covered the unchanged
modules; it is not the cost of a cold build.

Trust base of what the branches add: no `sorry`; no `native_decide` (78
occurrences before and after, none in an added line); no `axiom` declaration.
`BitsLaws` (60 uses) and `CmpLaws` (29 uses) use `bv_decide`, whose
certificates rest on a native-evaluation axiom; 59 upstream modules already
use it. `74-bits.md` states this; `84-cmp.md` does not. `#print axioms` on
fourteen sampled theorems: `Cmp.reverse_involutive`, `Cmp.then_associative`
and `Stream.is_ready_eq` depend on no axiom; the `Strconv`, `Atomic`,
`Stream`, `Utf8`, `Bytes` and `Endian` samples on a subset of `propext`,
`Classical.choice`, `Quot.sound`; the two `Bits` samples additionally on
their `bv_decide` axiom.

The stateful-copy gate ran with `OAK_REQUIRE_STATEFUL_COPY_LEAN=1`, so the
fresh kernel proof could not be skipped: `TestLeanStatefulCopyProof` passes
(5 local modules, 33 theorems, 5 frozen bindings), as do the four
`tools/stateful_copy_proof` unit tests.

## 7. Verification

Run on the combined tree after the merge of `28922ab9`.

| Command | Result |
| --- | --- |
| `go build ./...` | ok |
| `go vet` on `stdlib`, `compiler`, `semir`, `evaluator`, `typechecker`, `codegen`, `modules`, `benchmarks` | ok |
| `gofmt -l` on every Go file that differs from upstream | only `compiler/status_inventory_test.go`, unformatted upstream and left alone |
| `go test ./stdlib/... ./modules/... ./semir/ ./evaluator/ ./typechecker/ ./codegen/lean -count=1` | ok |
| `go test ./compiler -run 'TestE2EStdlib\|TestLeanStdlibExtract\|...' -count=1 -timeout 240m` (the targeted set) | 16 tests fail, 3,935 s; see below |
| `go test ./compiler -run TestE2EStdlibFoundationPackagesCompose` | ok |
| `go test ./serialize -run TestGoldenCorpusMatches -count=1` | ok |
| `go test . -run 'Docs\|Spec\|Table\|TestSelfHostedLaws'` | `TestSelfHostedLaws` fails in five subtests; the rest pass; see below |
| `go test ./cmd/oak-architecture ./testrunner -count=1` | ok |
| `python3 .github/scripts/package_shards.py --check`, `.github/scripts` unit tests (36) | ok |
| `go test ./... -count=1 -timeout 6h` | finished in 19,573 s without a timeout: 50 packages ok, 4 fail (root, `asm`, `compiler`, `testrunner`), 36 top-level tests; classified below |

Every failure was checked against two other trees: plain `origin/specification`
at `28922ab9`, and the integration one commit before that tip was merged
(`d3cb4741`).

**Interpreter: `cannot infer unique type for variant`.** Twelve tests:
`TestE2EJsonScanAndAtomicWrite`, `TestE2ERingsSequential`,
`TestE2EStdlibArrayListPackage`, `TestE2EStdlibBitsetPackage`,
`TestE2EStdlibBufferPackage`, `TestE2EStdlibBytesPackage`,
`TestE2EStdlibFloatHardCases`, `TestE2EStdlibTimeISOCalendar`,
`TestE2EStdlibTimeRfc3339`, `TestE2EStdlibTimeDuration`,
`TestE2EStdlibBytesCopyFrames`, `TestStatefulCopyCallerMemoryFixtures`. All
twelve fail the same way on plain upstream. The thirteenth,
`TestE2EStdlibStrconvPackageParse/interpreter`, is new with the strconv
branch, fails with the same message, and passes at `d3cb4741`.

**C emission.** `TestE2EDerivedJsonReaderDecodesScalarsInline` (`emitted C
lacks "oak_byte_pack_le_u64_proven( src, at )"`) fails identically on plain
upstream and passes at `d3cb4741`.

**Native compare-exchange.** `TestE2EStdlibAtomicPackageEveryOperationAndOrder`
and `TestE2EStdlibAtomicNamespaceEmitsTheBuiltins`: the upstream lowering
regression of section 5. Both pass on `sam/stdlib-atomic` alone and at
`d3cb4741`; the reduced program fails on plain upstream.

**`TestSelfHostedLaws`.** `stdlib_encoding`, `stdlib_sort` and `stdlib_varint`
fail on plain upstream with `evaluation failed ...: unknown ADT type:
Result_u32_encoding__EncodingError` and the like. `stdlib_bits` (2 of 61 open)
and `stdlib_strconv` fail with the same message on the combined tree; they
are new with their branches, so they cannot be run on plain upstream. The
whole of `TestSelfHostedLaws`, these two included, passes at `d3cb4741`.

None of the failures carries the `oak_int` error of the inferred-literal
regression that also came with `22df3437`.

**Whole suite.** The 36 failing top-level tests of `go test ./...`:

- 27 in `compiler` fail on plain upstream as well: the twelve interpreter
  tests and the C emission test above, and `TestE2EBinaryCodec`,
  `TestE2EJsonStringSizeFusionOracle`, `TestE2EJsonDecodeViewErrors`,
  `TestProtocolLoweringMatchesInterpreterMixedMachine`,
  `TestE2EProtocolMonitorInterpreted`, `TestE2EProtocolPassInterpreted`,
  `TestE2EProtocolStaticInterpreted`, `TestLeanTimeCodecFaithful` (the same
  interpreter message), `TestCanonicalBytePackStaysRecognized`,
  `TestE2ENativeDarwinExecutable` (the same single subtest,
  `measured.exit40.oak`), `TestE2ENativeNestedZeroingLoopProven`,
  `TestE2ENativeStage2AllocTableProven`,
  `TestNativeLargeBlockedFillBacksOffUnprovenRotation` and
  `TestE2ENativeSelectAtComputedIndexProven`.
- 3 in `compiler` are new with a branch and fail from the same upstream
  causes: the two atomic tests and `TestE2EStdlibStrconvPackageParse`.
- `TestSelfHostedLaws` (root): the five subtests above.
- `asm` `TestSailScalarExecutionLean`: `external/lean-sail` is absent from the
  worktree; fails the same way on plain upstream.
- 2 were caused by the branches and are repaired in this commit:
  `TestLeanNetTextExtract` and `TestJsonCodecLowering` (section 4).
- 2 were load: `TestE2EKernelStridedStoresOnDevice` (the Metal runner was
  killed at its 60 s limit) and `testrunner`
  `TestDiscardTimeoutAndCrashIsolation`. Both pass when rerun alone, and the
  second passed in the earlier `./testrunner` run.

The whole suite was not run again after the two repairs; the two tests, every
`Extract` test and `lake build Oak` were.

So: with upstream at `b0137e6d` the tests named above pass; with upstream at
`28922ab9` they fail on upstream alone. The set must be rerun once those
upstream regressions are fixed.

## 8. Landing each branch alone

Every branch, alone on current `specification`:

- merges textually clean with upstream; the conflicts are only between the
  branches. Whichever lands second and later meets the conflicts of section 3;
- must recompute `statusFeatureCount` and `statusFeatureStateFNV64` for the
  rows present when it lands (192 and its own hash only if it lands first);
- inherits the upstream failures of section 7 until they are fixed.

| Branch | Additionally |
| --- | --- |
| layering | Place `glob`, `regex` and `net` in `packagePlacements`: the guard fails on current upstream without them. Regenerate `NetExtracted.lean` (`TestLeanNetTextExtract`), which the `bytes.range_fits` forward changes; cmp's change to `bytes` may require the same, which was not checked separately. Once `cmp`, `bits`, `strconv`, `atomic` or `stream` exist, each must be placed too, so this branch and each of those need the other's line: land layering first and have every later branch add its placement and its leaf entry. If cmp has landed, re-pin the stateful-copy digests for the combined `std.oak`, `bytes.oak` and `BytesExtracted.lean` and keep `order` in `bytesFlatName`. If strconv has landed, join the `deps` lists and regenerate `StringsExtracted.lean`. |
| cmp | Repair `TestJsonCodecLowering`, which this branch breaks on its own (section 4); the branch's targeted tests did not include it. If layering has landed, re-pin the stateful-copy digests for the combined texts (the values in `d3cb4741` are the ones for layering plus cmp) and extend the note's rationale; place `cmp` in the guard and in `foundationLeaves`. Consider stating the `bv_decide` trust base in `84-cmp.md` as `74-bits.md` does. The `compare` capture of section 5 is this branch's own. |
| bits | If layering has landed, place `bits` in the guard and in `foundationLeaves`, and drop `deps: bytes` from the `endian` extraction entry when resolving. Chapter 74 is its number. |
| strconv | Renumber its chapter to 73 (`f501b708` lists the nine files). If layering has landed: join `deps` to `bytes, strconv, unicode, utf8`, order the flat prelude `flattenUtf8` then `flattenStrconv`, regenerate `StringsExtracted.lean` with the generator, and place `strconv` in the guard and in `foundationLeaves`. |
| atomic | If layering has landed, place `atomic` in the guard and in `foundationLeaves`. Its two native tests fail on current upstream until the compare-exchange lowering regression is fixed, or until `atomic.oak` binds `umax32(seen, value)` to a local before the compare-exchange; the first is the right fix. |
| io-contract | If layering has landed, place `stream` as a freestanding service contract (and take the `contractLeaves` assertion). Its widened `excludeRoots` loop is compatible with layering's `FlatText` and atomic's `rootsFile` entry. |

A workable order for separate pull requests is the merge order used here:
layering, cmp, bits, strconv, atomic, io-contract. The reconciliation commits
of section 4 then fold into the branch that makes each one necessary.

## 9. Merge of `ec3344fe`

`origin/specification` advanced 37 commits from `28922ab9` to `ec3344fe` and
was merged again (`304dbb09`). This section supersedes sections 5 to 7 where
they describe upstream regressions: upstream has since fixed the interpreter
variant inference, the `// @source:` attribution, and the other failures
listed there.

Upstream added no package and no specification chapter in that range, so
chapters 72, 73, 74, 84, 89 and 122 and the layer-guard table needed nothing.
It did add two declarations to the core prelude: the alias
`Optional[T] = Option[T]` and `Ordering`.

Conflicts:

| File | Resolution |
| --- | --- |
| `stdlib/std.oak` | Upstream inserted `pub Optional[T]: type = Option[T]` (with its comment) after `Option` and `pub Ordering: type = Less \| Equal \| Greater` after `Result`. The cmp branch had inserted the same `Ordering` line at the same place under a two-line comment. The declaration lines are identical, so the conflict was only the comment: the result is upstream's `Optional` alias, then `Result`, then cmp's comment and the single `Ordering` declaration, then `Overflow`, with layering's `index_range_fits` below `option_or` as before. `Ordering` is declared once. |
| `docs/spec/75-standard-library.md` | One paragraph stating both facts: the prelude exports `Ordering`, `84-cmp.md` specifies it with `cmp`, and a package that declared its own can drop it; then upstream's `Optional`/`Option` paragraph. |
| `docs/spec/STATUS.md`, `stdlib/VERIFICATION.md` | Row by row against the common ancestor: upstream's updated `bitset` row; this branch's `bytes` and `endian` rows and its new rows. |
| `benchmarks/stdlib/run.py`, `README.md` | Union: upstream's `bitset` and `url` workloads with `bits`, `strconv` and `cmp`. |
| `host_capabilities_cli_test.go` | The stream branch's extra property name in the list, with upstream's stricter `PASS <path> (` check. |
| stateful-copy contract test, `check.py`, 2026-10 note | Upstream re-pinned `std.oak` for its own prelude change; re-pinned again for the combined text (below). Both rationales are kept in the note. |

Regenerated, with `OAK_LEAN_EXTRACT_UPDATE=1 go test ./compiler -run
'TestLeanStdlibExtract$|TestLeanNetTextExtract'` (`43425bab`):
`BytesExtracted.lean`, `StreamExtracted.lean` and `StringsExtracted.lean`.
Upstream's extractor now sequences a short-circuit `&&` or `||` whose right
operand performs a call. `bytes.range_fits` is a call to `index_range_fits`
since the layering change, so `move_within`'s guard is now extracted in the
sequenced form, as are `stream.copy_writes`, `copy_reads` and `copy_active`.
`BytesLaws`, `StreamLaws` and `NetTextLaws` build against the new text without
changes.

Custody (`ba5b1fa6`): `std.oak` `145906e9...`, `bytes.oak` unchanged at
`fdb840a7...`, `BytesExtracted.lean` `d9d95331...`, contract test
`ef676edd...`. `copy_into`, `CopyError` and `Result[T, E]` are textually
identical to `da15f551`; the extracted `copy_into`, `copy_into.loop1`,
`CopyError` and `Result_u32_CopyError` are identical. Relative to the previous
pin the extraction changed only in `move_within`.

STATUS inventory: unchanged at 197 rows and `0x5eb78275148c146a`; upstream
edited row text only.

`TestJsonCodecLowering`: upstream commit `58ac92bc` fixed the source
attribution, the exact comparison passes again, and the loosening of
`d0c9391b` was reverted (`540ba7a1`). The file is identical to upstream's.

Two further changes this merge required:

- **Interpreter harness.** Upstream's fix for variant inference has test
  harnesses call `env.SetCheckedTypes(model.TypeChecker)` in place of
  `env.SetArithmeticWidths(...)`. The four new package tests that run the
  interpreter (`utf8`, `bits`, `strconv`, `atomic`) still used the old call,
  and `TestE2EStdlibStrconvPackageParse/interpreter` failed with `cannot infer
  unique type for variant: .Empty`. All four now use the new call.
- **`atomic.oak`.** The native lowering regression of section 5 is still
  present at `ec3344fe`: the reduced program there, builtins only, is still
  refused. The eight `acq_rel` and `seq_cst` compositions now bind the desired
  value to a local (`next: u32 = umax32(seen, value)`) before the
  compare-exchange, which the native backend accepts. The meaning is
  unchanged, `AtomicExtracted.lean` is unchanged (the compositions are not
  extracted), and every atomic test passes. The upstream defect remains and
  should be fixed there; the local can then go.

Verification on the merged tree (`go test ./...` was not rerun):

| Command | Result |
| --- | --- |
| `go build ./...`; `go vet ./stdlib/... ./compiler/ ./benchmarks/... .` | ok |
| `go test ./stdlib/... ./modules/... ./semir/ ./evaluator/ ./typechecker/ ./codegen/lean -count=1 -timeout 60m` | ok |
| `go test . -run 'Docs\|Spec\|Table\|TestSelfHostedLaws\|HostCapabilities' -count=1 -timeout 90m` | ok, including the `stdlib_bits` and `stdlib_strconv` laws |
| `go test ./compiler -run 'TestE2EStdlib(Utf8\|Cmp\|Bits\|Strconv\|Atomic\|Stream\|FoundationPackagesCompose\|Bytes\|Endian\|Text\|Bitset\|Varint\|Normalize\|Grapheme)\|TestStdlibBitsArm64InstructionSelection\|TestLeanStdlibBitsFaithful\|Extract\|StatefulCopy\|TestStatusFeatureInventoryIsClosed\|SourceSurface\|TestJsonCodecLowering\|TestE2EAtomic\|TestE2ERings\|Stream\|TestE2EIoPort\|TestE2EModules\|Derive' -count=1 -timeout 180m` | one failure after the two changes above: `TestE2EDerivedJsonReaderDecodesScalarsInline` (`emitted C lacks "oak_byte_pack_le_u64_proven( src, at )"`), which fails identically on plain `origin/specification` at `ec3344fe`. Before those changes the run (865 s) also failed the two atomic native tests and the strconv interpreter subtest; each was rerun and passes |
| `OAK_REQUIRE_STATEFUL_COPY_LEAN=1 go test ./compiler -run 'TestLeanStatefulCopyProof\|TestStatefulCopy'` and the `tools/stateful_copy_proof` unit tests | ok; fresh kernel proof, 33 theorems, 5 frozen bindings |
| `lake build Oak` in `spec/lean` | 474 jobs, success. The first attempt (215 s, with the Go tests running, load average above 70) failed in `TimeDecimalLaws` and `TimePeriodSignLaws` with `The SAT solver timed out`; neither is touched by this work, and the immediate rerun built both |


## 10. Merge of `8027e22e`

`origin/specification` advanced again, to `c071ae61` and then `8027e22e`, and
both were merged (`c0f5ff19`, then a README-only merge). This range added
standard-library packages from another line of work: `crdt`, `uuidsecure`,
`uuidsimd`, `probabilistic/filters`, `sync` with `syncnative` and `syncsim`,
seven `testing/*` packages, `strided`, `canon`, `kernels`, `intrusive` and
`net/mail`, and chapter `106-crdt.md`.

**No conflict of substance.** None of the new packages shares a name, a
chapter number or a role with the six. Chapters 72, 73, 74, 84, 89 and 122
are still used only here. `sync` is the blocking primitives (mutex, semaphore,
reader-writer lock) written over the atomic builtins in their flat spelling;
it does not import `atomic` and declares none of its names. The `testing/*`
packages build on the testing module and touch none of the six. Export names
now shared: `rest` (`stream`, `testing/fuzz`) and `begin` (`stream`,
`testing/stress`), in addition to those of section 5.

Conflicts, all registries, all resolved as unions: `stdlib/source.go`
`Packages`; `leanStdlibPackages` (this branch's `deps` lists for `path`,
`grapheme`, `normalize`, plus upstream's `crdt` and `intrusive` entries);
`benchmarks/stdlib` (`run.py` `PACKAGES`, `README.md`, `RESULTS.md`,
`runner.h`, `goref/corpus.go`); `.github/workflows/stdlib.yml`;
`docs/spec/STATUS.md` (row by row); the STATUS hash; and `NetExtracted.lean`,
which was regenerated, not merged.

Reconciliation, all inside the merge commit `c0f5ff19`:

- **Layer guard.** Nineteen upstream packages were unplaced. Placed from
  their imports and bindings: `intrusive`, `probabilistic/filters` and `crdt`
  (imports `causal_frontier`) in storage and algorithms; `uuidsecure`
  (imports `crypto/drbg`, `uuid`) and `uuidsimd` in text and data; `strided`
  (imported by `shape` and `tensor`), `canon` and `kernels` (import `reduce`)
  in the parallel layer; `sync` as a freestanding service contract and a
  second contract leaf, with `syncnative` (binds extern symbols) a target
  realization and `syncsim` in verification; the seven `testing/*` packages
  in verification; `net/mail` (binds extern symbols) a target realization.
  No upward edge, no cycle, no `knownExceptions` entry.
- **STATUS inventory.** Still 197 rows: upstream's 191 plus the six. Upstream
  changed the state of existing rows, so the hash is now
  `0xc7713d25e4c6ad2d`, again the test's own computed value.
- **Extractions.** Only `NetExtracted.lean` differed from the generator.
- **Custody.** `std.oak`, `bytes.oak`, `BytesExtracted.lean` and the contract
  test are unchanged by this merge; the pins of `ba5b1fa6` stand.

Verification at this tip (`go test ./...` was not rerun):

| Command | Result |
| --- | --- |
| `go build ./...`; `go vet ./stdlib/... ./compiler/` | ok |
| `go test ./stdlib/... ./modules/... ./semir/ ./evaluator/ ./typechecker/ ./codegen/lean -count=1 -timeout 60m` | ok |
| `go test . -run 'Docs\|Spec\|Table\|TestSelfHostedLaws\|HostCapabilities' -count=1 -timeout 90m` | ok |
| the targeted `./compiler` set of section 9, `-timeout 180m` | 1,400 s; one failure, `TestE2EDerivedJsonReaderDecodesScalarsInline`, which fails identically on plain `origin/specification` at `8027e22e`. Every test of the six packages, `TestE2EStdlibFoundationPackagesCompose`, every `Extract` test, the inventory and source-surface tests pass |
| `OAK_REQUIRE_STATEFUL_COPY_LEAN=1 go test ./compiler -run 'TestLeanStatefulCopyProof\|TestStatefulCopy'`; `tools/stateful_copy_proof` unit tests | ok |
| `lake build Oak` in `spec/lean` | 511 of 512 jobs build, including every module this work adds or regenerates. The root `Oak` module fails: `import Oak.Stdlib.IntrusiveTreeLaws failed, environment already contains 'Oak.Stdlib.Intrusive.Decided.perms._f' from Oak.Stdlib.IntrusiveListLaws`. Both modules are upstream's, byte-identical to `8027e22e`, and a file importing only those two fails the same way; `Oak.lean` with those two imports removed loads without error. 138 s, warm cache |

The native compare-exchange regression is still present upstream at
`8027e22e` (the reduced program of section 5 is still refused), so the local
binding in `atomic.oak` stays.

## 11. Merge of `30339a16`

Fourteen more upstream commits were merged (`862d5ff8`), among them #893
(bare uses of an imported package's members are an error), #905 (separate
namespace for the intrusive tree laws) and new `net` address laws.

- Conflicts: the `Self-hosted laws` row of `STATUS.md`, edited on both sides
  in different places (upstream's proof-cache wording, this branch's `cmp`
  laws; both kept), and `NetExtracted.lean`, regenerated.
- `spec/lean/Oak/Stdlib/NetAddressByteLaws.lean` is new upstream and did not
  build against the regenerated extraction: its `simp` sets unfold
  `bytes__range_ufits`, and since the layering change `endian` calls the
  prelude's `index_range_fits` directly. The four `simp` sets now name
  `index_range_fits`; no statement changed. This is the same adaptation the
  layering branch made to `EndianLaws`.
- STATUS inventory unchanged (197, `0xc7713d25e4c6ad2d`); custody digests
  unchanged; layer guard passes with no new placement.
- #893 removes the unqualified capture described in section 5. No test of
  the six packages relied on a bare member.
- #905 removes the import clash of section 10.

Verification at this tip:

| Command | Result |
| --- | --- |
| `go build ./...`; `go vet ./stdlib/... ./compiler/` | ok |
| `go test ./stdlib/... ./modules/... ./semir/ ./evaluator/ ./typechecker/ ./codegen/lean -count=1 -timeout 60m` | ok |
| `go test . -run 'Docs\|Spec\|Table\|TestSelfHostedLaws\|HostCapabilities' -count=1 -timeout 90m` | ok |
| the targeted `./compiler` set of section 9, `-timeout 180m` | 1,639 s; one failure, `TestE2EDerivedJsonReaderDecodesScalarsInline`, which fails identically on plain `origin/specification` at `30339a16` |
| stateful-copy gate with `OAK_REQUIRE_STATEFUL_COPY_LEAN=1`; `tools/stateful_copy_proof` unit tests | ok |
| `lake build Oak` in `spec/lean` | 515 jobs, success, after the `NetAddressByteLaws` adaptation (the first attempt, 143 s, failed only in that module) |

## 12. Merge of `190366df`

Thirty more upstream commits were merged (`05e5efb6`). This is the base the
pull request is opened against.

**Interpreter atomic cells (program logic).** Upstream #863 rewrote
`object.AtomicCell` and its use in `evaluator/memory.go`: the cell records
its carrier, holds only carrier values, and `Load`, `Store`, `Exchange`,
`FetchAdd` and `CompareExchange` fold every value into the carrier; cells in
records and arrays are built by `evaluator/zero.go`. The atomic branch had
its own version of the same thing (public `Bits`/`Signed` fields, `Wrap`, a
`newAtomicCell` and a `zeroAtomicStorage`). Upstream's implementation was
taken whole and the branch's was dropped. What remains of the branch in these
two files is exactly what the four new builtin kinds need:

- `object/memory.go`: one method, `FetchUpdate(next func(prior int64) int64)`,
  the compare-and-swap loop of `FetchAdd` with the update supplied;
- `evaluator/memory.go`: the `FetchSub`, `FetchAnd`, `FetchOr`, `FetchXor`
  kinds added to the store/exchange/fetch-add case, each calling
  `FetchUpdate`; fetch-add still calls upstream's `FetchAdd`.

`docs/spec/65-machine-memory.md` section 8 is upstream's text with the fetch
family named.

Other reconciliation:

- Layer guard: `testing/laws` and `testing/consistency` placed in
  verification.
- STATUS inventory: 199 rows (upstream's 193 plus six), hash
  `0x2ba954c15372eb3a` from the test's output.
- `NetExtracted.lean` regenerated; no other extraction drifted. Custody
  digests unchanged.
- #893 (bare use of an imported member is `OAK-M0117`):
  `TestE2EStdlibPackagesQualifyTheirReferences` passes, and `oak vet` of the
  `bits`, `cmp` and `strconv` benchmark packages and of
  `spec/oak/stdlib_{bits,cmp,strconv}` reports no `OAK-M0117`.
  `cmp.minimum`/`cmp.maximum` were not renamed.
- #913 (the interpreter keeps signaling NaN patterns): the cmp branch's
  tripwire `TestE2EStdlibCmpInterpreterQuietsSignalingF32` fired as designed.
  It is now `...KeepsSignalingF32` and asserts the exact pattern; the
  interpreted run of `TestE2EStdlibCmpPackage` carries every `f32` pattern,
  the same program as the compiled run; `84-cmp.md` and `VERIFICATION.md`
  say so.
- The native compare-exchange regression is not fixed at `190366df`: without
  the local binding the atomic native tests fail as before, and the reduced
  builtins-only program is still refused on plain upstream. The binding in
  `atomic.oak` stays.

Verification at this tip:

| Command | Result |
| --- | --- |
| `go build ./...`; `go vet ./stdlib/... ./compiler/ ./object ./evaluator ./benchmarks/...` | ok |
| `go test ./stdlib/... ./modules/... ./semir/ ./evaluator/ ./typechecker/ ./codegen/lean ./object/ -count=1 -timeout 60m` | ok |
| `go test . -run 'Docs\|Spec\|Table\|TestSelfHostedLaws\|HostCapabilities' -count=1 -timeout 90m` | ok |
| the targeted `./compiler` set of section 9, `-timeout 180m` | 1,241 s; three failures. `TestE2EDerivedJsonReaderDecodesScalarsInline` fails identically on plain `origin/specification` at `190366df`. `TestE2EStdlibCmpInterpreterQuietsSignalingF32` was the tripwire above and is fixed. `TestE2ERingsThreaded` did not finish under load and passes when rerun alone |
| stateful-copy gate with `OAK_REQUIRE_STATEFUL_COPY_LEAN=1`; `tools/stateful_copy_proof` unit tests | ok |
| `lake build Oak` in `spec/lean` | 515 jobs, success, 105 s warm |

## 13. Not done

- The benchmarks were not rerun on the combined tree.
- The whole Go suite was run once, at `28922ab9` and before the later
  repairs, and not again after the merge of `ec3344fe`.
- The upstream native compare-exchange regression was worked around in
  `atomic.oak`, not fixed.
- A cold `lake build` was not measured; both builds reused a seeded cache.
