# Standard library, core and text (stream S, gate G7): what remains

Status of this file: complete (2026-12-01). Every probe named "my run" was built and run
tonight with the tip compiler; nothing outside the scratch directory was written.

Scope: the part of workstream S that comes from the review reports `stdlib-core` (21 work
items, SC-01 to SC-21, 8 open questions) and `stdlib-text` (21 work items, TXT-01 to
TXT-21, 8 open questions), the road map rows that cite them (S1, S2, S3, S4, S5, S7, S9, and
S10, which is about `rings`; and A4, A17, A19, C1, L5, L7, L11 where a row of another
stream carries one of these items), and the placement of every registered package in the
cut. The hosted, crypto and
networking reports are other streams' and appear here only where the cut table needs a
line for their packages.

All paths below are in the snapshot of `specification` @ `98c4b0fb3`
(`scratchpad/perf2/snapshot`); "the tip compiler" is `scratchpad/bin/oak-perf2`, built
from that commit. Probe runs are in `scratchpad/roadmap/stdlib-core-work/`.

## 1. Finish line

Gate G7 in the production plan is one sentence: "A frozen, documented v1 package cut
(`75-standard-library.md`)". The road map's column for it says "Workstream S". Made
checkable for the core and text packages, v1.0 needs all of the following.

1. **The cut is recorded and enforced.** Every registered package has a tier (in the
   promise, experimental, target realization, verification support) in the registry
   (`stdlib.Packages`) and a row in `STABILITY.md`; a test fails when a registered package
   has neither. Importing a package outside the promise needs an opt-in the module states
   (S3, S4; SC-06, SC-16, TXT-11).
2. **A program gets no library name it did not ask for.** With no import, the four core
   types (`Optional`, `Result`, `Ordering`, `Overflow`) and the generic helpers over them
   are in scope and nothing else is. `import("bytes")` reserves no name but `bytes`. The
   flat `import(std)` is not part of the promise: removed, or refused outside a module that
   opts in. A name collision is a coded diagnostic with a file and a line (S1; SC-01,
   TXT-03).
3. **One surface style per package in the promise** (S2), each held by a test over the
   package's API snapshot:
   - no public member repeats its package's name (SC-03, TXT-04);
   - absence is `Optional[T]`, recoverable failure is `Result[T, E]`; no `Bool`, `ok`
     record, sentinel or status integer reports a recoverable failure; no per-type
     accessor helpers (SC-02, SC-05);
   - every state record (cursor, builder, arena, slab, encoder) is `pub(opaque)` with
     accessors (SC-09);
   - every public generic states its constraint, so a misuse is one error at the call
     (SC-10, with L7);
   - every callback parameter states its effect row (S8, with L11).
4. **Text** (S5): the substring representation is decided with #107 and `70-strings.md`
   says which (TXT-02); no read operation aborts on invalid UTF-8 (TXT-05); generated
   tables and scanner internals are not public (TXT-06); every transform is atomic on
   failure or reports the committed prefix (TXT-08); an index is a byte offset unless the
   name says otherwise (TXT-09).
5. **Evidence per package in the promise** (S9, and §16 of `75-standard-library.md`): a
   documentation comment on every public declaration, printed by `oak doc <package>`, with
   a CI rule (SC-11); a test suite that imports the package by path (SC-17); no strict-profile
   assumption in its own source (SC-18); a law file whose theorems `oak prove` settles
   natively in CI (SC-12; the road map's C0: "a `laws.oak` beside each v1 package"); a
   committed API baseline that `oak mod compat` checks (T4).
6. **No claim about a v1 package cites Lean** (G15, as Q1 scopes it). Today every universal
   law of the library is a Lean theorem over the extraction.

Explicitly after 1.0 (each can be added without breaking a frozen name, provided item 3
leaves room): growable collections, iteration and print helpers (SC-21); formatting with
width and padding, `append_f64` (TXT-19); JSON floats, owned strings and an unknown-field
policy (TXT-20), which needs `json` to be experimental at 1.0; a join-under-root helper
(the rest of TXT-21); a native proof of the quicksort by induction (SC-14), unless Q1
puts C3 before v1.0; networking (Q8), keyed cryptography, `rings`, kernels and `tensor`
(Q7), which are experimental at 1.0 by the road map's recommendation.

## 2. Where it stands at `98c4b0fb3`

The library has grown much faster than it has been cut. In the two days and 645 commits
between the review's snapshot (`6152059b`, 2026-11-28) and the tip, the registry went
from 56 packages to 100 and from 1,166 public declarations to 2,560, and 147,305 lines
were inserted under `spec/lean` (89 files under `spec/lean/Oak/Stdlib` then, 246 now).
The defects the review confirmed in these two reports are mostly fixed: 10 of the 42 work items are done
and 12 more are done in part. What the review called freeze blockers is where it was:
one library import still puts the whole prelude in scope and reserves its names, the
flat `import(std)` still exists beside the packages and breaks when the two are mixed,
text still cannot be stored in a record, and no package carries a tier. Two of the
review's open choices have been made in the tree and not in the road map's register:
`Ordering` is a core type with a `cmp` package around it (`84-cmp.md`), and new text
operations take the validated `string` type under short names (`strings.has_prefix`,
`strings.order`). Most packages added since the review follow the short-name regime and one `Error` type per package, so the older
prefixed packages are now the minority style, but nothing has been renamed.

**Counts.** 71 entries: 8 road map rows, 42 work items, 16 open questions, 5 items that
are in neither list.

| | Listed | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Road map rows (S1–S5, S7, S9, S10) | 8 | 0 | 5 | 2 | 1 | 0 | 0 |
| `stdlib-core` work items (SC-01–SC-21) | 21 | 4 | 7 | 7 | 3 | 0 | 0 |
| `stdlib-text` work items (TXT-01–TXT-21) | 21 | 6 | 5 | 9 | 1 | 0 | 0 |
| Open questions of the two reports | 16 | 0 | 0 | 0 | 16 | 0 | 0 |
| In neither list (N1–N5) | 5 | 0 | 0 | 1 | 4 | 0 | 0 |
| Total | 71 | 10 | 17 | 19 | 25 | 0 | 0 |

No entry's state is undetermined; section 8 lists the evidence I could not obtain.

The verifier's rows for these two reports (`verify-stdlib.md` at `712782a3`: 13 rows; 7
fixed, 2 fixed in part, 4 reproduce) are unchanged at the tip but for one: `stdlib-core`
F7 now has a comparator sort (`sort.sort_stable_by`, `1be6bb07f`), so what is left of it
is the missing constraint (SC-10). I re-ran all 13.

**Gate G7.** The road map's sentence for 2026-11-29 was "Five qualified packages are
stabilizing. The flat prelude injects 77 names. Two naming regimes and five failure
conventions coexist." At the tip:

- **Stabilizing: ten qualified packages**, not five. `STABILITY.md` has a row for
  `bits`, `bytes`, `bitset`, `utf8`, `endian`, `strconv`, `buffer`, `atomic`,
  `array_list` and `cmp` (with the core `Ordering`), all stabilizing; `stream` and the
  pair `testing/laws`, `testing/consistency` are direction; feature rows cover `tensor`
  and `reduce` (stabilizing, `reduce.reduce` direction), `iosim` and `ionative`
  (stabilizing) and `import(testing)` (stabilizing). The other 83 registered packages
  have no mark. No package is frozen.
- **The prelude injects 80 names**, not 77: `stdlib/std.oak` declares 79 public names
  and one private one (`oak doc std` lists the 79). `Optional` (an alias of `Option`),
  `Ordering` and `index_range_fits` are the additions. One `import("bytes")` still makes
  all of them usable unqualified and reserves all 80 (my run: `ring_push` declared by a
  user is `import: declaration "ring_push" conflicts with a standard library export`,
  no code, file or line). The flat `import(std)` splices 26 files: 687 public and 257
  private top-level declarations in one namespace.
- **Two naming regimes** still. By a script over the sources
  (`stdlib-core-work/inventory.py`): 60 packages repeat their name in no public member
  (`bytes.equal`, `cmp.min`, `slices.find`, `intrusive.list_push_back`), 9 in a few, and
  31 in half or more (`sort.sort_*` 19 of 19 public names, `url.url_*` 25 of 25,
  `path.path_*` 25 of 25, `json.json_*` 61 of 63, `uuid.uuid_*` 37 of 42,
  `float.float_*` 21 of 22, `slab.slab_*` 12 of 12, `varint` 14 of 18, `normalize` 23
  of 34). The script does not see a repeated stem, so `strings.text_*` and
  `filters.filter_*` are on top of the 31. `strings` now has both regimes inside one
  package.
- **Five failure conventions** still, each seen at the tip: `Option[T]`;
  `Result[T, E]` with three ways of naming `E` (`pkg.Error` in twelve packages,
  per-operation in `bytes`, `slices` and `strconv`, prefixed in fourteen, such as
  `VarintError` and `UrlError`); `Bool`
  (`rings.spsc_push`, `hash_table_remove`, `hash.sha256_final`,
  `host.host_write_all`); a record with `ok: Bool` (`arena.Reservation`,
  `slab.SlabAlloc`, `slab.SlabFree`, `json.JsonKeyScan`); a sentinel
  (`literals.find_from`, `literals.which_at`, the prelude's `RingPush`). A sixth has
  appeared: a status integer in a state record (`strings.TextBuilder.status`,
  `json.JsonEncoder.status`). 58 single-type accessor helpers (`*_ok`, `*_value`,
  `*_written`, `*_failure`, `*_error_code`) are public in 15 files.
- **Opaque state:** 18 of 207 public record types are `pub(opaque)`, all in `bufio`,
  `net/*` and `regex`. A user can still write `cursor[0].length` of an
  `array_list.Cursor` (my run: the forged length is accepted).
- **Documentation:** `oak doc <package>` works for every library package and prints
  comments. 1,205 of 2,560 public declarations (47%) have a comment on the line above;
  nothing enforces one.
- **Native laws:** 165 theorems in seven packages under `spec/oak/stdlib_*` (`bits` 80,
  `cmp` 56, `strconv` 10, `rings` 7, `varint` 7, `encoding` 3, `sort` 2), run by
  `TestSelfHostedLaws`. No `stdlib/*.oak` file states a theorem. Every universal law
  about a loop is in Lean.

## 3. Remaining work

### 3.1 Items

One row per entry that is not done, in the order of the road map's section 4. A road map
row of stream S has its own line, followed by the work items it carries. "My run" means
the reviewer's or the verifier's program built with the tip compiler tonight; the copies
and outputs are under `stdlib-core-work/p/`. The open questions are in section 5 and are
not repeated here. Sizes are of what remains.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A19 / SC-20 | Liveness check in `slab_alloc`; every `oak` block of `stdlib/README.md` compiled | `stdlib-core` F5, F11 | PARTLY | Done: the README's `rings` example builds, and a test compiles that block as the README has it (#859; `compiler/e2e_atomic_global_effects_test.go:341`). Left: (a) `slab_alloc` given a stale `Slab` value hands out a live slot: F11's program exits 161 (my run); (b) the README has 30 `oak` blocks and `TestFixedSpecExamplesCompile` compiles a chosen few. | S | (a) D5: a value-threaded allocator cannot see reuse unless liveness is in the storage; (b) T6 | F11's program traps or returns an error; a test compiles every `oak` block of the README | — |
| C3 / SC-14 | Native induction over loops: `sort` returns a sorted permutation, proved without Lean | `stdlib-core` F6 | OPEN | The universal law of `sort` is a Lean theorem over the `u32` extraction (`c1723889a`). The native ladder unwinds loops with exit obligations (K = 4, 16, 64) and has no invariants. | XL | C3 (contracts, loop invariants, induction); Q1 decides whether it precedes v1.0 | SC-14's | prover session: a control skeleton for loop-exit checks, which is not induction; C3 has nobody on it (the prover session's input §4) |
| C1, C3 / TXT-17 | Native proofs for text laws | `stdlib-text` §9 | OPEN | Stated natively: hex round trip on one byte, base64 on one and two bytes, varint on `u16`, ZigZag at full width (`spec/oak/stdlib_encoding`, `stdlib_varint`). The `JsonDigits` word laws are Lean only; no universal varint or hex round trip. | L | C1 for the word laws (fixed-width facts: S once restated); C3 for the loop laws | TXT-17's | prover session (word level in Oak) |
| L5 / SC-02 | One name for absence (`Optional`); `Ordering` in the core | `stdlib-core` F13 | PARTLY | Done: `Ordering` is in the prelude with `cmp` around it (`84-cmp.md`, #922); `bytes.order`, `slices.order`, `strings.order` and the `sort` comparators use it; `Optional[T]` is an alias and both spellings resolve (`7302ac35f`). Left: the library spells `Option[` on 64 lines of 17 files and `Optional[` on one, its declaration; the packages written since the review that need absence write `Option`; `bytes.compare`, `strings.text_compare`, `uuid.uuid_compare` return `i32`; `derive.compare` finds `Ordering` by its spelling (`compiler/derive.go:486-516`), and `try` and the checked builtins did the same in the verifier's run at `712782a3` (`language-design-freeze` F4). | M | D9; L5 (LDF-4: core types as language items) | `grep -c '\bOption\b' stdlib` is 0; `derive.compare` takes `Ordering` by identity; no `i32` ordering in a package of the promise | — |
| L7 / SC-10 | Declared constraints on public generics | `stdlib-core` F7, risk 7 | OPEN | `sort.sort_span[P]` over a record with no `<`: 14 `OAK-T1103` errors at `<stdlib>/sort.oak`, none at the call (my run). `hash_table` (fields `key`, `state`) and the prelude heap (`priority`) are the same. `84-cmp.md` says its integer templates wait for "a named integer constraint". | M | L7 (LDF-8: interfaces gated or finished) | one error at the user's call line | — (#1137 and `sam/elements-and-arguments` change how a generic is instantiated, not what it declares) |
| L11 / SC-15 | Comparator sort, `upper_bound`, integer `min`/`max`/`abs`, `clamp` | `stdlib-core` §5 | PARTLY | Done: `sort.sort_stable_by` sorts records by a caller's comparator (my run: exit 123 as computed; `1be6bb07f`, `5829c828e`); `sort_upper_bound_by`, `sort_equal_range_by`, `sort_search_by`, `sort_dedup_by` (`dd41df20`, `876047da`, `386973b30`); `cmp.min`, `cmp.max`, `cmp.clamp` on integers (#922, #925; my run). Left: no integer `abs`; the unqualified `min`, `max`, `abs` are float-only (N5); the comparator sort needs a scratch span and there is no in-place form; a comparator cannot read the caller's storage (requests R4). | S | SC-03 (names); L11 (R4); N5 | SC-15's, under the names SC-03 chooses | library session (collection packages) |
| S1 | A prelude of the core types only; one import form; no flat `import(std)` in the promise | SC-01, TXT-03, MP-09, ECH-7 | OPEN | Nothing of the row has landed. See its two items. | M, plus the migration | D1, D2 | the row's sentence, as item 2 of section 1 | — |
| S1 / SC-01 | Reduce the prelude to the core types; move its collections into packages | `stdlib-core` F3 | OPEN | `std.oak` declares 79 public names and one private one: five types (`Option`, `Optional`, `Result`, `Ordering`, `Overflow`), `option_or`, `index_range_fits`, and 72 names of the sequential ring, the binary codec results, the embedded-hook lists and queue, splice and transfer, the min-heap, the deque and the ID pool. One library import exposes and reserves all 80; the collision message has no code, file or line; with no import `Option` is `OAK-T1002 … not found` (my runs, `p/f3/`). | M | D2; L5 (LDF-4), DS-13; the owner's policy of 2026-11-29 (`75` §9.1: `intrusive` is the default linked structure) decides whether the prelude's lists and heap move to a package or go | SC-01's; DS-13's `package ring` with no import resolves `Option` | #1145 (merge gate) lists the collision message among three plain errors that still need a code |
| S1 / TXT-03 | One identity for prelude and package types; fluent calls under mixed imports | `stdlib-text` 3 | OPEN | `fl2`: `fluent call .finish_text: finish_text belongs to … add import("strings")`, no code or position; following the advice: `OAK-M0107 import "strings" is unused`; with one qualified use: `OAK-T1101 expected strings.TextBuilder, got TextBuilder` (my runs, `p/text-f3/`). The flat surface is still derived from 26 files by 18 regular expressions and a replacer table (`stdlib/source.go:641-980`). It is used by 55 files under `examples/`, 117 files under `compiler/` (268 occurrences, nearly all in tests), 47 files under `docs/`, and one library package (`net/status`, a recorded exception in `stdlib/layering_test.go`). | S to refuse it outside an opt-in; L to remove it, which is the migration of those files | D1; ECH-7, MP-09 | `fl2` and `fl3` build and return 5, or `import(std)` beside a package import is a coded diagnostic with a position and no file under `examples/` uses it | #1145 lists the fluent-call advice among the errors that need a code |
| S2 | One naming convention, one failure convention with an open-ADT policy, opaque state records, read-only access through a span | SC-03–SC-05, SC-09, TXT-04 | PARTLY | Done: read-only access through a span (SC-04, section 7). The other four items are below. | M each | D3, D4, D5 | item 3 of section 1 | — |
| S2 / SC-03 | One naming convention; rename the prefixed packages | `stdlib-core` risk 2 | DECISION | 31 packages repeat their name in half or more of their public names; `strings` and `filters` do it by stem. No test holds a rule. The two sugar packages (`json`, `strings`) keep prefixes because compiler-generated code spells their members by the flat name (`stdlib/source.go:1216-1223`). | M for the packages of the promise (11 prefixed packages, about 350 public names); L for all | D3; S1 first (without a flat surface a member needs no prefix to be unique); SC-06 (rename what will be promised) | a test fails if a public member of a package in the promise starts with the package's name; the regex tables are deleted | — |
| S2 / SC-05 | One failure convention | `stdlib-core` risk 3, F11, F16 | OPEN | All five conventions and a sixth (a status integer in a state record) are at the tip (section 2). 58 accessor helpers are public; `varint.varint_value`, `url.url_value`, `text_result_value` still return a default on `Err`. The prelude has `option_or` and no generic `is_ok` or `unwrap_or`. | M | D4; SC-02 | SC-05's, over the packages of the promise | — |
| S2 / SC-09 | Opaque state records with accessors | `stdlib-core` F12 | OPEN | 18 of 207 public record types are `pub(opaque)`, in `bufio`, `net/*` and `regex`. `array_list.Cursor`, `buffer.Cursor`, `buffer.Builder`, `arena.Arena`, `slab.Slab`, `slab.SlabSlot`, `strings.TextBuilder`, `json.JsonEncoder` and the ring cursors are open records. Writing `cursor[0].length = 3` from user code builds and the forged length is used (my run, `p/core/opaque/`). | M | D5 (a one-element span of an opaque record still admits a longer span; requests R10); SC-03 (rename once) | SC-09's | #1137 (merge gate) carries a fix for reading an opaque field in a generic function instantiated from another package (`0d3e1ef7d`) |
| S2 / TXT-04 | Naming, `Optional`, `Ordering` pass over the text packages | `stdlib-text` risks B, C, E, F | OPEN | At the tip: `text_compare` and `uuid_compare` return `i32`; `text_case_size(src, mode: u32)`, `normalize_form(…, form: u32)`, `text_bom(): u32`; four range shapes (`TextRange`, `PathRange`, `UrlRange`, protobuf `Window` and `Field`); `Option[` on 25 lines of `strings`, `url`, `uuid`, `path` and `protobuf`; the end of iteration is `.Err(.Empty)` (`text_split_next`). First increments: `utf8` and `strconv` were cut out of `strings` under short names (#922); `strings.order` returns `Ordering`. | M | D3, D7, TXT-03, N4 (the acceptance is a test over API snapshots, which cannot be made) | TXT-04's | — |
| S3 | A stability tier in the registry and a mechanism for experimental packages | SC-06, CS-05 | OPEN | See SC-06. | M | D6 | item 1 of section 1 | — |
| S3 / SC-06 | Stability in the registry and an experimental mechanism | `stdlib-core` question 4 | DECISION | `stdlib.Packages` is a `map[string]string` (`stdlib/source.go:1073`). `experimental rings` in `oak.mod` is `OAK-M0112 unknown directive`; a module that says `oak 99.0.0` builds (my runs; `language-design-freeze` F7 reproduces). What exists and could carry the tier: `stdlib/layering_test.go` places every registered package in a layer and an environment and fails when one is missing. | M | D6; L3 (one gate mechanism for language features and packages) | SC-06's | — |
| S4 | The cut itself, recorded | TXT-11, crypto C1, NET-01, WASM-01 | DECISION | Nothing is recorded. 83 of 100 registered packages have no mark. Section 3.2 is a proposal. | S | Q7, Q8; N1 | every registered package has a tier and a `STABILITY.md` row | — |
| S4 / TXT-11 | Publish the v1 text cut | `stdlib-text` §5 | OPEN | `STABILITY.md` has rows for `utf8` and `strconv` only. `STATUS.md` has rows for `encoding`, `url`, `uuid`, `path`, `grapheme`, `normalize`, `float` and one for `sort`, `varint`, `random`; none for `strings`, `unicode`, `protobuf`. `70-strings.md` is still marked frozen and its §12 still says the interfaces of §2–§3, §6 and §10 "remain target interfaces". | S | Q7; D7 | TXT-11's | — |
| S5 | Text: the substring representation decided with #107; read operations stop trapping; tables and scanner internals private | TXT-02, TXT-05, TXT-06, TXT-08, TXT-09 | PARTLY | Done: `normalize` is atomic on failure (TXT-08); the generated tables are private (part of TXT-06). The rest is below. | L | D7, D8 | item 4 of section 1 | — |
| S5 / TXT-02 | Decide the substring representation | `stdlib-text` 2, risk A (#107) | DECISION | `Person: type = struct { name: string, age: u32 }`: `oak vet` gives `OAK-R0305 … the type string has no established placement`, `oak build` gives `OAK-B0109` twice (my run, `p/text-f2/`). A local record with a `[]u8` field builds; passed, returned or put in an array it is `OAK-B0109` (verifier, `712782a3`). | L if a view may be stored (a destination lifetime for aggregates, in the borrow checker); M to unify the four range types instead | D7 | TXT-02's | — (`sam/view-slice-owner` is about the owner of a sliced view, not about storing one) |
| S5 / TXT-05 | Text read operations stop trapping | `stdlib-text` 6, risk D | PARTLY | Done, as a first increment: `strings.has_prefix`, `has_suffix`, `match_at` and `order` take the validated `string` type and cannot trap (`f4f0a7d95`, `f669e1230`). Left: `text_require` (`strings.oak:489`) asserts and has the same 13 direct callers; `final/trap.oak` exits 133 with `assertion failed at <stdlib>/strings.oak:489` (my run). | M | D8; TXT-04 (one rename) | TXT-05's | — |
| S5 / TXT-06 | Tables and scanner internals non-public | `stdlib-text` 9, 13 | PARTLY | Done: the twelve generated tables of `unicode`, `normalize` and `grapheme` are private (`aa8283bac`); `final/tablewrite.oak` is `OAK-M0106 unicode_lower_table is not exported by package unicode` (my run). Left: `json` exports 63 names, as at the review, among them `json_scan_integer_slow`, `json_digits_at` and `JsonIntegerScan`, because derived decoders in user packages call them. | M | a visibility that compiler-derived code can use and a user cannot (no road map row); or Q7: if `json` is experimental at 1.0 this is after 1.0 | `json` exports at most 20 names; derived decoders still build | — |
| S5 / TXT-09 | `text_index_rune` returns a byte offset, or is renamed | `stdlib-text` 15 | OPEN | `strings.oak:819`: "Rune search returns a scalar index, never a byte index"; the name is unchanged; on `"héllo"` it returns 2 (my run, `p/text-lit/rune.oak`). | S | TXT-04 (one rename) | TXT-09's | — |
| S7 / TXT-07 | `uuid` takes random bytes or a source constraint (the part of row S7 that is this stream's; the rest is the crypto inventory's) | `stdlib-text` 12 | PARTLY | Done: `uuid_v4_from_bytes`, `uuid_v7_from_bytes`, `uuid_v7_monotonic_from_bytes` take the random bytes, and `uuidsecure` draws from `crypto/drbg` (#892; raw-bytes and OS-entropy tests in `0b2999951`). Left: the plain names `uuid_v4` and `uuid_v7` are still the forms that take `[*]random.Xoshiro`, and the flat prelude exports them; the verifier's `stdlib-crypto` F1 is partly fixed for the same reason. | S | the crypto stream's S7 decision on which form owns the plain name; D3 | a plain `v4` cannot be called with a non-cryptographic generator, or its name says what it is | — |
| S9 | Documentation comments and a generated reference; a law file per v1 package | SC-11, SC-12, CLI-10, DOC-10 | PARTLY | Done: `oak doc <package>` for the library; seven native law packages. Left: a comment rule, the comments, the reference, the other law files. | L | SC-06 | item 5 of section 1 | — |
| S9 / SC-11 | `oak doc` for library packages, with comments | `stdlib-core` F9 | PARTLY | Done: `oak doc bytes` prints every public declaration with its comment (`bd1ccdcfd`, #1066; my run; `doc_list_stdlib_test.go`; `internal/doccmd/doccmd_test.go`, `TestEveryPublicDeclarationOfTheStandardLibraryIsShown`). Left: no rule requires a comment. 1,205 of 2,560 public declarations have one. In the proposed promise: `endian` 0%, `wide` 0%, `unicode` 0%, `array_list` 10%, `strconv` 18%, `strings` 26%, `bits` 29%, `varint` 33% (section 3.2). `oak doc` prints no effects. | S for the rule; M for the comments | SC-06; the comment form (CLI-10) | CI fails if a public declaration of a package in the promise has no comment | the owner's documentation pushes this week (tour, guides, manuals) do not touch library comments |
| S9 / SC-12 | Native law files for the v1 packages; `oak prove <file>` accepts qualified imports | `stdlib-core` F6 | PARTLY | Done: seven law packages under `spec/oak/stdlib_*`, 165 theorems, run by `TestSelfHostedLaws` (`formal.yml:443`) and `stdlib.yml:106`; ZigZag over `i64` is stated (`stdlib_varint/main.oak:16`). Left: `oak prove laws.oak` with a qualified import is `import: unsupported module "bytes"`, exit 2 (my run; the directory form works); no law file for `bytes` or `bitset`, although the tip prover decides `range_fits_exact` and `storage_bytes_covers` (my run, `p/core/prove1/`); 20 of the 26 packages proposed for the promise have no law file; whether a law file lives beside its package (the road map's C0) or under `spec/oak` is not settled. | S | B8 (package patterns and qualified imports in `oak prove`); D10 | SC-12's, and one law file per package of the promise | prover session (the prover written in Oak; not the file form) |
| S10 | Target constants the library needs, the cache-line size first | requests R5 | PARTLY | `rings.SpscCursor` is `struct(align: 128)` with its sides 128 bytes apart, and `sync` pads `RwMutex` and `Counter` to 128 (#962 for `rings`; `sync.oak:105-114`): both use the largest line everywhere. `MpscCursor` and `MpmcCursor` still pad by 60 bytes for a 64-byte line (`rings.oak:263`, `:366`). There is no target constant (`sync.oak:112-114` says so). | S | Q7: if `rings` and `sync` are experimental at 1.0 this is off the v1 path | a target constant for the line size, used by `rings` and `sync` | — |
| SC-16 | Generate `VERIFICATION.md` and the package list of `83` §9 from the registry | `stdlib-core` F14 | OPEN | No test or workflow reads `stdlib/VERIFICATION.md`. At least 30 registered packages have no row (`rings`, `slab`, `literals`, `wide`, `utf8`, `host`, `process`, `crypto/hmac`, `crypto/hkdf`, most of `net/*` among them). The footer still dates the snapshot 2026-09-14 while rows were added this week. `83-modules.md` §9 names 19 packages in prose. | S | SC-06 | SC-16's | the library session edits the file by hand with each proof |
| SC-17 | Per-package `*_test.oak` suites that import by path | `stdlib-core` F15 | PARTLY | Of the five packages the review found without a by-path test, three have one (`bitset_algebra`, `causal_frontier`, `unicode`); `hash_table` is imported by path only by the slice-helper shape test of #883; `filters` by none. No `*_test.oak` is under `stdlib/`; the Oak suites are under `examples/`. Per package: section 3.2. | M | SC-06 (which packages need one); T5 (where a library's own tests live for `oak test`) | SC-17's | the library session writes suites for the packages it adds |
| SC-18 | `oak vet` hides library warnings by default; the packages of the promise pass strict | `stdlib-core` F8 | DECISION | A program whose one import is `json`: 508 lines, 124 `OAK-D0103` and 5 `OAK-T0701`, every one at `<stdlib>` (101 at the review); `bytes`: 9 (7 at the review). `oak vet --profile strict` and `oak build --profile strict` exit 0 on them (my runs, `p/core/vet/`). Over the 25 packages proposed for the promise: 234 `OAK-D0103` in 18 library files (section 3.2). | S to count them in one line (Q30); M to make the promise strict-clean | Q30; the loop recognizer (A11) | SC-18's | — |
| SC-19 | Attribute library assertions to the library file; give traps a message | `stdlib-core` F10 | PARTLY | Done: F10's program prints `oak: assertion failed at <stdlib>/array_list.oak:10` (my run; #1057, #1108). Left: an out-of-range span store, and `filters.filter_index` with `cells: 0`, exit 133 and print nothing (my runs). | S | L9 (traps and exit status specified) | a bounds or division trap prints a located message | — |
| SC-21 | Growable collections, iteration helpers, print helpers, a byte-string hash | `stdlib-core` §5 | OPEN | After 1.0. `slices` adds search and comparison helpers and `probabilistic/filters.hash_bytes` hashes a byte view; nothing grows and nothing prints (`println` is undefined). | L | the allocation capability contract (`75` §17 step 6); the S2 conventions, so the bounded names leave room | SC-21's | library session (collections) |
| TXT-12 | Linear search and validate-once iteration | `stdlib-text` 5 | PARTLY | Done (`aa8283bac`; my run at `--opt 2`, instructions retired): `index_quad` 18 M and 0.00 s of user time; `split_quad4` 113 M for 800 KB against `text_split` 24 M for 200 KB. Left: the prefix strip is 6.31 G instructions at 200 KB, because `text_has_prefix` validates all of `src` on every call; the linear path is the `string`-typed `strings.has_prefix`. | S | TXT-05 | no `text_*` read operation validates its whole input on every call | — |
| TXT-16 | Close the data-pipeline and CI gaps | `stdlib-text` 18, 19 | OPEN | `stdlib.yml` regenerates and diffs `unicode.oak`, `encoding.oak` and `normalize.oak`, not `grapheme.oak`; `extract_unicode.py` does not exist; `examples/protobuf` is in no workflow; `examples/unicode/unicode.oak`, `examples/unicode/runes` and three `STRINGS_*.md` files at the root are still there; no public constant states the Unicode version. | S | D12 for the constant | TXT-16's | — |
| TXT-18 | Wire external suites | `stdlib-text` §6 | OPEN | No JSONTestSuite subset and no protobuf conformance input is in the tree; the reviewer's differential generators (`probes/stdlib-text/t/`) are not in it either. | M | A18 (the probe sets committed) | TXT-18's | — |
| TXT-19 | Formatting basics | `stdlib-text` §5 | OPEN | After 1.0. No `append_f64` and no padded integer form; `STABILITY.md` lists `strconv`'s "fixed-width padded forms" as direction. | S | TXT-04 | TXT-19's | — |
| TXT-20 | JSON breadth | `stdlib-text` 13 | OPEN | After 1.0, if `json` is experimental. `71-codecs.md` still lists floats, top-level arrays and dynamic values as unsupported; an unknown field is always an error. | L | TXT-06; Q7 | TXT-20's | — |
| TXT-21 | Path and time interop | `stdlib-text` §5 | PARTLY | After 1.0. Done: `path_is_local`, `path_valid_fs_name` (`86bc75fc1`; `e2e_stdlib_path_names_test.go`); the leap-second policy is stated (`time.oak:12`) and tested (`e2e_stdlib_time_test.go:461`). Left: a join-under-root helper. | S | — | a join-under-root helper with traversal tests | — |
| N1 | Place the 44 packages registered since the review's snapshot | in neither list | DECISION | 13 are `net/*` and 10 are `testing/*` (other streams). The other 21 are `atomic`, `bits`, `bufio`, `canon`, `cmp`, `crdt`, `glob`, `intrusive`, `kernels`, `probabilistic/filters`, `regex`, `slices`, `strconv`, `stream`, `strided`, `sync`, `syncnative`, `syncsim`, `uuidsecure`, `uuidshared`, `uuidsimd`. Four of them already have a stabilizing row (`bits`, `cmp`, `strconv`, `atomic`) and `stream` a direction row. Proposal: section 3.2. Why it is needed: S4 cannot be recorded without it, and Q7 was written when the registry had 56 packages. | S | Q7 | every registered package has a tier | library session (`bufio`, CRDT and collection packages are still being added) |
| N2 | Decide the contract defects the library session's proofs found | in neither list; the library session's input §3 | DECISION | Eight, each with a kernel-checked instance, code changes held: `seq_merge` leaves a stale index and returns `Ok` above 2^31 - 1 nodes; `rb_try_erase` does not return for a foreign hook; `hash_try_erase` tests `prev != i`, not membership; `sem_release`, `rw_read_enter` and `wg_add` assert overflow after the fetch-add; `dots_apply_delta` can wrap a `u32`; `ormap_counter_inc` over-counts after state loss; preconditions that hang or corrupt in normal mode (`heap_erase` of an absent element, `list_merge` with `dst == src`, and five more). Why it is needed: a package with a known contract defect cannot enter any tier above experimental, and items 3, 4 and 8 are questions of the failure convention (SC-05) and of G11 if "safe code" includes them. | S each | D11 | each is fixed, or the contract says the precondition and a test pins the refusal | library session holds the changes for the owner |
| N3 | Say what the library's proofs may cite at 1.0 | in neither list; G15 | DECISION | Lean files under `spec/lean/Oak/Stdlib`: 89 at the review's snapshot, 246 at the tip; 147,305 lines inserted under `spec/lean` in between. Every refinement proof of `crdt`, `intrusive`, `probabilistic/filters`, `uuid`, `sync` is Lean over an extraction. G15 says no v1 claim cites Lean. | — | D10 (beside Q1) | the rule is in the road map's section 6 | library session and prover session both add Lean models tonight |
| N4 | An API snapshot of each library package, and a committed baseline for the promise | in neither list; T4 names the gate | OPEN | `oak mod api --package bytes stdlib/bytes.oak` fails to type-check (`OAK-T1002 … ADT type Result not found`): a library source does not check without the spliced prelude (my run). `api-snapshot.yml` tests the mechanism on user modules; no baseline of the library is committed. Why it is needed: nothing else can hold "frozen" for a package, and the acceptance tests of SC-03, SC-05 and TXT-04 are tests over snapshots. | M | T4 (tools-modules stream); SC-01 (once the core types are language items a library source checks alone) | `oak mod api` emits a snapshot for every library package; the baseline of the promise is committed; `oak mod compat` fails a breaking change | — |
| N5 | One home for the numeric helpers | in neither list; `stdlib-core` risk 9 | DECISION | `min`, `max`, `abs`, `sqrt`, `floor` are unqualified builtins for floats only. `math.sqrt` is `OAK-M0105 package math has no member sqrt`; `min(a, b)` on `i32` is refused; `clamp` unqualified is undefined, with a help line that names `cmp.clamp`; integer `abs` is nowhere (my runs, `p/core/basics/`). | S | Q23 (are builtin names reserved) | each helper has one documented spelling, and the other spellings are a diagnostic that names it | — |

### 3.2 The cut, package by package

A proposal, for Q7 to confirm or change; nothing in the tree records a cut. It follows the
road map's recommendation for Q7 ("core data structures, text without `json` and
`protobuf`, the hosted command-line set, `hash` digests and OS entropy; keyed
cryptography, rings, kernels, `tensor` and networking are experimental") and the review's
tiers, extended to the 44 packages registered since.

**Place:** **P** proposed for the v1 promise once what the last column lists is done;
**E** importable and experimental, outside the promise, behind the opt-in of S3; **T**
target realization, outside the portable promise, follows its port; **V** verification
support, follows the testing surface; **fold** merge into the named package before the
freeze. Packages whose placement another inventory owns are grouped at the end.

**Columns.** Layer and environment are the ones `stdlib/layering_test.go` checks. Pub is
public declarations. Mark is the package's own row in `STABILITY.md` at the tip. Names:
"short" when no public member repeats the package's name, else how many do. Failure is
what the package uses today: R `Result`, O `Option`, B a `Bool` that reports a
recoverable failure, K a record with `ok: Bool`, S a sentinel value, U a status integer
in a state record, A accessor helpers that return a default on `Err`, T a trap on bad
input. Opaque is `pub(opaque)` records of public records. Doc is the share of public
declarations with a comment on the line above. Tests is the number of Go test files and
of `*_test.oak` files that import the package by path (tests through the flat
`import(std)` are not counted: that surface is to go). Laws is native theorems under
`spec/oak/stdlib_*`, then where the universal laws are today. Numbers come from
`stdlib-core-work/inventory.py`, `returns.py` and `tests-by-path.txt`, run over the
snapshot.

| Package | Layer | Pub | Mark | Place | Names | Failure | Opaque | Doc | Tests | Laws | What stands between it and a frozen API |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| core prelude (`std.oak`) | core | 79 | direction (the cut and the `Option` migration) | **P** for `Optional`, `Result`, `Ordering`, `Overflow` and generic helpers; the 72 collection and codec names leave | — | R, own `RingPush` | 0 of 6 | 34% | flat only | 0; none | S1 (SC-01): the split, and the collision diagnostic; L5: the four types as language items found by identity; D2, D9; generic `is_ok`, `unwrap_or` to replace 58 accessors (SC-05) |
| `bytes` | foundation | 15 | stabilizing | **P** | short | R (`CopyError`, `RangeError`), O | no state | 73% | 18, 26 | 0; Lean | `compare: i32` beside `order: Ordering`; the `Option` spelling (D9); error-type naming (D4); a law file (`range_fits_exact` decides at the tip); 7 strict-profile assumptions in its own source (SC-18) |
| `bits` | foundation | 51 | stabilizing | **P** | short, a width in every name | R (checked forms) | 0 of 6 | 29% | 4, 0 | 80; Lean | comments on 36 declarations; an Oak suite; decide whether a named integer constraint (L7) replaces the per-width names before 51 of them freeze |
| `cmp` | foundation | 23 | stabilizing | **P** | short | O (`partial_f32`, `partial_f64`) | no state | 39% | 5, 6 | 56; Lean | the integer templates declare no constraint (SC-10, L7); N5; comments |
| `slices` | foundation | 25 | none | **P** | short | R (`RangeError`), O | no state | 52% | 1, 9 | 0; Lean at `u32` | a `STABILITY.md` row and a chapter of its own; callback rows are `effects { }` and a callback cannot read the caller's storage (S8, L11); `RangeError` duplicates `bytes.RangeError`; a law file |
| `endian` | foundation | 13 | stabilizing | **P** | short | R (`Error`) | no state | 0% | 6, 0 | 0; Lean | comments on all 13; a law file (the `u32` round trip decides at the tip in 33 BDD nodes); an Oak suite |
| `utf8` | foundation | 8 | stabilizing | **P** | short | R (`Error`) | no state | 75% | 6, 0 | 0; Lean (the vector validator) | `decode` and `encode` have not moved from `strings` (`72-utf8.md` §5); the Table 3-7 kernel is compiled into `utf8` and `strings` (a declared shared fragment in `layering_test.go`); a law file; an Oak suite |
| `strconv` | foundation | 66 | stabilizing | **P** | short, a width in every name | R (`FormatError`, `ParseError`) | 0 of 2 | 18% | 2, 0 | 10; Lean | `STABILITY.md` lists the package's name itself as direction; padded forms; comments on 54 declarations; an Oak suite; the per-width question of `bits` |
| `atomic` | foundation | 12 | stabilizing | **P**, with L8 | short | none | no state | 0% | 4, 0 | 0; Lean for the step functions | L8 (atomics in a compiler-known library, the execution model stated); comments; weak compare-exchange and pointer carriers are direction |
| `math` | foundation | 40 | covered by the float row | **P** | short | none | no state | 50% | 3, 0 | 0; extraction, no laws | N5 (`math.sqrt` does not exist); a row of its own; no law is stated about any function |
| `mx` | foundation | 9 | none | **E** | short | none | 0 of 1 | 88% | 2, 0 | 0; none | MXFP4 block formats; the review placed it experimental or out; Q7 |
| `bitset` | storage | 5 | stabilizing | **P** | short | R (`Error`) | no state | 80% | 2, 0 | 0; Lean | a law file (`storage_bytes_covers` and read-after-set decide at the tip); an Oak suite; absorb the two operations of `bitset_algebra` first |
| `bitset_algebra` | storage | 9 | none | **fold** into `bitset`; the flags stay E | by stem | R (`FlagError`), B | 0 of 1 | 11% | 1, 0 | 0; none | `COLLECTION_PORTS.md` asks users to treat `FlagBits` fields as private |
| `buffer` | storage | 16 | stabilizing | **P** | short | R (`Error`), a sticky `Builder.failed` | 0 of 2 | 56% | 6, 0 | 0; Lean | SC-09 (`Cursor`, `Builder` are open records); D5; two builders in the library (`buffer.Builder`, `strings.TextBuilder`) with different failure states; a law file |
| `array_list` | storage | 10 | stabilizing | **P** | short | R (`Error`) | 0 of 1 | 10% | 1, 0 | 0; Lean at `u8` | SC-09 (a forged `Cursor.length` is accepted, my run); D5; comments on 9 declarations; one by-path test file; a law file |
| `sort` | storage | 19 | none | **P** | 19 of 19 | R (`SortError`), O | 0 of 1 | 84% | 8, 7 | 2; Lean (`u32`, full range) | SC-03 (all 19 names); SC-10 (no constraint: 14 errors inside the library); callback rows (S8); a mark and a chapter; the universal law is Lean (SC-14) |
| `hash` | storage | 12 | none | **P** for SHA-256 and CRC-32C; BLAKE3 is the crypto inventory's | short (algorithm names) | B (`sha256_final`, `sha256`, `blake3_final`, `blake3`) | 0 of 2 | 75% | 8, 0 | 0; extraction, no laws | `sha256_final` and `blake3_final` report a short destination by a `Bool` that a caller can drop, and then no digest was written (SC-05; L6, results that must be used); `Sha256State` and `Blake3State` are public, copyable records (SC-09; `stdlib-crypto` F3 reproduces); a mark |
| `random` | storage | 9 | none | **P**, named or documented as non-cryptographic | 7 of 9 | none | 0 of 1 | 88% | 4, 0 | 0; Lean | SC-03; SC-09 (`Xoshiro`); D5; `splitmix64_next` returns no advanced state; S7 (which `uuid` form may take it) |
| `hash_table` | storage | 11 | none | **E** | 7 of 11 | R, O, B (`hash_table_remove`) | 0 of 1 | 9% | 1 (a shape test), 0 | 0; none | keys are `u64` only; tombstones are never reclaimed; `intrusive` now has a chained hash set and the owner's policy prefers it: keep one |
| `filters` | storage | 11 | none | **E**; decide against `probabilistic/filters` | by stem | R (`FilterError`), B | 0 of 1 | 27% | 0, 0 | 0; none | no test imports it by path; `filter_index` divides by an unchecked `cells` (exit 133, my run); the library now has two filter packages |
| `slab` | storage | 12 | none | **E** | 12 of 12 | K (`SlabAlloc`, `SlabFree`) | 0 of 5 | 58% | 2, 0 | 0; Lean hand model | a stale `Slab` value allocates a live slot twice (my run); SC-05; SC-09 (a generation is forgeable) |
| `arena` | storage | 10 | none | **E** | 8 of 10 | K (`Reservation`) | 0 of 2 | 60% | 2, 0 | 0; none | as `slab`; `align_up_ge` is open in the prover (the node budget, on `%`) |
| `causal_frontier` | storage | 5 | none | **E**, with `crdt`, which imports it | 5 of 5 | R | no state | 20% | 0, 1 | 0; Lean hand model | the review placed it with the database project |
| `intrusive` | storage | 165 | none | **E** at 1.0; D13 asks whether the owner's policy of 2026-11-29 wants it in the promise | short (`list_*`, `rb_*`, `heap_*`, `hash_*`) | R (`Error`) in 22 functions; 61 return `()`, some under documented preconditions that are not checked (N2 item 8) | 0 of 7 | 55% | 4, 1 | 0; Lean refinement over the extraction | N2 items 3, 4, 8; requests R1, R4, R10 (headers are `[1]Queue` spans); 165 names written in two days, no second consumer yet (`75` §17 step 9); timer-wheel proofs in flight |
| `probabilistic/filters` | storage | 117 | none | **E** | short | R (`Error`) | 0 of 8 | 49% | 2, 1 | 0; Lean | cuckoo relocation, counting removal and xor/fuse completeness are unproved; the shared forms are model-checked only; the only two-segment path outside `crypto`, `net` and `testing` |
| `strings` | text | 118 | none (`70-strings.md` is marked frozen for the language type) | **P** | two regimes: `text_*`, and 4 short `string`-typed members | R (`TextError`, `TextParseError`), O, U (`TextBuilder.status`), A, T (13 functions assert valid UTF-8) | 0 of 6 | 26% | 17, 6 | 0; Lean for the codec, folding and cursors | TXT-02 (D7), TXT-03, TXT-04, TXT-05 (D8), TXT-09; SC-09; comments on 87 declarations; the largest rename of the cut |
| `unicode` | text | 9 | none | **P** | 9 of 9 | none | 0 of 1 | 0% | 1, 0 | 0; extraction, no laws | comments; D12 (no constant states the Unicode version); `extract_unicode.py` (TXT-16); `unicode_in_ranges(table, …)` is public while every table is private |
| `grapheme` | text | 29 | none | **P** | 11 of 29; 18 public `u32` constants | none | 0 of 1 | 44% | 3, 0 | 0; Lean hand machine | kinds as `u32` constants (TXT-04); its generator is not diffed in CI (TXT-16); D12 |
| `normalize` | text | 34 | none | **P** | 23 of 34; 11 public `u32` constants | R (`NormalizeError`), A | no state | 47% | 3, 0 | 0; Lean hand model and table data | `normalize_form(…, form: u32)` (TXT-04); no stream-safe mode (`RunTooLong` above 256 non-starters); D12 |
| `encoding` | text | 28 | none | **P** | short but for 5 accessors | R (`EncodingError`), A | no state | 35% | 3, 0 | 3; Lean (every codec's round trip) | `Bool` flag pairs as parameters (`base64_encode(dst, src, url, pad)`) (TXT-04); the padding policy (D14); comments |
| `float` | text | 22 | none | **P** | 21 of 22 | R (`FloatError`), A | no state | 36% | 2, 0 | 0; an extraction Lean cannot decide | the spelling to freeze (D15); the rename; no error offsets |
| `varint` | text | 18 | none | **P** | 14 of 18 | R (`VarintError`), A (`varint_value` is zero on `Err`) | 0 of 2 | 33% | 3, 2 | 7; Lean | SC-03, SC-05 |
| `wide` | text | 3 | none | **P**, or **fold** into `bits` | short | none | no state | 0% | 1, 0 | 0; none | three functions over `u128`; `bits` already has the wide product |
| `path` | text | 25 | none | **P** | 25 of 25 | R (`PathError`), O, A, integer codes (`path_match_code`) | 0 of 2 | 60% | 4, 2 | 0; Lean | `PathRange` (D7); the rename; say that it is lexical and slash-only |
| `glob` | text | 1 | none | **fold** into `path` | — | R | no state | 100% | 1, 2 | 0; in `path`'s extraction | one public function |
| `url` | text | 25 | none | **P** | 25 of 25 | R (`UrlError`, no offset), O, A (`url_value` is `url_empty()` on `Err`) | 0 of 3 | 48% | 3, 3 | 0; Lean | `UrlRange` (D7); whether errors carry an offset (a field changes the type); the rename |
| `uuid` | text | 42 | none | **P** after S7 | 37 of 42 | R (`UuidError`), O, A, an `i32` ordering | 0 of 1 | 71% | 4, 2 | 0; Lean | TXT-07 (the plain `uuid_v4` takes `Xoshiro`); 18 names became 42 this week; the rename |
| `uuidsecure` | text | 3 | none | **E** (it imports `crypto/drbg`) | 3 of 3 | R | no state | 100% | 0, 1 | 0; none | follows the crypto cut |
| `uuidsimd` | text | 1 | none | **E**; keeping it is with the owner | 1 of 1 | R | no state | 100% | 0, 1 | 0; none | its speedup is unsettled (4x in one run, 1.18x in another, by the library session's account) |
| `uuidshared` | text | 7 | none | **E** | 7 of 7 | R | no state | 85% | 1, 0 | 0; model-checked | atomics; no liveness property |
| `json` | text | 63 | none (derived codecs are stabilizing as a language form) | **E** | 61 of 63 | R, B, K (`JsonKeyScan`), U (`JsonEncoder.status`), A | 0 of 8 | 34% | 4, 0 | 0; none | TXT-06 (63 exports freeze the scanner's internals); 30 strict-profile assumptions in its own source; TXT-20 |
| `protobuf` | text | 33 | none | **E** | short | R (`Error`) | 0 of 2 | 18% | 1, 7 | 0; Lean for the wire reader | 9 names became 33 this week; in no workflow by its example suite (TXT-16) |
| `literals` | text | 9 | none | **E** (the compiler reads its source) | short | S (`find_from`, `which_at`) | 0 of 1 | 100% | 1, 0 | 0; a proved scanner | sentinel results; four table parameters on every call |
| `crdt` | text | 141 | none | **E** | short (`gcounter_*`, `lww_*`, `seq_*`) | R (`Error`) | 0 of 12 | 68% | 6, 8 | 0; Lean refinement over the extraction | N2 items 1, 2, 6, 7; where it sits in the layering is with the owner; `sam/crdt-seq-slab` to land or drop |
| `reduce` | parallel | 10 | stabilizing (`reduce.reduce` is direction) | **E** | short | none | no state | 100% | 9, 1 | 0; hand model | function-typed parameters do not extract |
| `tensor` | parallel | 32 | stabilizing | **E** (Q7) | 17 of 32 | T (15 assertions) | 0 of 4 | 96% | 6, 0 | 0; Lean | Q7 |
| `shape`, `strided`, `canon`, `kernels` | parallel | 10, 19, 18, 4 | none (kernels as a language form are stabilizing) | **E** (Q7) | short | R (`strided.Error`) | 0 of 2 | 80–100% | 2, 0; 1, 1; 1, 2; 1, 1 | 0; Lean for `strided` and `canon` | three of the four were lifted from `ml` this week; their hand models are not linked to the extraction |
| `rings` | parallel | 35 | none | **E** (Q7) | short | B (push), O (pop) | 0 of 7 | 77% | 7, 1 | 7; Lean hand model | Oak has no thread API; S10; the borrow rule for spans of globals across foreign calls (requests R11) |
| `stream` | service | 37 | direction | **E** at 1.0, unless the hosted set needs it | short | named outcomes (`Status`, `Transfer`) | 0 of 4 | 62% | 15, 9 | 0; Lean | first increment 2026-11-29; its row says the status set and helper spellings may change |
| `bufio` | service | 30 | none | **E** | short | named outcomes (`Poll`, `Peek`) | 3 of 6 | 63% | 2, 4 | 0; Lean for line splitting | in flight (#1138 landed bytes and tokens; a token scanner is not built); the generic reader and writer do not extract |
| `sync`, `syncnative`, `syncsim` | service, realization, verification | 73, 16, 12 | none | **E** | short | `Bool` from the try forms; a `Step` machine | 0 of 12 | 61–100% | 2, 2; 1, 0; 0, 1 | 0; hand models and TLA+ | N2 item 5; untested on Linux; no liveness; the parking shim is unproved; S10 |
| `regex` | realization | 8 | none | **E** | short | R (`Error`) | 1 of 2 | 0% | 0, 2 | 0; a range lemma | it binds the host's engine and allocates; no comments |

Placement owned by another inventory (listed so that the 100 add up):

| Packages | Count | Layer | Mark | Owner | Road map's recommendation |
| --- | --- | --- | --- | --- | --- |
| `host`, `process`, `time` | 3 | realization, service, text | none | hosted | **P** as "the hosted command-line set" (Q7); `time` has 108 public names |
| `processnative`, `streamnative`, `entropynative`, `pagesnative`, `timenative`, `timehost`, `ionative`, `objc` | 8 | realization | `ionative` under the IO port row (stabilizing) | hosted | **T**; D16 asks where realization packages live |
| `iosim`, `objsim`, `timesim`, `processsim`, `streamsim`, `entropysim` | 6 | verification | `iosim` under the IO port row | hosted, testing | **V** |
| `crypto/subtle`, `crypto/hmac`, `crypto/hkdf`, `crypto/drbg` | 4 | storage | "experimental" in prose (`source.go:332`) | crypto | **E** (Q7); OS entropy in the promise |
| `net`, `net/mail`, `net/tcp`, `net/udp`, `net/quic`, `net/http`, `net/grpc`, `net/stream`, `net/status`, `net/tls`, and three test doubles | 13 | realization, service, verification | none | networking | outside the promise (Q8) |
| `testing/laws`, `testing/consistency`, `testing/property`, `testing/iotest`, `testing/differential`, `testing/simulation`, `testing/emulation`, `testing/hypothesis`, `testing/fuzz`, `testing/stress` | 10 | verification | the first two direction | testing | **V**; `import(testing)` itself is stabilizing |

**What the table adds up to.** 26 packages are proposed for the promise (25 and `atomic`,
which waits on L8), 2 fold into one of them (`bitset_algebra`, `glob`; `wide` may), 28
are experimental here, and 44 are placed by another inventory. Of the 26:

- **Mark:** 10 have a `STABILITY.md` row, all stabilizing. The other 16 need one, and 15
  of those (`slices`, `sort`, `hash`, `random`, `varint`, `wide`, `unicode`, `grapheme`,
  `normalize`, `encoding`, `float`, `path`, `url`, `uuid`, `strings`) have no chapter of
  their own to mark.
- **Names:** 11 repeat the package's name and need the rename (`sort`, `random`,
  `varint`, `strings`, `unicode`, `grapheme`, `normalize`, `float`, `path`, `url`,
  `uuid`): about 350 public names.
- **Failure:** 8 export accessor helpers that default on error (`strings`, `varint`,
  `encoding`, `float`, `normalize`, `path`, `url`, `uuid`); `hash` reports failure by
  `Bool`; `strings` traps on invalid UTF-8 and keeps a status integer.
- **State:** none of the 31 public record types of the 26 is opaque. Result records can
  stay open; the 11 state records are `buffer.Cursor`, `buffer.Builder`,
  `array_list.Cursor`, `hash.Sha256State`, `hash.Blake3State`, `random.Xoshiro`,
  `strings.TextBuilder`, `strings.TextSplitCursor`, `strings.TextFoldCursor`,
  `grapheme.GraphemeState` and `uuid.UuidV7State`.
- **Effects:** none of the 26 binds an extern symbol or declares a host effect. `slices`
  and `sort` take callbacks, each declared `effects { }`; what a callback may capture is
  L11 (requests R4), and S8 has to be decided before those signatures freeze.
- **Docs:** 15 of the 26 have a comment on fewer than half of their public
  declarations; `endian`, `wide`, `unicode` and `atomic` have none.
- **Tests:** every one of the 26 is imported by path by at least one Go test file; 17
  have no `*_test.oak` suite that imports them by path.
- **Strict profile:** `oak vet` over one program that uses each of the 25 (`atomic`
  apart) lists 234 `OAK-D0103` loop assumptions and 29 `OAK-T0701` reports, every one in
  a library file (my run, `p/core/census/`): `strings` 66, `float` 27, `url` 22, `sort`
  21, `path` 20, `encoding` 18, `utf8` 11, `hash` 10, `normalize` 9, `bytes` 7,
  `strconv` 6, `uuid` 4, `grapheme` 4, `varint` 2, `unicode` 2, `random` 2, the prelude
  2, `slices` 1. `bits`, `cmp`, `endian`, `math`, `bitset`, `buffer`, `array_list` and
  `wide` have none. A generic body is checked only where it is instantiated, so
  `slices`, `sort` and `array_list` are counted low.
- **Proofs:** 6 have native theorems (`bits`, `cmp`, `strconv`, `sort`, `varint`,
  `encoding`). By `stdlib/VERIFICATION.md`'s account, which I did not check against the
  Lean files, 21 of the 26 have Lean theorems over an extraction or a hand model;
  `math`, `hash`, `unicode` and `float` have an extraction and no law that Lean can
  decide about it, and `wide` has neither. Under G15 none of that can be cited at 1.0
  unless D10 says so.

## 4. Order

The road map puts all of S in v0.5. Three of its pieces are breaking changes that grow
with every package and example written before them (44 packages in two days, each
spelling `Option` and many tested through the flat prelude), so this order moves them to
v0.2, beside L1–L3, for the reason the road map gives for those: each later release
makes them dearer.

**Step 0. Decisions (the owner; nothing else starts without them).** Q7 with the
proposal of 3.2 and N1; D1 and D2 (the flat import and what is in scope with no import);
D3, D4, D5 (names, failure, state: one style); D6 (the opt-in); D7 (#107). D8 to D17 can
follow, each before the package it shapes is swept.

**Step 1. Mechanism (v0.2, with L1–L3). All parallel; none needs another.**

1. SC-06 (S3): a tier per package in the registry, the opt-in line in `oak.mod` (one
   mechanism with L3's feature gate), a test that every registered package has a tier
   and a `STABILITY.md` row. M.
2. TXT-03, first half (S1): `import(std)` beside a package import, or outside a module
   that opts in, is a coded diagnostic with a position; the collision and fluent-call
   messages get codes. S.
3. N4: an API snapshot of a library package, with the tools-modules stream (T4). M.
4. SC-12: the file form of `oak prove` takes qualified imports; law files for `bytes`,
   `bitset`, `endian`, `array_list` and `wide` from theorems the tip prover already
   decides (section 7, SC-13); the home of a law file is fixed. S.
5. The small independent items: SC-16, SC-19, SC-20, TXT-07, TXT-09, TXT-16, N5, S10.
   S each.

**Step 2. The prelude and the flat surface (v0.2 to v0.3).** SC-01: the four core types
become language items (L5, with the freeze stream) and the 72 other prelude names move
to packages or go. Then the migration: 55 example files, 117 files under `compiler/`, 47
documentation files and `net/status` leave `import(std)`; the 18 regular expressions,
`SugarPackages` and `CompatibilityNames` are deleted, which needs the compiler's fluent
calls, derived codecs and text literals to name library members by identity. M, then L
(mechanical, and it splits by directory). This is the longest piece, and step 3 waits on
it: renaming a member while the flat surface exists means keeping two spellings in the
regex tables.

**Step 3. One sweep per package (v0.5). Parallel across packages; serial inside one.**
For each of the 26: `Optional` (SC-02), names (SC-03, TXT-04), failure (SC-05), opaque
state (SC-09), declared constraints (SC-10, after L7), callback rows (S8, after L11), in
one change with one API-snapshot diff, so that a package breaks its users once. Order:
the foundation leaves first (`bytes`, `bits`, `cmp`, `slices`, `endian`, `utf8`,
`strconv`), then storage (`bitset`, `buffer`, `array_list`, `sort`, `hash`, `random`),
then text, `strings` last. `strings`, `path` and `url` wait on TXT-02, which is language
work (#107) in the freeze stream and should start at step 0: it is the one L item on
this path that this stream cannot do itself. TXT-05 and TXT-12 are part of the `strings`
sweep. TXT-06 is in the sweep only if Q7 keeps `json`.

**Step 4. Evidence per package (v0.5; beside step 3, per package, once its names are
settled).** Comments and the rule (SC-11); an Oak suite by path (SC-17); the 234
strict-profile sites (SC-18, or the recognizer in stream A); a law file (SC-12), whose
loop laws need C1 for bounded statements and C3 for universal ones; TXT-18. N2's eight
defects are fixed or written into contracts before their packages get any tier above
experimental.

**Step 5. Record and freeze (v0.5, then v1.0-rc).** S4 and TXT-11: a row per package,
`STATUS.md` rows, `70-strings.md` split into implemented and target text,
`VERIFICATION.md` generated (SC-16), the API baseline committed (N4). Then the road
map's release-candidate cycle: Oak OS and the database use the 26 for one cycle with no
change to a frozen surface, which is also step 9 of `75-standard-library.md` §17.

**After 1.0.** SC-21, TXT-19, TXT-20, the rest of TXT-21; SC-14 and the loop laws of
TXT-17 unless Q1 puts C3 before v1.0; graduation of experimental packages.

**Critical path.** Q7, D1 and the style decisions; then SC-01 with L5; then the migration
off `import(std)`; then the sweep of the 26, with `strings` behind #107; then the
baseline and the recorded cut; then the release-candidate cycle. The two long poles are
the migration (step 2) and #107 (TXT-02); everything else on the path is M or smaller
and parallel across packages.

**By release.** v0.2: steps 0 and 1, and the start of step 2. v0.3: the rest of step 2;
the law files that C1 makes possible. v0.4: nothing of this stream but SC-14, if Q1 says
so. v0.5: steps 3, 4, 5. v1.0-rc: the cycle.

**Total of what remains, by size.** Before 1.0: 16 S (SC-12, SC-15, SC-16, SC-19, SC-20,
TXT-07, TXT-09, TXT-11, TXT-12, TXT-16, N1, N5, S10, and the small halves of TXT-03,
SC-11 and SC-18), 16 M (SC-01, SC-02, SC-03 for the promise, SC-05, SC-06, SC-09, SC-10,
SC-17, TXT-04, TXT-05, TXT-06, TXT-18, N2, N4, and the large halves of SC-11 and SC-18),
3 L (the migration of TXT-03, TXT-02, TXT-17), and 1 XL (SC-14) only if Q1 requires it.
After 1.0: 2 S (TXT-19, TXT-21) and 2 L (SC-21, TXT-20).

## 5. Decisions needed

The road map's numbers first, then the questions of the two reports that have no number
(D1 to D17, numbered here). "Core n" and "text n" are the question numbers in the
reports' section 8. All 16 of those questions are open: none is answered in the road
map's section 6, though the tree has moved on three of them (D8, D9 and D14).

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| Q7 (core 7, text 5) | The cut: which packages are in the promise. Written when the registry had 56 packages; it has 100. | (a) The 26 of section 3.2. (b) Only the ten stabilizing packages and `strings`. (c) Wider: also `intrusive`, `json`, `stream`, `bufio`. | S4, TXT-11; the scope of SC-03, SC-05, SC-09, SC-11, SC-17, SC-18; whether TXT-06, TXT-20 and S10 are before 1.0 | (a), recorded in the registry in the change that lands SC-06. `rings`, `json`, `protobuf` experimental, as both reports recommend. |
| Q8 | Networking in the library. | In or out of the promise. | 13 registered `net` packages; `net/status` is the one library package on the flat prelude | Out, as the road map recommends; the networking inventory owns it. |
| Q30 | Does `oak vet` list the library's own warnings for a user's program? | List all; count them in one line with a flag to list. | SC-18 | The road map's: count in one line. 234 assumptions sit in the 25 packages proposed for the promise. |
| Q4 (text 4) | Is there a `rune` type? | A refined `u32`; or strike `70-strings.md` §9 and keep `u32`. | the scalar parameter type of `strings`, `unicode`, `utf8`; TXT-11 | Decide with Q4. The annotated name builds as `u32` since `f0d3dbc5`; the library uses bare `u32` and a run-time `InvalidScalar`. |
| Q1 with D10 (core 5; N3) | What may the library's evidence cite at 1.0, and must every package of the promise have natively checked laws? | (a) A native law file per package is required; Lean refinement proofs stay as a legacy check outside the evidence statement (Q1's recommendation applied to the library). (b) Library refinement proofs may cite Lean at 1.0. (c) Stop adding Lean for the library until C0–C2. | G15 for the library; SC-12, SC-14, TXT-17; what the library session does next | (a), and (c) for packages placed experimental: the Lean theorems name the invariants the native system has to re-derive, and 157 files were added in two days. The owner's call, beside Q1. |
| D1 (core 1, text 2) | Is `import(std)` part of 1.0? | Keep (two names for every function and the regex tables freeze); gate behind an opt-in; remove. | S1, TXT-03; SC-03 (a rename while it exists keeps two spellings); MP-09, ECH-7 | Remove before the release candidate; refuse it beside a package import at v0.2. Both reports and the road map's S1 say so. |
| D2 (core 2) | What is in scope with no import? | Nothing (today: `Option` is not found); the four core types and generic helpers; the whole prelude. | SC-01; L5 (LDF-4); DS-13; the checked builtins, which need `Result` and `Overflow` | The four core types and four to six generic helpers, always. The tree has `Ordering` and `index_range_fits` in the prelude already. |
| D3 (core 3) | Short names everywhere? | Short names behind the qualifier; keep prefixes; allow both. | SC-03, TXT-04; the rename of about 350 names in 11 packages | Yes. 60 of 100 packages already have no repeated name, and every package added since the review is in that style but the three `uuid*` ones. |
| D4 | One failure convention, and how an error type is named. | `Result[T, pkg.Error]` for every recoverable failure, one `Error` per package unless an operation's set is strictly smaller; or keep five. Open or closed error ADTs (the road map's "open-ADT policy"). | SC-05; the 58 accessors; N2 items 3, 4, 8 | The review's: `Optional` for absence, `Result[T, pkg.Error]` for failure, generic `is_ok`, `unwrap_or` in the core. Twelve packages already name their error `Error`. |
| D5 (core 6) | One convention for mutable state. | A one-element span checked at run time (today in `array_list`, `buffer`, `rings`, `random`, `intrusive`); a mutable borrow of one record (requests R10, a language change); a value threaded through results (`arena`, `slab`, the builders). | SC-09; SC-20 (the slab check); every stateful signature of the promise; L11 | Decide with L11 before any rename. If the span stays, make its length a type fact. The value-threaded allocators cannot detect reuse (my run of F11). |
| D6 (core 4) | How is a package marked experimental? | A path prefix (`x/rings`) with an opt-in line; a tier in the registry with an opt-in line and no rename; prose. | SC-06, S3; CS-05; every package placed E in 3.2 | A tier in the registry and an `experimental <path>` line in `oak.mod`, the same mechanism as L3. A prefix would rename 28 packages now and again at graduation. |
| D7 (text 1) | Is the 1.0 text API offset-based or view-based (#107)? | Views may be stored in records (language work); or freeze ranges and unify the four range types, saying view-returning forms will be added beside them. | TXT-02; the sweep of `strings`, `path`, `url`; TXT-11 | Do not freeze those three until #107 is decided. If views slip past 1.0, one core range type. |
| D8 (text 3) | Should `strings` take `string`, not `[]u8`? | Yes for search, compare and trim; no. | TXT-05, TXT-12; 13 trapping functions | Yes. The tree started: four functions take `string`. Record it and finish, with byte-level forms in `bytes`. |
| D9 | `Option` or `Optional`. | One name; both spellings forever (today's alias). | SC-02; L5; every signature that mentions absence | `Optional`, as `75-standard-library.md` §5 says, with the old spelling removed by a fixing formatter. No package uses `Optional`; those written since the review that need absence write `Option` (`slices`, `cmp`, `bufio`, three `testing/*`). |
| D11 (N2) | The eight contract defects the proofs found. | Fix each; or state the precondition and leave the behavior. | N2; `crdt`, `intrusive`, `sync` leaving the experimental tier | Fix 1 to 6, which break a stated contract (3 and 4 are in the forms named safe). Write 7 into the contract. For 8 decide with D4 whether a normal-mode form may hang or corrupt on a broken precondition; G11 says safe code may not. |
| D12 (text 6) | The Unicode version across 1.x. | Fixed for 1.x; may advance in a minor release. | `unicode`, `grapheme`, `normalize` in the promise; TXT-16's constant | May advance in a minor release, with an exported constant and the conformance files updated in the same change. |
| D13 | Is `intrusive` in the promise at 1.0? The owner's policy of 2026-11-29 makes it the default linked structure. | In (165 names, two days old, three held defects); experimental at 1.0 with the prelude's lists and heap removed in its favor. | SC-01 (where the prelude's collections go); Q7 | Experimental at 1.0. Without it the promise has no list, heap or ordered map; say so in the release notes. |
| D14 (text 7) | Leap seconds; base64 padding. | Keep rejecting `:60`; keep accepting padded and unpadded input. | `time`, `encoding` in the promise | Document both as deliberate. The leap-second half is done in the tree (`time.oak:12`, tested). |
| D15 (text 8) | Freeze Go's `%g` float spelling and `+Inf`, `NaN`? | Yes, named as such; leave room for another spelling. | `float` in the promise | Yes. |
| D16 (core 8) | Where do realization packages live? | Top-level names (`processnative`); `<port>/native` and `<port>/sim`. | 16 packages (14 of the hosted inventory, and `syncnative`, `syncsim`); whether `internal/` is enforced | `<port>/native`, `<port>/sim`, renamed before the freeze. |
| D17 (N5) | One home for `min`, `max`, `abs`, `sqrt`, `clamp`. | Float builtins plus `cmp` for integers (today); widen the builtins to integers; qualified only. | SC-15; `math`, `cmp` in the promise; Q23 | Keep the float builtins, re-export them from `math`, keep integers in `cmp`, add integer `abs`. |

## 6. Risks and unknowns

1. **The library grows faster than it is cut.** 44 packages and 1,394 public
   declarations in two days. Each adds to the sweep of step 3: names in the old spelling
   (`Option` in every new package), users of the flat prelude, Lean that G15 has to
   retire. A decision on Q7 and D1 this week costs less than the same decision in two.
2. **The packages of this week were not reviewed.** The review read 56 packages at
   `6152059b`. Five of the 26 proposed for the promise did not exist then (`bits`, `cmp`,
   `slices`, `strconv`, `atomic`), `utf8` had two public names and has eight, and by the
   library session's account its packages merged without a completed CI run. Their own proofs found eight
   contract defects (N2). The promise should not freeze a package nobody outside its
   author has read: a review pass over those six belongs before step 5.
3. **G15 against the library's evidence.** Every universal law about a loop is Lean.
   The native prover at the tip decides straight-line code, `Result` locals, fixed
   arrays and word-level identities (my runs), and enumerates small domains; it has no
   induction. If Q1 keeps C3 after 1.0 and D10 forbids citing Lean, the 1.0 evidence for
   `sort`, the codecs and the byte copies is tests and bounded theorems.
4. **A rename is compiler work, not only library work.** Fluent calls, derived codecs
   and text literals name members of `strings`, `json`, `bytes` and `buffer` by their
   flat spelling (`stdlib.SugarPackages`, `stdlib.CompatibilityNames`; `compiler/modules.go:316`, `compiler/stdlib.go:398`).
   Renaming those members without first resolving the sugar by identity breaks the
   generated code.
5. **#107 is borrow-checker work.** Storing a view in a record needs a destination
   lifetime for aggregates. The borrow checker stays outside every proof at 1.0 (the
   road map's section 7), so a hurried change there is a G11 risk; if it slips, the text
   API freezes on offsets.
6. **Nothing can hold a library package frozen today.** No API snapshot of a library
   package can be produced (N4), and it depends on SC-01. Until then "stabilizing" is a
   sentence in `STABILITY.md` that 44 new packages in two days did not consult.
7. **Traps on data.** Thirteen `strings` functions abort on invalid UTF-8, which is
   input, not a programmer's error; `filters.filter_index` divides by an unchecked
   field. The extraction reads a default where compiled code traps (library session, §4),
   so no Lean theorem says a library function does not trap, and every one takes a fuel
   hypothesis for termination.
8. **The documentation teaches the surface that is to go.** 47 files under `docs/` use
   `import(std)` (146 occurrences), among them material written this week. Step 2's
   migration includes them.
9. **Two consumers per package.** `75-standard-library.md` §17 step 9 freezes a package
   only after two external consumers agree with its shape. Oak OS and the database are
   the two; nobody has listed which of the 26 each uses.
10. **Unknown: performance of the new packages.** Every benchmark number for them is
    provisional (taken at load 40 to 500, by the library session's account).
11. **Limits of this inventory's numbers.** The per-package counts are from scripts
    over source text (declarations at the left margin, a comment on the line above, an
    import line in a test file), not from the compiler. `oak vet` checks a generic body
    only where it is instantiated, so the strict-profile count is a floor. The machine
    was at load 25 to 100 throughout, which affects the two timings in section 7 and
    nothing else.

## 7. Done since the review

Ten work items meet their acceptance criterion at the tip.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| A4 / TXT-01 | String literals keep their bytes | `b0137e6d`; #857 (`f76a81d7`) | Landed log; verifier row FIXED on every lane at `712782a3`; my run: `lit/oob.oak` prints `00303031`, `"éa"` has length 3, the UTF-8 line prints; `compiler/e2e_string_literal_bytes_test.go` holds every byte pair and every trigraph on the C lane under the sanitizers and on the native lane |
| A17 / SC-07 | One-slot MPSC and MPMC rings refused | #852 (`c55010bc`) | Landed log; verifier row FIXED; my run: F1's program stops at `assertion failed at <stdlib>/rings.oak:279`, exit 133; seven ring theorems in `spec/oak/stdlib_rings` |
| A17 / SC-08 | One name for slice helpers of imported record types | #878 (`b51a29ca`); tests #883 | Landed log; verifier row FIXED; my run: the three programs exit 2, 2, 3; corpus case `regressions/cases/stdlib-core/f02-slice-of-imported-record-view.oak`; `compiler/e2e_slice_element_names_test.go` |
| A17 / TXT-10 | `float_parse` counts dropped integer digits | #865 (`ca5ae254`) | Landed log; verifier row FIXED; my run: `final/float800.oak` exits 0 |
| A17 / TXT-15 | The `IPv6address` grammar in `url` | `ec3344fe`; tests #865 | Landed log; my run: the six malformed literals of finding 11 are refused and six forms of RFC 4291 §2.2 are accepted (`p/text-final/ipv6all.oak`, exit 0); `compiler/e2e_stdlib_url_ipv6_test.go`. `UrlError` still carries no offset: that half of the title is a freeze question in 3.2 |
| C1 / SC-13 | The bit-level decider takes `Result` and `Option` locals, fixed arrays and `u128` | #888 (`70361c90f`), `3173fbd0c`, `54119b81f`, #1083 | My run of the reviewer's files with the tip prover: `endian_le32_round_trip` decided in 33 BDD nodes and `bitset_read_after_set` in 1,592 (0.6 s for the file); `pack_halves` decided by word-level normalization (0.4 s). Also decided now: `varint_size_range` (a data-dependent loop) and `filter_mix` (64-bit multiplication). Still open: `align_up_ge` (the node budget, on `%` by a variable) |
| S2, L11 / SC-04 | Read-only access through a span | `f0d3dbc5` | Verifier row FIXED at `712782a3`; my run: `bytes.find(view(s), …)` builds and exits 1, the other four spellings are refused as before; `50-borrowing.md:30`; `compiler/e2e_stdlib_slices_test.go`. Not in the road map's landed log |
| S5 / TXT-08 | `normalize` is atomic on failure | `8dbdd166`; the header in #1089 | Verifier row (interpreter and reading); my run on the interpreter: `decided destination_untouched`, `refuted partial_output_as_reported` (`p/text-f7/`). The compiled program could not be run here (section 8) |
| F3 / TXT-13 | Unreferenced package code and data are stripped | `73e74e6f1` | My run on darwin/arm64: hello with `strings.text_equal` is 34,184 bytes (180,112 at the review; the criterion is 45 KB), an empty `import(std)` program 16,840 (397,824; 20 KB); `TestBuildDeadStripsUnusedStdlibCode`; the same numbers in `perf2/report.md` A4 |
| TXT-14 | Float fast paths | `3e240ea69` | `float.oak` has Clinger and Eisel–Lemire parsing and Schubfach formatting; my timing at `--opt 2`: 2,000,000 short parses in 0.02 s of user time and 511 M instructions, 2,000,000 shortest formats in 0.08 s and 1.14 G (about 10 and 40 ns each; the review measured 330 and 520; the criterion is 60 and 100) |

Parts of the remaining items that are done, for the landed log (the rest of each is in
3.1):

| ID | Part | By | How you know |
| --- | --- | --- | --- |
| L5 / SC-02 | `Ordering` in the core, `cmp` around it, `bytes.order`; `Optional` as an alias | #922 (`14b96d089`), #925, `7302ac35f` | `std.oak`, `84-cmp.md`, `76-bytes.md:33`; 56 native theorems in `spec/oak/stdlib_cmp` |
| L11 / SC-15 | Comparator search, range, dedup and stable sort; integer `min`, `max`, `clamp` | `dd41df20`, `876047da`, `386973b30`, `1be6bb07f`, `5829c828e`; #922 | My runs (`p/core/basics/sortby.oak` exits 123, `cmpint.oak` 21). The verifier's row at `712782a3` predates the stable sort |
| S5 / TXT-05 | Four `string`-typed operations that cannot trap | `f4f0a7d95`, `f669e1230` | `strings.oak:477-485` |
| S5 / TXT-06 | The twelve generated tables are private | `aa8283bac` | My run: `OAK-M0106 unicode_lower_table is not exported by package unicode` |
| S7 / TXT-07 | `uuid_v4_from_bytes` and its siblings; `uuidsecure` | #892 (`9929e5ef`); tests in `0b2999951` | `uuid.oak:140`, `:169`, `:255`; `uuidsecure.oak:49` |
| S9 / SC-11 | `oak doc <package>` for the library, with comments | `bd1ccdcfd`; #1066 (`b9107d24a`) | My run of `oak doc bytes` and `oak doc std`; `doc_list_stdlib_test.go`; `internal/doccmd/doccmd_test.go` |
| S9 / SC-12 | Seven native law packages, 165 theorems | #922 (`14b96d089`) for `bits`, `cmp`, `strconv`; #852 for `rings`; the three older packages grew | `spec/oak/stdlib_*`; `spec_laws_test.go`; `formal.yml:443` |
| S10 | The SPSC cursor and two `sync` records are padded to 128 bytes | #962 (`7f50ad290`) for `rings`; `sync` since it was added | `rings.oak:60`, `sync.oak:105-114` |
| A19 / SC-20 | The README's ring example compiles, and a test holds it | #859 (`cc3926ef`) | Verifier row FIXED (`stdlib-core` F5); my run (exit 0, and 5 for the control); `compiler/e2e_atomic_global_effects_test.go:341` |
| SC-17 | By-path tests for `bitset_algebra`, `causal_frontier`, `unicode` | `compiler/e2e_stdlib_bitset_package_test.go`, `examples/testing/laws/crdt_test.oak`, `compiler/e2e_stdlib_text_test.go` | Import lines in those files |
| SC-19 | A library assertion names the library file | #1057, #1108 | My run: `assertion failed at <stdlib>/array_list.oak:10` |
| TXT-12 | Linear `text_index`; split and fields iteration validate once | `aa8283bac` | My run, instructions retired (3.1) |
| TXT-21 | `path_is_local`, `path_valid_fs_name`; the leap-second policy stated and tested | `86bc75fc1` | `path.oak:206`, `:223`; `e2e_stdlib_path_names_test.go`; `time.oak:12`; `e2e_stdlib_time_test.go:461` |

## 8. Not determined

No entry's state is undetermined. These parts of the evidence I could not obtain:

1. **TXT-08, the compiled program.** `nfd_partial.bin` was killed at launch (exit 137)
   and removed from disk by this machine's endpoint-security software, twice, as the
   verifier reported on 11-29 and 11-30. The verdict rests on the interpreter and the
   source.
2. **TXT-13 on linux/arm64.** The review measured 1,770,216 bytes there. I did not
   build for Linux; `cbuild.go` passes `--gc-sections` for it and the performance
   inventory did not build it either.
3. **TXT-14's own criterion.** It names the CI arm64 host and the differential tests.
   My timings are from this machine under load, and no Go test suite was run tonight.
4. **The Lean side.** Nothing was elaborated. File counts are from `git ls-tree`; the
   Lean half of the Laws column in 3.2 is `stdlib/VERIFICATION.md`'s account, which
   SC-16 says is partly stale.
5. **Test coverage.** The Tests column counts files with an import line. No test was
   run, so a package may be imported by a test that is skipped or red.
6. **N2.** The eight contract defects are the library session's account; I did not
   re-run their witnesses.
7. **#1145, #1137, #1170.** They are in the merge gate and not in the snapshot. The
   ledger says #1145 leaves the two uncoded library messages as they are and #1137
   fixes an opaque-field read; I did not check either branch.
8. **The smaller notes of `stdlib-core` F17 and `stdlib-text` 19.** They have no work
   item. Commit subjects suggest two are closed (`eae8b8444`, the sort budget;
   `308d88239`, the tenth varint byte); I did not run them.

For the record, three findings with no work item in these reports, run tonight:
`stdlib-text` 14 still reproduces (`ok ? str_bytes("yes\n") | str_bytes("no\n")` is
`OAK-B0109 … string view conversion requires an explicit new binding`); `stdlib-text`
17's `r: rune = u32(65)` now builds; and of the compiler defects the two reports listed
as outside their scope, the nested match in a local initializer and the match
expression as a call argument build and run, while a `for` loop is now
`OAK-P1005: for_loop.oak:5:13: ..`, located and coded with a message of two dots.
