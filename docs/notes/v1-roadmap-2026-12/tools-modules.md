# Tools and contracts (modules, language server and editors, documentation): what remains

Stream `tools-modules`: the part of the road map's workstream T (gates G8
and G5; rows T4, T6, T7, T8, T9) that comes from the review reports
`modules-packages`, `lsp-editors` and `docs-consistency`, with the items of
other reports those rows cite (TP-08, DH-02, DH-06, DH-07, ECH-9, CP-06,
CIR-14, DS-11, DS-12). State is at `specification` @ `98c4b0fb3`, read in
the snapshot and run with the compiler built from it (`oak version`:
`commit = 98c4b0fb3db42ec630b61e1e34c81f84c4ca465b`).

`S` is `S`.
Everything run for this file is under `S/roadmap/tools-modules-work/`:
module probes in `p/`, the language-server sessions in `lspw/` (outputs in
`lspw/out/`), the documentation runs in `docsw/`, running notes in
`notes.md`. Every run used a private `OAKCACHE`, `OAKMODCACHE`, `OAKBIN`,
`OAKPROOFCACHE` and `TMPDIR`, `nice -n 10`, no network. No Go test was run
and nothing was built from the repository, so a test named below as
holding an item was read, not run; where a behavior could be run through
the command line or a language-server session, it was, and the row says so.

<!-- PROGRESS (for a resumed run): all eight sections are written; the
     file is assembled from roadmap/tools-modules-work/parts/s1..s8.md by
     roadmap/tools-modules-work/assemble.sh. Notes: .../notes.md -->

## 1. Finish line

What must hold at v1.0 for this stream. The road map's words are quoted;
where they are vague the checkable form follows, numbered so that sections
3 and 4 can cite it.

**G8, diagnostics and tooling** ("Workstream T").

*T4, modules.* "Pins that hash content and are enforced after the first
download; transitive download; the major-version rule; a minimum-bump
rule; an API snapshot that is total, versioned and carries effects,
refinements and theorems; the `internal` rule, nested manifests,
vendoring, and a baseline gate for the standard library's API."

- M1. `oak mod api` succeeds on every package that passes `oak vet`, the
  standard library's v1 packages included, in place, and a CI step does it.
- M2. The snapshot is a specified and versioned format (a `"format"`
  field, the producing toolchain) whose names are `path.Name`. It carries
  effects, refinement predicates, theorem statements, tag schemas,
  protocols, measured ranges and laws, and `82-package-semver.md` sections
  1 and 2 have a row for each. A generic function that returns a generic
  record is projected with its result type.
- M3. A pinned requirement is checked against its pin wherever the entry
  is used: `oak mod download`, `oak mod verify` and every build. `verify`
  covers the modules the build selects, the transitive ones and `vendor/`.
  What the `sha256:` of a `require` line hashes is stated in
  `83-modules.md` section 4.4, and the cache layout is written down and
  carries a version.
- M4. `oak mod download` on a fresh cache succeeds for A→B→C in any
  `require` order, through the command; no command drops a pin without
  saying so.
- M5. Two requirements of one module that differ in major version are a
  coded error that names both (or the rule the owner chooses), tested.
- M6. `oak mod bump` accepts `0.y.z → 1.0.0` and a declared level above
  the computed one (or the rule the owner chooses); a renamed type
  parameter is not a change.
- M7. An import of `…/internal/x` from outside its parent subtree is
  refused, the standard library's included. A nested `oak.mod` is a
  boundary or an error. A vendored tree builds a module with `link`
  inputs, and a vendored version that is not the selected one is
  reported. A `v`-prefixed version is refused or normalized.
- M8. Per-package API snapshots of the standard library's v1 cut are
  committed, and `api-snapshot.yml` fails on an unreviewed major change.
- (L3, stream L) the `oak` line is enforced. (S1, stream S) one import
  form, and `testing` importable only from tests.

*T6, documentation.* "Every example and every documentation block compiled
and run in CI; the tour replaced; a user-facing reference; a guide to
proving with Oak; install and command manuals."

- D1. One test walks every fenced block of `README.md`, `docs/**`,
  `stdlib/*.md` and `book/**`. A block is `oak` (it builds, and runs with
  status 0 when it has `main`), a fragment with its context, `oak
  reject=CODE`, or a marked sketch. No block is unmarked. `oak vet` alone
  is not the check.
- D2. The tour is `docs/tour/` and every block passes D1.
- D3. The user chapters of `docs/spec` read as a reference: no Go path or
  pilot provenance in a normative paragraph, a stability mark on each
  section, a grammar appendix.
- D4. "Proving with Oak" exists, with ten or more examples proved in CI
  and the verdict asserted.
- D5. `docs/install.md` exists and its command sequences run in the
  release workflow on both ARM64 hosts. The command manual covers every
  command and flag, and a test fails on drift.
- D6. Every `oak` command line in any document names a command and flags
  that exist.
- D7. `examples/` is a tested contract (ECH-9), and the tour has a
  "command-line program" chapter (DH-07) once the hosted file package (S6)
  exists.

*T7, the Go API boundary.* "Packages moved under `internal/` before a tag
promises them."

- G1. `go list ./...` shows no importable package outside `internal/`,
  `cmd/` and the root, or `RELEASING.md` and `STABILITY.md` say the Go
  packages are outside the promise. Either way before the first tag.

*T8, the C interface.* "The `c.*` conversion table completed; the
generated header treated as a product."

- C1. `c.Long`, `c.ULong` and an inbound `c.Size` convert to and from Oak
  integers; a C library function bound with its real prototype builds
  without a C compiler warning on LP64 and ILP32; every block of
  `92-ffi.md` compiles in a test.
- C2. A generated header declares the exported functions and the types
  they name, in the package's own namespace; two headers include in one C
  file; `cc -Wall -Wextra -Werror` accepts a file that includes one.

*T9, language server and editors.* "The extension starts the server; a
crash boundary; one package rule shared with the command line; every
diagnostic of the module published and kept current; analysis off the
request loop with a front-end cache; hover, definition and completion from
the checked model; theorem verdicts shown in the editor; the extension
built and published from CI."

- E1. The extension starts the server, shown by a CI job that launches the
  built binary with the extension's argument list and reads a
  `publishDiagnostics`.
- E2. No input kills the server: a compiler panic is one `OAK-I0001`
  diagnostic and the next request is answered; a fuzzed session runs in CI.
- E3. The server and `oak vet <file>` agree on the file set of every
  `.oak` file in the repository, by one rule that both call.
- E4. If a build of the module would fail, the server shows at least one
  error on the faulty file, open or not, and publishes dependents again
  after an edit, a close and a change on disk.
- E5. Diagnostics follow typing: at most three analyses in a burst of 30
  changes, a hover answered within 50 ms, `$/cancelRequest` honored; at
  most 50 ms of CPU for one analysis of a five-line file that says
  `import(std)`; a 2,000-line package that imports `strings` under 300 ms
  at the 95th percentile, held by a benchmark in CI.
- E6. Hover, definition and completion come from the checked model;
  definition reaches the standard library.
- E7. A refuted theorem is an error at the theorem with its
  counterexample, an open one a warning, and every theorem has a lens; no
  C compiler runs.
- E8. The extension is built from a lockfile, smoke-tested in an extension
  host and published from CI under a registered publisher.

**G5, compatibility** ("G19, plus a `## Changes` rule enforced in CI").
`oak.mod` is one of the four things commitment 1 freezes. For this stream:
`STABILITY.md` has a row for the manifest grammar, for `api.json`, for the
module cache and vendor record formats, and for `oak lsp` with the
extension; no row contradicts behavior; and the change-control rule that
`STABILITY.md` states has a CI check (DOC-06, the road map's L10).

**Explicitly after 1.0.** Workspaces, private-archive authentication,
per-target `link` inputs, assembler units in dependencies and a registry or
index (MP-22); the module and SemVer laws stated in Oak (MP-21), which
wait for an induction rung over lists (stage C3); a tree-sitter grammar
(LE-20); rename, inlay hints and workspace symbols (what is left of
LE-21); tests in the editor (LE-22); range and incremental tokens (LE-23);
a documentation site (DOC-16). Two reservations make them additive:
whether pre-release versions (`1.0.0-rc.1`) are in the manifest grammar
has to be decided before the manifest freezes, and messages that cite
spec sections need a stable way to cite them before the reference is
reorganized (the `docs-consistency` freeze risk 4).

## 2. Where it stands at `98c4b0fb3`

Most of what is closed in this stream was closed by the owner's direct
pushes of 2026-11-30. The language server went from one 968-line file with two
tests to about 8,200 lines with 4,300 lines of tests, and the user-visible
half of the review's acceptance list now passes when run: test files and
files that are not open are checked, flat directories work, completion
works on a new import, hover and definition come from the checked model
across packages, a refuted theorem is an error in the editor with a lens
on every theorem, and hostile sibling files no longer block or exhaust
the server. Documentation gained a compiled tour, a proving guide whose
verdicts are asserted, an install guide, a command manual with a drift
test, a changelog, a contributing guide, a complete four-part spec index
and a glossary. In modules the API snapshot is total over field kinds and
carries effects, predicates, theorems, tags, protocols, measured ranges
and laws, downloads are transitive, and the critical finding F4 is closed
by `98020e38` for a pinned requirement that is built from the cache; that
is a reading, not yet a verifier's run, and by the same reading the pin
still does not reach a vendored tree. What is left is of four kinds. First, the format decisions of
`oak.mod` and `api.json`, none of which has been taken: the two high
findings that still reproduce whole (F7, the exact-bump rule; F8,
selection across majors) are among them, and so are the `oak` line, the
`internal` rule, nested manifests and what a pin hashes. Second, the
gate over the specification's own examples and the reference built on
it: 81 of the specification's 228 `oak` blocks pass `oak vet` as written,
no better than at the review, and changes made since (#1054, #1101) have
made more of them wrong. Third, the server's architecture: analysis is
still on the request loop with no debounce, no cancellation and no cache,
and the extension has never been built, started or published by any
machine. Fourth, two rows nobody has touched: the Go API boundary (T7)
and the `c.*` conversion table (T8). Nothing in this stream has a CI
verdict; section 7 says for each item what was run here and what was only
read.

**Counts.** 76 items: the 64 work items of the three reports (MP-01 to
MP-22, LE-01 to LE-24, DOC-01 to DOC-18), the 9 items of other reports
that rows T4 and T6 to T8 cite, and 3 this inventory adds (TM-1 to TM-3).

| | Listed | Done | Partly | Open | Decision | Obsolete | Not determined |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Modules (MP, TP-08, DH-02, TM-1) | 25 | 1 | 8 | 13 | 3 | 0 | 0 |
| Documentation (DOC, DH-06, DH-07, ECH-9, TM-2) | 22 | 4 | 11 | 7 | 0 | 0 | 0 |
| Go API (CP-06, CIR-14) | 2 | 0 | 0 | 0 | 2 | 0 | 0 |
| C interface (DS-11, DS-12) | 2 | 0 | 1 | 1 | 0 | 0 | 0 |
| Language server and editors (LE, TM-3) | 25 | 6 | 14 | 5 | 0 | 0 | 0 |
| **Total** | **76** | **11** | **34** | **26** | **5** | **0** | **0** |

No item is undetermined as a whole; section 8 lists the claims inside
items that were read and not run, or not reached. Of the 34 partly done,
23 have a leftover of size S. Of the 26 open, 5 are after 1.0 by the
review's own account (MP-21, MP-22, DOC-16, LE-20, LE-22). Ten rows of
section 3 are owned by another stream's row: L3 (MP-08), L10 (DOC-06), S1
(MP-09), S9 (DOC-10), B8 (LE-12), stage C0 (DOC-18), stage C3 (MP-21), A14
through SF-11 (LE-03), R1 (TM-3) and the `examples-corpus-health` items
(ECH-9).

**The road map's rows.**

| Row | State | In one line |
| --- | --- | --- |
| T4 Modules | PARTLY | Snapshot and pin enforcement landed; every format decision, vendoring, the default cache and the library baseline are open. |
| T6 Documentation | PARTLY | Tour, proving guide, manuals and index are in and gated; the specification's blocks are not compiled and the reference is not started. |
| T7 Go API boundary | DECISION | Nothing has moved: 79 importable package directories, no statement. |
| T8 C interface | PARTLY | The header lists only what is exported and compiles clean when included; the conversion table is as the review found it. |
| T9 Language server and editors | PARTLY | Of the row's eight clauses four hold when run (the crash boundary, short of a stack overflow; the module's diagnostics; the checked model behind hover, definition and completion; theorem verdicts); two hold in behavior and not as worded (the extension's argument list is right but nothing has started it; flat directories work but by a rule the command line does not share); two do not (analysis off the request loop with a cache; the extension from CI). |

**The gates.**

- **G8, diagnostics and tooling: does not hold.** Of the conditions of
  section 1, D2, D4, E4 (but for the manifest's own file), E6 (but for
  the standard library) and E7 hold when run. Still needed: M1 to M8, D1,
  D3, D5 to D7, G1, C1, C2, E1, E2 (a stack overflow still ends the
  server), E3, E5 and E8.
- **G5, compatibility: does not hold.** `CHANGELOG.md` exists and
  `STABILITY.md` points at it, with rows for the command line, the
  testing library, the data model and `oak lsp`; no CI rule enforces an
  entry (DOC-06). `oak.mod`, one of the four things the promise freezes,
  has one "stabilizing" row and the open format questions of section
  5.1; `api.json` and the cache files have no version and no row.

## 3. Remaining work

One row per item that is not done, in the order of the road map's
section 4 (T4, T6, T7, T8, T9). Where the road map files an item under
another row (L3, L10, S1, S9, a stage of C, R1) the ID says so and that
stream owns it; it is listed because one of the three reports raised it.
An item that no row cites (the review's P1 and P2 items, and LE-02)
carries the row its report belongs to.
"Run here" names the directory or script under
`S/roadmap/tools-modules-work/`. Decisions are numbered in section 5.
P1 and P2 are the review's priorities for items it did not put before
v1.0; every other row was P0.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T4 · MP-04 | Pins enforced on every use | `modules-packages` F4 (critical), F13 | PARTLY | (a) `oak mod verify` checks the root manifest's `require` lines at the required versions and nothing else (`modules/record.go:279`): not the version the build selects, not transitive modules, not `vendor/`. Run here: in `p/f8` it lists `a 1.0.0` and `b 1.0.0` while the build compiled `a 2.0.0`; in `p/f11` a vendored module is `missing`. (b) An unpinned requirement has no anchor: an entry with a record is checked against the record stored beside it, an entry without one is not checked, and both build (`p/f8`: `Built`, while `verify` says `unrecorded`). Whether a build may use such an entry is M-Q1b. (c) The pin does not reach a vendored build, by reading: `oak mod vendor` copies a cache entry without verifying it (`locateForVendor` and `copyModuleTree` in `compiler/module_vendor.go` call no check), and the loader verifies only entries it takes from the cache (`compiler/modules.go:1018`), never one under `vendor/`. (d) What the pin hashes (M-Q1): `98020e38` keeps the archive's bytes and stores the archive. | M | M-Q1, M-Q1b; MP-06 for "selected" | A cache entry whose record disagrees with the pin makes `download` fail and `verify` exit 1; `verify` exits 1 for an added symbolic link and covers selected, transitive and vendored modules; a rewritten `.oakdigest` under a pin is refused by `download`, `verify`, `vendor` and a build | The owner's direct push `98020e38`, made after the evening re-run |
| T4 · TM-1 | The cache layout of `98020e38` written down, versioned, and run by a verifier | this inventory: the finish line (M3) needs it and no item covers it | OPEN | `83-modules.md` section 4.4 and `115-tooling.md` section 2 describe `.oakdigest` and not `.archives/<sha256>.tar.gz`; neither file format has a version line. `oak clean --modcache` empties the whole directory, the archive store with it; `oak mod vendor` neither copies nor consults it. By reading, a cache filled before the commit fails closed for pinned entries (`verified archive … is missing; re-run oak mod download`). No verifier has run the F4 cases against it: this file reports it by reading, as asked. | S | MP-04 | The two chapters describe the layout; a version line in `.oakdigest` and `vendor/modules.txt`; the verifier's F4 row at the tip | The owner's direct push `98020e38` |
| T4 · MP-06 | The major-version rule in selection | F8 (high) | DECISION | Reproduces. Run here (`p/f8`): the root requires `a 1.0.0`, a dependency requires `a 2.0.0`, the program builds against 2.0.0 and exits 22 without a diagnostic. `modules.Select` takes the maximum per path (`modules/version.go`). | S | M-Q2 | `TestSelectRejectsMajorSkew`; the F8 reproduction fails with `OAK-M0112` naming both requirements | |
| T4 · MP-07 | The minimum-bump rule, promotion to 1.0.0, type-parameter names | F7 (high) | DECISION | Reproduces. Run here (`p/f7`): `0.5.0 → 1.0.0` is `patch API change requires version 0.5.1; declared 1.0.0`; a declared 2.0.0 over a body change is refused; `g[T]` renamed to `g[U]` is `semantic type changed (major)`. The rule is stated in `82-package-semver.md` section 3 and proved unique in `spec/lean/Oak/Semver.lean` (`enforce_unique`), so the change touches the chapter, `packageapi/semver.go`, `semver_laws_test.go` and the Lean model. | S | M-Q3 | `0.5.0 → 1.0.0` accepted; a declared major over a required patch accepted; the review's probe 11 classifies `patch`; the laws updated | |
| L3 · MP-08 | A checked `oak` line; manifest errors that a newer directive can explain | F9 (high) | OPEN | Reproduces. Run here (`p/f9`): `oak 99.0.0` is accepted; `edition` and `toolchain` are `unknown directive`; `oak mod init` writes `oak 0.1.0` whatever the toolchain; a byte-order mark is `unknown directive "\ufeffmodule"`. | S | M-Q4; a language-version constant in the toolchain (L3) | `oak 99.0.0` is `OAK-M0112` "requires oak ≥ 99.0.0, this is …"; `init` writes the toolchain's version; `edition` and `toolchain` reserved | |
| T4 · MP-13 | `v`-prefixed versions | F12 | OPEN | Reproduces. Run here (`p/f9`): `version v1.2.3` is accepted and the snapshot says `"version": "v1.2.3"`, which the download check compares with `1.2.3`. | S | | `version v1.2.3` is a manifest error, or stored as `1.2.3`; a pack-to-download round trip test | |
| T4 · MP-10 | The `internal` rule; path segments that can never be a package name | F15 | OPEN | Reproduces. Run here (`p/f15`): another module imports `…/internal/secret` and builds; `net/internal/nettest` resolves for a user program; `oak mod init example.org/oak-json` says nothing, though no package can be named after that segment. | S | M-Q7 | An import of `…/internal/x` from outside its parent subtree is `OAK-M0102`, the library's included; `init` warns or the loader explains the rule | |
| T4 · MP-11 | A nested `oak.mod` | F10 | DECISION | Reproduces. Run here (`p/f10`): the outer module imports the inner module's package without requiring it; `oak mod api outer` lists `outer/tools/gen`; `oak mod pack` ships `tools/` with its `oak.mod`; `oak list --json` attributes the package to the outer module. Boundary or error is M-Q8. | S | M-Q8 | `api`, `pack` and `list` on the F10 tree exclude `tools/`; the outer import is `OAK-M0102` | |
| T4 · MP-12 | Vendoring: consistency and completeness | F11 | OPEN | Reproduces whole. Run here (`p/f11`): `oak mod vendor` copies two files and no `libdep.a`; the build from `vendor/` fails `OAK-M0112 … link native/libdep.a`; with the archive copied by hand, a manifest that requires 7.0.0 builds from the vendored 1.0.0; `verify` says `missing`; `graph` prints the root's edge only. `vendor/modules.txt` is written and read by nothing. | M | MP-04 | The loader reports inconsistent vendoring when `modules.txt` disagrees with the selected version; vendoring a module with `link` builds; `verify` and `graph` read `vendor/`; a test for each | |
| T4 · MP-05 | Transitive download: what is left | F5 (high) | PARTLY | (a) Every intermediate version must be in the cache: `locateDependencies` (`compiler/modules.go:941`) locates each version it selects on the way to the maximum; the verifier at `69d33c94` saw a missing `a@v1.0.0` fail `OAK-M0112`. (b) The tests drive `modules.Fetcher`; `internal/modcmd` has no test file, so nothing runs `oak mod download` itself. (c) `oak mod tidy -w` still writes a requirement with no URL and no digest from a cache entry, as `83-modules.md` section 4.5 says it does, and the build then uses that entry (run here, `p/tidy`: `require example.org/lib 0.1.0`, then `Built`). | S | MP-06 for (a) | A→B→C on a fresh cache through `modcmd.download` with an injected client; exit 1 listing requirements with no source; `tidy --write` never breaks a later fresh-cache download | |
| T4 · MP-17 | `oak mod get`; `edit` that keeps a pin | F5.4 | PARTLY (P1) | `oak mod get` is `unknown command`. `oak mod edit --require lib@0.1.1` over a pinned line writes `require example.org/lib 0.1.1` and prints only `rewrote app/oak.mod` (run here, `p/f5`). | S | MP-05 | The command downloads, verifies and writes the five-field `require`; `edit --require` keeps a pin or refuses to drop it | |
| T4 · MP-14 | A default cache directory; a guarded `clean --modcache` | F5.6, F17 | OPEN | Reproduces. Run here (`p/f17`): with `OAKMODCACHE` naming a directory of projects, `oak clean --modcache` removed both entries; no marker is written or asked for (`internal/cleancmd/cleancmd.go:77`). Without the variable, `download` says `no module cache directory (set $OAKMODCACHE)` (`modules/fetch.go:231`, read). | S | | `download` works with `OAKMODCACHE` unset; `clean --modcache` refuses a directory without the cache marker | |
| T4 · MP-01 | The snapshot is total: the standard library | F1 (high) | PARTLY | No command snapshots a library package in place: `oak mod api --package bytes` takes `bytes` for a directory (`p/mp15`). Of five library files copied out the way the review did, `math` snapshots and `bytes`, `strings`, `json` and `hash` fail (`p/mp01`: prelude types not found, `unsupported module "bytes"`, an assembler unit not found). `api-snapshot.yml` is as the review described it: a name pattern over compiler and parser tests, no library package, no baseline. | M | S1 for packages that lean on the flat prelude | `oak mod api` succeeds for every package that passes `oak vet`; a CI step snapshots every library package | |
| T4 · DH-02 | The projection of a generic function that returns a generic record | `dogfood-hosted-apps` 2 (high) | OPEN | Reproduces. Run here (`p/dh02`): `make[T]: (a: T, b: T): Pair[T]` is recorded `forall[T].fn(T,T)->()`, so changing its result to `Box[T]` is `required change: patch`; a function that returns `Pair[u32]` is recorded `fn()->Pair_u32`. The finding is in no verifier's table. | S | | `forall[T].fn(T,T)->Pair[T]`; `oak mod diff v1.json v2` prints `major`; `unit` projects `Pair[u32]`; a test in `packageapi` | |
| T4 · MP-02 | The verification surface in the snapshot: the text and the laws | F2, F3 (high) | PARTLY | `82-package-semver.md` sections 1 and 2 have no row for a refinement predicate, a theorem, a tag schema, a protocol, a measured range or a law (none of the words occurs in the chapter). `semver_laws_test.go` and `Semver.lean` model kind, type and ABI. A theorem's verdict is not recorded (M-Q5). Strengthening an `assert` in a `pub` function is `patch` (run here, `p/f3`); no chapter decides it. | S | M-Q5 | The chapter lists the new rows; `semver_laws_test.go` covers them | |
| T4 · MP-03 | `api.json` versioned and specified | F6a, F14 | PARTLY | No `"format"` field and no toolchain version in a snapshot (`p/f7/v100.json`). `VerifyArchiveAPI` compares the carried snapshot with the consumer's own by text (`packageapi/module.go:108`), so every change of spelling, those of `df7ab43f` and `e548d423` included, makes earlier archives uninstallable. The canonical type grammar is not in `82-package-semver.md`. | M | DH-02 and MP-02 first, so the spelling is settled once | A `"format"` field; no `__` in any snapshot of `examples/modules` or the library; `TestCheckSealedCompatibility` gains a cross-package sum parameter; a fixture archive with a pinned golden `api.json` fails CI on an unversioned change | |
| T4 · MP-15 | A baseline gate for the standard library's API | F1 | OPEN | No snapshot of a library package is committed and the workflow compares with nothing. | S | MP-01, MP-02, MP-03; the cut (S4, Q7) | Per-package snapshots of the v1 cut committed; `api-snapshot.yml` runs `oak mod diff` against them and fails on an unreviewed major | |
| S1 · MP-09 | One import form; prelude collisions; `testing` only in tests | F16; Q28 | OPEN | Reproduces. Run here (`p/f16`): with `import("bytes")`, declaring `Option` or `deque_get` is `import: declaration "Option" conflicts with a standard library export`, with no code and no position; `import(bytes)` and `import("std")` are both accepted; `import(testing)` in `oak build` now builds without a word (it was a linker error); `stdlib/std.oak` has 79 `pub` declarations. Q28's cases (`p/q28`): a late `import(std)` in a single file is `OAK-M0111`; an unused `import(std)` is accepted; `oak test` on one test file accepts a late import and on a package directory refuses it. | M | M-Q6, Q28; the cut (S1, S4) | `83-modules.md` section 3.2 lists one spelling; the five collision probes build or give a coded diagnostic with a position; `import(testing)` in `oak build` is an `OAK-M` diagnostic | |
| T4 · MP-16 | Archive interoperability | F13 | OPEN (P1) | By reading `readTarGzMembers` and `ExtractTarGz` (`modules/fetch.go:444`, `:520`): a `pax_global_header` member is still `unsupported kind`, so a forge's tarball does not extract; `._*` members are not skipped; duplicate and case-colliding members are not refused (the last one wins, in `ArchiveTreeHash` too); hidden and `vendor` members are extracted. Since `98020e38` a case collision on a case-insensitive volume makes the entry's tree differ from the archive's, which fails verification, by reading. | S | M-Q1 | Each case skipped or rejected, with a test | |
| T4 · MP-18 | A pinned dependency used in CI | debt | OPEN (P1) | None of the 70 committed manifests has a `require` or `replace` line, and no workflow packs, serves and downloads. `TestPackRoundTripsThroughDownload` is in `compiler/module_api_test.go`. | S | MP-05 | A two-module fixture packed, served over local HTTPS, downloaded and built in a workflow | |
| T4 · MP-19 | `why` and `graph` | F18 | PARTLY (P1) | `oak mod why` ignores test files and `tidy` counts them: for a path only a test imports, `why` says no package imports it and `tidy` keeps the line (run here, `p/f6`). `oak mod graph` prints required versions, not selected ones (`p/f8`). | S | MP-06 | `why` and `tidy` agree; `graph` prints selected versions and reads `vendor/` | |
| T4 · MP-20 | Repairs to the chapters and messages | F18 | PARTLY (P1) | `83-modules.md` lines 344 to 349: the `replace` paragraph still has one sentence spliced into another; lines 363 to 366 list five admissible `admit` codes, then three; section 4.1 has no `version` directive and no lexical grammar; `82-package-semver.md` line 261 still says "Until Oak gains an explicit visibility modifier"; importing the root's own `main` is still `import cycle` (`OAK-M0104`, run here). | S | | The paragraphs and messages corrected; section 4.1 documents the lexical grammar and `version` | |
| C · MP-21 | The module and SemVer laws stated in Oak | direction | OPEN (P1) | `spec/oak/` has 29 entries and none for modules or versions. The list-quantified laws wait for an induction rung (stage C3). | L | stage C3 | `spec/oak/modules.oak` holds the procedures and laws; the finite ones are `decided` | The prover session |
| T4 · MP-22 | Workspaces, pre-release versions, private archives, per-target `link`, assembler units in dependencies, a registry or index | gaps | OPEN (P2, after 1.0) | Nothing started. One part cannot wait: whether a pre-release version is in the manifest grammar (M-Q11). | XL | | Separate designs | |
| T6 · DOC-01, DH-06 | Every documentation block compiled | `docs-consistency` F1, F2; `dogfood-hosted-apps` 10 | PARTLY | The gate covers `docs/tour` and `docs/proving`. Elsewhere no block is marked, and none is checked but the fourteen of `TestFixedSpecExamplesCompile`. Run here (`docsw/extract_vet_all.py`, the review's script): 115 of 298 `oak` blocks pass `oak vet` as written in `docs/spec`, `docs/*.md`, `stdlib/*.md`, the README and `book/` (39%, the review's figure); in `docs/spec`, 81 of 228, over 45 files; `stdlib/README.md`, 13 of 30. First error of the failing blocks of the specification: `OAK-P1007` 41 (a statement at the top of a file, an error since #1054), `OAK-T1001` 19, `OAK-C0401` 16, `OAK-T0000` 13, `OAK-P1002` 13, `OAK-P1001` 13, `OAK-M0107` 10 (since #1101). | M | The info strings of the tour test are the scheme | No unmarked block; `oak` builds and runs, a fragment checks after its context, `oak reject=` fails with its code, a sketch is captioned | The owner's direct pushes (documentation) |
| T6 · DOC-02, DOC-17 | The wrong examples outside the specification; the architecture documents and the book | F2 items 11 and 12; F12 | PARTLY; OPEN (P1) | `docs/LANGUAGE_MODEL.md`: 0 of 9 blocks pass; `docs/SEMANTIC_ARCHITECTURE.md`: 0 of 5; `docs/SYNTAX_DIRECTION.md`: 3 of 5. None of the five `docs/*.md` architecture files has a banner. `docs/COMPILER_API.md` presents the Go packages as a public API (T7). `book/`: 8 of 9. | S | DOC-01; G-Q1 for `COMPILER_API.md` | Each of the five files and the book passes DOC-01 and is linked from the index, or moves to `docs/history/` | |
| T6 · DOC-05 | A user-facing language reference | gap a | OPEN | The index has four parts and a reading path. In the fifteen user chapters 130 lines name a Go file (`50-borrowing.md` 28, `125-verification.md` 19) and 22 carry pilot or finding provenance; no section shows a stability mark; there is no grammar appendix (SF-05, the road map's L2). | L | DOC-01; L2; D-Q4, D-Q5; the decisions of stream L that change these chapters | No Go path or pilot provenance in a normative paragraph; a stability mark per section; a grammar appendix; every example passes DOC-01 | |
| L10 · DOC-06 | The change-control rule in CI | F5 (high) | PARTLY | No workflow or script checks that a change to a frozen chapter comes with an entry. `STABILITY.md` now puts the migration note in `CHANGELOG.md`; G5's sentence says "a `## Changes` rule"; one chapter, `15-diagnostics.md`, has a `## Changes` section. | S | D-Q8 (one home for the note) | CI fails a pull request that changes a chapter marked frozen without the entry | |
| T6 · DOC-07 | The legacy corpus leaves the root | F9 | PARTLY | The nineteen files (8,247 lines) are still in the root; none moved to `docs/history/`, none deleted; `LEGACY_RECONCILIATION.md` not brought up to date. | S | D-Q6 (move or delete) | The root holds `README.md`, `BENCHMARKS.md`, `CHANGELOG.md`, `CONTRIBUTING.md`; fourteen files in `docs/history/`, five deleted | |
| T6 · DOC-09 | The terminology lint | F14, F6 | PARTLY | The lint exists for the tour (four retired spellings) and for `fn name[` in the specification's `oak` blocks. The glossary records `Option` and `Optional` as two spellings of one type and `proved` beside `proven`: the decisions are open. | S | D-Q1, D-Q2, D-Q3 (the road map's L5 and stage C0) | A test rejects the retired spellings in `oak` blocks and in prose | |
| S9 · DOC-10 | A generated standard-library reference | gap c | PARTLY | `oak doc bytes` prints signatures with parameter names and comment text (run here). There is no Markdown or JSON output, no lint that every `pub` declaration of the cut has a comment, and `stdlib/README.md` is still hand-written. `oak doc` on a module's own package prints the snapshot form (`pub length: fn(Shape)->i32`, `p/f6`). | L | The cut (Q7); the doc-comment form (CLI-10) | `oak doc --package <p>` emits Markdown for every library package; a CI lint on comments | The library session |
| T6 · DOC-11 | The install guide run in the release workflow | gap d | PARTLY | `release.yml` qualifies an archive with its own script (`.github/scripts/qualify-release.sh`: the version line and two proof runs), not with the guide's sequences; the test checks that the guide's commands exist, not that they work. | S | The first tag (R4) | Its command sequences run in the release workflow on both ARM64 hosts | |
| T6 · DOC-12, TM-2 | Drift of the command manual; commands in the other documents | gap e; this inventory (D6) | PARTLY; OPEN | The manual is one hand-written page. The drift test covers commands, `oak mod` subcommands and environment variables, not flags. `TestDocsREADMECommandsValid` reads three files; the 64 `oak` command lines in the shell blocks of `docs/tour`, `docs/proving`, `docs/editors.md` and `CONTRIBUTING.md` are checked by nothing, and one is wrong: `oak mod api -o api.json .` (`docs/tour/09-modules-and-packages.md:136`) is `unknown flag: -o`, status 2 (run here, `docsw/sh-lines.txt`). | S | | Every flag of every command is in the manual or the test fails; the command test reads every document; the tour's line corrected | |
| T6 · DOC-13 | The evidence audit of `STATUS.md` | F13 | OPEN (P1) | Run here (the review's script, changed to walk the snapshot): 199 rows, 178 claim I and T, and 65 of those name no test file or test function (64 of 170 at the review); all 76 named test functions exist. | M | Stage C0 (`STATUS.md` reworded) | Every row with a mark under T names an existing test; `status_inventory_test.go` checks that named files, tests and Lean modules exist | |
| T6 · DOC-14 | The README's `int` paragraph and "nominal records" | F10, F4 | PARTLY | Lines 111 and 155 still say "nominal records" and that `int` and `uint` are 32-bit on 64-bit targets. | S | Q4; the records question of `type-system` | The paragraphs follow the outcome | |
| T6 · DOC-16 | A documentation site | gap i | OPEN (P1, after 1.0) | None. | M | DOC-04, DOC-05, D-Q5 | Built and link-checked in CI; published per tag | |
| C0 · DOC-18 | Engine-neutral verification text | F6 (high) | PARTLY (P1) | The index now says Oak-native theorems are decided by `oak prove` and that Lean checks models. The legend of `STATUS.md` is unchanged. "Lean" occurs 717 times in 75 of the 91 files of `docs/spec` (621 in 64 of 82 at the review); no list of them with the claim each rests on. | M | Q1; stage C0 | The legend admits Oak-native statements and proofs; the list is kept beside the replacement plan | Lean models still being added |
| T6 · DH-07 | A "command-line program" chapter and a `json` section | `dogfood-hosted-apps` 10 | OPEN | The tour has neither: no chapter shows arguments, standard input, a file, or printing a number. | S | S6 (the hosted file package) | A new reader builds `wc` from the chapter alone | The library session |
| T6 · ECH-9 | `examples/` as a tested contract | `examples-corpus-health` F9 | OPEN | No test walks `examples/`; there is no `examples/README.md` and no `examples/hello`. Single examples have tests (`TestE2EModulesExampleDirectory`, `TestE2EExampleAsmPackage` and others). Not looked at further here. | M | ECH-2, ECH-7 | A test walks `examples/`: `oak vet` passes and, where `main` exists, the lanes agree | |
| T7 · CP-06, CIR-14 | The Go API boundary | freeze risk | DECISION | 79 directories with Go source lie outside `internal/` and `cmd/` (`compiler`, `typechecker`, `parser`, `modules`, `packageapi`, `lsp`, `lsp/server`, `prove` and the rest; `experiments/` and `examples/` not counted) and 20 inside (the command packages and a few helpers). `docs/COMPILER_API.md` presents `compiler` as "one obvious public path". `RELEASING.md` and `STABILITY.md` say nothing about Go packages. The first tag makes `github.com/SCKelemen/oak` a Go module version. | S for the statement; M for the move | G-Q1; Q17 (a rename changes the module path) | `go list ./...` shows no importable package outside `internal/`, `cmd/` and the root, or `RELEASING.md` says the Go packages are not covered | |
| T8 · DS-11 | The `c.*` conversion table | `dogfood-systems` 12 (high) | OPEN | Reproduces. Run here (`p/t8`): `c.Long(i64(…))` is `no conversion constructs c.Long from an Oak value` and `u64` of a `c.Size` is `primitive constructor u64 requires a primitive integer argument, got c.Size`, both under the fallback code `OAK-T0000`. `92-ffi.md` line 84 still says the inverse "is not provided in v1". 10 of the 16 blocks of `92-ffi.md` pass `oak vet`; one is pinned by a test. | M | | `conv-probe/conv.oak` builds; `strlen` bound as `c.Size` and read as `u64` builds without a clang warning on LP64 and ILP32; every block of `92-ffi.md` compiles in a test | |
| T8 · DS-12 | The header as a product: its size and its namespace | `dogfood-systems` 13 (high) | PARTLY | Run here: the header of the four-function package is 1,499 lines with 78 `static` or inline definitions; it typedefs `u8`, `u32`, `i64`, `byte`, `rune` and `f32` into the including file; a dependency's types are spelled `oak_example_dcom_scinterop_sdns__WireHeader`; its opening comment says "package main" for package `dnsapi`. | M | DS-10 (the road map's F8: the layout of `Bool`) | `dnsapi.h` lists exactly four prototypes and the types they name | |
| T9 · LE-07 | Analysis off the request loop, debounced and cancellable | finding 6 (high) | OPEN | `$/cancelRequest` is in the list of ignored notifications (`lsp/server/server.go:366`); analysis runs on the loop that reads frames; there is no debounce. Run here (`t19_storm.py`): 30 changes give 30 `publishDiagnostics` and the hover behind them is answered after the last; a cancelled hover returns its result (`t10_lifecycle.py`, A5). One analysis of the 1,504-line document is now 14 ms (about 270 ms at the review), which hides the design on small inputs. `stdlib.yml:44` runs the race detector on `./lsp`, not on `./lsp/server`. | M | CP-13 (cancellation in the compiler) | At most three analyses in the burst and the hover within 50 ms; `$/cancelRequest` returns `-32800`; `go test -race ./lsp/...` passes | The owner's direct pushes (language server) |
| T9 · LE-08 | A front-end cache for unchanged packages | finding 6 (high) | OPEN | The server makes a new compilation for every analysis and uses no cache (`lsp/server` does not import `buildcache`). Run here (`t21_trim.py`, load average near 100): 585 ms of CPU for one analysis of the five-line `import(std)` file (1,415 ms at the review; the criterion is 50 ms), 220 ms for the five-line file that imports `strings`, 22 ms for 2,000 one-line functions, 67 ms for 2,000 lines that import `strings`. No benchmark in CI. | L | F1, F2 (the cache in front of the front end serves `oak build`, not the server); LE-07 | At most 50 ms of CPU per analysis of the `import(std)` file; under 300 ms at the 95th percentile for a 2,000-line package that imports `strings`; a benchmark in CI | The owner's cache in front of the front end; the second performance measurement |
| T9 · LE-04 | One package rule: the shared part | finding 3, freeze risk 2 | PARTLY | The server decides by its own `analyzeFlatDir` (`lsp/server/server.go:964` to `:1187`), not by a function the command line also calls. The test uses fixtures, not every `.oak` file of the repository. | S | CP-07 (T1: one loader for a file) | A test asserts that `oak vet <file>` and the server agree on the file set for every `.oak` file in the repository | |
| T9 · LE-03 | The parser cannot kill the server: deep nesting | finding 2 (c) | PARTLY | Run here: two million unclosed `[` end the server with `fatal error: stack overflow` in `parser.(*Parser).parseArrayLiteral`, and `oak vet` on the same file dies the same way, status 2 (`p/deep`). There is no depth limit in `parser/`: 3,000 nested parentheses are accepted and 100,000 fit in the stack. A Go stack overflow cannot be recovered, so the crash boundary does not help. | S | SF-11 (A14, gate G12) | The session ends with a diagnostic and a live server | |
| T9 · LE-02 | A fuzzed session in CI | finding 2 | PARTLY | `lsp/` has no `Fuzz` function. | S | LE-03 | `FuzzServerSession` runs 60 s in CI without a death | |
| T9 · LE-10 | Definition into the standard library; hover in a package that does not check | finding 9 | PARTLY | Definition on `bytes.equal` is `null`: the library is embedded and has no file (run here, `my_stddef.py`). In a package with an error, hover on `a := geo.area(2, 3)` prints `a: example.com/mf/geo.i32` (`t17_multifile.py`). | S | E-Q6 | Definition on a standard-library name opens its source | |
| T9 · LE-06 | A manifest error on the manifest | finding 5 | PARTLY | A broken `oak.mod` is published on the open document at its first line (`OAK-M0112 … oak.mod:1: unknown directive "modul"`), not on `oak.mod` (run here, `t18`). | S | | At least one error on the faulty file | |
| T9 · LE-12 | The counterexample as data | finding 7 | PARTLY | `prove.Result` has no counterexample field: the map in the JSON is parsed back out of the detail string (`prove/json.go:95`, `:142`), its values strings. Not determined: whether the two solvers print one text form. It belongs with the `--json` schema of B8. | S | B8 (CLI-08, PP-04) | `prove.Result` carries a typed counterexample; both solvers print one text form | The prover session (`oak prove --json` and budgets) |
| T9 · LE-14 | Word lists generated; a grammar test over the corpus | findings 7, 12, 16 | PARTLY | The test checks that each keyword occurs somewhere in the grammar file. The grammar, the server's list of builtin types and the keyword table are still three lists kept by hand, and nothing tokenizes the syntax corpus with the grammar. | S | L1 (the reserved words settle the list) | Lists generated from `token` and `typechecker`; a grammar test finds no unscoped reserved word | |
| T9 · LE-01, LE-15 | The extension built, tested and published from CI | findings 1, 12; freeze risks 3 to 5 | PARTLY | No workflow names `editors/`, `vsce` or `ovsx`; there is no lockfile; nothing has started the server from the extension (there is no working Node on this machine either); the extension does not compare `serverInfo.version`; the dependency floats (`^9.0.1`); no `repository`, icon or changelog. With the owner: the publisher `oak-lang`, the name `oak-language`, and the setting name `oak.serverPath` (the review proposed `oak.server.path`). | M | E-Q7, Q17; R6 for the publishing secrets | A workflow runs `npm ci` from a lockfile, packages a `.vsix`, runs an extension-host smoke test that reads a `publishDiagnostics`, and publishes tagged releases to both registries | |
| T9 · LE-24 | The chapter and the stability row say what the server does | finding 17 | PARTLY (P1) | `115-tooling.md` section 5 lists five requests, says diagnostics go to "every open document of that package" and calls cross-package definition "direction"; the `STABILITY.md` row repeats that. The server now also publishes for files that are not open, analyzes flat directories file by file, and answers `signatureHelp`, `references`, `formatting`, `codeLens` and `executeCommand`. | S | E-Q1 | The chapter states which diagnostics are published and every request that is answered | |
| T9 · LE-18 | Invalid JSON | finding 15 | PARTLY (P1) | A well-framed body that is not JSON, or a JSON array, ends the session with status 1 (run here, `t11_framing.py`); JSON-RPC asks for `-32700` and `-32600`. `115-tooling.md` section 5 says a malformed frame ends the session, so this is a sentence to confirm or change. | S | | `-32700` for invalid JSON, or the sentence kept and the item closed | |
| T9 · LE-19 | The other editors tested | section 5 | PARTLY (P1) | No configuration is tested and no CI job starts the server from an editor. The Emacs lines name `oak-mode`, which nothing provides; Helix and Zed need a grammar to highlight (LE-20). | S | LE-01 | A CI job starts the server from Neovim headless and reads a diagnostic | |
| T9 · LE-20 | A tree-sitter grammar | section 5 | OPEN (P1, after 1.0) | None. | M | SF-05 (L2) | It parses the syntax corpus without an error node | |
| T9 · LE-21, LE-22, LE-23 | Rename, inlay hints, workspace symbols; tests in the editor; range tokens | section 5; finding 16 | PARTLY; OPEN; PARTLY (P2, after 1.0) | `rename`, `inlayHint`, `workspace/symbol`, `codeAction` and `semanticTokens/range` are `-32601` (run here); no lens runs a test. | L; M; S | LE-10; TI-06 | Each has a server test on `examples/modules` | |
| R1 · TM-3 | A verdict for the tests behind this week's direct pushes | this inventory: sections 2 and 7 rest on them | OPEN | The items of section 7 are held by 3,557 lines of new tests in `lsp/server` (beside 6,802 new lines of server code, in five pushes between 17:29 and 18:35 on 2026-11-30), by five test files in the root (`docs_cli_test.go`, `docs_proving_test.go`, `docs_spec_integrity_test.go`, `docs_tour_test.go`, `editors_config_test.go`), and by `modules/record_security_test.go` and `compiler/module_trust_and_api_test.go`. None passed this effort's gate; the evening re-run ended before the documentation pushes and `98020e38`; no CI run of the tip has a verdict. What was run here is the behavior, through the command line and the server. | S | R1 (a green run of the `root-rest` and `packages-rest` shards on the tip) | Each named test has passed on a commit that contains it | Another session (the tests that are red on the tip) |

## 4. Order

The stream is three tracks that share nothing but reviewers (modules;
documentation; server and editors) and two small ones (T7, T8). They run
in parallel. Inside each track the order is fixed by what follows.

**The road map puts all of T at v0.5.** Two parts should not wait for it,
for the reason the road map gives for L1 to L3 ("each later release makes
them dearer"): the module rules that reject what is accepted today, and
the gate over the specification's examples, which the changes of A and L
keep breaking.

| Step | What | Rows | Release | Needs first |
| --- | --- | --- | --- | --- |
| 0 | Before the first tag: say what the Go packages are (S); correct the tour's `oak mod api -o` line and make the command test read every document; get one green run of the shards that hold this week's tests; run the install guide's sequences in the release workflow. | T7 (statement), TM-2, TM-3, DOC-11 | v0.1.0 | G-Q1; R1 |
| 1 | The owner's answers on the manifest and the snapshot. | section 5: M-Q1 to M-Q8, M-Q11 | before step 2 | |
| 2 | The module rules that reject: majors, the bump rule, the `oak` line, `v` versions, `internal`, nested manifests; the rest of pin enforcement with the layout written down and a verifier's run. Each is S; they touch `modules/`, `packageapi/` and the loader and can be one person's two weeks. | MP-06, MP-07, MP-08, MP-13, MP-10, MP-11, MP-04, TM-1 | v0.2, with L1 to L3 | step 1 |
| 3 | The standing gate over documentation blocks, started as marking: every block of the specification gets an info string and the 147 that fail are fixed, marked as fragments with a context, or marked as sketches. Then `stdlib/*.md`, `docs/*.md` and the book. | DOC-01 (with DH-06), DOC-02, DOC-17 | v0.2 | nothing; Q5 (statement separators) will break more blocks, so the gate should be up before it |
| 4 | The parser's depth limit, then a fuzzed server session. | LE-03 (SF-11), LE-02 | v0.2 (G12) | A14 |
| 5 | The snapshot as a format: the projection defect, the chapter's rows, then the version field and the golden archive; then the library in place. | DH-02, MP-02, MP-03, MP-01 | v0.3 or v0.4 (no gate of those releases needs it) | M-Q5; step 2 |
| 6 | The dependency workflow: vendoring, intermediate versions and a command-level download test, a default cache and a guarded clean, `oak mod get`. | MP-12, MP-05, MP-14, MP-17 | v0.3 or v0.4 | step 2 |
| 7 | The server's architecture: analysis off the request loop with debounce and cancellation, then the cache. | LE-07, then LE-08 | v0.3 for LE-07; v0.4 for LE-08 | CP-13; F1 and F2 (v0.3) |
| 8 | The extension from CI; then the other editors' smoke test. | LE-01 with LE-15, LE-19 | v0.3 or v0.4 | E-Q7 with Q17; R6 |
| 9 | The C interface. | DS-11, DS-12 | v0.3 or v0.4 | DS-10 (F8) for the header |
| 10 | Small server leftovers, any order. | LE-06, LE-10, LE-14, LE-12, LE-04 | by v0.5 | E-Q6; L1; B8; CP-07 |
| 11 | The cut: one import form and the prelude; the library's API baseline; the generated library reference; the README paragraphs. | MP-09 (S1), MP-15, DOC-10 (S9), DOC-14 | v0.5 | Q7, Q4, Q28; S1, S4; step 5 |
| 12 | The reference: the user chapters cleaned, stability marks, the grammar appendix. | DOC-05 | v0.5 | step 3; L2; D-Q4, D-Q5; the L decisions that change the chapters |
| 13 | The compatibility paperwork: the CI rule for the changelog; stability rows for the manifest, `api.json`, the cache files and the editor; the legacy corpus out of the root; the terminology lint; the tooling chapter's section on the server; the command manual's flags. | DOC-06 (L10), DOC-07, DOC-09, LE-24, DOC-12 | v0.5 (G5) | D-Q1 to D-Q3, D-Q6, D-Q8; E-Q1 |
| 14 | The Go packages moved, if the owner chooses the move. | T7 (move) | v0.5, at a point with few open branches | G-Q1; Q17 |
| 15 | The review's P1 items and the examples: archive interoperability, a pinned dependency in CI, `why` and `graph`, the chapter repairs; invalid JSON; the status audit; the engine-neutral text; the tour's command-line chapter; the examples test. | MP-16, MP-18, MP-19, MP-20, LE-18, DOC-13, DOC-18, DH-07, ECH-9 | v1.0-rc | S6 for DH-07; stage C0 for DOC-13 and DOC-18 |
| after | | MP-21, MP-22, DOC-16, LE-20, LE-21, LE-22, LE-23 | 1.x | |

**In parallel.** Steps 2, 3 and 4 have no file in common and can start
together once step 1 is answered (3 and 4 need no answer). Steps 5 and 6
are one track (modules), 7 and 8 and 10 another (server and editors), 9
is the compiler's code generator and nobody else's. Steps 11 to 13 wait
on other streams (S, L) and on decisions, not on work here.

**The critical path** to G8 and G5 for this stream has three arms of
about the same length, and the longest link in each is outside it:

1. Modules: the owner's answers (step 1), the rules (step 2, two weeks),
   the snapshot format (step 5, about a month), then the standard
   library's cut (S4, Q7) before the baseline can be committed (MP-15).
2. Documentation: the gate over the specification (step 3, two weeks to
   mark and a tail of fixes), then one grammar (L2) and the language
   decisions, then the reference (DOC-05, up to two months).
3. Server: LE-07 (up to two weeks), then LE-08 (up to two months), which
   needs the front end's own speed work (F1, F2) to be worth caching.

**Total by size**, section 3's 58 rows:

| | S | M | L | XL |
| --- | ---: | ---: | ---: | ---: |
| Before 1.0, this stream's rows (45) | 32 | 11 | 2 | |
| Before 1.0, owned by another stream's row (8): MP-08, DOC-06, LE-03, LE-12, TM-3; MP-09, DOC-18; DOC-10 | 5 | 2 | 1 | |
| After 1.0 (5 rows, 7 items): LE-23; DOC-16, LE-20, LE-22; MP-21, LE-21; MP-22 | 1 | 3 | 2 | 1 |

The two L of the first line are DOC-05 and LE-08. T7 is counted as its S
(the statement); the move is an M on top if chosen. ECH-9 is counted in
the first line though the `examples-corpus-health` stream may own it.

## 5. Decisions needed

The road map's numbers are used where it has one (Q1, Q4, Q7, Q17, Q28).
The rest are the reports' questions for the maintainer: M-Q*n* is
question *n* of `modules-packages`, E-Q*n* of `lsp-editors`, D-Q*n* of
`docs-consistency`; G-Q1 is the question CP-06 and CIR-14 both ask. The
recommendation is one line and is this inventory's unless it says "the
review's".

### 5.1 The module version rules and the manifest (they freeze with `oak.mod`)

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| M-Q1 | What does the `sha256:` of a `require` line hash? | (a) The archive's bytes, as now. `98020e38` enforces this by keeping every archive in the cache and re-deriving the tree from it. It ties a pin to one compressed file: a forge's tarball of the same tag, a mirror, or a vendored tree cannot be checked against it. (b) A hash of the module's tree. The tree hash is length-prefixed since `3caf54e0` and `ArchiveTreeHash` already computes it from an archive in memory, so a download can check any archive against it, and the cache and `vendor/` are checked against the pin itself with no stored archive and no record beside the files. It changes the fifth field of a `require` line. | MP-04, MP-12, MP-16, TM-1; the meaning of a `require` line at 1.0 | (b), under a versioned prefix so the form can be told apart; nobody has published an archive yet, and after 1.0 this cannot be changed. The review's recommendation too. |
| M-Q1b | May a build use a cache entry that no pin covers? | As now: an unpinned `require` builds from whatever the cache holds, and `oak mod verify` reports `unrecorded`. Or a locked mode in which every selected module must have a verified pin. | MP-04 (b) | A locked mode, on by default for `--verified` and for `profile strict`; the unpinned path stays for local work. |
| M-Q2 | Two requirements of one module differ in major version. | Take the maximum silently (now: the program asked for `a 1.0.0` and ran with `a 2.0.0`); fail closed; let majors coexist under distinct paths. | MP-06, MP-05 (a), MP-19; which versions `verify` must cover | Fail closed at 1.0, and below 1.0.0 on a minor difference. A rule that rejects can be relaxed in 1.x; a silent upgrade cannot be taken back. The review's. |
| M-Q3 | Is the computed SemVer level exact or a minimum? | Exact (now, stated in `82-package-semver.md` section 3 and proved unique in Lean): `0.5.0 → 1.0.0` is refused, so no module, the standard library included, can reach 1.0.0 through `oak mod bump` or `oak mod pack --previous`; a release that breaks behavior without changing a signature cannot be declared major. Or a minimum, with `0.y.z → 1.0.0` always allowed and type parameters compared up to renaming. | MP-07; the library's own 1.0.0 | A minimum. Drop the uniqueness law from the Lean model rather than port it; the Go laws test carries the rest. |
| M-Q4 | Is the `oak` line required, and enforced as the least language version? | Informational (now); enforced. | MP-08 (L3; condition G19.5 of the freeze) | Enforced and required; reserve `edition` and `toolchain` in the same change. The review's. |
| M-Q5 | Is a theorem's verdict part of a module's API? | The statement only (now, since `df7ab43f`); the statement with its verdict and rung, a regression being major; consumers re-run the deciders on download. | MP-02's rows, MP-03's format | The statement only at 1.0: a verdict depends on the toolchain and its budgets, and a consumer can run `oak prove` on what it downloaded. Leave room in the format version. |
| M-Q6, Q28 | Does `import(std)` survive, and is a single file held to a directory's import rules? | The road map's S1 already says no flat `import(std)` in the promise. Q28: one rule for a file however it is given; an unused `import(std)` left alone until the prelude is a package. | MP-09 | As Q28 recommends. Add to it: `import(testing)` outside a test file is an error (it builds silently today). |
| M-Q7 | Is `internal` a reserved path segment, for the standard library too? | Yes; no. | MP-10 | Yes, before `net/internal/nettest` is in a tag. The review's. |
| M-Q8 | A nested `oak.mod`: a boundary, or an error? | Boundary (the tools stop there); error. | MP-11 | An error at 1.0: it is the smaller change and can be relaxed. The review's. |
| M-Q11 | Pre-release versions and the manifest's lexical grammar. | Versions are digits only today; comments are `//`; no quoting, so a `replace` target cannot hold a space. | MP-20 (the grammar in section 4.1), MP-22 | Write the grammar as implemented; refuse `1.0.0-rc.1` with a message that names it, so a later toolchain can admit it. |

M-Q9 (may `profile strict` demand strict dependencies) and M-Q10 (a
registry) block nothing before 1.0: an opt-in directive and an index can
both be added later, the second provided the first path segment is stated
to be a name its publisher controls.

### 5.2 The Go packages, the editor, the documentation

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| G-Q1 | Are the Go packages an API? | Say in `RELEASING.md` and `STABILITY.md` that they are not covered; or move all but the root and `cmd/` under `internal/` (79 directories; an import-path rewrite across the tree). | T7; the first tag; what becomes of `docs/COMPILER_API.md` | Both, in that order: the statement before `v0.1.0`, the move at one quiet point before `v1.0.0`, since a major version of a Go module does promise its packages. |
| Q17 | The name. | The road map's. | The extension's permanent identifier (`oak-lang.oak-language`), the Go module path, the URLs in `docs/install.md` | Nothing to add; this stream needs the answer before the extension is first uploaded. |
| E-Q7 | The extension's publisher, name, setting names and language ids. | Publisher `oak-lang` and name `oak-language` (not checked on either registry); settings `oak.serverPath`, `oak.trace.server` (the review proposed `oak.server.path`, `oak.server.extraEnv`, `oak.prove.onSave`); ids `oak`, `oak-mod`, `oak-asm` (in place). | LE-15's publishing step | Register one publisher on both registries with Q17; rename the setting now or never, since nothing is published. |
| E-Q1 | Is editor support in the 1.0 promise? | A companion with its own version; or a row that says the capability set only grows within 1.x. | LE-24; the row's mark | The row, at "stabilizing" until E5 holds; the extension on its own version. The review's. |
| E-Q6 | Where do the standard library's sources live, for go-to-definition? | Written read-only under a known directory on first use; served under a URI scheme of their own. The server already names them `<stdlib>/<package>.oak` internally. | LE-10 | Written read-only under the cache root; decide together with `oak doc`. |
| D-Q4, D-Q5 | Is the specification the user's reference, and how do messages cite it once it is reorganized? | One text in four parts (the index already is) with stable section identifiers; or a second reference. The review counted 158 message strings that cite a chapter, most with a section number; `TestGoSpecCitationsResolve` now holds them to headings that exist, and an installed binary still has no `docs/`. | DOC-05, DOC-16 | One text; identifiers that do not renumber; print a versioned URL once a site exists. The review's. |
| D-Q8 | Where does a frozen surface's migration note live? | `CHANGELOG.md`, which `STABILITY.md` now names; or a `## Changes` section in each chapter, which G5's sentence names and one chapter has. | DOC-06's CI rule | `CHANGELOG.md`, and reword G5: one file is one check. |
| D-Q6 | The legacy documents: moved, or deleted? | The push kept all nineteen in the root with banners. | DOC-07 | Move fourteen to `docs/history/`, delete five; the banners are already written. The review's. |
| D-Q1 to D-Q3 | The verdict words (`proved` beside `proven`), `Option` or `Optional`, `module name { }` for a nested package. | The glossary records both spellings of each. The first is the road map's B5 and stage C0, the second its L5. The tour's chapter 9 teaches `module name { }`. | DOC-09's lint, DOC-18; the tour if D-Q3 changes | As the review: engine-neutral verdict words with the per-body `proven` renamed; `Option`; `package name { }` or the feature left out of the cut. |
| Q7, Q4, Q1 | The library's cut; the machine-sized integers; how much Lean replacement gates 1.0. | The road map's. | MP-15 and DOC-10 (Q7); DOC-14 (Q4); DOC-18 (Q1) | Nothing to add. |

Overtaken by what landed, for the record: E-Q4 (an unused import as an
error made completion on a new import impossible; the server now reads
the imported source and LE-11 passes); E-Q5 (proofs run on save and on
demand, in process, with no C compiler and a budget of two seconds,
`lsp/server/prover_lenses.go:45`: `ce773156` implements the review's
recommendation); E-Q9 (#829 is merged, with the three defects fixed);
E-Q3 (LE-16 holds whether or not the layout style is in 1.0).

## 6. Risks and unknowns

- **Nothing here has a verdict.** The pushes that closed most of section
  7 went straight to `specification`: five to the server and extension
  between 17:29 and 18:35 on 2026-11-30 (6,802 lines of server code, 3,557
  of tests), four to documentation between 20:43 and 20:55 (6,617 lines
  added), and `98020e38` at 22:12. None passed the fix effort's
  gate, the evening re-run stopped at `69d33c94` before the last five,
  and CI has no verdict for the tip. This inventory ran behavior, not
  tests. A test named in section 7 may be red (TM-3).
- **The specification's examples are getting worse, not better.** Two
  fixes made since the review are the first error of 51 failing blocks
  (`OAK-P1007` from #1054, `OAK-M0107` from #1101). The statement
  separator (Q5), the reserved words (L1) and the import form (S1) will
  each do the same. Until DOC-01 covers `docs/spec`, every language change
  silently unmakes a chapter that is about to be frozen.
- **The dependency machinery has no user.** No committed manifest has a
  `require` line. Every module fix so far was checked on fixtures and on
  the reviewers' probes; the first real two-level dependency tree will
  find what they did not (MP-18 is the cheap way to be that user).
- **Formats change without versions while they are still cheap to
  change.** `api.json` changed its spelling twice this week (`df7ab43f`,
  `e548d423`) and the cache gained a directory (`98020e38`), all with no
  version field anywhere. That is right before a tag and impossible after
  one: MP-03 and TM-1 have to land before any archive is published.
- **`98020e38` by reading only.** It was read here, as asked, and not
  run. By reading, it leaves four things: an unpinned requirement is
  still trusted by name; `oak mod verify` still covers one level;
  `oak mod vendor` copies a cache entry without checking it, and nothing
  checks a vendored tree afterwards; and a cache filled by an earlier
  toolchain fails closed for pinned entries until it is downloaded
  again, which no document says.
- **The server's speed rests on the compiler's, not on its design.** One
  analysis of a 1,500-line file fell from about 270 ms to 14 ms, so the
  single-threaded loop no longer shows on small files. A five-line file
  that says `import(std)` (32 of the 62 example files did at the review)
  still costs 585 ms of CPU on every change, and a burst still runs one
  analysis per keystroke.
- **Eight thousand lines in an afternoon.** `lsp/server/intellisense.go`
  alone is 3,652 lines. The review's concern that features match names
  instead of resolving them was not re-examined; `references` exists now
  and is the feature that concern was about.
- **The extension has never run.** Not at the review (no Node, no
  editor), not here, not in CI. E1 is a reading of two files.
- **A stack overflow ends `oak vet` and the server** on two megabytes of
  `[`. It is A14's item (SF-11) and G12's sentence ("no input makes the
  compiler panic"), found again here through the server.
- **Text that describes the tools is drifting the other way now.**
  `115-tooling.md` section 5 and the `STABILITY.md` row understate the
  server; `83-modules.md` and `115-tooling.md` do not know the archive
  store; the tour has a command that does not exist. The drift tests
  added this week cover commands, not flags, and three files, not all.
- **The Go package move collides with everyone.** An import-path rewrite
  touches most files of the tree while several sessions hold branches.
  The statement is cheap and has a deadline (the first tag); the move
  needs a quiet day.
- **Dependence on other streams.** MP-15 and DOC-10 wait on the library's
  cut (Q7, S4); DOC-05 on one grammar (L2) and the language decisions;
  LE-08 on the front end's speed (F1, F2); LE-04 on one loader (CP-07);
  the extension's identity on the name (Q17); everything on R1 for a
  verdict.
- **Unknowns.** The server on Windows paths (never run); the extension in
  Restricted Mode; `oak mod download` over real TLS and with two
  processes at once (the review suspected a rename race); whether
  `oak mod pack` is deterministic across Go releases; whether the
  `CHANGELOG.md` entry for the unreleased version, which lists features
  wholesale, claims more than `STATUS.md` does (not audited).

## 7. Done since the review

"Run here" means a command-line run or a language-server session with the
compiler of `98c4b0fb3`; the script or directory is under
`S/roadmap/tools-modules-work/`. A test is named as the thing that holds
the item; it was read in the snapshot and not run.

### 7.1 Items closed whole

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| T4 · TP-08 | Specification facts in `api.json` and in the bump rule | `df7ab43f`, `e548d423` | The evening verifier's row `types-as-proofs` F6 is FIXED at `69d33c94`: the two snapshots differ in the measured range, the predicate, the theorem's statement, two laws and the `forbids` clause, and `oak mod diff` prints six `(major)` lines. Run here on the F3 probe (`p/f3`): `alias(u16 where (value < u16(8)))`, kind `theorem` with its statement, `tag{name:string}`. Tests: `compiler/api_snapshot_measured_and_laws_test.go`, `compiler/api_snapshot_effects_and_surface_test.go`. |
| T9 · LE-05 | Test files are checked | `beb3b5c1` | Run here (`lspw/t18_multifile2.py`): `bad: i32 = true` in `main_test.oak` publishes `OAK-T1101` unsaved and saved; hover on `test_check` is `fn(Bool, u32) -> ()`; `main.oak` stays clean. Test: `TestTestFilesAreCheckedAndHovered`. |
| T9 · LE-09 | The server bounds what it reads and keeps | `beb3b5c1` | Run here (`t41_dos.py`): a FIFO, a symbolic link to `/dev/zero` and a link loop beside a source each give one diagnostic, a hover in under 0.2 s and 29 MB resident (at the review the first blocked the server and the second passed 1.5 GB). `MaxSourceBytes` is 16 MiB (`lsp/server/server.go:75`). `t22_memory.py`: 377 MB after fifteen edits of one `import(std)` document, 379 MB after sixteen more packages were opened and closed (1,343 MB at the review). Tests: `TestHostileSiblingFileGuards`, `TestDidCloseEvictsDirectoryCaches`, `TestProverLSPNeverInvokesExternalBinaries` (shims on `PATH`). The guard reports under the fallback code `OAK-C0000`. |
| T9 · LE-11 | Completion, with the defects of finding 14 | #829 (`1f111415`), `87828939` | Run here (`t50_completion.py`): `strs.` straight after a new `import("strings")` lists 118 members; `geo.origin().` offers nothing; nothing inside a comment or a string; locals come first (`sortText` present); a member removed on disk is no longer offered. Tests: `TestCompletionNewlyAddedImports`, `TestCompletionExcludesCommentsAndStrings`, `TestCompletionCallReceiverNotVariants`, `TestCompletionPriorityUnicodeAndRemovedDecls`. Not in the acceptance and still empty: `q.` where `q := p` is inferred and the document has never compiled. |
| T9 · LE-13 | Theorem verdicts in the editor | `ce773156` | Run here (`my_thm.py` on `thm/main.oak`): after `didSave`, one error `OAK-V0101` on `never_zero` with `counterexample x = 255` and structured `data`; a lens on each of the five theorems (`oak.proveTheorem`); the outline gives each `detail: theorem`. `mul_commutes` over `u64` is now decided by word-level normalization, so the probe no longer shows the open-theorem warning; `OAK-V0102` is registered in `15-diagnostics.md`. Tests: `TestProverCapabilitiesCodeLensDiagnosticsAndCommands` (counts proof-cache hits), `TestProverProtocolCodeLensAndDiagnostics`, `TestProverLSPNeverInvokesExternalBinaries`. |
| T9 · LE-16 | Layout-aware syntax features | `beb3b5c1` | Run here (`t16_layout.py`): the layout-style and the brace-style program give the same three symbols and the same hovers and definitions for every probed position. Test: `TestLayoutAwareSymbolsHoverAndDefinition`. |
| T9 · LE-17 | Formatting through `oak fmt` | `beb3b5c1` | Run here (`my_fmt.py`): `textDocument/formatting` returns one edit with the canonical text for a document `oak fmt -l` lists, and no edit for a document that does not parse. Test: `TestDocumentFormatting`. |
| T6 · DOC-03 | The tour is replaced by a compiled one | `f67b2e48` | `docs/tour/` has twelve chapters and the README links to it. Run here (`docsw/tourcheck.py`): all 49 checked blocks behave as their info string says: 25 `oak` blocks emit C and run with status 0, 18 `oak reject=` blocks fail with their code, 2 `oak test`, 3 `oak prove`, 1 `oak prove=refuted`. Two blocks of chapter 9 that declare `module name { }` do so as a package directory, which is how the test compiles them; given as a single file the command line prints `OAK-T0000 … unknown statement type: *ast.ModuleDeclaration` (T2 and T3 of `tools-cli`). Tests: `TestDocsTourCodeBlocks`, `TestDocsTourStructureAndLinks`. The old `TOUR_OF_OAK.md` is still in the root, with a banner (DOC-07). |
| T6 · DOC-04 | The spec index is complete and tested | `5358599f` | Run here (`docsw/speccheck.py`): all 90 other files of `docs/spec` are linked from `docs/spec/README.md`, which has four parts and a reading path; no chapter has two headings with one number (the review found four such chapters); the layout diagram names every directory of `spec/`. Tests: `TestSpecIndexCoversAllSpecFiles`, `TestSpecSectionHeadingsAreUnique`, `TestGoSpecCitationsResolve`, `TestDocsSpecRelativeLinksResolve`. Not in the acceptance: three chapters still have sections out of order (`10-syntax.md`, `90-backend.md`, `93-simd.md`), and the chapter numbers 69, 91, 94 and 95 are each used by several files. |
| T6 · DOC-08 | "Proving with Oak" | `e5f0fc94` | `docs/proving/` has six chapters and a README (1,281 lines), with a chapter for readers of Lean, TLA+, Sail and Stateright; `125-verification.md`, `126-verification-chain.md` and `112-protocols.md` are in the index. Run here (`docsw/provecheck.py`, `--solver go`): 18 proof blocks, 68 verdicts, every one as the block marks it. Tests: `TestDocsProvingExamples` (at least 15 verdicts, with decided, refuted, trapping and open all present), `TestDocsProvingChaptersExist`, `TestDocsProvingLinksResolve`. |
| T6 · DOC-15 | `CONTRIBUTING.md` | `c11b6402` | Present (128 lines) and linked from the README. Its `oak` command lines name commands and flags that exist (`docsw/sh-lines.txt`). |

### 7.2 Parts done inside rows that stay open

So that nobody does them twice. The row of section 3 says what is left.

| ID | What is done | By | How you know |
| --- | --- | --- | --- |
| T4 · MP-01 | The snapshot no longer fails on common field types, or on private and opaque structs | `3caf54e0`, `df7ab43f` | Verifier row `modules-packages` F1 FIXED at `69d33c94` (every field kind probed). Tests: `TestPublicAPISnapshotAdmitsPrivateOpaqueAndFloatStructs`, `TestAPISnapshotStructABIAgreesWithCompilerLayoutModel`. |
| T4 · MP-02 | Effects, refinement predicates, theorem statements, tags, protocols, measured ranges and laws are in the snapshot and classified | `df7ab43f`, `e548d423` | Verifier rows F2 and F3 FIXED at `69d33c94`; TP-08 above. Tests: `TestCompareClassifiesEffectsAndForbidsChanges`, `TestModuleAPISnapshotTransitiveEffectsAndSealedRowCompat`. |
| T4 · MP-03 | Names of another package's types are spelled `path.Name` | `64cd141b` | Verifier row F6 FIXED. Run here (`p/mp03`): the snapshot of `examples/modules` holds `fn(example.com/hello/geometry.Shape)->i32` and no `__`. |
| T4 · MP-04 | A pinned cache entry is bound to its pin when it is downloaded, verified or built from | `3caf54e0`, then `98020e38` | Read, not run (see section 2). `98020e38` stores each downloaded archive at `$OAKMODCACHE/.archives/<sha256>.tar.gz`; for a pinned requirement `VerifyCachedEntryInCache` (`modules/record.go:170`) requires the stored archive to hash to the pin and its member tree, hashed in memory, to equal the tree hash of the entry. The loader (`compiler/modules.go:1021`), `oak mod download` and `oak mod verify` call it; `oak mod vendor` does not (section 3). A rewritten `.oakdigest`, a replaced archive and a deleted archive are each refused. Tests: `TestVerifyCacheRejectsRewrittenOakdigestAndTamperedArchive`, `TestModuleLoaderEnforcesCachePinAndRefusesSymlinks`, `TestTreeHashRefusesSymlinksAndIsInjective`, `TestVerifyCacheEnforcesPinnedArchiveDigest`. Before it, at `69d33c94`, the verifier found another pin, a symbolic link, a split blob and an edited file refused. |
| T4 · MP-05 | Downloads are transitive and dependency-first in any order; an unpinned requirement that is not cached fails; `pack` refuses a local `replace` | `a31f5cb0`, `e6ab8f66` | Verifier row F5 at `69d33c94`. Run here (`p/f5`): `oak mod download` of an unpinned requirement prints `unpinned requirement has no URL/digest, no replace directive, and is not in cache`. Tests: `TestFetchDownloadsTransitiveDependenciesBeforeVerify`, `TestFetchRejectsUnpinnedMissingRequirement`. |
| T4 · MP-17 | `oak mod edit --require` at the same version keeps the URL and digest | `a31f5cb0` | Run here (`p/f5`). |
| T4 · MP-19 | `compat` and `upgrade` no longer succeed vacuously | `64cd141b` | Verifier row F6 FIXED. Run here (`p/f6`): for a module with no sealed import, `upgrade` prints `unsealed import cannot be verified from a snapshot alone; seal the import or use oak mod try` and no `require` line. |
| T4 · MP-20 | The `OAK-M0110` help text typo | not attributed | `grep` finds no `ofs the value` in the tree. |
| T9 · LE-01 | `oak lsp --stdio` serves and `--clientProcessId` is accepted; the extension passes `["lsp", "--stdio"]` and no transport | #839 (`f92871c8`), `4a8afeb6` | Run here: both invocations exit 0 on end of input; `--socket` and `--pipe` are `unknown flag`, status 2. `editors/vscode/src/extension.js` read. Not run inside an editor by anyone. |
| T9 · LE-02 | A crash boundary; no crash on a value-less hover | #874, #839, `beb3b5c1` | Run here: `python3 frames.py 'a := (x: u8)\n' 0 0 \| oak lsp` exits 0 with a `null` hover. Tests: `TestCompilerPanicIsADiagnosticAndTheServerContinues`, `TestRequestPanicIsAnErrorReplyAndTheServerContinues`, `TestHoverNilDeclarationVariantsDoNotCrash`. |
| T9 · LE-03 | Typing `buf: [0x` no longer kills the server | not attributed | Run here (`t31_trim.py`): `[0x` and `[0b]` give `OAK-P1006` and a live server; 3,000 and 100,000 nested parentheses are answered. There is still no depth limit: they fit in the stack (section 3). |
| T9 · LE-04 | A flat directory of single-file programs is analyzed file by file | `beb3b5c1` | Run here (`t03`, `t04`): `stdlib/strings.oak` with an injected error publishes `OAK-T1101` at its line and the same two diagnostics as `oak vet strings.oak`; `examples/stdlib_ring.oak` likewise. Test: `TestFlatDirectoryFallback`. |
| T9 · LE-06 | Errors in files that are not open are published on those files; dependents are published again after an edit, a close and a change on disk; `publishDiagnostics` carries `version`; a five-line `import(std)` file gets no diagnostic of the library's | `e548d423`, `beb3b5c1`, #1108 | Run here (`t18`, `t17`, `t15`, `t01`). Verifier row `diagnostics` 5 FIXED at `69d33c94`. Tests: `TestUnopenedWorkspaceDiagnosticsAndWatchedFiles`, `TestCrossPackageStalenessOnEditSaveAndClose`, `TestMultiFilePackagePublishes…` (three), `TestLibraryDiagnosticsAreNotPublishedInTheDocument`, `TestLSPPublishesRelatedInformationNotesAndHelp`. |
| T9 · LE-10 | Hover and definition from the checked model, across packages | `87828939` | Run here (`t01_basic.py` on `examples/modules`): hover on `p` is `p: example.com/hello/geometry.Point`, on `make` its signature, on `geo` the import path; definition on `geo.make` opens `geometry/point.oak` line 9; hover on a library member shows its type and comment; hover keeps checked types while another function has a type error (`my_stddef.py`). Tests: `TestRichHoverAndMidEditResilience`, `TestCrossPackageFieldAndVariantDefinition`, `TestExamplesModulesEndToEnd`. |
| T9 · LE-12 | Proof results carry a source span; `oak prove --json`; a context | `ce773156` | Run here (`p/le12`): `oak prove --json --solver go` prints `schema_version: 1` and, per theorem, `file`, `line`, `column`, `end_line`, `end_column` and a `counterexample` map. `prove.TheoremsWithContext` exists. Tests: `TestResultLocations…`, `TestFormatJSONDeterministicAndSchema`, `TestTheoremsWithContextCancellation`. |
| T9 · LE-14 | `theorem` and the proof words are keywords in the grammar and in semantic tokens; theorems have `detail: theorem` | `4a8afeb6`, `87828939` | `oak.tmLanguage.json` read; run here (`t20_theorems.py`): token `('keyword', 'theorem')`. Tests: `TestVSCodeExtensionManifestAndGrammars` (every word of `token.Keywords()` occurs in the grammar), `TestSemanticTokensProofProtocolAndTypes`. |
| T9 · LE-15 | The manifest: no `license` field, `oak.serverPath` is `machine-overridable`, `untrustedWorkspaces` is declared, `oak.mod` and `.oakasm` have their own language ids, a `.vscodeignore`; `serverInfo.version` is sent | `4a8afeb6`, `beb3b5c1` | `editors/vscode/package.json` read; the `initialize` reply read. Test: `TestVSCodeExtensionManifestAndGrammars`. |
| T9 · LE-18 | Lifecycle: `-32002` before `initialize`, `-32600` for a second one and after `shutdown`, status 1 for `exit` without `shutdown`, stray responses ignored, a `range` change applied, header lines bounded | `beb3b5c1` | Run here (`t10_lifecycle.py`, `t11_framing.py`). Tests: `TestLifecycleProtocolConformance`, `TestExitWithoutShutdownReturnsError`, `TestIncrementalRangeDidChange`, `TestClientURISpellingAndVersionEchoed`, `TestReadFrameBoundsHeaders`. |
| T9 · LE-19 | Configurations for Neovim, Helix, Zed and Emacs | `4a8afeb6` | `docs/editors.md` read. None is tested. |
| T9 · LE-21, LE-23 | References, signature help and nested symbols; semantic tokens linear in multi-line tokens | `87828939`, `beb3b5c1` | Run here (`t20_theorems.py`): `references`, `signatureHelp`, `codeLens`, `completion` and `formatting` answer; `rename`, `inlayHint`, `workspace/symbol` and `semanticTokens/range` are `-32601`. Tests: `TestReferences`, `TestSignatureHelp`, `TestNestedDocumentSymbols`, `TestSemanticTokensLinearOn8000MultilineComments`. |
| T9 · LE-24 | `115-tooling.md` has unique section numbers (the server is section 5); `STABILITY.md` has a row for `oak lsp` and the extension | `4a8afeb6`, `5358599f` | Read; `TestSpecSectionHeadingsAreUnique` holds the numbering. |
| T6 · DOC-01 | The gate exists for the tour and the proving guide | `f67b2e48`, `e5f0fc94` | DOC-03 and DOC-08 above. An unknown info string fails both tests. |
| T6 · DOC-02 | Items 1 to 10 of the F2 table are corrected and pinned | `5358599f` | `TestFixedSpecExamplesCompile` extracts fourteen blocks from `10-syntax.md`, `20-types.md`, `25-type-inference.md`, `40-records.md`, `50-borrowing.md`, `92-ffi.md` and `stdlib/README.md` and emits C for each; it also refuses `fn name[…]` in any `oak` block of the specification. |
| L10 · DOC-06 | `CHANGELOG.md` with an Unreleased section; `STABILITY.md` points at it, cites `83-modules.md` section 6.6 for derive, and has rows for the command line, `import(testing)`, the data model and C dialect, and `oak lsp` | `c11b6402` | Read. |
| T6 · DOC-07 | Every one of the nineteen legacy files in the root opens with a banner that names its successor | `c11b6402` | First lines of each read. |
| T6 · DOC-09 | `docs/spec/GLOSSARY.md` (324 lines) defines the verdict words, the memory words and the module words | `5358599f` | Read. |
| T6 · DOC-11 | `docs/install.md` (248 lines): archives, source build, optional toolchains, first program, test and proof, uninstall | `c11b6402` | Read. `TestDocsREADMECommandsValid` checks its `oak` command lines against the command tree. |
| T6 · DOC-12 | `docs/cli/README.md` (461 lines) with a section for every command, a row for every `oak mod` subcommand, the environment variables, caches and exit codes | `c11b6402` | `TestDocsCLICoversAllRegisteredCommands` fails when a command, a `mod` subcommand or a variable of `oak help environment` is missing from the manual. |
| T6 · DOC-14 | The README says `oak run examples/modules` exits 42 by design and links the tour, the install guide and the proving guide; a test checks its commands and flags | `c11b6402` | README lines 22 to 30 and 76 to 78; `TestDocsREADMECommandsValid`. |
| T8 · DS-12 | The header lists the four exported prototypes and no prelude function; its guard carries a digest; two headers include in one C file; a file that includes it passes `-Wall -Wextra -Werror` | #1064 | Run here (`p/t8/cinterop`): `oak build --emit-c --header` on the report's `dnsapi` package, then `cc -std=c99 -Wall -Wextra -Werror -fsyntax-only` on a file that includes it (no diagnostic) and on a file that includes it and a second package's header (no error). |

## 8. Not determined

No item is undetermined as a whole. These claims inside items were not
settled, with what was tried.

- **Whether the tests named in section 7 pass.** Not run: the brief rules
  out Go test suites. Each was read. TM-3 is the row.
- **`98020e38` in operation** (MP-04, TM-1). Read in full
  (`modules/record.go`, `modules/fetch.go`, the one changed line of
  `compiler/modules.go`, both test files, and `compiler/module_vendor.go`
  for what it does not cover); no cache was tampered with here, as
  asked. What sections 3 and 6 say it leaves is read from the code,
  except the reach of `verify` and the unpinned path, which were run on
  caches nobody tampered with (`p/f8`, `p/f11`, `p/tidy`).
- **MP-16 and F14:** read, not run. The review drove the fetcher through
  a Go harness; building one is a build of the repository.
- **LE-09, the size limit:** `MaxSourceBytes` (16 MiB) was read; no file
  over the limit was put beside a source.
- **LE-12:** whether the Go ladder and the Oak solver print one text
  form for a counterexample (only `--solver go` was run, to keep the C
  compiler out), and whether cancellation stops within 100 ms (the test
  `TestTheoremsWithContextCancellation` was read).
- **LE-13, the open-theorem warning:** the probe's one open theorem is
  now decided, so only the error and the lenses were seen; `OAK-V0102`
  and the test that covers it were read.
- **LE-15:** whether the publisher `oak-lang` exists on the Marketplace
  or Open VSX, and anything the extension does inside an editor.
- **The server's latencies.** Wall times were taken at a load average of
  80 to 130 and are not quoted; the CPU figures are `ps` deltas over six
  analyses (`lspw/out/t21.out`). The time from save to a theorem's
  diagnostic was not measured (the script's wait hid it).
- **Probes not run again:** `t12_uris.py`, `t13_positions.py`,
  `t14_latency.py`, `t30_fuzz.py`, `t40_security.py`, `t60_misc.py`,
  `t61_midedit.py` of `lsp-editors` (solid at the review, or held by a
  test read here), and of `t31_known_crashes.py` only the first five
  trials (the rest cost minutes of CPU each at the review).
- **DOC-10:** the share of public library declarations with a comment
  (43% at the review) was not counted again.
- **DOC-13:** the adapted script reports seven named files as missing;
  three are placeholders (`api.json`, `name.rv64.oakasm`) and the rest
  were not chased.
- **ECH-9:** only that no test walks `examples/` and that two named files
  do not exist; the seven stale examples of that report were not run.
- **T7:** `go list ./...` was not run; the count of 79 is of directories
  that hold Go source outside `internal/`, `cmd/`, `experiments/` and
  `examples/`.
