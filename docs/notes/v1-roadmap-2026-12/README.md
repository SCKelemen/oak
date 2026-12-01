# The inventory of 2026-12-01

On 2026-11-30 the owner asked for a full road map of everything that has to
be done to finish Oak. These files are the evidence under the answer, which
is [the road map](../v1-roadmap-2026-11.md): one inventory per part of a
workstream, of the state of every item at `specification` @ `98c4b0fb3`.

Each inventory took the rows of its workstream in the road map's §4, every
work item of its review reports whatever its priority (the reports are in
[v1-review-2026-11/](../v1-review-2026-11/README.md)), and their open
questions. For each it says: done, done in part, open, waiting on a
decision, or obsolete, with the evidence beside it: a change, a test in the
tree, a row of a re-run, or a run of the reviewer's own program with a
compiler built from that commit. Then it orders what is left.

| Workstream | Gates | File | Entries |
| --- | --- | --- | ---: |
| A. Types, patterns, syntax, arithmetic | G10, G12 | [language-types.md](language-types.md) | 85 |
| A. Borrows, effects, memory safety, concurrency | G11 | [language-memory.md](language-memory.md) | 89 |
| A. C backend, optimizer, pipeline | G10, G11, G12 | [backends-c.md](backends-c.md) | 93 |
| A, R. Native lanes, Wasm, cross targets | G10, G11, G6 | [backends-native.md](backends-native.md) | 69 |
| B. The prover | G13, G14, G18 | [prover.md](prover.md) | 66 |
| C. Replacing Lean | G15, G14 | [replace-lean.md](replace-lean.md) | 96 |
| D. Model checking | G16 | [model-checking.md](model-checking.md) | 38 |
| E. Instruction models | G17 | [instruction-models.md](instruction-models.md) | 37 |
| F. Performance | G9, G18 | [performance.md](performance.md), with the measurement in [performance-measurement.md](performance-measurement.md) | 27 |
| L. The freeze, and the decision register | G19, G5 | [freeze.md](freeze.md) | 40 |
| S. Core and text library | G7 | [stdlib-core.md](stdlib-core.md) | 71 |
| S. Crypto, hosted runtime, networking | G7, G6 | [stdlib-hosted.md](stdlib-hosted.md) | 59 |
| A, S, T. The reviewers' programs, the examples, the requests note | | [dogfood.md](dogfood.md) | 65 |
| T. Command line, diagnostics, testing | G8, G5 | [tools-cli.md](tools-cli.md) | 73 |
| T. Modules, editors, documentation | G8, G5 | [tools-modules.md](tools-modules.md) | 76 |
| R. CI, releases, governance | G1 to G4 | [release.md](release.md) | 58 |

Every file has the same eight sections: the finish line, where the stream
stands, the remaining work as a table, the order, the decisions it needs,
risks, what was done since the review, and what could not be determined.

## How to read them

- **They are a snapshot.** The tip moved by about thirty commits while they
  were written. Changes that landed after `98c4b0fb3` are "in flight" in
  these files; the road map's first section and its landed log say which
  have landed since (#1145, #1137, #1170, #1180, #1185, #1187 among them).
- **Paths that begin `S/` or `R/` are outside the repository.** `S` is the
  working directory of the inventory and `R` the review's directory of
  reports, probe programs and re-run tables. Neither is committed; the road
  map's row A18 is to commit the probe sets.
- **"My run" means a run by the inventory's author** with a compiler built
  from `98c4b0fb3`, on darwin/arm64, usually on the default C build. The
  machine was heavily loaded, so nothing in these files is a wall-clock
  time: the performance files count instructions retired and peak memory.
- **Other sessions are named by what they do**: the prover session, the
  native-validation session, the library session, and the fix effort that
  merges fixes through a gate run by hand. Each of the first three sent its
  own list of what is open, and the inventories cite those lists as
  witnesses beside what the tree shows.
- **Sizes** are the road map's: S up to two days, M up to two weeks, L up
  to two months, XL more.

## What they did not do

- Nothing was run under AddressSanitizer or UndefinedBehaviorSanitizer, and
  no Go test suite was run: the states come from reading and from single
  programs.
- Nothing ran on Linux or under a WASI runtime as part of the method. One
  inventory ran four linux/arm64 programs in a container and some WASI
  modules under a WASI runtime, and says so.
- The cost of native validation was measured for call chains and for one
  small program that calls the library, not for the library itself.
- The adversarial security review of the toolchain was stopped during the
  review and is not part of any inventory.
