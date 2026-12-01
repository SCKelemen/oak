# What version 1 is to retire, counted

Version 1 of Oak is to replace Lean, TLC, Apalache, Stateright and Sail with
Oak's own type system and proofs (gates G15, G16 and G17 of the
[road map](v1-roadmap-2026-11.md)). One of the road map's risks (its §7) is
that what is to be retired grows faster than what retires it. This note
records both, one row per commit, so that the growth is seen without anybody
counting by hand.

It is a record and not a rule. Nothing compares a row with the tree, and no
test fails because a number grew: whether the growth stops is the owner's
decision (Q38 and Q40 of the road map).

## The command

`go run ./tools/retirement` reads one commit from the repository's objects and
counts its sources. It builds and runs none of the tools, and a file that is
not committed is not counted.

| Run | Prints |
| --- | --- |
| `go run ./tools/retirement` | every count of `HEAD` as a table, with the detail the record leaves out: the generated and the extracted Lean, the Lean files outside `spec/lean` by directory, and each workflow job with the tools it names |
| `go run ./tools/retirement --json` | the same as JSON |
| `go run ./tools/retirement --row` | the row of `HEAD` for the record below |
| `go run ./tools/retirement --diff COMMIT` | the counts that changed from `COMMIT` to `HEAD`, as a Markdown table for the description of a pull request |
| `go run ./tools/retirement --rev COMMIT` | any of the above for another commit than `HEAD` |

To add a row, run `--row` at a commit of `specification` and append its line
to the table at the end of this note. For what a branch changes, give `--diff`
the commit the branch started from:
`go run ./tools/retirement --diff "$(git merge-base origin/specification HEAD)"`.

## What the columns count

The definitions are those of the inventories of 2026-12-01
([v1-roadmap-2026-12](v1-roadmap-2026-12/README.md)), so that their numbers
continue. Each is implemented, with its rule, in
[`tools/retirement/main.go`](../../tools/retirement/main.go).

| Column | What it counts | Defined by |
| --- | --- | --- |
| Lean files, lines, theorems | The `.lean` files under `spec/lean`. A theorem is a `theorem` or `lemma` declaration, found as the inventory's census found it: a reading of the source line by line, not a run of Lean. | [replace-lean.md](v1-roadmap-2026-12/replace-lean.md) §2 |
| Hand-written | The theorems outside the generated checks. Those are the decoder batches (`Oak/ArmDecoderClassification`, `Oak/ArmDecoderPartition`) and the two fixture files beside `Oak/`. | the same |
| Lean files elsewhere, theorems elsewhere | The `.lean` files outside `spec/lean`: the Sail bridge, the verification experiment and a few more. | not in the inventories |
| `spec/oak`, `stdlib`, `prove` theorems, Oak theorems elsewhere | Declarations `name: theorem (` in `.oak` files, outside comments and strings (`docs/spec/125-verification.md` §2), by directory. `spec/oak` is the native law suite: the inventory's "native theorems". The rest are declarations and not a body of proofs: today those under `prove` are inputs of the prover's tests (`prove/testdata`), some of them false on purpose, and those elsewhere are regression cases and examples. | replace-lean.md §2 |
| Model-checker jobs | Workflow jobs whose text names TLC, Apalache or Stateright. A job with a matrix is one job. | [model-checking.md](v1-roadmap-2026-12/model-checking.md) §2 |
| Sail jobs | Workflow jobs whose text names Sail. | [instruction-models.md](v1-roadmap-2026-12/instruction-models.md) §2 |
| Lean jobs | Workflow jobs whose text names Lean: the word `lean` or `lake` standing alone, or a download from `leanprover`. | replace-lean.md §1, row K6, which counts the workflow files |
| TLA+ modules, lines | The `.tla` files under `spec/tla`: the modules that exist only in TLA+. | model-checking.md §2 |
| Sail files, lines | The `.sail` files. | instruction-models.md §2 |
| `asm/verify.go` lines | The length of the validator's hand-written instruction semantics. | instruction-models.md §2 |
| Lines beside it | The six files the inventory names beside it: `system_effects.go`, `rules.go`, `high_product.go`, `wordlevel.go`, `tail_step.go` and `loop_word.go` in `asm`. | the same, and its row E5 |
| `asm` files | The Go files of `asm` that are not tests. The package also holds the assembler and the deciders, so this bounds the semantics; the inventory's "twelve new files" is its difference. | the same |

Lines are a file's newlines, and one more for a last line that does not end
in one. The date is the commit's own, in UTC.

## Where the counts and the inventories differ

At `98c4b0fb3` the command gives every number the inventories give for the
columns above: 1,220 files, 284,652 lines, 17,030 theorems and 10,855
hand-written theorems, with the same count as the census for each of the 1,220
files; 467 native theorems; five jobs that run a model checker; three that run
Sail; 28 TLA+ modules of 2,716 lines; 22 Sail files of 27,079 lines; 14,006
lines of `asm/verify.go`. At `6152059b` it gives the inventories' numbers too,
with one exception, and two columns need a caution.

- **Lean lines at `6152059b`.** The inventories quote 139,497, which is the
  number of newlines; the census counts lines, and `Oak/ResourceFlow.lean` has
  no newline at its end. The record uses the census's count for every row, so
  its first row says 139,498.
- **Lean jobs.** The inventory counts the workflow files that use Lean, 10
  of 31, and states no rule. The rule here finds 10 files too, with 18 jobs
  in them. Two more files contain the word and are not counted: `wasm.yml`
  names tests to skip, and `sanitizers.yml` has it inside another word.
- **Naming is not running.** A job is counted for a tool that its text in the
  workflow file names, which is how the inventories searched. One counted job
  installs no Lean: `stdlib-content` in `stdlib.yml` tests the Go code that
  writes Lean. A job that reached a tool only through a script, with no word
  of it in the workflow, would not be counted; a search of the scripts the
  workflows call found none at these commits.

Not in the record, and printed by the command: three TLA+ modules under
`lib/net/formal` and five in the verification experiment, which the inventory
of model checking does not list; the modules extracted from Oak source, which
the census counts among the hand-written files and which state no theorem.

## The record

| Commit date (UTC) | Commit | Lean files | Lean lines | Lean theorems | Hand-written | Lean files elsewhere | Theorems elsewhere | `spec/oak` theorems | `stdlib` theorems | `prove` theorems | Oak theorems elsewhere | Model-checker jobs | Sail jobs | Lean jobs | TLA+ modules | TLA+ lines | Sail files | Sail lines | `asm/verify.go` lines | Lines beside it | `asm` files |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2026-11-28 22:31 | `6152059ba9` | 901 | 139,498 | 11,261 | 5,086 | 178 | 1,834 | 264 | 0 | 2 | 29 | 3 | 3 | 18 | 0 | 0 | 22 | 27,079 | 12,512 | 0 | 80 |
| 2026-11-30 22:09 | `98c4b0fb3d` | 1,220 | 284,652 | 17,030 | 10,855 | 181 | 1,865 | 467 | 0 | 85 | 71 | 5 | 3 | 18 | 28 | 2,716 | 22 | 27,079 | 14,006 | 3,864 | 92 |
| 2026-12-01 03:51 | `c5f863000f` | 1,257 | 298,451 | 17,644 | 11,469 | 183 | 1,882 | 467 | 0 | 128 | 82 | 5 | 3 | 18 | 28 | 2,716 | 22 | 27,079 | 14,308 | 3,913 | 94 |
| 2026-12-01 06:49 | `ce77a30c00` | 1,257 | 298,758 | 17,665 | 11,490 | 183 | 1,882 | 467 | 0 | 314 | 252 | 5 | 3 | 18 | 28 | 2,716 | 22 | 27,079 | 14,313 | 3,924 | 95 |
| 2026-12-01 12:00 | `a7f89211bf` | 1,283 | 304,222 | 17,902 | 11,727 | 184 | 1,884 | 475 | 0 | 356 | 255 | 5 | 3 | 18 | 28 | 2,717 | 22 | 27,079 | 14,376 | 3,924 | 95 |
| 2026-12-01 14:57 | `5166f133cc` | 1,284 | 304,774 | 17,923 | 11,748 | 184 | 1,884 | 475 | 0 | 412 | 256 | 5 | 3 | 18 | 28 | 2,792 | 22 | 27,079 | 14,402 | 3,925 | 95 |

Two columns of the last row are not growth of the native side. Since
`d398d35ea` the count of Oak theorems elsewhere includes 170 in the
reviewers' programs under `regressions/differential`, and since
`2a1a9bcdd` the count under `prove` includes the battery of false
theorems and their true twins under `prove/testdata/false-theorems`
(188 cases). Both are test inputs, as the 128 theorems under `prove`
already were. The native law suite is the `spec/oak` column, which has
not moved.
