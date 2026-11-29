# Repository hygiene, third-party material and project process: v1.0.0 readiness

Reviewer `repo-hygiene-governance`. Snapshot `6152059b`. Every finding was re-checked against
`specification` at `639a30f1` (2026-11-29 01:18 +0100) and holds there unless a line says otherwise.
The branch moved 25 commits past the snapshot while this review ran (20 pushed directly, 5 through
pull requests).

The maintainer's decision that the project carries no license (`e7d4dba0`, `docs/RELEASING.md:30-32`)
is taken as given. Nothing below recommends one. What is reported is whether the repository and its
release archives meet the terms of the third-party material they redistribute.

## 1. Scope covered

**Read.** The root tree at snapshot and head; `.gitignore`, `.gitattributes` and the eleven nested
ignore files; `go.mod`, `go.sum`, `lib/net/native/go.mod` and `go.sum` (head); all 29 workflows and
`.github/scripts/build-release.sh`; `docs/RELEASING.md`; `docs/spec/STABILITY.md`;
`docs/spec/LEGACY_RECONCILIATION.md`; `stdlib/UNICODE-LICENSE.txt`, `spec/sail/SAIL-LICENSE`, the
headers of every `.sail` file, `stdlib/math.oak`, `float.oak`, `utf8.oak`, `hash.oak`;
`asm/internal/isagen/main.go`; `spec/sail/setup.sh`, `regen.sh`; `lib/net/Makefile`;
`editors/vscode/package.json`; `experiments/verification-poc/tools.lock.json`; the license files of
eleven Go modules in the local module cache; the notice shipped with Arm's ISA XML under
`../external` (outside the repository).

**Ran (all read-only).** `git ls-tree -r -l` at snapshot and head; `git count-objects -vH`;
`git rev-list --objects | git cat-file --batch-check` over the default branch (33,983 objects);
`git ls-files --eol` for binary detection; `git check-ignore`; pattern greps for credentials over the
tree, the last 500 commits, their messages, and every commit on all 437 remote branches;
`go version -m` on both prebuilt compilers; `brew info oak`, `brew info oakc`; one GET each to the
npm, crates.io, PyPI and JSR registries; read-only `gh` calls for repository settings, branch
protection, rulesets, Actions permissions, the last 100 merged pull requests, open issues and pull
requests.

**Not done.** No builds and no tests. The license texts of `quic-go`, `qpack`,
`golang.org/x/crypto@v0.54.0` and `genproto/googleapis/rpc` are not in the local module cache, so
their licenses below come from upstream knowledge, not from a file I read. Issue and pull-request
bodies were not scanned for credentials. I did not check the VS Code Marketplace, Open VSX, or domain
registrations. Whether GitHub's merge queue is available to a repository owned by a personal account
was not confirmed (section 8, question 3). The legal reading of the Arm ISA XML terms is stated as
facts and a decision for the maintainer; it is not legal advice.

**Folded in from finished reviewers, not rediscovered:** the stale `generate_golden` binary and the
64 unrun tests (`testing-infra`), 62 public Go packages (`compiler-pipeline`), the legacy root
documents and the missing change-control mechanism (`docs-consistency` F5, F9, F11), the Arm-derived
files without notices (`formal-estate` F11, which left the legal reading to this review), the
networking shim's dependencies (`lib-networking`), the committed TLC jar (`replace-tla-modelcheck`).

## 2. What is solid

- **No credentials.** Eleven credential patterns over the tree at `da15f551` (cloud keys, GitHub,
  Slack and API tokens, PEM blocks, JWTs, password and secret assignments) have zero hits, and so
  do employer and workspace URLs. A twelfth pattern, URLs with embedded credentials, matches two
  files, both test fixtures on `example.com` and `host.example`
  (`compiler/e2e_stdlib_url_test.go`, `modules/fetch_test.go`). The last 500 commits (back to
  2026-09-23) and their messages add nothing. All 3,650 commits reachable from any remote branch
  have zero hits for keys, tokens and private-key headers. The scan was checked against synthetic
  tokens and a known recent string before the zeros were trusted.
- **Unicode terms are met.** `stdlib/UNICODE-LICENSE.txt` (Unicode License V3) is tracked; both test
  files keep their Unicode headers; `build-release.sh:33` copies the license into each archive.
- **The compiler's Go dependency set is small.** `go version -m` on the prebuilt binary lists five
  modules: `clix/v2`, `SCKelemen/unicode`, `go.yaml.in/yaml/v3`, `golang.org/x/sys`,
  `golang.org/x/term`.
- **External specifications are fetched, not vendored, and pinned.** `external/` is ignored
  (`.gitignore:24` at head); CI fetches `sail-arm`, `sail-riscv` and Sail at pinned commits with
  checksums (`formal-sail.yml:126-140`); `spec/wasm-core/provenance.json` pins the WebAssembly
  specification by commit and file hash.
- **Five of six Arm-derived Sail files keep their license header**, and `spec/sail/SAIL-LICENSE`
  covers the Sail library copies.
- **The release workflow is carefully built**: read-only token at the top with write only in the
  publish job, version and revision checks, checksums, a draft release, and a documented rehearsal.
- **An automated reviewer comments on pull requests**: 98 of the last 100 merged pull requests carry
  a Codex review summary, 89 of them posted before the merge.

## 3. Findings

### F1. Release archives redistribute third-party code without the notices its licenses require

**high · CONFIRMED · holds at `639a30f1`**

```
.github/scripts/build-release.sh:32  CGO_ENABLED=1 make -C lib/net native OAK="$work/$name/oak"
.github/scripts/build-release.sh:33  cp README.md stdlib/UNICODE-LICENSE.txt "$work/$name/"
lib/net/Makefile:19                  go build -tags netgo -trimpath -buildmode=c-archive -o "$(SDK)/liboaknet.a" .
```

An archive holds `oak`, `oak-libs/<os>/arm64/liboaknet.a`, `README.md` and the Unicode license. No
other notice is in the archive, in the repository, or printed by any command: a case-insensitive
search of every Go, shell, workflow, Python, Markdown, text, JSON and TOML file for
`third-party notice`, `THIRD_PARTY`, `NOTICE.txt`, `go-licenses` and `oak licenses` finds one line,
an unrelated sentence in a design note that uses "licenses" as a verb.
What the two binaries contain, and what each license asks of a binary redistribution:

| Shipped in | Component | License | Condition | Met |
| --- | --- | --- | --- | --- |
| `oak`, `liboaknet.a` | Go runtime and standard library 1.27.1 | BSD-3-Clause | reproduce the copyright notice, conditions and disclaimer "in the documentation and/or other materials provided with the distribution" | no |
| `oak` | `golang.org/x/term`, `x/sys` | BSD-3-Clause | same | no |
| `oak` | `github.com/SCKelemen/clix/v2` | MIT; two copyright holders, one of them not the maintainer | notice "in all copies or substantial portions" | no |
| `oak` | `github.com/SCKelemen/unicode` | MIT-style text ("BearWare 1.0") | same | no |
| `oak` | `go.yaml.in/yaml/v3` | MIT and Apache-2.0, with `NOTICE` | license copy and `NOTICE` contents | no |
| `oak` (embedded library source) | `stdlib/math.oak`, a port of fdlibm | Sun notice | "provided that this notice is preserved" | no (F4) |
| `oak` (embedded tables) | Unicode 17 data | Unicode-3.0 | notice with the data or its documentation | yes |
| `liboaknet.a` | `google.golang.org/grpc`, `genproto/googleapis/rpc` | Apache-2.0; grpc ships `NOTICE.txt` | license copy and the `NOTICE` text | no |
| `liboaknet.a` | `quic-go`, `qpack` | MIT | notice in all copies | no |
| `liboaknet.a` | `golang.org/x/net`, `x/crypto`, `x/sys`, `x/text`, `google.golang.org/protobuf` | BSD-3-Clause | as the first row | no |

Why it matters: the first published archive is the first binary redistribution. The fix is one
generated file and does not touch the project's own licensing. The same obligations pass to users:
every Oak executable linked against `liboaknet.a`, and every `oak mod pack` archive that carries
it, redistributes this code, so users need the same file.

### F2. A compromised action tag or download in CI can push to the default branch

**high · CONFIRMED (configuration read; nothing exploited) · holds at `639a30f1`**

```
$ gh api repos/SCKelemen/oak/actions/permissions/workflow
{"default_workflow_permissions":"write","can_approve_pull_request_reviews":true}
$ gh api repos/SCKelemen/oak/actions/permissions
{"enabled":true,"allowed_actions":"all","sha_pinning_required":false}
$ gh api repos/SCKelemen/oak/branches/specification/protection
{"message":"Branch not protected", ... "status":"404"}
```

- 13 of 29 workflows have no `permissions:` key, `ci.yml` among them, so their jobs get a token that
  can write to the repository.
- 0 of 137 `uses:` references are pinned to a commit. One action is third-party:
  `mlugg/setup-zig@v2`, a movable tag, at `ci.yml:165`, `release.yml:53`, `checkpoint.yml:42`,
  `wasm.yml:65` and `:95`.
- `ci.yml:62` downloads `tla2tools.jar` from `releases/latest` with no digest, and `ci.yml:87` hands
  it to the tests, which run it. (Upstream rebuilds that asset on every commit, according to
  `experiments/verification-poc/tools.lock.json`.)
- `ci.yml` checks out at lines 43 and 157 without `persist-credentials: false`, so the token stays
  in the checkout's git configuration for the later steps.

Put together: if the `v2` tag or the jar were replaced upstream, the replacement would run on every
push with a token able to push to `specification`, which nothing protects, and releases are tagged
from that branch. In `release.yml` the token is read-only, but the same movable action runs in the
job that builds the archive, before the checksum is computed.

### F3. Nothing gates what lands on the default branch

**high · CONFIRMED · holds at `639a30f1`**

Counted along the first-parent history, which is what was pushed or merged:

| Window | Landings | Through a pull request | Pushed directly |
| --- | ---: | ---: | ---: |
| since the snapshot (under two hours) | 25 | 5 | 20 (80%) |
| last 100 (since 2026-10-20) | 100 | 35 | 65 (65%) |
| November 2026 | 92 | 27 | 65 (71%) |
| October 2026 | 207 | 163 | 44 (21%) |
| September 2026 | 1,461 | 523 | 938 (64%) |

October shows the pull-request route works at this project's pace; November went back to direct
pushes. The last 100 merged pull requests (#722 to #834):

```
authors: {'SCKelemen': 100}   merged by: {'SCKelemen': 100}   reviewDecision: {'(none)': 100}
review states: {'COMMENTED': 24}  (22 by chatgpt-codex-connector, 2 by the author)
open->merge minutes: min 0.2, median 7, p90 329        merged within 10 minutes: 51 of 100
lines changed per PR: median 410, p90 3421, max 31958  (#725: 128 files, 79 minutes, no review)
```

- No approval exists on any of the 100. The automated review is advisory, and direct pushes get none.
- Four checks run on pull requests only, so a direct push skips them: `api-snapshot.yml` (the
  published-API snapshot test, the closest thing to a compatibility gate), `no-neon.yml`,
  `generalization.yml`, `resource-boundaries.yml`.
- No ruleset exists (`gh api repos/SCKelemen/oak/rulesets` returns `[]`), so nothing restricts who
  creates a `v*` tag. A pushed tag starts the release workflow, and it is at once installable with
  `go install github.com/SCKelemen/oak@vX.Y.Z`: the draft release gates the archives, not the Go
  install route (section 4, risk 2).
- Sessions act through the maintainer's account, the only collaborator and an admin. Unless a
  session's token is narrower than the account (not visible from here), it can change settings,
  delete branches, push tags and publish a draft.
- The 100 most recent workflow runs were all created inside 13 minutes; 54 were already cancelled,
  44 were queued or running, and none had a verdict. This is the saturation `testing-infra` reports.

Why it matters: a compatibility promise is kept by whatever checks every change. Today no check is
required, and two thirds of recent changes bypass the checks that exist.

### F4. Notices are not retained in source derived from Arm's Sail model, fdlibm and riscv-opcodes

**medium · CONFIRMED (files and license text); extends `formal-estate` F11 · holds at `639a30f1`**

`git grep -il "arm limited\|copyright"` over the whole tree returns 13 files: five Arm-derived
`.sail` files with full headers, `arm_primitives.sail` (a prose mention only), three Sail library
copies, `SAIL-LICENSE`, one Markdown file, and two Unicode files. Everything else derived from
third-party sources has no notice:

| Material | Upstream and its condition | State |
| --- | --- | --- |
| `spec/sail/arm_primitives.sail` (80 KB) | `sail-arm`, BSD-3-Clause-Clear: source redistributions "must retain the above copyright notice, this list of conditions and the following disclaimer" | Says its function bodies "are copied from" the model (lines 5-9) and names the license; carries none of the three (a search of the file for `Redistribution` or `DISCLAIMED` finds neither) |
| `spec/sail/lean/Out.lean`, `Out/`, `STRExecution/`, `ScalarExecution/`, `ReturnExecution/` | Generated by Sail from Arm's model. Upstream treats such output as covered: its `LICENSE` says "Snapshots in this repository of artefacts that are generated by Sail from the models are also subject to the same license" | no notice |
| `spec/lean/Oak/ArmDecoder*/`, 442 files | Each embeds the tokenized text of Arm's decode clauses (`Batch000.lean:7`) | no notice |
| `spec/lean/Oak/ArmASL.lean` | Hand transliteration of the same functions | prose attribution only |
| `stdlib/math.oak` (1,199 lines), `spec/lean/Oak/Stdlib/MathExtracted.lean` | fdlibm (Sun Microsystems, 1993): "Permission to use, copy, modify, and distribute this software is freely granted, provided that this notice is preserved"; hyperbolic functions from musl (MIT) | Names fdlibm 29 times and reproduces its coefficients as "the fdlibm bit patterns exactly" (`math.oak:11-15`, `EXP_P1`…`LG7` at `:28-41`); no notice |
| `asm/rv64_encodings_gen.go` (36 KB) | `riscv/riscv-opcodes` at `f5befa2` (BSD-3-Clause, from upstream knowledge) | facts-only table; no notice |

`stdlib/math.oak` is embedded in the compiler and compiled into user programs, so its notice also
belongs in F1's file. The fix is a header written by each generator, the BSD-3-Clause-Clear text in
one file under `spec/sail/`, and four lines in `math.oak`.

SUSPECTED, low: `stdlib/float.oak:5-8` says it uses "the algorithm Go's strconv uses on its slow
path". If it was ported from `strconv/decimal.go`, Go's BSD notice applies. It does not contain
Go's shift table (`leftcheats`), which suggests an independent implementation; a side-by-side read
of the two files would settle it.

### F5. The encoding tables come from a document that grants no license, and the repository records no basis for them

**medium · CONFIRMED (the facts); the legal question is the maintainer's · holds at `639a30f1`**

- `asm/encodings_gen.go` (2.7 MB, 3,110 encodings) and `asm/sysregs_gen.go` (72 KB) are generated
  from `ISA_A64_xml_A_profile-2026-06` and `SysReg_xml_A_profile-2026-06`.
- That release's `notice.xml` says: "No part of this document may be reproduced in any form by any
  means without the express prior written permission of Arm Limited", and each XML file says it "may
  only be used and distributed in accordance with the terms of the agreement entered into by Arm and
  the party that Arm delivered this document to."
- The repository's position is one doc comment: "Only these derived facts are written; none of Arm's
  prose is reproduced" (`asm/internal/isagen/main.go:13-14`). The tables hold Arm's encoding names,
  mnemonics, masks, field names and positions, and assembler template symbols. They are compiled
  into every `oak` binary.
- Because the XML cannot be fetched under those terms, the regeneration check is skipped in CI
  (`asm/isa_xml_test.go:106`: `t.Skip("Arm A64 ISA XML not present under external/isa-a64")`). Only
  someone with `../external/isa-a64` can regenerate or audit 2.8 MB of the assembler.

This is how the repository depends on `external/`: generators and drift tests read
`../external/isa-a64`, `../external/sysreg`, `../external/sail-arm`, `../external/lean-sail` and
`external/riscv-opcodes`; CI re-creates the Sail ones at pinned commits and leaves the two Arm XML
releases out. Note the two conventions: `spec/sail/setup.sh` puts `external/` beside the checkout,
`formal-sail.yml` puts it inside.

SUSPECTED: Arm also publishes a machine-readable A-profile release under a BSD license, without
pseudocode or prose. If it carries what `isagen` reads, regenerating from it gives the tables a
stated license and lets CI run the drift test. Confirm on Arm's Exploration Tools page.

### F6. "Oak" and the `oak` binary are already taken in the places a 1.0 would be published

**high (a decision that cannot be changed after 1.0) · CONFIRMED · independent of head**

```
$ brew info oak
==> oak: stable 0.3 (bottled), HEAD
Expressive, simple, dynamic programming language      https://oaklang.org/
Conflicts with:  oakc (because both install `oak` binaries)        License: MIT
$ brew info oakc
==> oakc: stable 0.6.1 (bottled), HEAD
Portable programming language with a compact intermediate representation
Conflicts with:  oak (because both install `oak` binaries)         License: Apache-2.0
```

| Place | Holder of `oak` |
| --- | --- |
| Homebrew core | Two other programming languages, each installing an `oak` binary. `thesephist/oak` uses `.oak` source files (`samples/fib.oak`, `hello.oak`) and the domain `oaklang.org` |
| npm | `oak` 9.0.0, an Electron kiosk framework that installs an `oak` command |
| crates.io | `oak` 0.8.0, a PEG parser generator |
| PyPI | `Oak` 0.1.8.1, a static blog generator |
| JSR | `@oak/oak` 17.2.2, the Deno HTTP framework |
| GitHub | organizations `oak-lang` (created 2020, no public repositories) and `OakLang` exist; `editors/vscode/package.json:6` already names the publisher `oak-lang` |

Why it matters: the command name, the `.oak` extension, `oak.mod`, the `OAK_*` variables and the
`OAK-` diagnostic prefix all freeze at 1.0. A Homebrew core formula named `oak` is not available, and
any formula would have to declare a conflict with two existing ones.

### F7. Build outputs and a third-party jar are tracked; the ignore rules do not prevent it

**medium · CONFIRMED · holds at `639a30f1`**

`git ls-files --eol` reports 20 binary files. Twelve are test fixtures under 5 KB. The other eight
are below. The six at the root are files with mode `100755`, not directories as one other report
describes them.

| Path | Size | What it is |
| --- | ---: | --- |
| `repro`, `repro2`, `repro3`, `main`, `variants` | 17 KB each | Mach-O arm64 executables with the symbols `_oak_main`, `repro`, `variants`: outputs of `oak build <probe>.oak` run in the root. Added by #249 (33 files changed), 2026-09-12. Their sources were never tracked |
| `k` | 17 KB | The same, a kernel probe (`_oak_axpy`, `_oak_relu`), added by #269 |
| `cmd/generate_golden/generate_golden` | 3.5 MB | Mach-O executable from 2025-12-08; its source last changed 2026-09-06 |
| `experiments/verification-poc/tools/tla2tools.jar` | 4.5 MB | TLC 1.8.0, bundled with jline, Eclipse LSP4J, gson, Commons Math and JavaMail. The largest file in the tree. License files are inside the jar; none is beside it |

Ignore gaps, from `git check-ignore -v --no-index`:

```
build/x                            NOT IGNORED     .claude/worktrees/x                NOT IGNORED
a.o                                NOT IGNORED     editors/vscode/node_modules/x      NOT IGNORED
lib/net/native/liboaknet.a         NOT IGNORED     cmd/generate_golden/generate_golden NOT IGNORED
cmd/verify_golden/new_file.go      .gitignore:6:verify_golden
```

- `build/` is listed entry by entry (five at head) and is untracked in four local worktrees.
- `.claude/` is untracked in the main checkout and holds six nested agent worktrees; `git add -A`
  there would try to add them.
- The unanchored rule `verify_golden` (line 6 at the snapshot, shown above; line 7 at head) ignores
  the source directory `cmd/verify_golden/`: a new Go file there never shows in `git status`.
- `oak build` writes an executable named after the program into the working directory, so no
  pattern can catch every stray. Only a CI check on the tracked tree can.

Why it matters: whatever is in the tree at the first tag is published for good (section 4, risk 3).

### F8. The root is one Go `main` package of 81 files among 163 entries

**medium · CONFIRMED · holds at `639a30f1`**

The root holds 51 directories and 112 files: 11 Go sources, 70 Go tests (69 at the snapshot, with
10,971 lines), 21 Markdown files, 6 executables, 4 configuration files. All 81 Go files are
`package main`. A script over the 70 tests found:

```
open repository-relative paths ("spec/oak/*.oak", "docs/spec/*.md", ...):       37
run the built CLI through oak(t, ...):                                          22
call solver-driver functions (oaksolver.go, prove_sat.go, ...):                 15
call functions in the CLI source files:                                          5
```

So the tests sit in the root for three reasons, none of which needs it: the solver driver
(`oaksolver.go`, 50 KB, which embeds `prove/solver/*.oak`) lives in `main` and cannot be imported;
the CLI helper `oak(t, ...)` is defined in `main_test.go:376`; and paths are relative to the root.
`util/` is two files with two importers. Appendix B gives a target layout of 27 root entries.

Why it matters: the root is the first thing a 1.0 user sees. And since the root is `main`, moving it
to `cmd/oak` would change the documented install command, so the choice must precede the first tag
(section 4, risk 2).

### F9. Half of the history's weight is deleted build output

**low · CONFIRMED · measured at `da15f551`**

```
$ git count-objects -vH       size-pack: 98.34 MiB (10 packs)   size: 29.23 MiB loose   garbage: 1
GitHub diskUsage: 83811 KB
reachable from specification:  commits 2,761 (1.5 MiB)  trees 14,584 (3.1 MiB)  blobs 16,638 (92.8 MiB packed)
```

| Path, no longer in the tree | Versions | Packed |
| --- | ---: | ---: |
| `oak` (the compiler binary) | 34 | 31.4 MiB |
| `typechecker.test` | 5 | 8.1 MiB |
| `parser.test` | 3 | 4.1 MiB |
| `verify_golden` | 1 | 2.0 MiB |
| `spec/lean/.lake/build/...` | 176 | 1.7 MiB |
| all paths no longer in the tree | | **47.8 MiB of 92.8** |

The sizes above are from this machine's packs. GitHub reports 83.8 MB for all references, so a full
clone is about 80 MiB, roughly half of it build output. A depth-1 clone is about 17 MiB (58 MiB
checked out, 4,573 files at `639a30f1`).

The largest tracked files: the jar (4.5 MB), `generate_golden` (3.5 MB),
`stdlib/testdata/NormalizationTest-17.0.0.txt` (2.8 MB, needed), `asm/encodings_gen.go` (2.7 MB,
generated, F5), `spec/sail/decoder_classification_source.sail` (833 KB, third-party),
`docs/spec/94-assembler.md` (745 KB), and three generated Lean files of 386 to 555 KB under
`spec/lean/Oak/Stdlib/`. Only the first two are candidates for removal. Two documents account for
most of the remaining churn: `docs/spec/STATUS.md` (738 commits) and `docs/spec/94-assembler.md`
(503 commits, 6.1 MiB packed). Recommendation in section 8, question 5: do not rewrite history; stop
the recurrence.

### F10. No project files, and the free GitHub protections are off

**medium · CONFIRMED · holds at `639a30f1`**

```
$ gh api repos/SCKelemen/oak/community/profile       health_percentage: 14
  code_of_conduct, contributing, issue_template, license, pull_request_template: null
$ gh api repos/SCKelemen/oak   secret_scanning: disabled   secret_scanning_push_protection: disabled
                               dependabot_security_updates: disabled
$ gh api repos/SCKelemen/oak/private-vulnerability-reporting      {"enabled":false}
$ gh api repos/SCKelemen/oak/collaborators                        [{"login":"SCKelemen","role":"admin"}]
```

A search of the head tree for `CONTRIBUTING`, `SECURITY`, `CODEOWNERS`, `CODE_OF_CONDUCT`,
`CHANGELOG`, `NOTICE`, `AGENTS.md`, `CLAUDE.md`, issue or pull-request templates and a Dependabot
configuration finds none. `.github/` holds workflows and scripts only. The repository has no
description, topics or homepage; the nine labels are GitHub's defaults; there are no milestones.

- There is no private way to report a vulnerability. For this project a miscompile or a verifier
  bypass is a security bug, and the library ships cryptography.
- No file in the repository tells an agent session the working rules. The maintainer's conventions
  (no commit footers, squash merges) live in private configuration that a session may or may not
  load. Two signs that not all do: 45 of the last 500 landings carry a `Co-authored-by` trailer,
  and 41 of the last 200 are merge commits.
- With several sessions pushing, push protection is the cheapest guard against a leaked token, and
  it is off.

`docs-consistency` F11 covers the missing user documentation; this finding is the governance half.

### F11. Work is tracked in notes, and the files every session edits collide

**medium · CONFIRMED · holds at `639a30f1`**

- Fourteen issues are open. The newest issue in any state is #576, filed on 2026-09-17; 352 changes
  have landed since. No issue has an assignee or milestone. Eleven issues have ever been closed,
  against 812 pull requests. The road map is a table in
  `docs/notes/production-arm64-wasm-2026-11.md` whose status cells say "Open" and "In progress"
  with no owner.
- 36 local worktrees exist under two roots: `../worktrees/<name>` (29) and
  `oak/.claude/worktrees/agent-<hex>` (6). Names under the first root are chosen by the session and
  do not match the branch (`worktrees/cli` holds `sam/cli-clix`, `worktrees/plan` holds
  `sam/production-plan`). A second session that picks the same name lands in the same directory.
- 437 remote branches exist under 17 naming schemes (`sam/` 143, `codex/` 120, `feat/` 54, no
  prefix 34); 118 are fully merged; delete-on-merge is off. `origin/master` holds one commit that
  `specification` lacks, and `ci.yml:8-10` still triggers on `main` and `master`.
- Shared registry files are edited by a large share of all work, so parallel branches conflict:

| File | Commits touching it | Why |
| --- | --- | --- |
| `spec/lean/Oak.lean` | 99 of the last 500 | hand-kept import list; every new Lean module adds a line |
| `.github/workflows/formal.yml` | 83 of the last 500 | hand-kept module and audit lists |
| `docs/spec/STATUS.md` | 738 of 2,761 | one table; its longest line is 50,565 characters |
| `docs/spec/94-assembler.md` | 503 of 2,761 | 745 KB in one file |

### F12. Smaller items

**low · CONFIRMED · hold at `639a30f1`**

- `editors/vscode/package.json:7` declares `"license": "MIT"`, the only license statement on the
  project's own code and at odds with `docs/RELEASING.md:30`. No license text accompanies it, and
  the extension has no lockfile for its one dependency.
- 19 tracked benchmark result files hold 119 absolute paths under the maintainer's home directory,
  naming local folders and agent worktrees (`benchmarks/json/*.json`, `benchmarks/native/results/`,
  `benchmarks/stdlib/`). Author addresses on two personal domains are in 1,156 commits.
- Commit subjects follow two styles. Of the last 200 landings, 52 use `type(scope):`, 41 are
  `Merge pull request`, and 107 are plain sentences. 188 are longer than 50 characters and 52 longer
  than 72. The types in use include `perf`, `test`, `bench`, `prove` and `arch`, which no document
  lists.
- `release.yml:120` builds release notes with `--generate-notes`, which lists merged pull requests.
  Direct pushes, 65% of recent landings, will not appear.
- The existing road map (PR #832) lists "Add the license" as a release blocker. `e7d4dba0`
  supersedes that row; RH-01 and RH-02 below replace it.

**Outside my scope**, for `testing-infra`: `ci.yml:167` pins Zig 0.15.1 while the release, Wasm and
checkpoint workflows pin 0.15.2; 21 jobs run on the floating `ubuntu-latest`; the Actions cache holds
75 entries totalling 10.4 GB, at GitHub's 10 GB limit, so entries are being evicted.

## 4. Freeze risks

| # | Surface | Why it cannot move later | Decision and recommendation |
| --- | --- | --- | --- |
| 1 | The name: `oak` command, `.oak`, `oak.mod`, `OAK_*`, `OAK-` codes (F6) | Every user script and editor configuration depends on it | Decide before `v0.1.0`. Recommended: keep the language name; use `oak-lang` for every package, tap and publisher identifier; confirm who owns the `oak-lang` organization and publisher |
| 2 | `go install github.com/SCKelemen/oak@vX.Y.Z` (`docs/RELEASING.md:21`) | The module path is tied to a personal account and to the root being `main`. The checksum database records a tag's hash the first time anyone fetches it, so a tag can never be moved, and a pushed tag is a Go release whether or not the draft is published | Choose the path before the first tag: stay, move to an organization, or adopt a vanity path that survives a move. Keep `main.go` at the root. Restrict `v*` tag creation. Add "never move a tag; cut a patch release" to `RELEASING.md` |
| 3 | The tree at the first tag | The module zip, mirrors and forks keep it: the executables, the jar, Arm-derived files without notices, local paths | Do RH-02, RH-03, RH-07 before tagging |
| 4 | Archive layout (`oak`, `oak-libs/<os>/<arch>/liboaknet.a`, `README.md`, `UNICODE-LICENSE.txt`) | Packagers script against it | Add the notices file and a `licenses/` directory now (RH-01) |
| 5 | Branch names: releases are cut from `specification` (`RELEASING.md:3`) | Documentation, workflow triggers and users' remotes name it | Rename to `main` and reserve `release/1.x` before the first tag; delete `master` |
| 6 | The text of the promise (`STABILITY.md:14`, `:67`) names a `## Changes` section and a design log, neither of which exists (`docs-consistency` F5) | It is the contract users read | Replace with the process in RH-14 before any surface is called frozen in a release |
| 7 | VS Code identifiers: publisher `oak-lang`, name `oak-language`, language id `oak`, scope `source.oak` | A published extension cannot be renamed | Settle with risk 1 before publishing |

## 5. Gaps against a 1.0 user's expectations

| Gap | Can it be added compatibly after 1.0? |
| --- | --- |
| A way to report a vulnerability, with supported versions and a response time | Yes, but it is needed on the day of the first release |
| Third-party notices in the archive, and a way for users to get the notices for what `oak build` links into their programs | The archive file is needed at the first release (F1); a command that prints the notices can follow |
| A change log, and release notes that include changes pushed without a pull request | Yes; cheaper before the first release (`docs-consistency` DOC-06) |
| A written change process: who accepts a change to a frozen surface, the deprecation period, how a module opts in | No: the promise is empty without it (RH-14) |
| A contribution guide and templates; a statement of whether outside contributions are accepted | Yes |
| Installation through a package manager | Yes; limited by risk 1 and by Appendix A.3 |
| Provenance for release binaries (checksums are in the same release as the archives and unsigned) | Yes |
| A support statement: which versions get fixes, which targets | Yes; should exist at 1.0 |
| A public tracker that reflects the real backlog | Yes |
| A second person able to publish a fix | Yes; see Appendix D |

## 6. Debt and maintainability

- **Tracked artifacts**: eight files, 8.1 MB (F7); 47.8 MiB of dead history (F9).
- **Root**: 163 entries where 27 would do (F8, Appendix B); 19 legacy documents (`docs-consistency`
  F9); 62 importable packages (`compiler-pipeline`).
- **Branches and worktrees**: 437 remote branches, 36 worktrees, a diverged `master` (F11).
- **Conflict hot spots**: four registry files (F11).
- **Unreproducible generated code**: `asm/encodings_gen.go` and `asm/sysregs_gen.go` can be
  regenerated on one machine (F5).
- **Workflow drift**: 29 workflows, 13 without `permissions`, none pinned, two Zig versions, four
  checks that never run on pushes (F2, F3, F12).
- **Benchmark records** carry machine-specific paths (F12).
- **Release notes** depend on pull requests that most changes do not have (F12).

## 7. Recommended work items

P0 means before 1.0. Items marked † must precede the first tag, `v0.1.0`.

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| RH-01† | Ship third-party notices in every archive | F1 | `tar tf oak-*.tar.gz` lists `THIRD-PARTY-NOTICES.txt` and `licenses/`. A test builds the expected set from `go version -m oak`, from `go list -m all` in `lib/net/native`, and from a short list of non-Go entries (Go itself, Unicode, fdlibm), and fails when a module has no license text in the file. `qualify-release.sh` asserts the file is in the extracted archive | S | P0 | |
| RH-02† | Retain upstream notices in derived source | F4 | `arm_primitives.sail` carries the BSD-3-Clause-Clear header. The Sail-to-Lean and decoder-batch generators emit a notice header, and regeneration is byte-identical. `stdlib/math.oak` and `MathExtracted.lean` carry the Sun notice and musl's copyright line. `asm/rv64_encodings_gen.go` names its upstream license. A test fails when a file listed in `docs/third-party.md` lacks its notice. Coordinates with `formal-estate` FE-9 | S | P0 | |
| RH-03† | Record the basis for the Arm-derived tables | F5 | `docs/third-party.md` states the source, its terms, and the project's basis. If the tables are regenerated from a licensed release, `asm/isa_xml_test.go` runs in CI without skipping | S to decide, M to regenerate | P0 | question 2 |
| RH-04† | Protect the default branch and release tags | F3 | A ruleset requires a pull request and named status checks, and blocks force pushes and deletion, with no bypass for agent credentials. A second ruleset restricts creating `v*` tags. Merge commits and rebase merges are disabled; delete-on-merge is on. A direct `git push origin HEAD:specification` with an agent credential is rejected | S | P0 | RH-12 for throughput |
| RH-05† | Harden the workflows | F2 | `default_workflow_permissions` is `read`. All 29 workflows declare `permissions`. A script in CI finds no `uses:` without a 40-character commit and no download without a digest. `ci.yml:62` fetches a digest-pinned jar. `sha_pinning_required` is on. Dependabot proposes action updates | S | P0 | |
| RH-06† | Turn on the security features and add `SECURITY.md` | F10 | Secret scanning, push protection, Dependabot alerts and private vulnerability reporting are enabled. `SECURITY.md` says what counts (miscompiles, verifier bypasses, memory unsafety from safe code, the cryptography packages), which versions get fixes, and the response time | S | P0 | |
| RH-07† | Remove tracked build outputs and stop new ones | F7 | The six root executables and the `generate_golden` binary are deleted. The jar is fetched by digest from a release asset. `.gitignore` gains `/build/` and `/.claude/` and anchors the `verify_golden` rule. A test fails on any tracked file that starts with Mach-O, ELF, PE or zip magic and is not on an allowlist (the twelve fixtures), on any file over 1 MiB not on an allowlist, and on any root entry not on an allowlist | S | P0 | |
| RH-08† | Decide the name and reserve its identifiers | F6 | A dated decision in `docs/`. If the name stays: one package identifier used everywhere, ownership of the organization and publisher confirmed or the identifier changed, and the Homebrew conflict documented in the install guide | S, or L for a rename | P0 | question 1 |
| RH-09† | Decide the install path | risk 2 | `go.mod` carries the chosen module path. `RELEASING.md` states that a tag is a release for Go users and is never moved. A rehearsal run is recorded for the commit that gets tagged | S | P0 | question 3 |
| RH-10 | In-repository rules for agents and people | F10 | `AGENTS.md` covers the claim protocol, branch names, "never push to the default branch", commit style, the no-footer rule, private `OAKCACHE`/`OAKBIN`/`TMPDIR`, and "never run a command with the working directory in a checkout you did not claim". `CONTRIBUTING.md` links to it. A pull-request template has fields for the issue and the session. A commit-message check fails on `Co-authored-by` | S | P0 | |
| RH-11 | Claim and track work through issues | F11 | Each road-map item is an issue with a milestone and a priority label. `tools/claim <issue>` creates the branch, worktree and draft pull request as in Appendix C. A test against a local bare remote runs two claims of one issue at once and exactly one succeeds. Entering another session's worktree fails. Review snapshots are created read-only on disk | M | P0 | RH-04 |
| RH-12 | One CI verdict per landing | F3, `testing-infra` TI-18 | Ready pull requests are merged in batches into a staging branch; the default branch only fast-forwards to a batch that passed. Over a week, no landing lacks a completed run | M | P1 | RH-04, question 3 |
| RH-13 | Empty the root | F8, `compiler-pipeline`, `docs-consistency` DOC-07 | The root holds the 27 entries of Appendix B. `go install github.com/SCKelemen/oak@<commit>` still builds `oak`. `go vet ./...` passes and the test count is unchanged | M | P1 | the `internal/` move |
| RH-14 | A change process for the language after 1.0 | risk 6 | `docs/process/changes.md` defines the proposal template, who accepts, the deprecation period, how the `oak` line in `oak.mod` gates a change, release branches and the support window. `STABILITY.md` points at it. CI fails a pull request that edits a chapter marked frozen without a change-log entry. Coordinates with `docs-consistency` DOC-06, `language-design-freeze` 4.7 and 4.8, `modules-packages` MP-08 | M | P0 | |
| RH-15 | Remove the conflict hot spots | F11 | `spec/lean/Oak.lean` and the module lists in `formal.yml` are generated from the directory and checked for drift. `STATUS.md` is assembled from one file per area. Two branches that each add a Lean module merge without conflict | M | P1 | |
| RH-16 | Clean up branches and worktrees | F11 | Fewer than 40 remote branches; `master` deleted; `ci.yml` triggers name one branch; `git worktree list` shows only claimed work | S | P1 | RH-04 |
| RH-17 | Provenance for release archives | section 5 | The release workflow attests each archive; the install guide shows `gh attestation verify` | S | P1 | RH-05 |
| RH-18 | Portable benchmark records | F12 | No tracked file matches `/Users/` or `/home/<name>/`; the recorders write repository-relative paths; a test enforces it | S | P2 | |
| RH-19 | Settle the editor extension's license field | F12 | The field matches a recorded decision; a lockfile is tracked | S | P1 | question 7 |

## 8. Open questions for the maintainer

1. **Keep the name "Oak" and the `oak` command, given F6?** Recommended: keep the language name and
   settle on `oak-lang` for packages, the tap and the publisher, after confirming who owns the
   `oak-lang` organization. If a rename is ever wanted, it is free only until the first tag.
2. **On what basis do the Arm-derived tables ship (F5)?** Recommended: write the facts-only position
   into `docs/third-party.md` now, and check whether Arm's BSD-licensed machine-readable release
   carries the same data. If it does, regenerate from it before 1.0.
3. **Does the repository stay under a personal account?** An organization gives a second owner and,
   I believe, the merge queue (not confirmed for personal repositories), but changes the Go module
   path. Recommended: decide before `v0.1.0`; if a move is likely, adopt a vanity module path first.
4. **Rename `specification` to `main` and cut releases from `release/1.x`?** Recommended: yes, before
   the first tag.
5. **Rewrite history to drop 48 MiB of build outputs?** Recommended: no. The documents cite 107
   distinct commits of this repository by identifier, 39 benchmark and evidence files record one,
   and 17 open pull requests and 437 branches would need rebasing. Prevent recurrence with RH-07.
6. **May agent sessions push tags, publish releases or change settings?** Recommended: no. Give
   sessions a fine-grained credential with contents and pull-request access only; keep tag creation
   and publishing with the maintainer.
7. **Is `"license": "MIT"` on the VS Code extension intended?** Recommended: make it match the
   recorded decision, or exempt the extension on purpose and add the license text beside it.
8. **What support does 1.x promise?** Recommended: fixes for the newest minor release only;
   vulnerability reports acknowledged within seven days; three tier-1 targets.
9. **Who else can publish a fix?** Recommended: one more person with owner rights and a written
   recovery procedure before 1.0.
10. **Does `experiments/verification-poc` stay for v1, given that TLC is to be replaced?**
    Recommended: keep the experiment until the native checker covers it; move the jar out now.

## Appendix A. Third-party inventory

### A.1 Material in the tree

| Material | Where | Source and license | Terms met |
| --- | --- | --- | --- |
| Unicode 17.0.0 test files | `stdlib/testdata/NormalizationTest-17.0.0.txt` (2.8 MB), `GraphemeBreakTest-17.0.0.txt` | Unicode, Inc.; Unicode License V3 | Yes: headers kept, license tracked and shipped |
| Unicode-derived tables | `stdlib/unicode17*.json`, tables in `unicode.oak`, `normalize.oak`, `grapheme.oak`, `spec/lean/Oak/Stdlib/*Extracted.lean`, `NormalizeTables.lean` | same | Yes |
| Arm Sail model, copied intact | `spec/sail/decoder_classification_source.sail` (833 KB), `scalar_execution.sail`, `str_execution.sail`, `return_execution.sail`, one repro evidence file | `rems-project/sail-arm` at `1bf2e55`; BSD-3-Clause-Clear, Arm Limited and others | Yes: headers kept |
| Arm Sail model, adapted or generated | `arm_primitives.sail`, `spec/sail/lean/Out*`, `*Execution/`, `spec/lean/Oak/ArmDecoder*/` (442 files), `ArmASL.lean` | same | No (F4) |
| Sail library copies | `spec/sail/*_execution_vector.sail` | Sail; BSD-2-Clause; `SAIL-LICENSE` present | Yes |
| Patch to `lean-sail` | `spec/sail/lean-sail-4.33.patch` | `rems-project/lean-sail` at `79b4d08`; the checkout at that revision has no license file | Unclear: confirm upstream terms |
| Arm ISA and SysReg XML, derived tables | `asm/encodings_gen.go`, `asm/sysregs_gen.go` | Arm, 2026-06 releases; proprietary notice, no license | Open (F5) |
| RISC-V opcode table | `asm/rv64_encodings_gen.go` | `riscv/riscv-opcodes` at `f5befa2`; BSD-3-Clause (upstream knowledge) | No notice (F4) |
| fdlibm, FreeBSD and musl mathematics | `stdlib/math.oak`, `MathExtracted.lean` | Sun notice; musl MIT | No (F4) |
| TLC 1.8.0 | `experiments/verification-poc/tools/tla2tools.jar` | TLA+ tools, MIT; bundles jline (BSD), LSP4J (EPL), gson and Commons Math (Apache-2.0), JavaMail (CDDL) | Redistributed unmodified with its own license files inside; no notice in the tree; remove (RH-07) |
| BLAKE3, SHA-256, CRC-32C, SplitMix64, civil-date algorithms | `stdlib/hash.oak`, `random.oak`, `time.oak` | Specifications and public-domain or CC0 references, each cited in comments | Yes: no notice required |
| UTF-8 validation tables | `stdlib/utf8.oak` | Keiser and Lemire, as in simdjson and simdutf (Apache-2.0 or MIT); cited; proved against Unicode Table 3-7 | Attribution present; add to the notices file if the tables were copied |
| Decimal conversion | `stdlib/float.oak` | Go's `strconv` algorithm (BSD-3-Clause) | SUSPECTED port (F4) |
| WebAssembly specification | `spec/wasm-core/provenance.json` | `WebAssembly/spec` at `970c411`; hashes only, nothing copied | Yes |
| JSON comparison parser | `benchmarks/json/` | simdjson from a local checkout; not vendored | Yes |
| Rust model checker | `spec/stateright/Cargo.lock` | `stateright` 0.31.0 and `serde`; lockfile only | Yes |
| Editor dependency | `editors/vscode/package.json` | `vscode-languageclient` ^9.0.1 (MIT); not vendored | Yes until a packaged extension bundles it |
| Go runtime support for the playground | `playground/web/wasm_exec.js`, `oakc.wasm` | Go, BSD-3-Clause; ignored, copied at build time | A published playground needs Go's notice |

### A.2 Go modules

Compiler module `github.com/SCKelemen/oak`. "Linked" is from `go version -m` on the prebuilt binary.

| Module | Version | Kind | License (file read locally) | Linked into `oak` |
| --- | --- | --- | --- | --- |
| Go runtime and standard library | 1.27.1 | toolchain | BSD-3-Clause, `PATENTS` | yes |
| `github.com/SCKelemen/clix/v2` | v2.10.0 | direct | MIT, two copyright holders | yes |
| `github.com/SCKelemen/unicode` | v1.1.1 | direct | MIT-style text titled "BearWare 1.0" | yes |
| `golang.org/x/term` | v0.48.0 | direct | BSD-3-Clause, `PATENTS` | yes |
| `go.yaml.in/yaml/v3` | v3.0.6 | indirect, through clix | MIT and Apache-2.0, `NOTICE` | yes |
| `golang.org/x/sys` | v0.50.0 | indirect | BSD-3-Clause, `PATENTS` | yes |
| `golang.org/x/text` | v0.44.0 | `go.sum` only | BSD-3-Clause | no |

Networking shim `github.com/SCKelemen/oak/lib/net/native` (head; it was `lib/rpc/native` at the
snapshot), built as `liboaknet.a`.

| Module | Version | Kind | License | In `liboaknet.a` |
| --- | --- | --- | --- | --- |
| `google.golang.org/grpc` | v1.84.0 | direct | Apache-2.0, `NOTICE.txt` (read) | yes |
| `github.com/quic-go/quic-go` | v0.62.0 | direct | MIT (upstream knowledge) | yes |
| `golang.org/x/net` | v0.57.0 | direct | BSD-3-Clause (read) | yes |
| `google.golang.org/protobuf` | v1.36.11 | direct | BSD-3-Clause (read) | yes |
| `github.com/bufbuild/protocompile` | v0.14.1 | direct | Apache-2.0 (read) | no: imported by the generator `cmd/oak-rpc-gen` |
| `github.com/quic-go/qpack` | v0.6.0 | indirect | MIT (upstream knowledge) | yes |
| `golang.org/x/crypto` | v0.54.0 | indirect | BSD-3-Clause (other versions read) | yes |
| `golang.org/x/sync`, `x/sys`, `x/text` | v0.22.0, v0.47.0, v0.40.0 | indirect | BSD-3-Clause (read) | as needed |
| `google.golang.org/genproto/googleapis/rpc` | 2026-07-06 | indirect | Apache-2.0 (upstream knowledge) | yes |
| `testify`, `go-cmp`, `go.uber.org/mock`, `gonum`, `golang/protobuf`, `go-ossfuzz-seeds` | | `go.sum` only, tests of dependencies | MIT, BSD-3-Clause, Apache-2.0 | no |

Two small nested modules (`benchmarks/kernels/go`, `benchmarks/state-machines/cross`) have no
third-party requirements.

### A.3 What the absence of a license means (a fact for the risk list)

With no license, copyright law reserves every right to the author. GitHub's terms let other users
view and fork the public repository on GitHub and nothing more. Nobody outside has stated permission
to use, modify or redistribute the compiler, the library or the documentation. The library matters
most: its source is compiled into every Oak program, so users have no stated right to distribute
what they build. An outside contribution would arrive with no license either, since GitHub's
"inbound equals outbound" rule applies only where a repository states a license. Channels that
require a recognized license are closed: Homebrew core, Debian, Fedora and the free set of nixpkgs.
pkg.go.dev hides documentation for modules without a detected license, and the Go module mirror, by
its own FAQ, keeps only a temporary copy of such modules. Companies whose policy requires a license
cannot adopt the toolchain. None of this changes the project's own duties under the licenses of what
it redistributes (F1, F4, F5).

The statements about Homebrew core, pkg.go.dev and the Go module mirror come from their published
policies as I know them; I did not re-read them during this review.

## Appendix B. Target layout and move/delete list

Target root, 27 entries (12 files and 15 directories):

```
README.md  BENCHMARKS.md  CHANGELOG.md  CONTRIBUTING.md  SECURITY.md  AGENTS.md
THIRD-PARTY-NOTICES.txt   go.mod  go.sum  main.go  .gitignore  .gitattributes
.github/   cmd/   internal/   stdlib/   spec/   docs/   examples/   golden/
benchmarks/   book/   editors/   playground/   tools/   experiments/   lib/
```

`lib/` stays because `lib/net/native` is a separate Go module built as a C archive.

| Path today | Action | Note |
| --- | --- | --- |
| `repro`, `repro2`, `repro3`, `main`, `k`, `variants` | delete | compiled probes without sources |
| `cmd/generate_golden/generate_golden` | delete | stale executable; the source is beside it |
| `experiments/verification-poc/tools/tla2tools.jar` | move to a release asset fetched by the digest already in `tools.lock.json` | upstream's asset is rebuilt per commit, so the project must host its pinned copy |
| `main.go` | keep at the root | preserves the install command |
| `app.go`, `build_cmd.go`, `cbuild.go`, `install_cmd.go`, `run_cmd.go`, `prove_cmd.go` | move to `internal/cli` | with the CLI tests two rows below |
| `oaksolver.go`, `prove_sat.go`, `prove_synthesis.go`, `clause_agreement.go` | move to `internal/oaksolver` | `go:embed` cannot reach up a directory, so add `prove/solver/embed.go` exporting the sources, as `stdlib/source.go` does |
| `cnf_*`, `lrat_*`, `solver_*`, `sat_*`, `prove_*`, `native_*certificate*`, `oaksolver_cache`, `clause_agreement`, `float_solver_comparison` tests (about 45 files) | move to `internal/oaksolver` | |
| `fmt_*`, `*_cli_test.go`, `app_test.go`, `main_test.go`, `main_webassembly_test.go`, `inferred_primitive_source_test.go` | move to `internal/cli` | the `oak(t, ...)` helper moves to `internal/repotest` |
| `docs_tables_test.go`, `spec_laws_test.go`, `spec_solver_test.go`, `spec_syntax_test.go` | move to `internal/doccheck` | 37 tests use root-relative paths; `internal/repotest.Root()` finds `go.mod` |
| `util/` | merge into `scanner` or move to `internal/lexutil` | two importers |
| the 62 public packages; `semir/` | as `compiler-pipeline` recommends | one change with the rows above |
| 14 legacy root documents | move to `docs/history/` | `docs-consistency` DOC-07 |
| `README_old.md`, `VARIABLE_SYNTAX.md`, `FEATURES_COMPLETE.md`, `IMPLEMENTATION_STATUS.md`, `IMPLEMENTATION_SUMMARY.md` | delete | DOC-07 |
| `cmd/oakcurl/` (an Oak program among Go commands) | keep; say so in `cmd/README.md` | release qualification builds it |
| branch `master`; 118 merged branches | delete | F11 |

## Appendix C. A claim-and-track mechanism

The two collisions seen during this review had one cause each. Two sessions shared a worktree
because the directory name was chosen by each session, and reusing an existing directory is not an
error. A stray compiler run wrote into another checkout because that checkout was writable. The
mechanism below makes the first an error and the second impossible.

**Track.** One GitHub issue per road-map item, titled with the item's ID, with a milestone per
release and a priority label. Design notes stay in `docs/notes`; status leaves them. An issue, unlike
a status table in the repository, can be updated without a commit to the default branch, so tracking
does not itself create conflicts.

**Claim.** One script, `tools/claim <issue>`, is the only way to start work:

1. It checks that the issue is open and has no open pull request linked.
2. It derives the branch name from the issue, `sam/<issue>-<slug>`. The session does not choose it.
3. It creates the branch on the remote with
   `gh api repos/SCKelemen/oak/git/refs -f ref=refs/heads/<branch> -f sha=<base>`. GitHub refuses to
   create a reference that exists, so when two sessions race, exactly one wins. No force flag is
   involved.
4. It runs `git worktree add <root>/<issue>-<slug> <branch>`. Git refuses an existing path and
   refuses to check one branch out twice.
5. It writes the session's identity into the worktree's private git directory and opens a draft pull
   request that closes the issue. The linked draft is the visible claim.

`tools/claim --enter <issue>` prints the directory and a private `OAKCACHE`, `OAKBIN`, `OAKMODCACHE`
and `TMPDIR`, and refuses when another live session holds the claim. `--release` removes the
worktree and branch after a merge or an abandonment. `--list` shows every claim with its last push.

**Enforce.** RH-04 makes the default branch reject direct pushes, so the claim route is the only
route. A required check fails a pull request whose title names no issue, or whose issue already has
another open pull request.

**Isolate.** All worktrees live under one root; `.claude/` is ignored. Review snapshots are created
with `git worktree add --detach` followed by `chmod -R a-w`, so a stray write fails loudly instead of
landing. RH-07's check on root entries and executables stops a stray file from being committed even
if one is created.

## Appendix D. What one maintainer plus agents can sustain through 1.x

Typing is not the limit. Review is: no pull request in the last 100 was approved by anyone, and the
median one merged seven minutes after it opened. So the promise has to be kept by checks that
machines run on every landing, and by keeping the surface that carries the promise small.

1. **Each frozen surface gets a snapshot test that is a required check**: the published API (it
   exists and runs on pull requests only), the command line, the `oak.mod` format, the diagnostic
   codes, and a corpus of programs with expected output. A change to a snapshot needs a change-log
   entry.
2. **Development and releases separate.** A hundred landings a day go to `main`; 1.x users get
   `release/1.x`, which takes only fixes with a regression test, picked by the maintainer.
3. **The supported set stays small**: three tier-1 targets, the newest minor release only, no
   long-term-support branch.
4. **Security response is stated at a level one person can meet**: private reports, an
   acknowledgment within a week, fixes on the newest minor release.
5. **Agents work with less authority than the maintainer** (question 6). Tags, releases and
   settings stay with a person.
6. **Continuity is written down**: a second owner, the recovery steps, and a release procedure that
   works from a clean machine. Today the Arm XML needed to regenerate the assembler tables exists on
   one laptop (F5).
7. **Every change is traceable to a session** through a field in the pull-request template, which
   respects the no-footer rule for commits.
