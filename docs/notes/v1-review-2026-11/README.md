# v1 readiness review: the reports

These are the 40 area reports and 5 verification tables behind the
[review summary](../v1-review-2026-11.md) and the
[road map](../v1-roadmap-2026-11.md). They were written on 2026-11-28 and
2026-11-29 against `specification` @ `6152059b`.

They are a record of the tree on those dates and are not edited as fixes
land. For the current state of an item, read the State columns of the road
map and `git log`.

## How to read a report

Every reviewer worked from the same brief and had one area. A report has
these parts:

1. **Scope covered**: what was read and run, and what was not reached.
2. **What is solid**: only things the reviewer checked.
3. **Findings**, numbered. Each has a claim, a severity, a status and a
   reproduction (the program, the command and the trimmed output, or a
   `path:line`).
4. **Freeze risks**: surfaces that would be painful to keep forever, with the
   decision to make and a recommendation.
5. **Gaps** against what a 1.0 user would expect, and whether each can be
   added compatibly after 1.0.
6. **Debt and maintainability**.
7. **Work items**, each with an ID, a priority, a size and an acceptance
   test.
8. **Open questions** for the project owner.

| Term | Meaning |
| --- | --- |
| critical | Unsoundness, a miscompile, memory unsafety from safe code, a wrong proof verdict, a security hole or data loss |
| high | Blocks a 1.0 user or a freeze |
| CONFIRMED | The reviewer reproduced it or read the exact code |
| SUSPECTED | Inferred; the report says what would confirm it |
| P0 | Must precede 1.0. The road map cites all 449 P0 items |
| S, M, L, XL | Up to two days, two weeks, two months, more |

The road map's Sources column cites work items by ID. The index below gives
each report's prefix. Five families need the report's name in front because
their prefixes are short: `effects W2`, `optimizer W1`, `crypto C2`,
`hosted H1`, `targets T3`.

## Names used in the reports

| Name | Meaning |
| --- | --- |
| `$OAK` | The compiler built at `6152059b`, the review snapshot |
| `$OAK_HEAD` | The compiler built at `40d236d3`. Reviewers re-ran every reproduction with it ("at head") |
| `$OAK_TIP` | The compiler built at `da15f551`. The verifiers used it ("at tip") |
| `$REPO` | A detached worktree at `6152059b`. `path:line` references are relative to it |
| `$WORK`, `probes/<report>/` | The reviewer's working directory, which holds its probe programs and outputs |
| `review/env.sh` | The script that set these variables and gave each reviewer private `OAKCACHE`, `OAKBIN`, `OAKMODCACHE` and `TMPDIR` |
| `../external` | A directory beside the checkout with third-party inputs that are not in the repository, Arm's instruction-set XML among them |
| the brief | The instructions every reviewer worked from: scope, ground rules, the severity scale and the report structure above |
| the coordinator | The session that ran the review |
| coordinator update 1 | A note sent during the review with the owner's direction for v1: Oak's own type system and proofs are to replace Lean, Apalache, Stateright, TLA+ and Sail, and be fast |
| the digest | A survey, by another session, of what each of those replacements starts from |

## What is not here

- **The probe programs.** The reviewers wrote 9,573 Oak files, 105 MB with
  their outputs. They are kept outside the repository. Each finding carries
  its reproduction inline, and item A18 of the road map commits the probe
  sets as regression suites.
- **A security review of the toolchain.** It did not run. Hardening items in
  the road map come from the other reports.
- **Linux hosts.** Nothing ran on one, except static binaries in a container.

## Verification tables

Five verifiers re-ran the critical and high findings with `$OAK_TIP`, using
the reviewers' own programs, and checked each claim against the section of
the specification that governs it. Of 191 findings, 184 reproduce, 5 were
fixed in between, 1 was overstated and 1 was not run. Where a table and a
report disagree, the table is the later result.

| Table | Reports it re-runs |
| --- | --- |
| [verify-language](verify-language.md) | syntax-frontend, type-system, adt-patterns-records, borrowing-ownership, effects-discipline-memory, types-as-proofs |
| [verify-backends](verify-backends.md) | c-backend, optimizer, compiler-pipeline, native-arm64, wasm, targets-rv64-cross |
| [verify-redteam](verify-redteam.md) | redteam-memory-safety, redteam-arith-types |
| [verify-prover-tooling](verify-prover-tooling.md) | prove-engine, types-as-proofs, replace-tla-modelcheck, cli-dx, diagnostics, modules-packages, testing-infra |
| [verify-stdlib](verify-stdlib.md) | stdlib-core, stdlib-text, stdlib-hosted, stdlib-crypto, lib-networking, language-design-freeze |

## Index

### Language

| Report | Subject | Item prefix |
| --- | --- | --- |
| [syntax-frontend](syntax-frontend.md) | Lexing, layout, parsing, the formatter | `SF-` |
| [type-system](type-system.md) | Type system and inference | `TS-` |
| [adt-patterns-records](adt-patterns-records.md) | ADTs, pattern matching, records, representations, derive | `APR-` |
| [borrowing-ownership](borrowing-ownership.md) | Borrow checker, ownership, resources | `BO-` |
| [effects-discipline-memory](effects-discipline-memory.md) | Effects, discipline profiles, allocation, the memory model | `effects W` |
| [concurrency-systems-surfaces](concurrency-systems-surfaces.md) | Concurrency, atomics, SIMD, kernels, assembler units, FFI | `CS-` |
| [language-design-freeze](language-design-freeze.md) | The freeze decision register | `LDF-` |

### Compiler and targets

| Report | Subject | Item prefix |
| --- | --- | --- |
| [compiler-pipeline](compiler-pipeline.md) | Pipeline, robustness, build cache | `CP-` |
| [c-backend](c-backend.md) | The C backend and the C FFI | `CB-` |
| [optimizer](optimizer.md) | Optimizer and optimization levels | `optimizer W` |
| [native-arm64](native-arm64.md) | Native ARM64 backend, assembler, validator, Oak linker | `N-` |
| [wasm](wasm.md) | The direct WebAssembly emitter, WASI preview 1 through C, the playground | `WASM-` |
| [targets-rv64-cross](targets-rv64-cross.md) | Target matrix, cross-compilation, RV64, freestanding | `targets T` |
| [performance](performance.md) | Compiler and generated-code performance, gate G9 | `PERF-` |

### Red team

| Report | Subject | Item prefix |
| --- | --- | --- |
| [redteam-memory-safety](redteam-memory-safety.md) | Memory safety of safe code on every lane | `MS-W` |
| [redteam-arith-types](redteam-arith-types.md) | Arithmetic, representation, agreement between lanes | `AR-` |

### Proofs

| Report | Subject | Item prefix |
| --- | --- | --- |
| [prove-engine](prove-engine.md) | `oak prove`: soundness, trusted base, user contract | `PE-` |
| [types-as-proofs](types-as-proofs.md) | The bridge between the language and the prover | `TP-` |
| [prover-performance](prover-performance.md) | How fast native verification is, and what would make it fast | `PP-` |
| [replace-lean](replace-lean.md) | Replacing Lean with native proofs | `RL-` |
| [replace-tla-modelcheck](replace-tla-modelcheck.md) | Replacing TLC, Apalache and Stateright with native protocol checking | `MC-` |
| [replace-sail-isa](replace-sail-isa.md) | Replacing Sail and the herd material with native instruction-set and memory models | `ISA-` |
| [formal-estate](formal-estate.md) | The existing Lean, Sail and model-checker estate and its CI health | `FE-` |
| [selfhost-strategy](selfhost-strategy.md) | Self-hosting: where it stands and what v1 should require | `SH-` |

### Library

| Report | Subject | Item prefix |
| --- | --- | --- |
| [stdlib-core](stdlib-core.md) | Core library and the v1 package cut | `SC-` |
| [stdlib-text](stdlib-text.md) | Strings, Unicode, text and data formats | `TXT-` |
| [stdlib-hosted](stdlib-hosted.md) | Hosted runtime and simulation, gate G6 | `hosted H`, `hosted X` |
| [stdlib-crypto](stdlib-crypto.md) | Cryptography, hashing, randomness | `crypto C` |
| [lib-networking](lib-networking.md) | gRPC, HTTP/1.1 to 3, TLS, TCP, UDP, QUIC | `NET-` |

### Tooling

| Report | Subject | Item prefix |
| --- | --- | --- |
| [cli-dx](cli-dx.md) | The `oak` command line and the first hour | `CLI-` |
| [diagnostics](diagnostics.md) | Compiler diagnostics | `DG-` |
| [lsp-editors](lsp-editors.md) | Language server and editor support | `LE-` |
| [modules-packages](modules-packages.md) | Modules, packages, dependencies, SemVer tooling | `MP-` |
| [testing-infra](testing-infra.md) | `oak test` and the compiler's own tests | `TI-` |

### Use and project

| Report | Subject | Item prefix |
| --- | --- | --- |
| [dogfood-hosted-apps](dogfood-hosted-apps.md) | Four small hosted programs written as a newcomer | `DH-` |
| [dogfood-systems](dogfood-systems.md) | Oak used as an embedded and systems programmer would | `DS-` |
| [examples-corpus-health](examples-corpus-health.md) | Every example and corpus program on every lane | `ECH-` |
| [docs-consistency](docs-consistency.md) | Documentation accuracy and the 1.0 documentation set | `DOC-` |
| [ci-release](ci-release.md) | Continuous integration and release engineering | `CIR-` |
| [repo-hygiene-governance](repo-hygiene-governance.md) | Repository hygiene, third-party material, project process | `RH-` |
