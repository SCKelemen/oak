# Continuous integration and release engineering: v1.0.0 readiness

Reviewer `ci-release`. Snapshot `6152059b`; workflows, scripts and `RELEASING.md` were read at `specification` @ `af804353` because the release pipeline was rewritten after the snapshot. Live CI state was read between 2026-11-28 23:50 and **2026-11-29 00:33 UTC**. All times are UTC.

**Bottom line.** None of the production plan's gates G1 to G4 is met by CI evidence today. No commit has ever passed every lane, the `ARM64 hosts` workflow has never succeeded (83 runs), no nightly run has ever executed, the release workflow has never completed, and the newest commits on `specification` have no CI verdict at all. The main cause is capacity: one push or pull-request update creates 68 to 75 jobs, and the account runs at most 40 jobs at once (5 on macOS). The workflow configuration is in better shape than the results (no privileged triggers, no secrets, no script-injection sinks, a least-privilege draft-only publish job), but nothing is pinned by commit, the default token is read-write, and the branch has no protection. For the maintainer's direction, the most important finding is that no job measures prover performance and that prover effort is not deterministic today: the same `oak prove` command prints different node counts on every run.

## 1. Scope covered

**Read**

- All 29 workflow files and the 7 files in `.github/scripts` at head, and the snapshot versions of the three workflows that changed since (`release.yml`, `wasm.yml`, `oak-libraries.yml`).
- `docs/RELEASING.md` (snapshot and head), `docs/notes/production-arm64-wasm-2026-11.md`, the existing roadmap (PR #832), the reports named in my assignment.
- `tools/hosttests/main.go` (header and lists), the `tools/lanes` change in `e86cca88`, `compiler/sdk_archive.go`, `lib/net/Makefile`, both `go.mod` files, the `clix` version extension, `prove/prove.go` (worker pool, result reporting), `prove/bench_test.go`.

**Ran (GitHub, read-only)**

- Repository settings, branch protection, rulesets, Actions permissions, secrets and environments (names only), caches, tags, releases, branches.
- Every workflow run created on 2026-11-28 between 09:23 and 23:51 (2,286 runs, all events). The repository had no runs between 2026-10-27 and 2026-11-28, so one day is all the recent history there is.
- Job-level timings for the 1,157 runs created after 15:47, when the current concurrency policy landed (#819): 2,641 jobs. Runner assignment for the 968 cancelled jobs among them.
- Logs of seven jobs (both ARM64 host jobs of run 46186466711, both release rehearsal jobs, two native-solver shards, one `CI` aggregate job for its runner image).

**Ran (local, in my scratch directory)**

- `go install github.com/SCKelemen/oak@v0.1.0` against a local file proxy holding a module zip of `af804353`, with private `GOMODCACHE` and `GOBIN`.
- Two cross-builds of `oak` from different directories, and a double pack of the release tarball, to test reproducibility.
- `oak prove` repeated on `spec/oak/patterns.oak` and `examples/verification_quantum.oak`; `go test ./prove -bench '^BenchmarkTheorems'`.
- `oak mod api` and `oak mod diff` on a copy of `examples/modules`.

**Not done**

- No workflow was run, rerun or cancelled. `actionlint` and `zizmor` are not installed, so the configuration review is by reading plus two small scripts.
- I queried no service other than GitHub, so the public Go module proxy's view of this module is unchecked.
- Gatekeeper behavior on a downloaded archive, and the minimum macOS and glibc versions of the archives, were not tested.
- `required_backend_tests.py` (49 KB) and `formal-sail.yml` (30 KB) were read only for pins, timeouts and triggers.
- Pull-request-side failures were counted but not opened.

## 2. What is solid

Each item below was checked.

- **Triggers and secrets.** No workflow uses `pull_request_target`, `workflow_run` or `issue_comment`. The repository has 0 secrets, 0 variables and 0 environments; the only token use is `github.token` in the publish job, passed through `env`.
- **Expressions in scripts.** Of 273 `run:` steps, 2 interpolate an expression, and both are `${{ matrix.shard }}`, a static value from the workflow file. Event data reaches steps only through `with:` and `env:`.
- **Publish job.** `release.yml` grants `contents: write` to one job, which only downloads the artifact and calls `gh release`. It creates a draft with `--verify-tag`, and before replacing assets it checks that the existing release is still a draft (head, line 117).
- **Release build checks** (`build-release.sh`): the tag must match `vX.Y.Z[-pre]`, the build must not be `+dirty`, the embedded module version must equal the tag, the embedded revision must equal the commit, and `oak --version` must print the version. Qualification unpacks the archive in a temporary directory and exercises the C, native and Oak-linked builds, both Wasm targets, the networking client and `oak prove`.
- **Version stamping.** `oak version` comes from Go build information through `clix`'s version extension. A release build reports the tag; a `go install` build reports the module version (confirmed, F7).
- **Reproducible compiler binary.** Two builds of `af804353` from different directories with `CGO_ENABLED=0 -trimpath` are byte-identical for both targets (F8).
- **Pinned oracles.** Lean 4.33.1 (three steps), Sail 0.20.2, sail-riscv 0.14, Tamarin 1.12.0 and Maude 3.5.1 are downloaded by version and checked against a SHA-256. herdtools7, sail-arm, sail-riscv, Sail-from-git, simdjson and the JSON benchmark baseline are fetched by full commit hash.
- **No masked failures.** No `continue-on-error`, no `|| true`, no `restore-keys`. Aggregate jobs use `if: always()` and then require `success`, so a cancelled or skipped matrix fails them.
- **Shard completeness.** `compiler_shards.py` and `package_shards.py` check that every test belongs to exactly one shard before running.
- **linux/arm64 at job level.** Since 15:47 the linux/arm64 host job succeeded 13 times in 20 to 27 minutes. On `3b205d17` it ran 204 host-gated tests (198 passed, 6 skipped for a gate that host lacks, 0 known failures) and the 17-file solver agreement corpus with nine native functions.
- **API snapshot mechanism.** `oak mod api` is deterministic on a module (two runs identical) and `oak mod diff` classifies the change (`required change: patch; required version: 0.0.1`). The mechanism a compatibility gate needs exists.

## 3. Findings

### Gate status by evidence (assignment question 1)

| Gate | Met? | Evidence |
| --- | --- | --- |
| G1 Target CI | No | `ARM64 hosts`: 0 successes in 83 runs. Newest commits have no completed run. No nightly has run. The WASI lane's stricter mode (`--require-execution`, `e86cca88`) has no completed run. Subtest skips do not fail the lane (`testing-infra.md`). |
| G2 Agreement | No | CI runs 2 lanes (`c`, `wasip1`) on x86-64 under Node (`wasm.yml:114`). The `native`, `oak-link` and `wasm` lanes do not run in CI; #830 is open with 30 checks pending. |
| G3 Known failures | No | `excluded` has one entry (the unrestricted native solver), and that workflow has never finished. `knownFailures` is empty although a darwin test fails (F3). Issue #541 still lists two tests as red while linux/arm64 reports 0 failures. |
| G4 Releases | No | 0 tags, 0 releases. The release workflow has run twice: one failure, one still queued (F5). |

### F1. No commit has passed every lane, and the newest commits have no verdict

**Severity: high. CONFIRMED.**

- 71 commits were pushed to `specification` on 2026-11-28. The `CI` workflow concluded `success` for 20, was cancelled for 49, and was still open for 2.
- 20 commits received no success or failure from any workflow (every run cancelled). A further 9 had no verdict yet and runs still open.
- 9 commits had every workflow green. All nine predate `arm64-hosts.yml` (#812, 14:23); the last is `dc661fff` at 12:50.
- The newest commit with a `CI` success is `3b205d17` (pushed 20:27). The review snapshot `6152059b` has 3 successes and 11 cancelled runs, with `CI` and `ARM64 hosts` both cancelled.
- 25 commits landed on `specification` between the snapshot and `639a30f1` (1 h 47 min). None has a `CI` success: of the 24 `CI` push runs created since 22:27, 22 were cancelled and 2 were still waiting at 00:33.

```
$ gh api -X GET repos/SCKelemen/oak/actions/workflows/arm64-hosts.yml/runs -f per_page=100 \
    --jq '[.total_count, (.workflow_runs | group_by(.conclusion // .status)
           | map("\(.[0].conclusion // .[0].status)=\(length)") | join(" "))] | @tsv'
83	cancelled=63 failure=10 in_progress=1 pending=2 queued=7
```

Why it matters: `RELEASING.md` requires "CI on the release commit is green, including ARM64 hosts". No commit qualifies, so `v0.1.0` cannot be tagged under the project's own rule, and a regression can sit on the default branch for hours before any lane reports it.

### F2. One event needs 68 to 75 jobs; the account runs 40 at once (5 on macOS)

**Severity: high. CONFIRMED** (the ceiling is observed; that it is the plan's limit is an inference, because the token cannot read the account's plan).

- A push triggers up to 22 workflows and 68 jobs; a pull-request update up to 25 workflows and 75 jobs. Five to seven of those are macOS jobs.
- Counting only jobs that finished or were running, concurrency peaked at exactly 40 (44 minutes at 40, 216 minutes at 36 or more) and macOS concurrency at exactly 5 (198 minutes at 5).
- Queue time, for the 2,186 jobs that got a runner after 15:47:

| Runner | Jobs | Waited 30 min or more | Waited 60 min or more | Longest wait |
| --- | --- | --- | --- | --- |
| Linux x86-64 | 1,897 | 31% | 10% | 196 min |
| Linux arm64 | 142 | 19% | 4% | 192 min |
| macOS arm64 | 147 | 36% | 18% | 181 min |

- At 00:15, 264 jobs were queued with no runner: 139 Linux x86-64, 65 macOS (one for 423 minutes), 60 Linux arm64.
- 939 of 968 cancelled jobs never got a runner. Cancellation wastes little compute (454 runner-minutes); the cost is that the commit gets no verdict.
- For the 9 `CI` runs that succeeded after 15:47, the longest job took 31 to 42 minutes and the whole run took 112 to 241 minutes. Waiting for runners was 65% to 85% of the time to a verdict. Over the whole day the median successful `CI` run on a push took 343 minutes.

Why it matters: the delivery rate (about one push every 12 minutes) is roughly 3.5 times what CI can judge. Appendix A has the per-workflow numbers.

### F3. The darwin/arm64 lane is red for a test failure and for proof time

**Severity: high. CONFIRMED** (job 141109744178, run 46186466711, commit `3b205d17`).

```
== ./asm: 2 tests, timeout 2h0m0s
FAIL TestWriteExecutableDarwinRuns (2.0s)
        macho_executable_test.go:523: a tampered image ended with exit status 1, want death by signal
== ./compiler: 197 tests, timeout 2h0m0s
NO RESULT TestE2EExampleSMEPackage: selected but never reported      (95 such lines)
    FAIL	github.com/SCKelemen/oak/compiler	7203.847s
./compiler: 102 passed, 0 known failures, 0 skipped for a gate this host lacks, 0 subtests skipped, 2h0m16s
```

The same tests on the same commit took 16 min 59 s on `ubuntu-24.04-arm`. Per test:

| Test | linux/arm64 | darwin/arm64 | Ratio |
| --- | --- | --- | --- |
| `TestE2ENativeStage2ReplicaProvenUnderEscalatedBudget` | 59.5 s | 3,309.5 s | 56x |
| `TestE2ENativeLiteralsVerdicts` | 202.3 s | 1,538.6 s | 7.6x |
| `TestE2ENativeMapPageProvenByCases` | 135.7 s | 858.5 s | 6.3x |
| `TestE2ENativeDispatchingFunctionStaysWithTheCBackend` | 142.0 s | 425.5 s | 3.0x |
| `TestE2ENativeBlake3PackageAgreesWithReference` | 108.3 s | 145.9 s | 1.3x |

- The test with the escalated node budget slows down most, which points at memory rather than processor speed (the standard macOS runner has far less memory than the Linux one). I did not measure memory on the runner, so the cause is SUSPECTED.
- Since `40d9417e` the darwin job is four shards. Three shard jobs have passed on pull requests (12, 14 and 21 minutes). No sharded run has completed on `specification`, so whether `TestWriteExecutableDarwinRuns` still fails at head is unknown.
- 63% of the macOS minutes spent after 15:47 (847 of 1,351) went to jobs that failed.

Why it matters: darwin/arm64 is a tier-1 target with no passing run, and verifier time on small hosts is what keeps it red.

### F4. No nightly run has ever executed

**Severity: medium. CONFIRMED.**

- `gh api -X GET repos/SCKelemen/oak/actions/runs -f event=schedule -f per_page=1 --jq .total_count` returns `0`.
- The 22 `schedule:` triggers were added on 2026-11-28 at 15:47 (#819) and 16:36 (`fa2b3438`). The first firing is due between 03:00 and 04:17 on 2026-11-29.
- A nightly starts about 135 jobs, 41 of them on macOS: the full native solver alone is 2 hosts x (1 + 32 + 1) jobs, with macOS shards allowed 340 minutes each and two at a time. At a macOS ceiling of 5 this can occupy the macOS queue for most of a day and collide with daytime pushes.
- GitHub disables scheduled workflows in a public repository after 60 days without activity. This repository has had gaps of 32 days (2026-10-27 to 2026-11-28) and of several months.
- Nothing reports a failed nightly: no issue is filed and no status is published.

### The release pipeline at a glance (assignment question 3)

| Aspect | State at head (`af804353`) |
| --- | --- |
| What it builds | `oak` for darwin/arm64 and linux/arm64 only, each on its own runner (`macos-15`, `ubuntu-24.04-arm`), plus that host's networking archive `oak-libs/<os>/arm64/liboaknet.a` |
| Build flags | Compiler: `CGO_ENABLED=0 -trimpath -buildvcs=true`. Networking archive: cgo, `-buildmode=c-archive` |
| Version stamping | From the tag through Go build information; the script fails unless the binary reports exactly the tag and the commit |
| Checksums | `SHA256SUMS`, unsigned |
| Signatures, provenance, bill of materials | None (F8) |
| macOS signing and notarization | None beyond the linker's ad-hoc signature (F8) |
| Reproducibility | Binary yes, tarball no, networking archive no (F8) |
| Installation channels | Unpack the archive, or `go install` (F7). No Homebrew tap, no install script. The README documents building from source |
| Supported hosts | Two; the fully tested host is not among them (F13) |
| Publication | Draft only; a person publishes. The tag itself is public first (F6) |
| Evidence that it works | None: no run has completed successfully (F5) |

### F5. The release workflow and the full native solver have never completed

**Severity: high. CONFIRMED.**

- `release.yml` has two runs, both rehearsals. Run 46200031062 (`928f58cd`) failed on both hosts in 0.8 and 1.9 minutes:

```
go: downloading github.com/SCKelemen/unicode v1.1.1
dirty compiler build
##[error]Process completed with exit code 1.
```

  `mlugg/setup-zig` puts its cache in `<workspace>/.zig-cache`, an untracked directory, so Go stamped the build `+dirty`. `9b5b5502` ignores that directory. Its rehearsal (run 46201614182) had been queued for 57 minutes at 00:23 and had not started.
- `Full native solver` has been dispatched three times (16:37, 22:23, 22:43) and none has finished. In the oldest (run 46166125655), four linux/arm64 verification shards failed. The one log I opened ends with `The runner has received a shutdown signal` after 16 minutes; another shard ran 151 minutes before failing.

Why it matters: gate G4 has no passing evidence, and the one exclusion in G3's list is guarded by a workflow that loses its runners.

### F6. Pushing the tag publishes the version before it is qualified

**Severity: high. CONFIRMED by reading** (`release.yml` trigger, `RELEASING.md` "Cutting a release"); the proxy behavior is general Go module behavior and was not exercised.

- The documented procedure is `git push origin v0.1.0`, after which the workflow builds and qualifies. The repository is public and `RELEASING.md` documents `go install github.com/SCKelemen/oak@vX.Y.Z`, so the tag is installable the moment it is pushed, whatever the workflow later concludes. The draft-only policy covers only the GitHub release assets.
- Once any client resolves the version through the default Go proxy, the proxy keeps it and the checksum database records it. Deleting the tag does not withdraw it, and moving the tag gives users checksum mismatches.
- There is no tag protection (no rulesets). Every session that can push to the repository can create, move or delete a `v*` tag.
- A rehearsal mode exists at head (`workflow_dispatch` without a tag), which is the right tool, but nothing requires a green rehearsal of the same commit before the tag.

### F7. `go install` works but produces a different toolchain than the archive

**Severity: medium (high if `stdlib/net` is in the v1 cut). CONFIRMED at head `af804353`.**

```
# module zip of af804353 served as v0.1.0 from a local file proxy; Go 1.27.1; private GOMODCACHE/GOBIN
$ GOPROXY="file://$P/proxy,file://$HOME/go/pkg/mod/cache/download" GOSUMDB=off GOFLAGS=-mod=mod \
  GOMODCACHE="$P/gomodcache" GOBIN="$P/gobin" GOTOOLCHAIN=local go install github.com/SCKelemen/oak@v0.1.0
$ $P/gobin/oak --version
oak version v0.1.0
$ go version -m $P/gobin/oak | grep -E 'mod|CGO'
	mod	github.com/SCKelemen/oak	v0.1.0	h1:w9P3UBtfkCfqZsFyQliIw0GaRaqepYNn1z5vbob6ZJw=
	build	CGO_ENABLED=1
$ for m in "" --native "--link oak"; do oak build $m -o ring stdlib_ring.oak; ./ring; echo $?; done
42  42  42
$ oak build -o oakcurl-bin oakcurl          # cmd/oakcurl, copied out of the tree
oak build: missing Oak networking archive for darwin/arm64 at <GOBIN>/oak-libs/darwin/arm64/liboaknet.a
(build it with make -C lib/net native OAK=/path/to/oak)
```

- The module path, the root `main` package, the embedded standard library and the 4,524-file module zip are all fine: no `replace` directive, no `export-ignore`, no file name the module zip format rejects.
- The installed compiler cannot link the standard library's networking packages, and the diagnostic tells the user to run `make` in a source checkout.
- The installed binary is built with cgo enabled and carries no commit; the archive binary is built with cgo disabled.
- With Go 1.26 and `GOTOOLCHAIN=local` the install fails with `requires go >= 1.27.0`; the default toolchain setting downloads Go 1.27.1.
- No CI job exercises this channel.
- The release archive carries only the host's networking archive (`make -C lib/net native` uses `go env GOOS/GOARCH`), so a networking program cannot be cross-compiled from a release install either.

### F8. Release artifacts carry no signature, provenance, inventory or notices, and the tarballs are not reproducible

**Severity: high. CONFIRMED by reading `release.yml` and `build-release.sh`**, and by the test below.

```
$ shasum -a 256 oak-*          # two builds of af804353, different directories, CGO_ENABLED=0 -trimpath -buildvcs=false
2d5dd4a3...e5e9b9b  oak-a-darwin-arm64      2d5dd4a3...e5e9b9b  oak-b-darwin-arm64
115667a3...fb625102 oak-a-linux-arm64       115667a3...fb625102 oak-b-linux-arm64
$ shasum -a 256 t1.tar.gz t2.tar.gz   # same binary packed twice with tar -czf, mtime touched between
20e65ae2...187a574  t1.tar.gz               4f2f73b4...880a0512 t2.tar.gz
```

- **Integrity.** `SHA256SUMS` is produced by the job that built the archive and is not signed. It detects corruption, not substitution. There is no provenance attestation and no signature.
- **Inventory.** No software bill of materials is published.
- **macOS.** No Developer ID signature and no notarization step exists. The Go linker's ad-hoc signature is all the binary has. A user who downloads the archive in a browser and unpacks it in Finder should expect Gatekeeper to refuse the binary (SUSPECTED: standard macOS behavior, not tested here).
- **Notices.** The archive ships `oak` (the Go runtime plus five modules, three of them third-party: `go.yaml.in/yaml/v3`, `golang.org/x/sys`, `golang.org/x/term`) and, at head, `liboaknet.a` (quic-go, gRPC, protobuf, `golang.org/x/net` and others) with only `README.md` and `UNICODE-LICENSE.txt`. Those dependencies' licenses require their notices to accompany binaries. This is about third-party terms, not a project license. I did not read each dependency's license file.
- **Reproducibility.** The compiler binary reproduces; the tarball does not, because `tar -czf` records modification times. The networking archive is built with cgo by the runner's C compiler and will not reproduce.
- **Portability (SUSPECTED).** `liboaknet.a` is compiled on `ubuntu-24.04-arm` and `macos-15`. Whether it links on older distributions or macOS releases is untested; a link test in an older container would confirm it.
- **Documentation.** `RELEASING.md` (head, lines 30 to 31) still lists a repository license as a precondition, which the maintainer has decided against.

### F9. Workflow configuration hygiene (assignment question 2)

**Severity: medium overall; high for the items that touch `release.yml`. CONFIRMED.** Appendix B lists every download.

| Check | State | Change |
| --- | --- | --- |
| Actions pinned to a commit | 0 of 136 `uses:` references. 131 are `actions/*@vN`; 5 are `mlugg/setup-zig@v2`, including the job that builds release binaries. Repository setting `sha_pinning_required: false`, `allowed_actions: all`. | Pin every reference to a 40-character commit with the tag in a comment; turn on the repository's pinning requirement; let Dependabot propose updates. |
| Default token | `default_workflow_permissions: write`, `can_approve_pull_request_reviews: true`. | Set the default to read and turn off review approval. |
| `permissions:` blocks | 16 workflows declare `contents: read`. 13 declare nothing and inherit the read-write default: `api-snapshot`, `ci`, `crypto`, `generalization`, `golden`, `invariant-synthesis`, `json-benchmark`, `no-neon`, `oak-libraries`, `resource-boundaries`, `stdlib-benchmark`, `stdlib`, `testing`. | Add `permissions: contents: read` to each. |
| Checkout credentials | 48 of 50 checkouts leave the token in the working copy. | Add `persist-credentials: false`. |
| Triggers | `push`, `pull_request`, `schedule`, `workflow_dispatch`, `workflow_call` only. Fork pull requests need approval for first-time contributors. | Keep. Consider requiring approval for all outside contributors. |
| Unpinned download | `ci.yml:62` fetches `tla2tools.jar` from `releases/latest` with no checksum, in all 13 test shards. The repository already vendors TLC 1.8.0 with a recorded SHA-256 (`experiments/verification-poc/tools.lock.json`), whose note says upstream rebuilds that asset in place. | Use the vendored jar and check its digest. |
| Unchecked downloads | elan 4.2.2 in 12 steps across 6 workflows; Wasmtime v51.0.0 piped into `tar` (`wasm.yml:102`); `pip install wasmtime==51.0.0` (`checkpoint.yml:40`); opam packages from the live repository. | One composite action for Lean with a checksum; add checksums for Wasmtime; `--require-hashes` for pip. |
| Runner images | `ubuntu-latest` in 21 job definitions (13 workflows, including the 13 test shards and the release's `archives` and `publish` jobs) now resolves to Ubuntu 26.04; other jobs name `ubuntu-24.04`. | Name the image everywhere. The host C compiler is part of what the C backend tests. |
| Release build isolation | At head the build and the qualification share a job, so Node and the third-party Zig action are set up before the compiler is built. `setup-go`'s cache is on, so the release build restores a build cache saved by other runs. | Build in a job with checkout and Go only, with `cache: false`; qualify in a second job. |
| Publish approval | No environment, so no required reviewer. | Add a `release` environment with a required reviewer for the publish job. |
| Caches | Five `actions/cache` uses, all keyed by a pinned commit or a lock file hash; none uses `restore-keys`. A hit is trusted without re-checking. | Acceptable outside the release build. |
| Stale triggers | `main` (no such branch), `master` (last commit 2026-03-08), about 30 `codex/*` branches, `consolidation`, `docs/spec-consolidation`. | Remove. |
| Repository scanning | Secret scanning, push protection and Dependabot security updates are disabled. | Enable all three. |
| Timeouts | 18 job definitions have no `timeout-minutes` and inherit 360 minutes; their `go test` commands have their own limits. | Add job timeouts. |

### F10. No branch or tag protection; most commits bypass review and required checks

**Severity: high. CONFIRMED.**

- `gh api repos/SCKelemen/oak/branches/specification/protection` returns 404; `gh api repos/SCKelemen/oak/rulesets` returns `[]`.
- Of 85 first-parent commits on 2026-11-28, 60 (71%) were pushed directly and 25 were squash-merged pull requests. All runs are attributed to one account, so sessions are indistinguishable in the history.
- `ci.yml` keeps four aggregate jobs whose comments say they "preserve the old check name for branch protection". There is no branch protection to preserve them for.
- 434 branches exist; `delete_branch_on_merge` is off. `master` has diverged (1 commit not in `specification`, 2,728 behind).

Why it matters: a compatibility promise needs a branch where every commit has passed the gates. Today that property is neither enforced nor true.

### F11. Duplicate and unfiltered work

**Severity: medium. CONFIRMED.**

- `stdlib.yml`'s `race-tests` job runs `package_shards.py` for the same five shards as `ci.yml`'s `test` job, with fewer oracles installed. That is 75 runner-minutes per event that add no coverage (13.8 + 11.0 + 7.0 + 16.7 + 26.3 on `0cdefebc`).
- 8 of 29 workflows have path filters. 12 of the day's 85 commits touched only documentation, benchmarks or examples and still started every unfiltered workflow.
- `formal-sail.yml` filters by path on push but not on pull requests: 66 runner-minutes per pull-request update.
- The `Lean 4` job runs `lake build` from scratch every time (42 minutes; no cache of `.lake`). 6 of 85 commits touched `spec/`.
- The Actions cache holds 10.58 GB against a 10 GB allowance. `setup-zig` saves a cache per run (55 entries, about 3.8 GB) and `setup-go` saves one per pull-request ref on arm64 (7 entries, 1.7 GB). If eviction removes the 2.66 GB Sail cache, the RV64 bridge job rebuilds Sail and the export, which its own comment puts at about 115 minutes.
- `verification-poc.yml` creates a skipped run on every push (71 on the day).

### F12. Nothing measures prover performance, and prover effort is not deterministic

**Severity: high. CONFIRMED at the snapshot and at head.** The cause is not isolated; a verdict flipping at a budget boundary is SUSPECTED.

No workflow or CI script runs `go test -bench`. The repository has prover benchmarks that report deterministic-looking metrics (`prove/bench_test.go`: `decided`, `largest-bdd-nodes`; `asm/bench_test.go`: `nodes`), but they are run by hand. The JSON and standard-library benchmark jobs upload measurements without a threshold. The only performance assertion in CI is Checkpoint's ratio of two wall-clock medians (`qualify-reactor.mjs:80`).

The same command on the same file gives different output every time:

```
$ cd $WORK/benchrun/spec/oak          # a copy of spec/oak/patterns.oak
$ for i in 1 2 3 4 5 6; do $OAK prove patterns.oak > s-$i.txt; done; md5 -q s-*.txt | sort -u | wc -l
6                                       # six runs, six different outputs; exit status 0 each time
$ cat s-*.txt | sort | uniq -c | awk '$1 != 6' | head -4
   1 decided   adding_arms_preserves_exhaustiveness: at the bit level (100 BDD nodes; lowered and decided in Oak); the Go lowering and decider agree (4120 nodes)
   4 decided   adding_arms_preserves_exhaustiveness: at the bit level (4120 BDD nodes, parameters in blocks; lowered and decided in Oak); the Go lowering and decider agree (4120 nodes)
   3 decided   counterexample_refutes_exhaustive: at the bit level (236 BDD nodes, control bits first; ...
   1 decided   counterexample_refutes_exhaustive: at the bit level (5831 BDD nodes, parameters in blocks; ...
```

- With `$OAK_HEAD prove --solver go patterns.oak`, 8 runs gave 8 different outputs.
- `BenchmarkTheoremsPatterns` reported `largest-bdd-nodes` of 1851, 1919, 2606, 4120 and 60578 across 43 runs. `decided` was 15 every time.
- With `GOMAXPROCS=1`, 12 runs still gave 4120 (9 times), 1851, 2606 and 60578, so the worker pool in `prove/prove.go:142` is not the only source.
- `--cnf` output is byte-identical across runs, so the obligations are stable and the variation arises when a variable order is chosen (`asm/blast.go`, `prove/prove.go:771`).
- The other three benchmark files (`lattice`, `effects`, `protocols`) reported identical node counts in three runs each.

Why it matters:

- A deterministic performance gate cannot pin a number that moves 41-fold between runs (100 to 4,120 nodes for one theorem).
- The verifier's budgets are fixed node counts (`asm/blast.go:100`, 2,000,000). If effort varies this much, a theorem near a budget could be decided on one run and open on the next. I did not observe a flip.
- `oak prove` output cannot be compared against a golden file.

Related measurement: the first `oak prove` after installation compiles the Oak-written solver. On `examples/verification_quantum.oak` the cold run retired 227 billion instructions and the warm run 3.5 billion (64.9 s and 0.70 s on a loaded machine). The release archive does not ship a prebuilt solver.

### F13. The fully tested host is not shipped, and the shipped hosts run 5% of the tests

**Severity: medium. CONFIRMED** (builds on `testing-infra.md`'s counts).

- The 13 test shards, the standard-library jobs and most proof jobs run on x86-64 Linux. `release.yml` builds archives only for darwin/arm64 and linux/arm64, where `arm64-hosts.yml` runs 204 host-gated tests.
- A user on x86-64 Linux, the most exercised host, has no binary; a user of either shipped host has a compiler whose full test suite never ran on that architecture.
- `ubuntu-24.04-arm` runs the gated `./compiler` tests in 17 minutes, so the full matrix can move to arm64 Linux runners.

### F14. No compatibility gate, no release notes, no advisory process (gate G5)

**Severity: medium now, high before a release candidate. CONFIRMED.**

- `api-snapshot.yml` runs `TestAPISnapshot*`, which tests the snapshot mechanism. No snapshot of the standard library or the command line is committed, and no job compares the current surface with a baseline. A breaking change to a frozen surface passes CI.
- Release notes are `gh release create --generate-notes`, which lists merged pull requests. With 71% of commits pushed directly, most changes would be missing. No changelog or release-notes file exists.
- No `SECURITY.md`; private vulnerability reporting is disabled; no advisory has ever been published; no `CODEOWNERS`.
- No written deprecation policy or support window. `RELEASING.md` "Versions" covers pre-1.0 minor and patch releases only.

## 4. Freeze risks

| Surface | Why it is hard to change later | Decision needed | Recommendation |
| --- | --- | --- | --- |
| Go module `github.com/SCKelemen/oak` with 47 importable packages outside `internal/` (`asm`, `compiler`, `typechecker`, `prove`, ...) | Tagging `v1.0.0` promises Go import compatibility for every exported identifier in them; `v2` would force a `/v2` module path. | Are the Go packages an API? | Move them under `internal/` before the release candidate. It is mechanical and legal at 0.x. |
| Tags | Go proxies make a fetched tag permanent (F6). | Tagging order and who may tag. | Rehearse the exact commit, tag `-rc.N` first, never move a tag, protect `v*` with a ruleset. |
| Archive name and layout: `oak-<version>-<os>-<arch>.tar.gz` holding `oak`, `oak-libs/<os>/<arch>/liboaknet.a`, `README.md` | Install scripts, package formulas and CI setups will hard-code it. `oak-libs` beside the executable means `/usr/local/bin/oak-libs/...` for a user who copies the binary. | Layout of an installation. | Adopt `bin/oak` and `lib/oak/<os>_<arch>/` with lookup relative to the executable, before the first archive that carries the SDK. |
| Default branch name `specification` | It is in the README's clone command, every workflow trigger and `RELEASING.md`. Renaming after 1.0 breaks scripts and links. | Keep or rename. | Rename to `main` before the first release candidate; delete `master`. |
| Supported host set | The promise names targets. Hosts are implied by which archives exist. | Which hosts ship. | State hosts explicitly. Add linux/amd64 as a second-tier host or move the full test matrix to arm64 (F13). |
| Install channels | `go install` already behaves differently from the archive (F7). | Is `go install` supported? | Call it a development install until the networking archive is embedded or fetched; test it in release qualification either way. |
| `oak --version` text | Scripts parse `oak version vX.Y.Z` and the `key = value` lines. | Owned by `cli-dx`. | Pin it with a golden test before 1.0. |

## 5. Gaps against a 1.0 user's expectations

| Gap | Can it be added compatibly after 1.0? |
| --- | --- |
| Signed and notarized macOS binary | Yes, but a blocked first run is a poor first impression. Do it for the release candidate. |
| Provenance attestation and a bill of materials | Yes. Cheap to add now. |
| Third-party notices in the archive | No: it is a condition of distributing the binaries. |
| Release notes with promotions, breaking changes and migrations (G5) | No: the policy has to be exercised on 0.x releases first. |
| Security policy and private reporting channel | Must exist at 1.0. |
| Deprecation policy and support window | Must be written at 1.0; migration tooling can follow. |
| Homebrew tap, install script, version manager | Yes. Depends on the archive layout being settled. |
| linux/amd64 and darwin/amd64 archives | Yes. |
| Nightly or snapshot builds for users | Yes. |
| Prebuilt solver in the archive (cold `oak prove`) | Yes. |
| Cross-target networking archives | Yes, if the layout already has a slot per target. |

### What a 0.x to 1.0 release train needs (assignment question 4)

| Need | Today | Proposal |
| --- | --- | --- |
| Versioning policy before 1.0 | `RELEASING.md` "Versions": a minor may change a surface with a migration note, a patch changes none | Add pre-release tags (`-rc.N`), the rule that tags never move, and how the `oak` directive in `oak.mod` relates to the toolchain version |
| Release notes with promotions and breaking changes (G5) | Generated from merged pull requests only | A checked-in `docs/releases/<tag>.md` with fixed sections, required by `release.yml`; a CI check that a change to a frozen surface adds an entry |
| Compatibility enforcement | None in CI | Committed API snapshots and `oak mod diff` as a required check (CIR-13) |
| Deprecation policy and migration tooling | Not written | A deprecated item gets a diagnostic code and survives every 1.x release; removal needs 2.0. Tooling can follow 1.0 |
| Support window | Not written | Newest minor, plus security fixes to the previous minor for 90 days |
| Security advisories | No policy, private reporting off | `SECURITY.md`, private reporting on, advisories published through GitHub |
| Branch model | `specification` is the default; `master` is stale; no release branches; workflows also trigger on branches that no longer matter | Default `main`; `release/1.x` cut at the release candidate; fixes land on `main` first and are cherry-picked; tags only from release branches after 1.0 |
| Required checks and protection | None | Rulesets on the default branch, release branches and `v*` tags; one required aggregate check |
| Merge policy with several sessions | 71% direct pushes; one pending run per workflow replaces the previous one | Pull requests only, through a merge queue; a fast lane on the pull request, the full matrix on the queue |

## 6. Debt and maintainability

- The same four-line concurrency expression is copied into 26 workflows and the elan installation into 12 steps. A checksum fix has to be made 12 times. A composite action for Lean and a reusable workflow for the common preamble would remove both.
- Two Zig versions are in use (0.15.1 in `ci.yml`, 0.15.2 elsewhere).
- Every action major in use (`checkout@v4`, `setup-go@v5`, `setup-node@v4`, `setup-zig@v2`) targets a retired Node runtime; each job log carries the deprecation warning.
- The four `ci.yml` aggregate jobs for non-existent branch protection (F10) and the stale trigger branches (F9) are dead configuration.
- Four macOS shards each rebuild the test binaries before running them.
- `tools/hosttests`' `knownFailures` list and issue #541 disagree with what the lanes report (see the gate table).
- A Mach-O executable from 2025-12-08 is committed at `cmd/generate_golden/generate_golden` (3.3 MB). It ships in the Go module zip.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| CIR-01 | Protect the default branch and `v*` tags with rulesets | F10, F6 | `gh api repos/SCKelemen/oak/rules/branches/<default>` lists pull-request, required-status-check, non-fast-forward and deletion rules with no bypass actor; a direct push and a `v*` tag push from a non-maintainer session are rejected | S | P0 | CIR-03 |
| CIR-02 | Pull-request fast lane plus full matrix in a merge queue | F1, F2 | A pull-request update starts at most 15 jobs and reports in 15 minutes; the full matrix runs on `merge_group`; over one week every commit on the default branch has a completed `CI` conclusion and the median queue-entry-to-verdict time is 60 minutes or less | M | P0 | |
| CIR-03 | One required aggregate check | F10 | A single job `required` depends on every gating job; the four legacy aggregate jobs are deleted | S | P0 | CIR-02 |
| CIR-04 | Remove duplicate and unfiltered work | F11 | `stdlib.yml` no longer runs `package_shards.py`; documentation-only changes start no test job; `formal-sail.yml` filters pull requests by path; `.lake` is cached; runner-minutes for a full run drop from about 656 to 560 or less | S | P0 | |
| CIR-05 | Make darwin/arm64 green | F3, G1 | `ARM64 hosts` succeeds on the newest default-branch commit and on three consecutive nightlies; no shard exceeds 30 minutes; `TestWriteExecutableDarwinRuns` passes or is listed with its reason | M | P0 | #827 |
| CIR-06 | Nightly that reports | F4 | Three consecutive `schedule` runs of every nightly workflow conclude; a failed nightly opens or updates one tracking issue; the native solver nightly no longer overlaps daytime (finishes within 6 hours or runs weekly) | S | P0 | CIR-05 |
| CIR-07 | Release pipeline passes end to end | F5, G4 | A rehearsal on the candidate commit succeeds on both hosts; a `v0.1.0-rc.1` tag yields a draft release with two archives and `SHA256SUMS` | S | P0 | CIR-02 |
| CIR-08 | Qualify before tagging | F6 | `RELEASING.md` requires a green rehearsal of the same commit; the workflow refuses a tag whose commit has no successful rehearsal; the document says tags are never moved | S | P0 | CIR-07 |
| CIR-09 | Harden the release path | F8, F9 | Every `uses:` in `release.yml` is a commit hash; build and qualify are separate jobs; the build restores no cache; the publish job needs an environment approval; `gh attestation verify <archive> --repo SCKelemen/oak` succeeds; the release carries a bill of materials and the archive a third-party notices file | M | P0 | CIR-07 |
| CIR-10 | Repository-wide configuration fixes | F9 | Default token is read-only; all 29 workflows declare `permissions`; all 136 references are commit-pinned; `tla2tools.jar` comes from the vendored copy; elan and Wasmtime are checksummed; no `ubuntu-latest`; secret scanning and Dependabot are on | S | P0 | |
| CIR-11 | Deterministic prover effort | F12 | 20 consecutive runs of `oak prove` on every file in `spec/oak` print identical output, with default and with `GOMAXPROCS=1`; a test asserts it | M | P0 | |
| CIR-12 | Prover performance gate (Appendix C) | F12, maintainer's direction | A required job fails when a theorem's status changes, when any per-theorem effort grows more than 10%, or when the corpus total grows more than 2% against a committed baseline; the baseline changes only in a reviewed diff | M | P0 | CIR-11 |
| CIR-13 | Compatibility gate and release notes | F14, G5 | A committed API snapshot per standard-library package; CI runs `oak mod diff` against it and fails on a change the version in development does not allow; `release.yml` uses `--notes-file docs/releases/<tag>.md` and fails without it | M | P0 | |
| CIR-14 | Decide the Go API surface | Freeze risk | `go list ./...` shows no importable package outside `internal/`, `cmd/` and the root, or `RELEASING.md` states the Go packages are not covered | S | P0 | |
| CIR-15 | Security and support policy | F14 | `SECURITY.md` exists; private vulnerability reporting is enabled; `RELEASING.md` states the deprecation policy and the support window | S | P0 | |
| CIR-16 | Branch model | Freeze risk | Default branch renamed; `master` deleted; workflows trigger on the default branch and `release/*`; `delete_branch_on_merge` on; merged branches pruned | S | P0 | CIR-01 |
| CIR-17 | Test what ships | F13 | The full Go test matrix runs on `ubuntu-24.04-arm`, or a linux/amd64 archive is built and qualified | M | P1 | CIR-02 |
| CIR-18 | macOS signing and notarization | F8 | `codesign -dv` shows a Developer ID authority; a quarantined copy of the archive's `oak` runs on `macos-15` without an override | M | P1 | maintainer decision |
| CIR-19 | Reproducible archives and a rebuild check | F8 | Tarballs are packed with fixed times and owners; a job rebuilds both binaries on a second runner type and compares hashes | S | P1 | CIR-07 |
| CIR-20 | Test and settle install channels | F7 | Release qualification runs `go install` of the tag and the ring example with that binary; the networking archive is embedded, fetched, or documented as archive-only | M | P1 | layout decision |
| CIR-21 | Cache hygiene | F11 | Cache usage stays under 8 GB for a week; `setup-zig` and `setup-go` no longer save per-run or per-ref caches | S | P1 | |
| CIR-22 | macOS capacity | F2, F3 | Either a larger macOS runner or a self-hosted Apple Silicon runner serves the merge queue and nightlies only; median macOS queue time under 10 minutes | M | P1 | maintainer decision |
| CIR-23 | Ship a prebuilt solver | F12 | First `oak prove` after unpacking the archive finishes within twice the warm time | M | P2 | CIR-07 |
| CIR-24 | Homebrew tap and install script | Gap | `brew install` and a checksum-verifying script install a working `oak` on both hosts | M | P2 | CIR-18, layout decision |

## 8. Open questions for the maintainer

1. **May sessions keep pushing directly to the default branch?** Recommended: no. Everything lands through a pull request and a merge queue; the ruleset has no bypass.
2. **Is the 40-job ceiling fixed?** Recommended: keep the plan, cut demand first (CIR-02, CIR-04), and add macOS capacity only for the merge queue and nightlies.
3. **Will the project obtain an Apple Developer ID for notarization?** Recommended: yes, before the release candidate.
4. **Which hosts ship in 1.0?** Recommended: darwin/arm64 and linux/arm64 as tier 1, linux/amd64 as tier 2 because it is already the most tested.
5. **Are the Go packages a supported API?** Recommended: no; move them under `internal/`.
6. **Is `go install` a supported way to install Oak?** Recommended: a development install only, until it can link everything the archive can.
7. **Does the cgo networking archive belong in the v1 toolchain archive?** It brings third-party notices, a per-target build and a non-reproducible artifact. Recommended: decide with the `lib-networking` findings; if it stays, fix the layout first.
8. **Rename `specification` to `main`, and when?** Recommended: before `v0.1.0`, since the first tag starts the period in which links matter.
9. **What is the support window?** Recommended: the newest 1.x minor, with security fixes to the previous minor for 90 days.
10. **Where do reports of security defects go?** Recommended: GitHub private vulnerability reporting, with a `SECURITY.md` that says what counts (miscompilation from safe code, verifier unsoundness, module fetch integrity).

## Appendix A. Per-workflow statistics

"Last 300" is the 300 newest runs on `specification` (created 21:32 to 23:45, read at 23:50): 199 cancelled, 42 succeeded, 1 failed, 17 skipped, 41 queued or pending. "Day" is every push run on 2026-11-28 (1,118 runs: 365 succeeded, 13 failed, 631 cancelled, 71 skipped, 38 open). "Wall" is run start to last update for a success, so it includes waiting. "Compute" is the sum of job durations in the newest green run, with the longest job in parentheses.

| Workflow | Last 300: ok / fail / cancelled / open | Day: ok / fail / cancelled (runs) | Median wall, min | Compute, runner-min |
| --- | --- | --- | --- | --- |
| CI | 0 / 0 / 15 / 2 | 20 / 0 / 49 (71) | 343 | 311 (42) |
| Standard library | 0 / 0 / 15 / 2 | 20 / 2 / 47 (71) | 219 | 95 (26) |
| Formal Verification | 0 / 0 / 15 / 2 | 16 / 6 / 47 (71) | 142 | 81 (42) |
| Formal Verification (Sail) | 1 / 0 / 0 / 2 | 10 / 0 / 5 (17) | 99 | 66 (36) |
| Kernel-checked complete-image bundle | 2 / 0 / 13 / 2 | 26 / 0 / 43 (71) | 71 | 31 (20) |
| Kernel-checked bitwise bundle | 4 / 0 / 12 / 2 | 27 / 0 / 42 (71) | 48 | 12 (12) |
| Core Wasm and browser compiler | 2 / 0 / 13 / 2 | 25 / 1 / 43 (71) | 51 | 10 (5) |
| Temporal library proofs | none | 2 / 0 / 1 (3) | 53 | 10 (10) |
| Oak testing tools | 3 / 0 / 12 / 2 | 27 / 0 / 42 (71) | 45 | 8 (8) |
| JSON benchmark smoke | 1 / 0 / 7 / 2 | 12 / 0 / 18 (32) | 79 | 5 (3) |
| Oak libraries | 1 / 0 / 12 / 2 | 1 / 0 / 13 (16) | 31 | 5 (5) |
| Source to complete image parity | 5 / 0 / 10 / 2 | 30 / 0 / 39 (71) | 39 | 4 (4) |
| Checkpoint application | 1 / 0 / 14 / 2 | 10 / 0 / 41 (53) | 93 | 4 (3) |
| Standard library benchmark smoke | 1 / 0 / 7 / 2 | 12 / 0 / 18 (32) | 62 | 3 (2) |
| ARM64 Conditional Branch Proofs | 6 / 0 / 9 / 2 | 30 / 0 / 39 (71) | 31 | 3 (3) |
| SPSC ring safety | 3 / 0 / 3 / 2 | 13 / 0 / 16 (31) | 54 | 3 (3) |
| Invariant synthesis | 4 / 0 / 5 / 2 | 22 / 0 / 13 (37) | 31 | 1 (1) |
| Crypto foundation | 3 / 0 / 12 / 2 | 28 / 0 / 41 (71) | 47 | 1 (1) |
| Bounded protocol model checking | none | 2 / 0 / 0 (2) | 47 | 1 (1) |
| Golden File Verification | 5 / 0 / 10 / 2 | 32 / 0 / 37 (71) | 43 | under 1 |
| ARM64 hosts | 0 / 0 / 15 / 2 | 0 / 4 / 37 (43) | never green | linux 23 to 25; darwin 123 (timeout) |
| Verification experiment (opt-in) | 17 skipped | 71 skipped | n/a | 0 |
| Full native solver (manual) | 0 / 0 / 0 / 2 | 3 started, none finished | n/a | n/a |
| Release (manual) | 0 / 1 / 0 / 1 | 1 failed, 1 queued | n/a | n/a |

A fully green push costs about 656 runner-minutes (647 on Linux x86-64) before the ARM64 host jobs. The longest single job is 42 minutes, so a verdict in about 45 minutes is possible when runners are free. Pull requests on the same day: 1,160 runs, 421 succeeded, 17 failed, 616 cancelled, 106 open; `CI` succeeded in 10 of 56.

Workflows whose newest success-or-failure result on `specification` is a failure: `ARM64 hosts` (F3) and `Release` (F5). Three others failed earlier in the day and have since passed: `Formal Verification` (step "Require stateful-copy representation and source contract", `9946a805`), `Standard library` (race shard `packages-rest`, `63a8abf8`), `Core Wasm and browser compiler` (solver backend agreement, `1ad23bae`).

### Cost and time reductions (assignment question 5)

Runner-minutes spent after 15:47 (8.5 hours): 13,145, of which 10,923 Linux x86-64, 870 Linux arm64 and 1,351 macOS. Estimates below are per full run unless stated.

| Change | Estimated effect | Basis |
| --- | --- | --- |
| Merge queue with batches, full matrix once per batch | Full-matrix runs fall from about 127 a day (71 pushes plus 56 pull-request updates) to about 11 for batches of 8; every landed commit gets a verdict | Counts for 2026-11-28 |
| Pull-request fast lane (build, vet, unit packages, a smoke subset) | About 60 runner-minutes per update instead of about 700 | Estimate; needs measuring |
| Drop the duplicate race shards | 75 runner-minutes and 5 jobs | Measured |
| Skip test jobs for documentation-only and benchmark-only changes | 14% of runs | 12 of 85 commits |
| Path-filter Sail on pull requests | 66 runner-minutes per pull-request update | Measured |
| Cache `.lake`; run `lake build` only when `spec/lean` or its inputs change | Shortens the 42-minute Lean job on the 93% of commits that do not touch `spec/`; time `lake build` alone to size it | 6 of 85 commits touched `spec/` |
| Race detector nightly instead of on all 13 shards | Unmeasured; the 13 shards are 300 of the 311 `CI` minutes. Run one shard without `-race` to size it | Estimate |
| macOS lanes on the merge queue and nightly only | 5 to 7 macOS jobs per pull-request update removed; relieves the ceiling of 5 | Job counts |
| Native solver weekly or on demand | 68 jobs off each night | Workflow definition |
| Stop per-run caches | Cache back under 10 GB; protects the 115-minute Sail rebuild | Cache listing |

## Appendix B. Downloads and installers

| What | Where | Version pin | Integrity check |
| --- | --- | --- | --- |
| `tla2tools.jar` | `ci.yml:62`, 13 shards | none (`releases/latest`) | none |
| elan 4.2.2 | `formal.yml` (5 steps), `formal-sail.yml` (3), `arm64-conditional-proofs.yml`, `source-image-parity.yml`, `rings.yml`, `temporal.yml` | version | none; elan then fetches the Lean named in `lean-toolchain` |
| Lean 4.33.1 archive | `checked-bitwise-bundle.yml:45`, `checked-image-bundle.yml:52,102` | version | SHA-256 |
| Sail 0.20.2, sail-riscv 0.14 | `formal-sail.yml:174,185` | version | SHA-256 |
| sail-arm, sail-riscv, Sail from git, herdtools7 | `formal-sail.yml:196,446,482`, `ci.yml:251` | full commit | commit hash |
| Tamarin 1.12.0, Maude 3.5.1 | `crypto.yml:38` | version | SHA-256 |
| Wasmtime v51.0.0 | `wasm.yml:102` | version | none (piped into `tar`) |
| Wasmtime Python package 51.0.0 | `checkpoint.yml:40` | version | none |
| opam packages | `ci.yml:272`, `formal-sail.yml:378,444` | Sail, libsail and Lem by version; `dune`, `ocamlfind` and the opam repository unpinned | none |
| apt packages | 7 steps | distribution default | apt signatures |
| Zig 0.15.1 and 0.15.2 | `mlugg/setup-zig@v2`, 5 jobs | version | by the action; not checked here |
| Go 1.27.1, Node 22, Java 21, Python 3.12 | `actions/setup-*` | Go exact; the others by major or minor | by the action |
| simdjson, JSON benchmark baseline | `json-benchmark.yml:29` | full commit | commit hash |

External verification tools in CI, for the plan to replace them with Oak-native proofs: Lean is installed by jobs in 8 workflows; TLC and a JVM in every `ci.yml` test shard; Sail in `formal-sail.yml`; Tamarin and Maude in `crypto.yml`; Herd in `ci.yml`; Stateright in `model-check.yml`. Apalache is not used in CI. From the CI side a native replacement needs three things: an agreement lane that runs the native check and the external tool on one corpus and compares verdicts while both exist, a deterministic effort budget per lane (Appendix C), and a release archive that carries everything `oak prove` needs so that no Lean, JVM or OCaml toolchain is part of the compatibility promise.

## Appendix C. A deterministic prover performance gate (assignment question 6)

No such job exists (F12). Proposal:

1. **Precondition.** Fix the order-selection variation (CIR-11). The job itself runs the corpus twice and fails if the two reports differ.
2. **Corpus.** The 17 law files of `TestOakShellAgreesNative`, `examples/verification_*.oak`, and native verification of a fixed program set (the ring example, BLAKE3, the nine solver functions).
3. **Measures, all hardware-independent.** Per theorem: status, deciding rung, winning order, nodes created, peak live nodes, enumeration cases, reachable states, solver conflicts and certificate size. Per verified body: verdict kind, candidates tried, nodes spent, and headroom (budget divided by nodes spent). Totals per file.
4. **Interface.** A machine-readable report (for example `oak prove --stats-json`) with sorted keys. The existing text output already carries most of the numbers.
5. **Rule.** Compare with a committed baseline. Fail on any status change, on per-theorem growth above 10%, on total growth above 2%, or on headroom below 2. The baseline is updated in the same pull request, so every cost change is a reviewed diff.
6. **Processor work for compiled solvers.** Hosted runners expose no hardware counters. Run the Oak-written solver under an instruction-counting emulator or instrumentation tool on the linux/arm64 runner and gate on the instruction count.
7. **Wall time and memory.** Record both on each ARM64 host nightly and fail only on a large regression against the recent median (for example 2x). F3 shows why memory belongs here: the same proofs take 6 to 56 times longer on the small macOS runner.

## Appendix D. Release-candidate checklist for 1.0.0 (assignment question 7)

**Branch and process**

- [ ] Default branch and `v*` tags are protected by rulesets with no bypass; the merge queue is on.
- [ ] Every commit on the release branch has a completed, successful required check.
- [ ] `release/1.x` exists and workflows trigger on it.

**Gates**

- [ ] G1: `ARM64 hosts` and the WASI lane are green on the candidate commit and on three consecutive nightlies; no gated test or subtest skips on its own host.
- [ ] G2: every lane of `tools/lanes` runs in CI on both ARM64 hosts with `--require-execution` and agrees with the C lane.
- [ ] G3: `excluded` and `knownFailures` in `tools/hosttests` are empty; the full native solver workflow has passed on both hosts; open issues that name red tests are closed or listed.
- [ ] G9 and the maintainer's direction: the prover gate of Appendix C is required and green.

**Compatibility**

- [ ] API snapshots for every v1 standard-library package are committed and the diff job is required.
- [ ] Command-line help, exit codes and `oak --version` are pinned by golden tests.
- [ ] `docs/releases/v1.0.0-rc.N.md` lists promotions, breaking changes with migrations, known limits, supported hosts and targets.
- [ ] Go packages are internal, or the exclusion is documented.

**Artifacts**

- [ ] A rehearsal of the exact commit passed on both hosts before the tag was pushed.
- [ ] Archives are built in an isolated job with commit-pinned actions and no restored cache.
- [ ] `SHA256SUMS`, a provenance attestation and a bill of materials are attached; `gh attestation verify` succeeds.
- [ ] The darwin binary is signed and notarized; a quarantined copy runs.
- [ ] Each archive contains the third-party notices.
- [ ] A second runner rebuilds both binaries to the same hashes.
- [ ] `oak version` prints the tag from the archive and from `go install`.
- [ ] Installation is tested from the archive, from `go install`, and from any package manager the release notes mention.

**Policy**

- [ ] `SECURITY.md` and private reporting are live.
- [ ] Deprecation policy and support window are in `RELEASING.md`.
- [ ] The draft release is reviewed and published by a person; the tag is never moved.

## Outside my scope

- `TestWriteExecutableDarwinRuns` fails on `macos-15` hardware (F3): a tampered Mach-O image exits with status 1 where the test expects death by signal. Owner: the Mach-O writer.
- The prover's run-to-run variation (F12) needs a root cause from whoever owns `asm/blast.go` and `prove`.
- `cmd/generate_golden/generate_golden` (a committed arm64 executable) and the vendored 4.3 MB `tla2tools.jar` are in the tree and therefore in the Go module zip. Owner: repository hygiene.
