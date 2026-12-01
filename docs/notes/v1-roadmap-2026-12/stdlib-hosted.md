# Standard library, hosted runtime, crypto and networking (stream S in part, gates G6 and G7): what remains

Stream `stdlib-hosted`. Sources: the review reports `stdlib-hosted` (X1, H1–H19),
`stdlib-crypto` (C1–C20) and `lib-networking` (NET-01–NET-19), 59 work items; the
road map rows that cite them (S2, S4, S6, S7, S8, R1; cross-references in A4, A17,
L6, L9, L11); their 26 open questions. Tree: `specification` @ `98c4b0fb3`
(`S/perf2/snapshot`), compiler `S/bin/oak-perf2`.

## 1. Finish line

**G6 Hosted runtime.** The production plan's words: "What a CLI or service
needs: arguments, environment, exit status, stdio, files, clocks, randomness,
and memory beyond caller buffers, on all three targets (through WASI preview 1
on Wasm)." The road map adds: "A general file package; Q9 decides whether
hosted programs are in the verified profile at 1.0." Made checkable:

1. *Facilities.* Each of the following has a native realization on
   darwin/arm64, linux/arm64 and wasip1 and a simulated twin with the same
   reach: arguments and environment; exit status; stdin, stdout, stderr; files
   (open an existing file read-only, create, write, append, sequential and
   positional reads and writes, close, remove, rename, mkdir, readdir, a size
   at 4 GiB and above, a path of 300 bytes, a FIFO); wall and monotonic
   clocks; entropy; page memory. Evidence: `examples/cli/{cat,wc,cp}.oak`
   build for the three targets and pass one script, and the same sources pass
   under simulation (H3's acceptance).
2. *No false success.* No host call reports success for an operation that
   failed (H1), and the entry point has a specified contract under which a
   failing status cannot exit 0 (H2).
3. *No simulated world in a product.* Building an executable with a simulated
   realization selected, or with `entropysim` imported, is an Oak diagnostic
   (H8, C17). Today it builds and runs (section 2).
4. *Run where it ships.* The hosted-runtime, hash, crypto and generator tests
   run on `macos-15` and `ubuntu-24.04-arm` for every commit and fail on a
   skip (H4, C6; this is G1 for this stream).
5. *The verified profile.* Either `oak build --link oak hello.oak` produces a
   running executable on linux/arm64 and darwin/arm64 (H13), or the release
   says in so many words that the verified profile covers closed programs
   (Q9).

What a v1 hosted runtime is, by facility. The G6 sentence covers the command
line set: a general file package, process inputs and exit status, clocks,
entropy, page memory. Sleep, signals, subprocesses and sockets are the service
set; whether they are in 1.0 is the hosted report's question 7 and road map Q7
("the hosted command-line set" is the recommendation, which puts them after
1.0). On WASI preview 1 a module cannot create a socket at all (it has
`sock_accept` on a pre-opened listener, `sock_recv`, `sock_send`,
`sock_shutdown`), so "sockets on the three targets" can only mean pre-opened
sockets there.

**G7 Standard library** (this stream's share). The production plan: "A
frozen, documented v1 package cut." Made checkable for the packages of these
three reports:

1. `STABILITY.md` has a row and a mark for `hash`, OS entropy, `random`,
   `uuid`, `crypto/*`, `host`, `process*`, `stream*`, `pages*`, `arena`,
   `time*`, the `io` port, `objstore`, `sync*` and `net/*` (C1, NET-01). It has
   none of these rows today except the `io` port and `stream`.
2. An experimental package is visible where the import is typed, and is not in
   the API snapshot of the stable set (C1, with S3).
3. One naming convention and one failure convention with an open-ADT policy
   hold across the hosted and crypto packages (H6, H7); port and state records
   are opaque (H9, C2); a failure of a call that yields key material cannot be
   dropped without a diagnostic (C3, with L6); `uuid` generation does not
   require the non-cryptographic generator (C4); a wipe survives optimization
   (C9); official vectors run in CI on the three targets (C7).
4. No callback-taking signature is frozen before the callback effect contract
   is decided (S8, NET-02).

**Explicitly after 1.0** (by the road map's text or a recommendation the owner
has not reversed): threads; WASI preview 2; keyed cryptography (`crypto/*`,
X25519) and everything its promotion needs (C10, C11, C13, C14) if Q7 is
answered as recommended; networking (`net/*`, `lib/net`) if Q8 is answered as
recommended, and with it NET-04 to NET-19; a host boundary under `--link oak`
(H13) if Q9 is answered as recommended, as the first 1.x item; the service set
(sleep, signals, sockets, spawn); time zones and leap seconds (hosted question
9); exhaustive simulation (H12) unless stream D takes it as D4.

## 2. Where it stands at `98c4b0fb3`

The hosted runtime works for a command-line program through the C lane on the
three targets, and no row that was fixed has come back: arguments, environment, stdin,
stdout to the named descriptor with failures reported, both clocks, entropy
and 100 MB of page memory ran on darwin/arm64; hello world, the page-map
guard and the directory operations ran as a `wasip1` module under Deno; the
failed-write and read-only-open cases ran on linux/arm64 in a container (my
runs, tip compiler). Since the second re-run (`712782a3`) one direct push,
`0b299995`, moved the gate's own sentence: a native path may be 4096 bytes
(a 73-byte and a 297-byte path open), a file on a read-only file system is
`Access`, not `IoFailed`, and `stat` of a file of 2^32 bytes completes with
the size in its window. The road map's G6 line still lists the paths and `stat`
as open. What is left of "files" is the design, not the defects: operation 1
still creates what it opens (by specification; operation 19 is the read-only
open), there is no sequential, append or write-only access, no `rmdir`, no
metadata, and no package a program would call a file API; `cmd/oakcurl` still
binds `fopen`. No host facility exists under `--link oak` (same refusal as at
the review). The crypto primitives are unchanged and give the review's
outputs; what moved is around them: a wipe builtin (`volatile_zero`) used in
the generator, HMAC, HKDF and the entropy edge, a direct CAVP test of the
generator with its limits, ten literal BLAKE3 vectors, and `uuid` functions
that take the caller's random bytes. The three findings the brief names are
as they were: a dropped `Bool` still leaves an all-zero key, the four state
records are still public, copyable structs, and `uuid_v4` is still predictable
from one value. The networking library is no longer the module `lib/rpc`: it
is `stdlib/net/*` and `stdlib/net.oak` (81 extern bindings) over a Go archive
that the compiler finds beside its executable and that the release workflow
builds and ships; `regex` and the `net` address package link the same
archive. Its handler rows are widened and the effect clauses of the report's
externs and of the test doubles are honest; its serving model, timeouts,
half-close and body-overflow behavior are unchanged in the source.

One thing got worse without anyone changing it on purpose. At the review a
production build that imported a simulated realization stopped at the C
linker, by accident (undefined test-host symbols). At the tip it builds and
runs: a `main` that seeds its generator from `entropysim` prints the same
sixteen "random" bytes on every run and exits 0, and a module with
`replace io => iosim` builds under `oak build` into an executable whose files
live in a simulated disk and are gone at exit (my runs; the compiler of
`69d33c94` builds the first as well; not bisected, and consistent with #1064,
which made unexported functions internal to the emitted C so that unused ones
no longer carry their references to the link). `stdlib/iosim.oak` still says
"it links into no native program, which is the intended failure". C17 and the
diagnostic half of H8 are therefore no longer hygiene: they are the only
thing between a manifest line and a program that silently stores nothing.

**Counts, the 59 work items.** DONE 4 (X1, H1, H5, C8). PARTLY 13 (H2, H3,
H10, H18, C4, C7, C9, NET-02, NET-03, NET-06, NET-15, NET-16, NET-19). OPEN
32. DECISION 9 (H6, H7, H8, H13, C1, C2, C3, NET-01, NET-04). OBSOLETE 1
(NET-17, as written). NOT DETERMINED 0 as a state; nine facts were not
determined and are in section 8.

| Report | Items | Done | Partly | Open | Decision | Obsolete |
| --- | --- | --- | --- | --- | --- | --- |
| `stdlib-hosted` (X1, H1–H19) | 20 | 3 | 4 | 9 | 4 | 0 |
| `stdlib-crypto` (C1–C20) | 20 | 1 | 3 | 13 | 3 | 0 |
| `lib-networking` (NET-01–NET-19) | 19 | 0 | 6 | 10 | 2 | 1 |
| Total | 59 | 4 | 13 | 32 | 9 | 1 |

**The road map's rows.** A4 (X1) and A17 (H1, H5, H10's example) are done
for this stream's part. S2 (H6, H7, H9): open, nothing started. S4 (C1,
NET-01): a decision, Q7 and Q8. S6 (H3, H8, H13, H15, H17, H18): partly, by
the read-only open and `0b299995`; the large part is ahead. S7 (C2–C5, C7,
C9): partly, by the wipe, the from-bytes `uuid` forms and some vectors; the
three API items wait on the owner. S8 (NET-02): partly, the rows are widened
and the contract is not written. R1 (C6, H4): open. L6 (C3): a decision. L9 (H2): partly, and what is
left is a decision. Four items were added that are in neither the reports nor the
road map (N1–N4 in section 3). Of the 26 open questions, none has a recorded
answer; section 5 groups them.

**Gates.** G6: holds for the facilities the review ran, on the C lane, with
one design gap (a general file package), one specified-but-wrong contract
(a status of 256 exits 0), one platform gap (directory sync on WASI answers
`Closed`), and no evidence on tier-1 hardware in CI. G7, this stream's share:
not started as a cut; no row of `STABILITY.md` names any package of these
reports except the `io` port and `stream`. G1, this stream's share: does not
hold; see "What runs where".

**What runs where** (read from the workflows at the tip; CI does not gate a
merge):

| Tests | Workflow, runner | Tier-1 hardware? |
| --- | --- | --- |
| Hosted capabilities (`TestProcessInputsCapturedAtTheEdge`, `TestStreamEdgesPipeThroughAPureCore`, `TestHostWriteReportsFailure`, `TestEntropySeedsAGeneratorAtTheEdge`, `TestPagesMappedAtTheEdge`, `TestNativeClockOnEveryHostedTarget`, the generator test) | `wasm.yml` job `wasi-target`, `ubuntu-24.04`, x86-64 Wasmtime v51, skips forbidden; and the general shards of `ci.yml`, `ubuntu-latest` | No. Native halves run on linux/amd64; WASI halves under an x86-64 engine. |
| `io` port end to end, the new long-path, read-only, `EROFS` and 4 GiB `stat` tests, hash known answers, hardware-against-portable SHA and CRC, BLAKE3 vectors, HMAC/HKDF/DRBG | `ci.yml` shards, `ubuntu-latest`; `crypto.yml`, `ubuntu-latest` (`^TestE2ECrypto` only) | No. On x86-64 the AArch64 SHA and CRC units are compiled out, so both arms of the hardware test run the portable body. |
| Tests that call an arm64, macOS or SME gate (`tools/hosttests`): `TestE2ENativeSha256Path`, the native BLAKE3 tests | `arm64-hosts.yml`, `ubuntu-24.04-arm` and `macos-15` | Yes, but none of the tests above carries a gate, so none is selected. `TestE2ECryptoVolatileZero` branches on the host OS and may be selected on macOS by the selector's stated rule; the selector's list mode was not run (section 8). |
| Lane agreement over the corpus | `arm64-hosts.yml` job `lanes`, both hosts, not on pull requests | Yes. |
| Checkpoint qualification | `checkpoint.yml`, `macos-15` and `ubuntu-24.04-arm` | Yes, and its host work is 198 lines of C against 56 of Oak, as at the review. |
| Simulation suites | `testing.yml` and `stdlib.yml`, `ubuntu-latest`, fixed seed 42, 20 to 500 runs | No, and no campaign with a varying seed. |
| Networking (`make -C lib/net test`) | `oak-libraries.yml`, `ubuntu-latest` | No. The release workflow builds the archive and runs one integration test (`TestOakCurl`) on both arm64 hosts when a release is built. |
| Networking models and Lean laws (`make -C lib/net formal`) | `formal.yml`, `ubuntu-24.04` | Runs TLC and Lean; see N3. |

## 3. Remaining work

One row per item that is not DONE or OBSOLETE: 54 of the 59 work items, then
four added ones (N1–N4). Order: the road map's rows A, L, S, R; then the items
no road map row cites, by report. "My run" is the tip compiler on darwin/arm64
unless a host is named; probes are the reviewers' and the verifier's, copied
to `S/roadmap/stdlib-hosted-work/`. "By the source" means read at the tip and
not run: nothing that imports `net/*` links here, for want of `liboaknet.a`.
`$WORK` is the report's probe directory.

### 3.1 Rows the road map cites

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A17 (H10) | A nightly simulation campaign | `stdlib-hosted` H10 (F10) | PARTLY | Done: the example (#881); `oak test --sim '^SimWal' --seed 11 --runs 1000` passes both scenarios (my run, 30 s). Left: the workflow. Today's use seed 42 or the default, and 20 to 500 runs. | S | R1 (nightlies that run and report) | a nightly workflow runs every `Sim` target for at least 10^5 attempts with a date-derived seed and uploads failing artifacts | — |
| L6 (C3) | Typed failures that cannot be dropped | `stdlib-crypto` C3 (F2, R2); also S7 | DECISION | All of it. With the report's failing hook linked in, the tip still prints the public xoshiro stream for seed 0 and an all-zero generator key (my run); `oak vet` says nothing; `entropynative_u64` still returns a value and a flag. Needs the language rule first (a discarded result of a must-use function needs `_ =`), then `Result` or `Option` on `entropynative_*`, `crypto/*` and `hash.*_final`. | M | the L6 rule (section 5, QC-a); C1 | `$WORK/entropy/main.oak` is rejected by `oak build`; `entropynative_u64` returns `Result` or `Option` | The fix effort measured the rule once: 49 statements in the tree would be reported (landed-log row of #1084). Nobody is on it. |
| L9 (H2) | The entry point's contract | `stdlib-hosted` H2 (F7, R6) | PARTLY | Done: `90-backend.md` §3a, `OAK-C0201` to `OAK-C0203`, `entry_point_cli_test.go` (#869). Left: the status range. `i32(256)` exits 0, `i32(300)` 44, `i32(-1)` 255 (my run); §3a says the range "is not decided". There is no `exit`. | S | hosted question 3 | an end-to-end test pins that 256 cannot exit 0; the result types 1.0 keeps are stated | — |
| L11, S8 (NET-02) | The effect contract of callback-taking APIs | `lib-networking` NET-02 (finding 2, F5) | PARTLY | Done: the handler rows of `http.serve`, `httptest`, `grpctest` and `nettest` list seven effects (`6ba124e4`); `TestStdlibNetHandlerRowsAndExternEffects` holds the accepted case; the report's logging handler passes `oak vet` (my run). Left: the decision itself, as a paragraph of `60-effects-allocation.md` (a closed wide row, no row, or row polymorphism); a test for the excluded case (an effect of the program's own naming is still `OAK-E0105`); the same answer for comparators that read the caller's storage (requests note R4). | M | owner (section 5, S8); A7 | the paragraph; `http.serve(server, h)` compiles for a handler that calls `host.host_write_all`; a test pins the diagnostic of the excluded case | — |
| S2 (H6) | One failure convention and an open-ADT policy | `stdlib-hosted` H6 (F12, R4) | DECISION | All of it. The library now has six conventions: the five of F12 and `stream.Transfer` (a count, a `Status` sum and a cause, since `14b96d08`). No marking makes a public error type open; a new variant of `time.TimeError` still breaks every exhaustive match outside `time`. | M | hosted question 2; L6 | a spec section; a wildcard arm is required outside the module for a type marked open; `oak mod bump` classifies a new variant; host APIs return `Result` | — |
| S2 (H7) | Hosted package names; `host.print` | `stdlib-hosted` H7 (R1, R2) | DECISION | All of it. `host.host_write_all`, `streamnative.streamnative_fill`, `processnative.processnative_args`, `entropynative.entropynative_fill`, `pagesnative.pagesnative_map`, `timenative.timenative_source` are as they were; two packages name stdout; hello world is the six-line form. Names added since the review keep the prefix (`streamnative_read`, `streamnative_write`). | M | hosted question 8; S1 (the prefixes exist for the flat prelude) | `oak doc host` lists no name starting with `host_`; the README hello world is the four-line form; old names alias for one 0.x release | Library session adds packages in the old style. |
| S2 (H9) | Opaque port records; a host effect vocabulary | `stdlib-hosted` H9 (R7, R8) | OPEN | `process.Inputs`, `time.TimeSource`, `arena.Arena`, `io.IoRing` and `streamsim.StreamSim` are public structs. The library declares seven effect names in all; arguments, environment and stdin share `Host.Read`, clocks and files share `Os.Syscall`. | M (the records alone: S) | A10 (a closed effect vocabulary); hosted R8 | the five records are `pub(opaque)` with constructors; each facility has its effect; a test forbids `Host.Clock` in a core that does file I/O | — |
| S4 (C1) | The crypto cut, recorded | `stdlib-crypto` C1 | DECISION | No row of `STABILITY.md` names `hash`, entropy, `random`, `uuid` or `crypto/*`. "Experimental" is said in `CRYPTO.md`, `stdlib/README.md` and file headers, not where the import is typed. | S | Q7; S3 (the tier mechanism) | the rows; the API snapshot of the stable set excludes `crypto/*`; an experimental import is visible | — |
| S4 (NET-01) | Networking scoped and labelled | `lib-networking` NET-01 (F1, finding 12) | DECISION | The opposite of the recommendation happened the night of the review: the library moved into the standard library (`b3da74ac`), the root README offers `net/http`, `net/grpc` and sockets as imports, and the release workflow builds `liboaknet.a` and ships it in the archive. No `STABILITY.md` row. The delegation to Go is one sentence under "API influences" in `lib/net/README.md`. | S | Q8 | a `STABILITY.md` row marked `direction`; the README says Go transport bindings and names what is bound | The owner pushes to it directly (`net`, `net/mail`, CIDR, UDP batching on 11-29). |
| S6 (H3) | A general file package | `stdlib-hosted` H3 (F2, R5, R9); G6 | PARTLY | Done: `io_op_open_read` (operation 19, `a371c0cf`): a missing file is `NotFound` and nothing is created; a `0444` file and `/etc/hosts` are read (my runs; on linux/arm64 a file on a read-only mount). Native paths up to 4096 bytes, `EROFS` mapped to `Access`, `stat` complete at 2^32 bytes (`0b299995`; my runs: 73 and 297 bytes; the mount; a sparse file). Left: the package. Operation 1 creates and needs write access, as specified; nothing reads or writes a path sequentially (a FIFO, a terminal); no append, write-only or mode; no `rmdir`, no metadata; one table of 16 slots; `iosim` keeps 64-byte names and 4 KiB files; `examples/cli` does not exist; `cmd/oakcurl` binds `fopen`, `fwrite` and `fclose`. | L | hosted questions 1 and 6; H6 (its error type); H8 (its simulated twin) | `examples/cli/{cat,wc,cp}.oak` build for the three targets and pass one script: a missing input exits nonzero and creates nothing; a `0444` file and a read-only mount are readable; a 300-byte path; a FIFO; the same sources pass under simulation | Library session: `stream` and `bufio` are machines over descriptors and give no way to open a path. Owner's direct pushes to `ionative`. |
| S6 (H8) | One realization-selection mechanism | `stdlib-hosted` H8 (F9, F11, R3) | DECISION | Nothing done, and one part is worse: `oak build` in a module with `replace io => iosim` builds and the executable runs against a simulated disk (my run; a linker error at the review). Neither `oak test` nor `oak build` has an override. The simulated twins of the value pattern still have other signatures than the native edges, so `main` is not simulated. | M | hosted question 5 | one module builds natively and runs its `Sim` tests with no manifest edit; building with a simulated realization selected is an Oak diagnostic; a stdin-to-stdout loop in `main` runs under `streamsim` faults | — |
| S6 (H13) | A host boundary the Oak linker can bind | `stdlib-hosted` H13 (F3) | DECISION | The same refusal at the tip: `host__oak_uhost_uwrite is an extern binding to oak_host_write_call; a natively linked program has no C to provide it` (my run). | L | Q9; a host ABI specified below libc (`svc` on linux/arm64, `libSystem` stubs on darwin/arm64) | `oak build --link oak hello.oak` runs on linux/arm64 and darwin/arm64; the `--verified` refusal for hello no longer names `host` | Native-validation session: ordered system effects in `asm/verify.go`, a prerequisite and not this item. |
| S6 (H15) | Page memory without `unsafe` in user code | `stdlib-hosted` H15 (F13) | OPEN | `pagesnative_map(bytes: u32, ok: [*]Bool): c.Ptr` is unchanged; a function still cannot return a `Buffer` (`OAK-T0000`, my run of `retbuf.oak`). | M | a way for a library to hand out a `Buffer` (A8) | the pages example has no `unsafe` outside the library; sizes are `u64` | — |
| S6 (H17) | Time: one civil API, monotonic semantics, one native package | `stdlib-hosted` H17 (R10, F14, F15) | OPEN | Both `parse_rfc3339` and `parse_rfc3339_datetime` are exported. `timenative` and `timehost` both exist; a freestanding build of a `timenative` program ends in three C errors (my run). No text on suspend or resolution. | M (the API choice: S) | hosted question 9 | one RFC 3339 parser in the cut; suspend behavior and resolution per host, with a test; a freestanding `timenative` program links against weak hooks | — |
| S6 (H18) | Housekeeping | `stdlib-hosted` H18 (F16 to F19) | PARTLY | Done: the two comments of `ionative.oak`. Left: `examples/io/io.oak` still does not parse (`OAK-P1001`, my run); `iosim.oak:18` and `:462` say 32 bytes for a 64-byte name; `io_open_region` clamps the file count silently; `objstore` has no native realization and no mark; `entropynative` imports `crypto/drbg`; on wasip1 `fsyncdir` completes with error 7, `Closed` (my run under Deno), and `120-io.md` has no sentence about WASI. | S | C1 (the marks) | as in the report; the WASI sentence is its P0 part | — |
| S7 (C2) | Opaque state for `Drbg`, `Sha256State`, `Blake3State`, `Xoshiro` | `stdlib-crypto` C2 (F3, F10, R1) | DECISION | The four are public structs and `misuse1` prints the review's five lines (my run). What `pub(opaque)` would and would not do at the tip (my probe, `mine/opaque`): a field read and a literal outside the package are `OAK-M0110`; a copy, `b[0] = a[0]`, builds and both values yield one stream; a declared, never-seeded value exists and only the package's own flag can refuse it. Three files outside `crypto/drbg` read or write its fields: `entropynative.oak`, `entropysim.oak` and one test file. | S for opacity; M with a record that cannot be copied | section 5, QC-b; A8 and Q6 for the copy | `misuse1` is rejected with `OAK-M0110` at `st[0].k` and at the literal; `forge` no longer compiles; the end-to-end tests pass | Owner's direct pushes to `stdlib/crypto` (`0b299995`). |
| S7 (C4) | `uuid` decoupled from xoshiro | `stdlib-crypto` C4 (F1, R3) | PARTLY | Done: `uuid_v4_from_bytes`, `uuid_v7_from_bytes`, `uuid_v7_monotonic_from_bytes`, and `uuidsecure` over the generator (#892); `TestE2EWave7StdlibUuidV4FromBytesAndEntropy` (`0b299995`); on `uuidsecure_v4` the reviewer's script finds no seed (verifier, `712782a3`). Left: `uuid_v4` and `uuid_v7` still take `[*]random.Xoshiro`, and that is the function the plain name gives. | S | section 5, QC-c | `uuid_v4` accepts caller-supplied random bytes; the documented example draws them from `entropynative_fill`; `recover.py` recovers nothing from that path | Library session (`uuid*`). |
| S7 (C5) | `random` and `uuid` out of the flat prelude; an unseeded generator refused | `stdlib-crypto` C5 (F1, F10, R4); S1 | OPEN | `flat` builds; `zeroseed` prints `00000000000040008000000000000000` three times and exits 0 (my runs). | S | S1; C2 | `flat` fails to resolve `random_seed`; `zeroseed` fails to compile or traps on first draw | — |
| S7 (C7) | Official vector corpora in CI | `stdlib-crypto` C7 (F9) | PARTLY | Done: ten official BLAKE3 digests as literals, the RFC 4231 and RFC 5869 edge lengths, the CAVP `COUNT = 0` generator vector on Oak's output (`0b299995`). Left: NIST CAVP SHA-256 short, long and Monte Carlo; the other 25 BLAKE3 vectors; `HMAC.rsp`, the SHA-256 groups of `HMAC_DRBG.rsp` and Wycheproof for the experimental packages; pins by upstream commit and digest; a job that fails on zero executed cases; the three targets, hardware and portable. | M | C6; C1 | as in the report | — |
| S7 (C9) | A wipe that survives optimization | `stdlib-crypto` C9 (F4) | PARTLY | Done on the C lane: the builtin `volatile_zero` (`aa8283ba`), used in `drbg_uninstantiate`, the generator's working copies, HMAC, HKDF and the entropy seed (`0b299995`); `TestE2ECryptoVolatileZero` builds at `-O0` to `-O3` and looks for stores after the last call; verifier row F4 FIXED with all 80 stores at `--opt 1` to `3`. Left: nothing under `nativegen/`, `asm/` or `optir/` names the builtin, so the native lane has no lowering to check; the test runs on x86-64 in CI; copies of `Sha256State` by value are not erased, as `CRYPTO.md` says. | S; M with the native lane | C6 | stores covering all 80 bytes at `--opt 0..3` on both arm64 hosts, and the same on the native lane | — |
| R1 (H4) | Hosted-runtime tests on the arm64 hosts | `stdlib-hosted` H4 (F4); G1 | OPEN | "What runs where" in section 2. `arm64-hosts.yml` runs only tests that call a host gate, and none of the six hosted tests nor the `io` port test calls one. | S | R1 (the whole suite on a tier-1 host, or a wider selector) | `arm64-hosts.yml` runs `host_capabilities_cli_test.go`, `clock_targets_cli_test.go` and `compiler/e2e_io_port_test.go` on `macos-15` and `ubuntu-24.04-arm` and fails on a skip | — |
| R1 (C6) | Hash, crypto and generator tests on arm64 hardware | `stdlib-crypto` C6 (F6); G1 | OPEN | `crypto.yml` is one `ubuntu-latest` job on `^TestE2ECrypto`. `TestE2EStdlibCrcShaHardwareMatchesPortable` has no gate and runs where the unit is compiled out. | S | — | `tools/hosttests` lists the named tests; the hardware test fails on arm64 without SHA2; `crypto.yml` has `ubuntu-24.04-arm` and `macos-15` legs | — |

### 3.2 Items of `stdlib-hosted` and `stdlib-crypto` that no road map row cites

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| H11 | Simulation fidelity for `io` | `stdlib-hosted` H11 (F8) | OPEN | The geometry is constants (4 KiB files, 16 entries, 64-byte names; the parity probe still answers 4096 yes, 4097 no). `Access` only for a write through a read-only slot, `NoSpace` only for a full directory, never `Interrupted`, never a short write. State is package-global. | L | H8; hosted question 10 | geometry is a parameter of attach; fault kinds counted in the ledger; one tape cursor; two instances coexist; a property test compares `iosim` without faults with `ionative` | — |
| H12 | Exploration speed and an exhaustive mode | `stdlib-hosted` H12 (F11) | OPEN | `oak help test` has no `--exhaust` and no `--check-determinism`, and still says "one fresh fork per case". Two scenarios of 1000 cases took 30 s wall here, under load. | L | stream D (D2, D4 ask for the same hooks from the model-checking side) | a CI benchmark above 10^5 cases a second on the arm64 runner; `oak test --exhaust depth` finds the F10 counterexample with no seed; `--check-determinism` | Model-checking inventory (D4). |
| H14 | Checkpoint's host in Oak | `stdlib-hosted` H14 (F4) | OPEN | `examples/checkpoint/host.c` is 198 lines and `checkpoint.oak` 56, as at the review. | M | H3 (H1 is done) | `examples/checkpoint` has no C source and `qualify.py` passes on the three targets | — |
| H16 | Sleep, terminal detection, current directory | `stdlib-hosted` H16 (5.1) | OPEN | None exists: no `nanosleep`, `isatty` or `getcwd` in the library or the shims. | M | H8; hosted question 7 (sleep is in the service set) | each has a native realization on the three targets and a simulated one; a retry-with-backoff example passes under `timesim` | — |
| H19 | The shims as real C files | `stdlib-hosted` H19 (section 6) | OPEN | Two shims are files (`oak_io_host.c`, `oak_sync_host.c`). Write, read, arguments, entropy, clocks and pages are Go string literals in `codegen/codegen.go`. | M | — | the shim text is in `stdlib/native/*.c`, compiled with `-Wall -Werror` for the three targets in CI | — |
| C10 | Secret types and a leakage verdict | `stdlib-crypto` C10 (F5, section 9) | OPEN | Nothing. No `Secret` type, no verdict. | L | Q7 (the evidence bar of a keyed primitive); the native validator | as in the report | — |
| C11 | A constant-time regression test for the C path | `stdlib-crypto` C11 (F5) | OPEN | No Valgrind, ctgrind or dudect job anywhere in the tree. | M | C6; Q7 | as in the report | — |
| C12 | The generator's lifecycle | `stdlib-crypto` C12 (F8, R10) | OPEN | The minimum seed is 32 bytes (the verifier's run at `712782a3`; the tree now tests the 31-byte refusal); `drbg_reseed` has no caller in the library; nothing on a duplicated process image. `0b299995` added only that a failed instantiation wipes the state. | M | C3; crypto questions 2 and 6 | a 48-byte minimum or split parameters; a generate that mixes 32 fresh OS bytes per request; the seed-once behavior documented at the API | — |
| C13 | The assembly units proved equal to their Oak bodies | `stdlib-crypto` C13 (F6, F7) | OPEN | The header of `hash.arm64.oakasm` still says the SHA and CRC instructions have no semantics in the verifier and the verdicts are "trusted". | L | stream E (an instruction described in Oak); Q7 | bit-vector semantics for `sha256h`, `sha256h2`, `sha256su0`, `sha256su1`, `crc32cx`; both units "proven" | — |
| C14 | The hash and crypto call tree through `--verified` | `stdlib-crypto` C14 (F7) | OPEN | Not re-run (section 8). 23 bodies were not proven at the review. Since then HMAC, HKDF and the generator call `volatile_zero`, which the native lane does not know, so the count cannot have fallen to the criterion. | M | C13; C9 on the native lane; F5 (82 s for a 20-line program at the review) | `oak build --verified` on `$WORK/verified/main.oak` succeeds, or refuses only for the bodies of C13 | — |
| C15 | Known answers as Oak tests and decided theorems | `stdlib-crypto` C15 (F7, section 6) | OPEN | No `stdlib/hash_test.oak`, no `stdlib/crypto/*_test.oak`, no theorem in `hash.oak` or `crypto/`. The vectors added since the review went into Go generators again (`e2e_wave7_stdlib_test.go`, `e2e_crypto_test.go`). | M | S9 (a law file for each v1 package); T5 (`oak test` on WASI) | the vectors are Oak tests that `oak test` runs on the three targets, C and native lanes | — |
| C16 | The hosted entropy shim cannot be overridden | `stdlib-crypto` C16 (F11, R8) | OPEN | The hosted definition is weak: the emitted C linked with the report's failing hook builds without a warning (my run). The hook's contract is one row of a table in `90-backend.md` §2a. | S | — | a strong `oak_host_entropy` in a hosted link is a duplicate-symbol error or has no effect; the contract text | — |
| C17 | A front-end rule for simulated realizations | `stdlib-crypto` C17 (F13) | OPEN | Worse than at the review: `$WORK/simprod` builds, prints `46222096109970cf194c2f88a4784bc5` on every run and exits 0 (my run). The linker no longer stops it. | S | H8 (one rule for both) | `simprod` fails with an Oak diagnostic naming `entropysim`, before C is emitted | — |
| C18 | Unit hygiene | `stdlib-crypto` C18 (F12) | OPEN | `nm` on a hash program: `d _hash__SHA256_uK`, writable data. The unit loads with `ldr q16, [x2]` and is gated on `__aarch64__` alone. | S | — | as in the report | — |
| C19 | The bulk path in `sha256_update` | `stdlib-crypto` C19 (F14) | OPEN | The loop at `hash.oak:163` is unchanged. | S | — | `offset1` within 10% of `aligned` | — |
| C20 | PR #662 (X25519) | `stdlib-crypto` C20 (section 6) | OPEN | Open on GitHub, last updated 2026-10-20; no `x25519.oak` on the tip. | S | C1; C7 | merged as experimental with Wycheproof and C11 coverage, or closed with a note | — |

### 3.3 Items of `lib-networking` that no road map row cites

All of these are outside the v1 line if Q8 is answered as recommended. The
library is `stdlib/net/*` over `lib/net/native` now; acceptance criteria that
name `lib/rpc` read with the new paths.

| ID | Item | Source | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| NET-03 | Extern effect clauses audited | finding 3 | PARTLY | Done: the report's two functions are refused (5 `OAK-E0101`, my run) and so is the verifier's test-double probe (2 `OAK-E0101`, my run; `e6ab8f66`); the test holds eight `forbids` cases. Left: 22 of the 81 externs declare no `Memory.Allocate` (close, stop, port, release, `is_grpc`, `http_status`), and `net.native_format_ip` declares no effect at all; nobody read their Go sides. | S | NET-02 | every extern into the archive declares `Memory.Allocate`, or the audit says why not | — |
| NET-04 | The single-client stall (critical at the review) | finding 1 | DECISION | By the source, unchanged: `http.serve` runs one handler at a time, the `incoming` channel is unbuffered with no queue or connection limit, and the server sets `ReadHeaderTimeout` and `IdleTimeout` only. | L | networking question 4; Q8 | 100 `GET /healthz` in under 1 s while a unary call is held open; a stalled stream ends `DEADLINE_EXCEEDED`; excess connections get 503 within 1 s under a stated memory bound | — |
| NET-05 | Requests failed on half-close | finding 5 | OPEN | By the source: `dispatch` returns on `ctx.Done()` and `ServeHTTP` then writes 503. | S | — | `halfclose.py` reports 200 of 200 | — |
| NET-06 | The end-of-stream sentinel | finding 6 | PARTLY | Done: `wireCode` maps every status above 16 to `Unknown` (`6ba124e4`), with `TestWireCodeSeparatesEOFFromStatus17`. Left: the exchange has not been run since the fix; no `oak prove` law says that no status maps to `.End` and that `from_native` inverts `number`. | S | — | the status-17 probe prints `002 102`; the law | — |
| NET-07 | An overflowed body read is sticky | finding 7 | OPEN | By the source: `readBoundedHTTPBody` returns the overflow and records nothing; the next read sees only `bodyErr`, which that path never sets. | S | — | the second read of `bodytail` returns `.Err`; documented | — |
| NET-08 | The toolchain and modules pinned and watched | finding 8 | OPEN | `go.mod` says `go 1.27.0` with no `toolchain` line; no `govulncheck`, no update bot. The release workflow sets Go 1.27.1 for the archive it ships; the Makefile takes whatever satisfies the floor. | S | — | as in the report | — |
| NET-09 | Tier-1 CI | finding 4 | OPEN | `oak-libraries.yml` is one `ubuntu-latest` job. The release workflow builds the archive natively on both arm64 hosts and runs `TestOakCurl` there, when a release is built. No cross recipe. | M | R1 | `make -C lib/net test` green on darwin/arm64 and linux/arm64 runners on the default branch; a documented cross target | — |
| NET-10 | Independent interoperability | A2 | OPEN | Nothing: every peer in the suite is the same Go libraries. | M | NET-09 | `h2spec`, the gRPC interop suite, an OpenSSL matrix and one HTTP/3 peer that is not quic-go, in CI | — |
| NET-11 | Handles as resource protocols | A2 item 2, F3 | OPEN | Twelve handle types are `pub(opaque)` now; `http.Request` and `net/stream.Stream` are still transparent; no `protocol` declaration anywhere in `stdlib/net`. | L | a spike on `via` across packages; A8 | a handler that returns without responding, a double `respond` and an unreleased stream are compile errors | — |
| NET-12 | An authentication surface | G1 | OPEN | By the surface: no per-call metadata on `grpc.unary` or `open_stream`, no client certificates on `listen_tls`, no peer address. | M | — | as in the report | — |
| NET-13 | Timeouts | finding 10, F7 | OPEN | `timeout_ms: u32` on every client call; zero is already expired (`context.WithTimeout`); `accept`, `read_body` and `respond` take none. | M | H17 (a duration type) | zero rejected or documented as "none"; every blocking call takes a deadline; the open timeout is separate from the stream's lifetime | — |
| NET-14 | A drift check between externs and exports | section 6 | OPEN | No test and no version symbol. By hand at the tip: 84 exports, 82 bound; `oak_http_fetch` and `oak_rpctest_response_header` have no Oak binding. | S | — | a test compares every `c.extern` with the archive's header; a version symbol the Oak side checks | — |
| NET-15 | Target-qualified native inputs | finding 11, F11 | PARTLY | Done for this library by another route: the archive is looked up per target (`oak-libs/<os>/<arch>/liboaknet.a`) and a missing one is a single error naming the target (`compiler/sdk_archive.go`). Left: no test pins it; no chapter describes that kind of input; `link` in `oak.mod` is unconditional for every other module. | M | stream T (T4) | `83-modules.md` §4.6 specifies a per-target `link` form; a test pins the one diagnostic | — |
| NET-16 | Fixtures out of the production archive | finding 16 | PARTLY | Done: the examples are outside the library (`examples/networking`). Left: `httptest`, `grpctest` and `nettest` bind the twelve `oak_rpctest_*` exports of `record_abi.go`, and Go's `net/http/httptest` is linked, inside the one archive every program links. | M | Q8 | `nm` shows no `oak_rpctest_*` in a production link | — |
| NET-18 | TCP and UDP in Oak over the IO port | A6, G9, G10 | OPEN | Nothing. `120-io.md` reserves operations 16 to 18 and marks sockets `direction`. It is the only item that gives the hosted runtime a socket without Go. | L | the socket design of `120-io.md`; hosted question 7 | `tcp` and `udp` in Oak over libc sockets with a simulated realization; they link with `--link oak` on linux/arm64 | — |
| NET-19 | Error detail and a logging hook | findings 13, 14 | PARTLY | By the source: a certificate failure is `Unauthenticated`, no longer `Unavailable`. Left: Go's server still logs handshake errors to standard error; no `ErrorLog` is set. | S | — | nothing is written to standard error unless the application asks | — |

### 3.4 Added: needed by the finish line and in neither list

| ID | Item | Why it is needed | State | What remains | Size | Depends on | Acceptance | In flight |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| N1 | `sync`, `syncnative`, `syncsim` in the cut | A blocking facility with a host shim (`stdlib/native/oak_sync_host.c`, pthreads) landed after the review (#895). The road map puts threads outside the promise; G7 needs a mark for every package. | OPEN | A `STABILITY.md` row; runs on tier-1 hosts (its tests are in `stdlib.yml`, x86-64; the library session reports it untested on Linux and its shim unproved). | S | Q7 | the row; the tests on both arm64 hosts | Library session. |
| N2 | Three texts that the tip contradicts | Road map section 8: a gate's sentence is updated when it stops being true. | OPEN | The G6 line lists paths over 63 bytes and `stat` at 4 GiB as open (closed by `0b299995`, which has no landed-log row and was in no re-run); `stdlib/iosim.oak` says it links into no native program; G1 says `arm64-hosts.yml` has no green run on `specification` (one exists, at `8412ee9a`, finished 2026-11-29 07:14Z). | S | — | the three texts say what the tip does | The coordinator of this roadmap. |
| N3 | External provers in this stream's CI | G15 and G16; the evidence statement names no external prover or model checker. | DECISION | `formal.yml` runs `make -C lib/net formal`: TLC on `Dispatch.tla`, `UDPDeadlines.tla` and `RegexHandles.tla`, and Lean on `NetTextLaws`, all added after the review. `crypto.yml` downloads Tamarin and Maude on every push for three models that no Oak code implements. | S to take them out of the required set; L to restate the three models as `protocol` declarations | Q8; crypto question 7; Q1; stream D (D7) | no workflow runs TLC, Lean or Tamarin for a claim in the v1 evidence statement | Model-checking inventory counts 28 TLA+ modules added for the library. |
| N4 | `regex`, `net` and `net/mail` rest on the Go archive | `compiler/modules.go:3106`: importing any of them links `liboaknet.a` (Go's `regexp`, its runtime and collector). A cut that puts networking outside the promise has to say where a text package goes. | DECISION | Nothing recorded. | decision; L for an Oak `regex` if it is to be in the promise | Q7, Q8; stream S text (S5) | the cut names each of the three | Owner's direct pushes. |

## 4. Order

**Phase 0. Decisions (the owner; no code).** Five groups, written out in
section 5: the cut (Q7, Q8, with N1, N3, N4); the failure convention (hosted
question 2 with L6); the file API and how a realization is selected (hosted
questions 1, 5, 6, 10); the crypto API (QC-a to QC-d); and four short ones
(hosted questions 3 and 8, S8, Q9). H3 is an L item that sits behind the third
group, so these are wanted by v0.2, when the road map makes its other cheap
breaking changes.

**Phase 1. Now; no decision needed; all in parallel; all S.**

1. H4 and C6: the hosted, `io`, hash, crypto and generator tests on both arm64
   hosts, failing on a skip. This is all of G1 for this stream. v0.2.
2. C17 and the diagnostic half of H8: a production build refuses a simulated
   realization. One rule in the front end. v0.2, because today it is a wrong
   program without a diagnostic.
3. C16, C18, C19; the text parts of H18 with the WASI sentence of `120-io.md`;
   N2. v0.2 or whenever.
4. H10's nightly campaign, with R1's nightlies.
5. If the Go archive keeps shipping in release archives: NET-08 (pin, scan)
   and NET-14 (drift check), whatever Q8 says about the promise.

**Phase 2. After the failure convention is decided.** H6 (M) in the library
and L6 (M, stream L) in the checker, in parallel. Then C3 (M) and the error
types of H3. H2 (S) after hosted question 3. NET-02's paragraph and its test
(M) after the S8 answer.

**Phase 3. After the file API is decided.** H8's mechanism (M), then H3 (L),
then H14 (M). Beside H3 once H8 exists: H11 (L), so that the simulated twin
has the reach of the native one, and H16 (M) if the owner wants it in 1.0.
H15 (M) waits on the language (A8); H17 (M) and H19 (M) wait on nothing.

**Phase 4. After the cut and the crypto API are decided.** C1 and NET-01 (S
each: rows and labels). C2 (S), then C5 (S) and the generator test moved
behind a package hook (it writes `reseed_counter` from outside today). C4
(S). C7 (M) after C6. C9's remainder. C15 (M) with S9. N1, N3, N4 are closed
by the same decision.

**Phase 5. Last among the API changes.** H7 (M, the rename) and H9 (M, opaque
records and effect names) touch every signature that phases 2 to 4 change, so
they go after them and before the snapshot. Then the `STABILITY.md` rows and
the API baseline of the stable set (S4). v0.5.

**Phase 6. After 1.0, or as Q7 to Q9 direct.** H13 (L). C10 (L), C11 (M),
C12 (M), C13 (L) then C14 (M), C20. NET-04 (L) and the rest of 3.3. NET-18
(L). H12 (L) with stream D.

**What runs in parallel.** Three tracks that share only the failure
convention: (a) files and simulation: H8, H3, H11, H14; (b) conventions and
names: H6, L6, C3, then H7, H9; (c) crypto and CI: C6, C7, C2, C4, C5, C9,
C15, H4, H10. Phase 1 is independent of all three.

**Critical path.** To G6: the file-API decision, H8 (M), H3 (L), H14 (M);
H6 and L6 must land before H3's signatures are final. By the road map's size
bounds that is up to three months of work after the decision, and it is the
only L item on the path unless Q9 is answered "yes", which adds H13 (L) and a
host ABI nobody has specified. To G7 for this stream: the cut and the failure
convention, then H6 and L6, then C3 and H3, then H7 and H9, then the rows. To
G1 for this stream: H4 and C6, two S items, blocked by nothing.

**Releases.**

| Release | This stream |
| --- | --- |
| v0.1.0 | Nothing gates the tag. The release notes owe the open high rows of this stream as known failures (hosted F2 in part, F3, F4, F7 in part; crypto F1 in part, F2, F3, F8; networking 1, 3 in part, 4) and the simulated-realization hazard. The archive ships `liboaknet.a`, so Q8 and NET-01's label are better answered before a tag names it. |
| v0.2 | Phase 0 answered. Phase 1 items 1 to 3 (G1; fail closed). H2. |
| v0.3, v0.4 | Nothing of this stream gates them. C13 would ride on stream E, H12 on stream D. |
| v0.5 | Phases 2 to 5: S2, S4, S6, S7, S8 for these packages; L6 and L9. G6 and G7 for this stream. |
| v1.0-rc | Oak OS and the database build against the hosted and `hash` packages for one cycle without a change. |
| after 1.0 | Phase 6. |

**Totals by size**, the 58 rows of section 3: S 25, M 23, L 9, and one that is
only a decision (N4). If Q7, Q8, Q9 and hosted question 7 are answered as
recommended, 33 rows are before 1.0 (S 18, M 13, L 2: H3 and H11) and 24 are
after it or outside the promise (S 7, M 10, L 7). The other way round, each
"yes" adds: Q9, one L (H13); keyed crypto in the promise, L 2 and M 3 (C10,
C13; C11, C12, C14) and an outside review; networking in the promise, L 3 and
M 6 at least (NET-04, NET-11, NET-18; NET-09, NET-10, NET-12, NET-13, NET-15,
NET-16), a third target it cannot reach, and N3.

## 5. Decisions needed

Road map numbers where they exist. "Hosted question n", "crypto question n"
and "networking question n" are section 8 of each report (26 questions; none
has a recorded answer). QC is this file's name for the crypto API decision,
which has no road map number.

### 5.1 The cut

**Q7. The standard-library cut, for these packages.**
- (a) As recommended: `hash` digests and OS entropy inside; the hosted
  command-line set inside; `crypto/*`, `random`'s place and `uuid` generation
  as QC decides; `sync` outside (threads are outside the promise). Costs the
  P0 items only. Breaks nothing that is not already scheduled.
- (b) Keyed cryptography inside. Adds C10, C11, C13, C14 and C12 before 1.0
  (two L, three M), official vectors for `crypto/*` at P0, and the outside
  review the report's evidence bar asks for. Freezes byte-view key APIs
  beside whatever typed keys come later.
- (c) No cryptography inside, `hash` included. Costs nothing here, and leaves
  Checkpoint and `examples/io/framecrc`, which import `hash` for CRC-32C, on
  an experimental package.
- Blocks: C1, the P0 set of C7, the size of C9, C10 to C14, C20, N1, N4.
- Recommendation: (a).

**Q8. Networking in the standard library.** The state the question now has
to start from: it is in `stdlib/net`, it ships in the release archive, and
`regex`, `net` and `net/mail` link the same Go archive.
- (a) Outside the promise, in the tree, marked `direction`, labelled as Go
  transport bindings. Costs NET-01 (S) and a row. Leaves a Go runtime in the
  archive users download; NET-08 and NET-14 are then owed anyway.
- (b) Outside the promise and out of the tree: its own module and version
  track, as the review recommended. Costs moving it back (it was `lib/rpc`),
  NET-15 for real (a per-target `link` form) and NET-17, which is obsolete
  only while the library is not a module. Removes the archive from releases
  and decides N4 by force: `regex` needs another body or leaves with it.
- (c) Inside the promise. Then NET-04 (critical at the review) and at least
  three L and six M items are before 1.0, the promise names a target it
  cannot reach (a Go archive cannot be a Wasm module), and N3 collides with
  G15 and G16.
- Blocks: NET-01, the standing of all of 3.3, N3, N4, what a release archive
  contains.
- Recommendation: (a) now, because it is one row and one paragraph, with (b)
  as the 1.x direction; and decide N4 in the same breath.

**N4. Where `regex` goes.** Outside with the archive; or inside, which needs
an Oak body (L). Recommendation: outside until it has one.

**N3 and crypto question 7. External provers for this stream.** Keep the TLC,
Lean and Tamarin jobs as research outside the required set, or restate the
models natively. Recommendation: out of the required set now (S); the three
`lib/net` models go to stream D's list of TLA+ modules "that are to be
claimed" only if Q8 is (c).

**Q9. Are hosted programs in the verified profile at 1.0?** Yes: H13 (L)
gates the release and needs a host ABI below libc on two systems. No: one
sentence in the release's evidence statement, and H13 is the first 1.x item.
Blocks H13 and what "verified" may be said to cover. Recommendation: the road
map's, no.

### 5.2 The failure convention

**Hosted question 2, with L6. One way for a host or library call to fail, and
whether a public error type may grow.**
- (a) `Result[T, E]` everywhere a call can fail, a marking that makes an
  error type open (a wildcard arm required outside its module), and the L6
  rule that a must-use result cannot be a bare statement. Costs H6 (M), L6
  (M), then C3 (M); every `Bool`, negative-count, sentinel and `Transfer`
  signature of the hosted packages changes once. The fix effort counted 49
  statements in the tree that the rule would report.
- (b) `Result` and open types without the L6 rule. Costs H6 only. Does not
  close crypto F2: a `Result` used as a statement is a discarded value, and
  since #1084 it compiles without a warning.
- (c) Keep the six conventions and document each. Costs nothing now. Freezes
  closed error sums, so a new host error is a major version, and freezes F2.
- Blocks: H6, C3, the error type of H3, the shape H7 renames, every hosted
  signature in the snapshot.
- Recommendation: (a). It is the one decision that most of this stream's
  signatures wait on.

### 5.3 Files and realizations

**Hosted questions 1 and 6. Is `io` the file API, and are paths strings or
directory capabilities?**
- (a) `io` stays the storage port (named for what it is, `stabilizing`), and
  a small file package is added over directory capabilities that the platform
  layer obtains. Costs H3 (L). WASI needs preopened roots anyway, and
  `75-standard-library.md` §12 already asks for capabilities.
- (b) The same package over path strings. Costs less to write and use; a
  capability parameter cannot be added after 1.0 without breaking every call.
- (c) `io` is the file API. Costs nothing; freezes "operation 1 creates" and
  a ring, a region and three requests for one read.
- Blocks: H3, H14, G6's only L item.
- Recommendation: (a).

**Hosted questions 5 and 10. How a realization is selected, and whether a
simulated one may be smaller.**
- (a) Module replacement for every OS-facing realization, chosen by the
  command: `oak test` takes the simulated one, `oak build` the native one,
  and building with a simulated one is a diagnostic. Costs H8 (M); makes
  `main` simulable; makes C17 a consequence.
- (b) Keep both patterns (values for process, streams, entropy, time, memory;
  `replace` for files and objects) and add only the diagnostic. Costs S.
  Leaves the edge loop in `main` outside every simulation.
- Same reach or smaller: same reach costs H11 (L); smaller is free and leaves
  the sentence of §12 ("the same contract") false.
- Blocks: H8, H11, H16, C17, the simulated half of H3's acceptance.
- Recommendation: (a) and the same reach, as the report says. Do the
  diagnostic now whichever way this goes.

**Hosted question 7. The command-line set, or the service set too?** The
service set adds sleep, signals, sockets and spawn: H16 (M), NET-18 (L) and
items nobody has written. Recommendation: the command-line set, with terminal
detection and the current directory from H16 if cheap.

### 5.4 The crypto API (QC)

The three findings the owner is asked about are one decision in four parts.
Nothing in them is about the primitives, which give the review's outputs at
the tip.

**QC-a. What a caller gets when a call that yields key material fails**
(F2: a dropped `Bool` leaves an all-zero key).

| Option | Costs | Breaks | Closes F2? |
| --- | --- | --- | --- |
| 1. The L6 rule, then `Result` or `Option` on `entropynative_*`, `crypto/*`, `hash.*_final` | M in the checker and formatter (stream L), M here | Every caller of those functions once; every bare statement that drops a must-use result (49 in the tree) | Yes |
| 2. `Result` without the rule | M here | The same callers | No: the `Result` can still be dropped |
| 3. Trap instead of returning failure | S | No signature; a host condition becomes a trap, against S5 ("read operations stop trapping") and against one failure convention | For entropy, yes; for an uninstantiated generator only if that traps too |
| 4. Keep `Bool` | Nothing | Nothing now. If `entropynative_fill` is in the promise it can never become `Result` | No |

Recommendation: 1, taken with 5.2.

**QC-b. Who holds generator and hash state** (F3: public, copyable
records).

| Option | Costs | Breaks | Closes F3? |
| --- | --- | --- | --- |
| 1. `pub(opaque)` on `Drbg`, `Sha256State`, `Blake3State`, `Xoshiro`, constructors exported | S | Field access outside the package: `entropynative.oak`, `entropysim.oak` and the generator test, which sets `reseed_counter`; any user code that reads a field | Reading and forging, yes; the layout leaves the API. Copying, no: `b[0] = a[0]` still builds and the copy replays the stream (my probe). An unseeded value still exists and needs a flag |
| 2. Opaque and not copyable: the state is a resource the language refuses to copy | M at least; waits on A8 and Q6, and on the spike NET-11 names | The value-passing hash API (`st = sha256_update(st, src)` is a copy by design) | Yes |
| 3. No caller-held secret state in the promise: hosted programs read the OS on every call (crypto question 2); `crypto/drbg` stays experimental for simulation and boards; option 1 for hash states and `Xoshiro` | S | As 1 | For promised code, yes by construction; F8 goes with it |

Recommendation: 3 with 1. It needs no language feature.

**QC-c. Which function is `uuid_v4`** (F1: predictable from one value).

| Option | Costs | Breaks |
| --- | --- | --- |
| 1. Leave both: `uuid_v4(Xoshiro)` and `uuid_v4_from_bytes` | Nothing | Nothing. The plain name stays the predictable one |
| 2. The plain names take the caller's bytes; the generator forms get a name that says deterministic | S | Every caller of `uuid_v4`, `uuid_v7`, `uuid_v7_monotonic` and the batch forms (five files in the tree name `uuid_v4(`; two of them are Oak sources outside `stdlib/uuid*`) |
| 3. Only parsing, formatting and the from-bytes forms are in the promise; the generator forms go with `random` | S | As 2 for promised code |

Recommendation: 2.

**QC-d. `random` and `uuid` in the flat prelude, and the name `random`**
(crypto question 8). Out with S1, which breaks every program that calls
`random_seed` or `uuid_v4` unqualified under `import(std)`; or stay, which
keeps the weak generator ambient. Recommendation: out, with S1.

Smaller crypto questions that ride on the above: one home for SHA-256 (crypto
question 3; `hash`, permanently); constant time as a language feature or a
convention with binary checks (question 5; only if Q7 is (b)); whether SP
800-90A conformance is a goal (question 6; if not, the documents say "the
construction of").

### 5.5 Short ones

| # | Question | Options | Blocks | Recommendation |
| --- | --- | --- | --- | --- |
| Hosted question 3 (L9) | What may `main` return, and what happens to a status outside 0..255? | `()` or `u8` only; or keep the integer types and reject or trap outside the range; or keep truncation | H2 | `()` or `u8`; if `i32` stays, a value outside 0..255 traps |
| Hosted question 8 | Drop the package-name prefixes now? | Rename with aliases for one 0.x release; or freeze `host.host_write_all` | H7; every new hosted name until then | Rename, after S1 |
| S8, networking question 5 | What effects may a callback perform? | A closed wide row (today's); no row on the general form plus a rowed variant; row polymorphism | NET-02; ordered containers (requests note R4); any callback-taking signature in the cut | The unrowed general form with a rowed variant, unless row polymorphism is planned before the freeze |
| Hosted question 9 | No time-zone database and no leap seconds in 1.0? | Yes, documented; or a zones package now | H17's text | Yes |
| Networking question 4 | More than one request at a time: threads in Oak, or an event-driven accept? | The second first; or wait for threads | NET-04 | The second, and only if Q8 keeps the library in view |
| Networking questions 2, 3, 7, 8 | Repository, a Go runtime in Oak processes, who owns security updates, the long-term source | Follow from Q8 | NET-08, NET-09, NET-17 | Answer with Q8 |

## 6. Risks and unknowns

- **A simulated world can ship.** Section 2. Until C17 and H8's diagnostic
  land, `replace io => iosim` or an import of `entropysim` in a product is
  silent, and the library's own comments say the opposite.
- **The one critical finding of these reports is in no re-run.** Networking 1
  (one idle client stops every server built on `http.serve`) and networking 4
  need the archive and a peer, so neither is a row of a verifier's table; the
  row counted as "not run" among the 191 is networking 6. By the source,
  finding 1 is as it was, in a library that has since moved into the standard
  library and into the release archive.
- **None of this stream's fixes has a CI verdict on `specification`.** The
  newest green run of `ci.yml` is at `ccdd88de` and of `wasm.yml` and
  `arm64-hosts.yml` at `8412ee9a` (both started 2026-11-28); #864, #880, `a371c0cf`,
  #892, `aa8283ba`, `6ba124e4` and `0b299995` are in none of them, and the
  last twelve runs of each workflow are eleven cancelled and one pending
  (`gh run list`, 2026-12-01 00:50). `TestHostWriteReportsFailure` has
  therefore never passed in a completed run of a workflow that names it.
  What stands behind the fixes is the fix effort's local gate, the two
  re-runs and tonight's probes.
- **`0b299995` passed no gate and is in no re-run.** It is a direct push of
  2026-11-30 22:36 that changes the `io` shim, the generator, HMAC, HKDF and
  adds about 900 lines of tests. Its behavior agrees with every probe run here; its
  tests were not run here. It has no row in the road map's landed log.
- **The surface is growing while the cut is open.** Since the review the
  library gained `stream`, `bufio`, `sync`, `syncnative`, `syncsim`,
  `uuidsecure`, `uuidshared`, `uuidsimd`, `net`, `net/mail`, `regex` and
  `glob`. The hosted ones follow the old conventions (prefixed names, a new
  failure type), so H6 and H7 get larger each week they wait.
- **The Go archive is in the product.** It is built by whatever `go`
  satisfies a floor when built by hand (NET-08), ships in the release
  archive, and three packages that are not transports link it (N4). A
  vulnerability in `net/http`, `crypto/tls` or quic-go is a vulnerability of
  an Oak release whatever `STABILITY.md` says about the promise.
- **WASI limits what "on the three targets" can mean.** A directory cannot be
  synced (F19 reproduces), a socket cannot be created, and the networking
  library cannot exist there. The G6 sentence needs its WASI exceptions
  written, or the acceptance of H3 fails on a tier-1 target by design.
- **C3 rests on a rule in another stream.** If L6 is declined, C3 has no
  cheap form: `Result` alone does not close the finding, and the alternatives
  are a trap or a typestate API.
- **"Not copyable" needs a language feature.** Opacity does not stop a copy
  (probe in section 3). If the owner wants F3's replay closed for a state the
  caller holds, C2 waits on A8 and Q6.
- **Two streams count the same work.** H12 is D4 seen from the test runner;
  C13 is stream E for five instructions; C15 is S9 for two packages; the L6
  rule is stream L's. The merge should count each once.
- **Sizes assume the decisions.** H3 is L with a capability design that
  touches every file signature; with path strings it is smaller, and with
  `io` declared the file API it is zero and G6's sentence is unmet.
- **The verified profile is slow where this stream meets it.** 82 s for a
  20-line program at the review; gating library crypto on three targets needs
  the shared verdict cache of B7 first.

## 7. Done since the review

Whole items first, then the parts of PARTLY rows that landed.

| ID | Item | By | How you know |
| --- | --- | --- | --- |
| A4 (X1) | String literal bytes without greedy hexadecimal escapes | `b0137e6d`, #857 | Landed log (A4). Verifier, `stdlib-text` 1: FIXED on every lane at `712782a3`. My run: `str_bytes("\0a")` exits 100; the `über 1é2 café` line builds and prints. |
| A17 (H1) | `host_write` writes to the named descriptor and reports failure | #864 | Landed log (A17). Verifier: F6 FIXED on three hosts, F1 checked in passing. My runs: closed stdout exits 1, read-only stdout 1, descriptor 4 receives 62 bytes and stdout none (darwin); `/dev/full` and closed stdout exit 1 (linux/arm64, container). `TestHostWriteReportsFailure` is in the tree and in `wasm.yml`'s list. Not run under Wasmtime (section 8). |
| A17 (H5) | The WASI page shim refuses what it cannot map | #880 | Landed log (A17). The guard is at `codegen/codegen.go:3671`; `TestPagesMappedAtTheEdge` asks for 4294967295 bytes (`host_capabilities_cli_test.go:711`). My run: the F5 module exits 0 under Deno's `node:wasi`. |
| A17 (H10), the example | `SimWalRecovery` | #881 | Landed log (A17). My run: 1000 cases of `SimWalRecovery` and of `SimWalEvents` at seed 11 pass. |
| C8 | The generator's test and its claim | `0b299995` | `TestE2ECryptoDRBGNistCAVP` (`compiler/e2e_crypto_test.go:341`) asserts the CAVP `COUNT = 0` output on the Oak generator, the 31-byte refusal, the 2^48 boundary and 65536 against 65537; generate and reseed after uninstantiate are in `TestE2ECryptoVolatileZero`. Read, not run. A 47-byte case belongs with C12. The test sets `reseed_counter` from outside the package, so C2 will move it. |
| L9 (H2), part | A missing `main`, a `main` with a parameter, a result with no status | #869 | Landed log (A13, L9); `90-backend.md` §3a; verifier F7 PARTLY FIXED. |
| S6 (H3), part | Read-only open of an existing file | `a371c0cf` | Verifier F2 PARTLY FIXED on three hosts. My runs with the verifier's probe: missing file error 1 and nothing created; `0444` file, `/etc/hosts`, a file on a read-only mount (linux/arm64) are read. |
| S6 (H3), part | Native paths to 4096 bytes; `EROFS` is `Access`; `stat` at 4 GiB and above | `0b299995` | My runs: a 73-byte path and a 297-byte path open; operation 1 on a read-only mount is port error 3 with errno 30 (it was 11); `stat` of a sparse file of 2^32 bytes completes with error 0 and a saturated result. The `120-io.md` text matches. Not in the landed log. |
| S7 (C9), the C lane | A wipe the optimizer keeps | `aa8283ba`, `0b299995` | Verifier, crypto F4: FIXED, 80 stores at `--opt 1` to `3`. Read: `volatile_zero` in `drbg.oak`, `hmac.oak`, `hkdf.oak`, `entropynative.oak`; `TestE2ECryptoVolatileZero`. |
| S7 (C4), part | `uuid` forms that take the caller's bytes; `uuidsecure` | #892 | Verifier, crypto F1: PARTLY FIXED. Read: `uuid.oak:140`, `:169`, `:255`; `uuidsecure.oak`. |
| S7 (C7), part | Ten BLAKE3 vectors, RFC 4231 and 5869 edge lengths | `0b299995` | Read: `compiler/e2e_wave7_stdlib_test.go:444`, `:525`. Not run. |
| S8 (NET-02), part | Handler rows that admit the library's own effects | `6ba124e4` | Landed log (S8); verifier, networking 2: FIXED. My run: the logging handler passes `oak vet`. |
| NET-03, part | Honest clauses on the report's externs and on the test doubles | `6ba124e4`, `e6ab8f66` | Landed log (S8, two rows). My runs: 5 and 2 `OAK-E0101`. |
| NET-06, part | Statuses above 16 no longer read as end of stream | `6ba124e4` | Verifier, networking 6: closed by reading and by the change's Go test; the exchange NOT RUN. Read at the tip: `wireCode`. |
| NET-15, part | The archive is found per target | the move into `stdlib/net` (`b3da74ac`) | Read: `compiler/sdk_archive.go`. |
| NET-17, the notices | Release archives carry third-party notices | #856 | Landed log (R). Read: `qualify-release.sh` checks `THIRD-PARTY-NOTICES.txt` for `liboaknet.a`. The rest of NET-17 is OBSOLETE while the library is not a module (it returns under Q8 (b)). |
| NET-11, NET-19, parts | Twelve opaque handle types; a certificate failure is `Unauthenticated` | direct pushes, not attributed | Read at the tip. |

## 8. Not determined

1. **C14: how many bodies of the hash and crypto call tree are unproven
   under `--verified` at the tip.** Not run: the same program took 82 s wall
   and 147 s of CPU at the review with an empty cache, and the brief rules
   out validations that may take gigabytes. Known by reading: HMAC, HKDF and
   the generator now call `volatile_zero`, which the native lane does not
   name.
2. **The host-gated test list at the tip.** `go run ./tools/hosttests` in
   list mode was refused by this session's permission layer. The verifier
   counted 312 gated tests at `712782a3`, none of them hosted. By `grep` at
   the tip, no hosted, `io`, hash or crypto test file calls a gate except the
   native SHA-256 and BLAKE3 tests, and `TestE2ECryptoVolatileZero` branches
   on the host OS, which the selector's stated rule may count.
3. **Whether the Go tests of `0b299995` pass** (`TestE2EWave7Stdlib*`, and
   `TestE2ECryptoDRBGNistCAVP`). No test suite was run. The `io` behaviors they
   name were run through probes; the crypto ones were read.
4. **Networking at run time**: NET-04, NET-05, NET-07, NET-12, NET-13,
   NET-19 and the exchange of NET-06. There is no `liboaknet.a` beside the
   tip compiler, and building one needs the Go toolchain and its module
   proxy. Their states are from the source.
5. **H1 and H5 under Wasmtime**, which their acceptance names. No Wasmtime
   here. H5 ran under Deno's `node:wasi` (mine), H1's descriptor case too
   (the verifier's). CI's Wasmtime job has no completed run on a commit that
   holds either fix.
6. **C9 on the native lane**: whether a body that calls `volatile_zero` is
   refused, left to the C backend or lowered. Not run.
7. **`syncnative` on wasip1 and on linux/arm64** (N1). Not built.
8. **The monotonic clock across a system sleep** (F15, SUSPECTED at the
   review). Not testable here.
9. **Which commit removed the link failure for simulated realizations.** Not
   bisected: the two compilers on hand (`69d33c94` and the tip) both build
   the program.
