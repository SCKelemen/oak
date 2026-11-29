# lib-networking: `lib/rpc` (gRPC, HTTP/1.1–3, TLS 1.2–1.3, TCP, UDP, QUIC)

Reviewer `lib-networking`. Snapshot `6152059b`; every reproduction was re-run with
`$OAK_HEAD` (`specification` @ `40d236d3`). `git diff 6152059b origin/specification`
is empty for `lib/rpc`, `examples/networking`, `.github/workflows/oak-libraries.yml`,
`modules/`, `cbuild.go`, `compiler/modules.go`, `testrunner/native.go` and spec chapters
83, 92 and 110, and the head compiler emits byte-identical binaries for the example
server and my TLS probe. **Every finding below reproduces at head; none is fixed.**

## Bottom line

1. **`lib/rpc` is a binding, not an implementation.** 487 lines of Oak (57 `c.extern`
   declarations and thin wrappers) sit on a 1,509-line Go shim that statically links
   361 Go packages, about 561,000 lines: Go's standard `net/http`, `crypto/tls` and
   `crypto/x509`, grpc-go 1.84.0, quic-go 0.62.0, x/net and protobuf-go. No protocol
   logic is written in Oak.
2. **"Protocol verification" in the commit title means tests.** No `oak prove` law, no
   `protocol` declaration, and no Lean, TLA+, Apalache, Stateright, Tamarin or Sail
   artifact covers the library (section A2).
3. **It builds, and its whole test target passes on this Mac at head.** That is the
   first evidence on a tier-1 target: CI runs it on linux/amd64 only, no workflow run
   exists for the commit that introduced it, and every later push run on `specification`
   was cancelled.
4. **TLS defaults are sound; the serving model is not.** Certificate, hostname, expiry
   and version checks behave correctly against OpenSSL peers. But one unauthenticated
   client that opens one request and sends nothing stops the server for everybody, for
   as long as it stays connected (finding 1).
5. **Recommendation:** keep it outside the 1.0 compatibility promise and outside any
   "verified" claim, relabel it as Go transport bindings, mark it `direction`, and
   preferably give it its own repository and version track (section A6).

## 1. Scope covered

**Read in full:** all 39 files under `lib/rpc` (3,652 lines), `examples/networking`,
`.github/workflows/oak-libraries.yml`, the three commits' changes outside `lib/rpc`
(`README.md`, `stdlib/source.go`, `docs/spec/110-testing.md`, `testrunner/native.go`),
`docs/spec/83-modules.md` §3.5–§4.6, `docs/spec/92-ffi.md` §1–§2.5.2,
`docs/spec/60-effects-allocation.md` §2–§2a, `docs/spec/112-protocols.md` §1 and §5,
`docs/spec/120-io.md` §1 and §6, `docs/spec/STABILITY.md`, and the compiler's link path
(`compiler/modules.go` `collectLinks`, `cbuild.go` `compileC`/`linkArguments`).
For defaults I read the pinned upstream sources: quic-go 0.62.0, grpc-go 1.84.0 and
Go 1.27.0's `net/http/internal/http2`.

**Ran** (on a private copy; the repository was not modified, `git status` is clean):

- `make native`, then built and ran the echo server and client; exercised the server
  with `curl` (HTTP/1.1, cleartext HTTP/2, HTTP/2 over TLS) and `grpcurl` (all four call
  shapes).
- Every step of `make -C lib/rpc test`, piecewise, with `$OAK_HEAD`: race-checked Go unit
  tests, the 3-second fuzz, the protobuf and networking Oak tests, the four mutants, the
  generator tests and the 52-second loopback integration test. All pass. `go vet` is clean.
- Fourteen probes of my own (listed in the appendix), each at snapshot and head.
- Cross-target builds (`linux/arm64`, `wasip1/wasm32`), `--link oak`, `--verified`,
  `oak mod api`, `oak mod pack`, and a consumer build from the module cache.

**How the Go side was built.** The machine's `go` is 1.26.0, so the library's
`go 1.27.0` line selects Go 1.27.0. I ran that toolchain from the existing module cache
(read-only) with private `GOMODCACHE` and `GOCACHE` under `$WORK`. Nine modules were
fetched from the Go module proxy; quic-go, qpack and x/crypto 0.54.0 were not in the
machine's cache, so the archive had not been built here before.

**Not done:** no `h2spec`, no gRPC interop suite and no independent HTTP/3 client (none
installed); the linux/arm64 executable was linked but not run (no user-mode QEMU); no
load or soak test; no `govulncheck` (not installed); I did not audit the upstream Go
libraries themselves; `stdlib/protobuf.oak` was read only as far as the tests use it.

**Conventions.** A bare Go file name (`transport.go`, `abi.go`, `network.go`,
`network_abi.go`, `record.go`, `record_abi.go`) is under `lib/rpc/native/`; `http.oak`,
`grpc.oak`, `rpctest.oak` and `netstream.oak` are under `lib/rpc/<package>/`. Upstream
paths are relative to the pinned module. After the review I removed the private Go build
cache to free disk; the private module cache is kept, so the archive rebuilds offline.

## A. Answers to the six assignment questions

### A1. What is Oak, what is native, which stacks

| Layer | Where | Size |
| --- | --- | --- |
| Oak API | `lib/rpc/{grpc,http,tls,tcp,udp,quic,netstream,rpcstatus,rpctest}` | 11 files, 487 lines; 57 extern declarations bind 54 symbols; 109 exported names (83 core, 14 in `rpctest`, 12 in `examples`) |
| Go shim | `lib/rpc/native/*.go` | 7 files, 1,509 lines (plus 598 lines of tests) |
| Generator | `lib/rpc/native/cmd/oak-rpc-gen` | 191 lines Go, uses `protocompile` |
| Linked Go code | inside `liboakrpc.a` | 361 packages, about 561,500 lines: standard library 221 packages (about 400,700 lines), nine third-party modules (about 160,100 lines) |
| Artifacts | built here | archive 39.6 MB (darwin/arm64), 49.3 MB (linux/arm64); echo server 17.7 MB against 0.4 MB for a plain Oak program; peak memory of a trivial run 15.0 MiB against 1.3 MiB |

Everything protocol-level is delegated. The Oak files convert strings and spans to
pointer-length pairs, call an export, and map a negative return value to a status code.

| Protocol | Implementation | Pin | License |
| --- | --- | --- | --- |
| TLS 1.2/1.3, X.509 | Go standard library `crypto/tls`, `crypto/x509` | none beyond `go 1.27.0` in `native/go.mod:3` (finding 8) | BSD-3-Clause |
| HTTP/1.1, HTTP/2 | Go standard library `net/http` | same | BSD-3-Clause |
| QUIC, HTTP/3 | `github.com/quic-go/quic-go` 0.62.0, `qpack` 0.6.0 | exact version and hash in `go.mod`/`go.sum` | MIT |
| gRPC | `google.golang.org/grpc` 1.84.0; server side through its experimental `Server.ServeHTTP` | exact | Apache-2.0, ships `NOTICE.txt` |
| Support | `golang.org/x/net` 0.57.0, `x/crypto` 0.54.0, `x/sys`, `x/text`, `google.golang.org/protobuf` 1.36.11, `genproto` | exact | BSD-3-Clause; `genproto` Apache-2.0 |
| Generator only | `github.com/bufbuild/protocompile` 0.14.1 | exact | Apache-2.0 |

Nothing is vendored into the repository; the modules are fetched at build time. A fact
that follows: every executable linked against the archive, and every archive produced by
`oak mod pack` (which contains the prebuilt `.a`), redistributes this third-party code in
binary form, and none of their notices travel with it today.

### A2. Evidence: which tool checked what

| Subject | What was checked | Tool |
| --- | --- | --- |
| `readMessage` (unary cardinality, bounded copy; `transport.go:272`) | 5 table cases; a fuzz target run for 3 seconds (51,058 executions here); 2 seeded mutants | Go `testing`, `go test -fuzz`, `tools/mutations.py` with `go test -overlay` |
| Request dispatcher (`transport.go:140`) | 5 scripted orderings: deadline before and after accept, cancel, shutdown, finish | Go `testing/synctest` virtual time. One schedule per scenario; this is not model checking |
| Test recorder and stub channel | unit tests | Go `testing` |
| Generator | golden file; compile and run generated accessors | Go `testing` plus `oak run` |
| `stdlib/protobuf.oak` (not part of this module) | 3 tests, one property (500 cases), one fuzz (1,000 cases), 2 seeded mutants | `oak test` |
| Echo handler | 4 tests and one property (100 cases), in process | `oak test` with `rpctest` |
| Wire behavior | Go gRPC client to Oak server; Oak client to a Go health server; HTTP 1.1/2/3 with TLS 1.2/1.3; raw TCP and TLS; UDP; QUIC | Go integration test (`-tags=integration`) |
| Anything | nothing | `oak prove`, `protocol` declarations, Lean, TLA+, Apalache, Stateright, Tamarin, Sail: **none is used for this library** |

Four qualifications. First, the README's "four implementation faults" are two edits to
`stdlib/protobuf.oak` and two to `readMessage` (`tools/mutations.py:49-52, 66-70`); no
other line of the library is mutation-tested. Second, both ends of every interoperability
test are the same Go libraries (grpc-go to grpc-go, `net/http` to `net/http`, quic-go to
quic-go), so they exercise the binding, not conformance. Third, the only independent peers
are the ones I added: `curl`/nghttp2, OpenSSL 3.6, and a 35-line raw HTTP/2 client.
Fourth, the only machine-checked statements that touch the library are the native
backend's per-body verdicts under `--native` (for example `rpcstatus.number` "proven equal
to its Oak body at the bit level", 118 BDD nodes). They validate code generation for the
Oak wrappers, not protocol behavior.

**What native checking would need**, smallest first:

1. *Finite laws under `oak prove`.* `from_native(0 - number(c)) == c` for the 17 codes,
   and "no status maps to the end-of-stream sentinel". The second is false today
   (finding 6); a law would have caught it.
2. *Handle lifecycles as resource protocols.* Oak already has the mechanism
   (`112-protocols.md` §5 `resource`/`via`, §5a typestate-indexed handles, terminal-state
   obligations in `50-borrowing.md` §9). The library uses none of it: every handle is a
   copyable `struct { id: i64 }`, and misuse is detected at run time by a Go map lookup
   or not at all. A declaration of this shape (a sketch after §5's grammar, not compiled)
   would turn "handler returned without responding", double `respond`, use after `close`
   and leaked streams into compile errors:
   ```oak
   RequestLife: protocol = {
     resource Request
     initial Accepted
     header:  Accepted -> Accepted via response_header(borrowed req)
     respond: Accepted -> Done     via respond(consumed req)
   }
   ```
   It needs a spike to confirm that `via` contracts hold for handles minted by an extern
   and returned inside `Result`, across packages, and through a function-typed parameter.
3. *Call shapes in types.* The generator returns the same `grpc.Stream` for all three
   streaming shapes (`examples/svc_echo/service.oak:21-33`). Four protocols, or one
   state-indexed stream type, emitted per method.
4. *The dispatcher.* It is Go. Either move the state machine into Oak as a `protocol`
   (Queued, Accepted, Completed, Cancelled, Expired) and derive its checks, or keep it in
   Go and feed a conformance monitor (`112-protocols.md` §2c) across the boundary.
5. *The wire protocols.* They cannot be checked natively while they are Go. In Oak they
   would need sockets on the IO port (`120-io.md` §6 calls that "the second design"),
   AEADs, key exchange, signature verification and X.509 (`stdlib/crypto` holds only
   `drbg`, `hkdf`, `hmac`, `subtle`), HPACK and QPACK, the HTTP/2 and QUIC state machines
   as `protocol` declarations, and a native replacement for the Tamarin projection for the
   TLS 1.3 handshake. That is a multi-month effort per protocol.
6. *Effects at the boundary.* An extern's effects are asserted, not checked. Finding 3
   shows the assertion is wrong here; the audit manifest that `92-ffi.md` §2.3 mentions
   is the native answer.

Speed, since the direction asks for it: a linked Go runtime forces one fresh process per
test case (`testrunner/native.go:282`), so the 104 networking cases take 8.5 to 14.4 s.
With an empty build cache the echo client builds in 4.0 s against 2.9 s for a plain
program; the archive, which is re-read and hashed on every build, accounts for about 1.1 s.

### A3. Security review summary

| Question | Answer | Evidence |
| --- | --- | --- |
| Chain, hostname, validity, key usage | enforced by Go for all four client entry points; no skip-verify path exists | `network.go:41-63`; probe table in section 2 |
| Revocation | none (Go checks neither CRL nor OCSP); not configurable | by design of `crypto/tls` |
| Versions | minimum TLS 1.2 on client and server; QUIC and HTTP/3 are 1.3 only; `.Tls12` caps a client at 1.2 | `network.go:42,169-173`; probes |
| Downgrade | no fallback logic in the library; a client pinned to 1.3 fails against a 1.2-only server | probe case 6 |
| Ciphers | Go defaults, not configurable; TLS 1.2 still accepts ECDHE-ECDSA-AES128-SHA (CBC, SHA-1) | finding 15 |
| Key schedule, randomness | Go's `crypto/tls` and `crypto/rand`; nothing is taken from Oak | by reading |
| Client authentication | none: no client certificates, no request metadata on RPCs, no peer address | gap G1; probe |
| Content-Length versus Transfer-Encoding | Go's rules: both present means chunked wins and Content-Length is dropped; differing lengths 400; unknown codings 501 | probe table in section 2 |
| Header limits | 1 MiB for HTTP/1.1, HTTP/2 and HTTP/3 (Go default); a 1 MiB header value is accepted. gRPC clients accept 16 MiB of response headers | `transport.go:120`; `grpc internal/transport/defaults.go:47` |
| HPACK and QPACK | Go's decoder under the header-list limit; qpack 0.6.0 has no dynamic table | upstream source |
| HTTP/2 streams, rapid reset | 250 streams per connection; Go's reset mitigation is present | `net/http/internal/http2/server.go:61, 2252` |
| QUIC amplification, validation, Retry | the 3x limit is enforced by quic-go; Retry is never sent because the listener is created with a nil config | `network_abi.go:234`; quic-go `transport.go:113-122` |
| gRPC limits and timeouts | 4 MiB each way; clients must pass a deadline; **servers have none** | `transport.go:27,111,255`; finding 1 |
| Memory per connection | bounded by Go defaults (1 MiB HTTP/2 receive buffer per connection and per stream, 6 MB per QUIC stream, 15 MB per QUIC connection); **the number of connections and of waiting requests is unbounded** | `net/http/internal/http2/config.go:55-60`; finding 1 |

### A4. Build story

`make -C lib/rpc native` works on this Mac: 8.4 s including the module download,
producing `native/liboakrpc.a`. It needs Go 1.27 or newer (fetched automatically when the local
`go` is older), a C compiler for cgo, `make`, and network access to the Go module proxy
on the first build. The echo server and client then build in 3.5 s each and run over
loopback; `curl http://127.0.0.1:50051/healthz` and all four `grpcurl` calls from the
README work as documented. Building an example without the archive fails closed with
`OAK-M0112 ... link native/liboakrpc.a: ... no such file or directory`, which does not
say how to produce it. Other targets: finding 4.

### A5. What the first non-standard-library module shows about the module system

- **The mechanism exists and is specified.** `oak.mod` lists `link native/liboakrpc.a`
  and two `framework` lines (`lib/rpc/oak.mod:3-5`). `83-modules.md` §4.6 and `92-ffi.md`
  §2.3 specify them; the loader checks containment, the archive's bytes enter the build
  cache key, and the arguments reach the C compiler as argv.
- **A module ships a prebuilt binary, never a build.** `link` takes a static archive or
  object. There is no build step and no source form. That is a sound supply-chain
  default, but the archive here is the output of a Go toolchain that the manifest cannot
  describe.
- **One path for every target.** `link` is unconditional. With the darwin archive in
  place, `oak build --target linux/arm64` passes it to the linker anyway and fails with
  26 `undefined symbol: oak_...` errors and no mention that the archive is for another
  target. A published module therefore serves exactly one target.
- **Third parties: only as a same-host binary.** The module is unversioned, so
  `oak mod pack` refuses it. With a `version 0.1.0` line added to a copy, it writes an
  11.6 MB archive of 56 members including the 39.6 MB host `.a`, the Go sources and the
  tests. Unpacked into `$OAKMODCACHE`, a consumer with no `replace` line builds and links
  on the same host. A consumer on another platform gets the undefined-symbol failure.
- **Linked modules leave the verified path.** `oak build --link oak` refuses ("an extern
  binding to oak_http_client; a natively linked program has no C to provide it") and
  `--verified` exits 1 after listing the externs and string parameters it leaves to C.
- **A Go archive is a heavy and exclusive guest.** It adds 17 MB, a garbage collector,
  runtime threads started before `main`, and signal handlers to every importing program;
  forked children lose the runtime, which the test runner already works around; and two
  modules that each ship a Go archive would bring two Go runtimes into one process
  (SUSPECTED: duplicate symbols at link; confirm by linking two c-archives).
- **The effect system meets its first callback API and does not fit** (findings 2, 3).

### A6. Recommendation for 1.0

- **Promise:** outside. Mark it `direction` in `STABILITY.md`. Fixing findings 1 to 4 and
  settling the freeze risks in section 4 each changes the public surface.
- **Label:** "Go transport bindings for Oak (experimental)". The root README's
  "provides Oak gRPC clients and servers, HTTP/1.1–3, TLS 1.2–1.3" and the commit's
  "with protocol verification" should say what is bound and what was tested.
- **Location:** a separate repository with its own module path and 0.x version, consumed
  through `oak mod pack` and `oak mod download` exactly as a third party would. That
  keeps a 561,000-line unverified dependency and its release cadence (quic-go is 0.x;
  grpc-go's `ServeHTTP` is experimental) out of the language's promise, and makes the
  module system prove itself. Keep a small C-archive fixture in the main repository for
  `link` conformance. If it stays in the repository, keep it out of the root README's
  feature list.
- **Evidence before any promise on it:** finding 1 fixed with regression tests; CI green
  on darwin/arm64 and linux/arm64 on the default branch; `h2spec`, the gRPC interop
  suite, an independent HTTP/3 peer and an OpenSSL matrix; fuzzing of every export;
  pinned toolchain with a vulnerability gate; handles as resource protocols with terminal
  obligations; audited effect clauses; a sealed API snapshot.
- **Native track:** TCP and UDP need no Go. A few hundred lines of Oak over libc sockets
  on the IO port would run on every native tier-1 target with honest effects and a
  simulated realization, and belongs in the standard library's planned `net`.

## 2. What is solid

Only things I checked.

- **Client TLS verification.** An Oak program calling `tcp.dial_tls` against
  `openssl s_server`, and `quic.dial` against the library's own listener. `00` is success,
  `14` is `Unavailable`:

  | Case | Result |
  | --- | --- |
  | good certificate, pinned as root | 00 |
  | same server, system roots | 14 |
  | certificate for another host name | 14 |
  | expired certificate | 14 |
  | certificate with client-auth usage only | 14 |
  | `.Tls13` against a server limited to TLS 1.2 | 14 |
  | `.Tls12` against a server limited to TLS 1.3 | 14 |
  | server limited to TLS 1.1 | 14 |
  | server limited to TLS 1.2, `.Negotiate` | 00 |
  | good server, a different certificate as root | 14 |
  | QUIC: good; wrong host; expired; ALPN mismatch; system roots | 00; 14; 14; 14; 14 |

- **Server TLS**, probed with `openssl s_client`: TLS 1.3 by default with ALPN `h2`;
  TLS 1.0 and 1.1 refused with `protocol_version`; CBC-SHA256 refused; `Alt-Svc`
  advertises HTTP/3 on the same port.
- **Bounds.** Every export that writes to Oak memory checks the length first
  (`abi.go:97-100, 168-171, 301-304, 366-369`; `network_abi.go:195-199`;
  `transport.go:280-293`). A failed read leaves the destination untouched.
- **Binding signatures.** I compared all 57 Oak extern declarations with the generated
  `liboakrpc.h`: 54 symbols, no mismatch, no export without a binding. Nothing checks
  this automatically (work item NET-14).
- **No retained pointers on the paths I traced.** gRPC sends, unary calls and HTTP
  fetches copy first (`abi.go:162, 234`; `network.go:112`); server operations run while
  the Oak caller is blocked on the acknowledgement (`transport.go:171-181`); Go 1.27's
  HTTP/2 server encodes DATA frames before `Write` returns
  (`net/http/internal/http2/server.go:1168-1174`).
- **Handle hygiene.** Identifiers are never reused (`transport.go:56-65`); a stale or
  wrong-kind handle yields `FailedPrecondition`; Go never calls back into Oak, so Oak
  code never runs on a Go thread.
- **HTTP/1.1 framing**, raw requests against the echo server: Content-Length with
  `Transfer-Encoding: chunked` is framed as chunked and the pipelined request is
  answered; two different Content-Length values get 400; `xchunked` and
  `chunked, identity` get 501; a space before the colon gets 400.
- **Dependency pinning** by exact version and hash, in a nested Go module that leaves the
  compiler's own `go.mod` untouched.
- **The module mechanism** fails closed, keys the cache on the archive's bytes, and the
  test runner detects a linked Go runtime.

## 3. Findings

`$WORK` is `probes/lib-networking`.
All are **CONFIRMED** unless a sentence says SUSPECTED, and all reproduce at head.

### 1. One idle client stops every server built on `http.serve`; waiting requests pile up without bound

**Status: CONFIRMED. Reproduces at head.**

**Severity: critical** (remote denial of service; availability only).

`http.serve` runs one handler at a time (`lib/rpc/http/http.oak:52-65`). A handler's read
blocks in Go until the peer sends or leaves: `readMessage` has no deadline
(`transport.go:272-294`), and the server sets only `ReadHeaderTimeout` and `IdleTimeout`
(`transport.go:120`). Every other request waits at `s.incoming <- id`
(`transport.go:147`) with no queue limit and no connection limit.

```sh
oak build -o echo-server lib/rpc/examples/server && ./echo-server &
curl -s -o /dev/null -w '%{http_code} %{time_total}s\n' --max-time 5 http://127.0.0.1:50051/healthz
#   200 0.000425s
sleep 12 | grpcurl -plaintext -import-path lib/rpc/examples -proto echo.proto -d @ \
    127.0.0.1:50051 oak.echo.v1.Echo/Chat &          # opens a stream, sends nothing
sleep 1.5
curl -s -o /dev/null -w '%{http_code} %{time_total}s\n' --max-time 5 http://127.0.0.1:50051/healthz
#   curl: (28) Operation timed out after 5003 milliseconds with 0 bytes received
grpcurl -plaintext -max-time 3 -import-path lib/rpc/examples -proto echo.proto \
    -d '{"text":"x"}' 127.0.0.1:50051 oak.echo.v1.Echo/Unary
#   ERROR: Code: DeadlineExceeded
```

Service resumes when the idle client leaves. A long stream is not required: a raw HTTP/2
client that sends only the request headers of the *unary* method (about 60 bytes,
`$WORK/scripts/h2_headers_only.py`) has the same effect, and the server answers it with
nothing but SETTINGS and WINDOW_UPDATE. While stalled, 3,000 further connections with
complete requests were all accepted, none was refused or answered, and the server grew
from 15.5 MiB to 82.9 MiB (`$WORK/scripts/pileup.py`).

The README says "a long stream occupies that loop until its handler returns"
(`lib/rpc/README.md:149-151`), which presents this as a property of the application's
streams, not as something any peer can do. A search of `stdlib/` for `pthread_create`
and `thrd_create` finds no thread-creation binding, so `http.accept` does not let an
application work around it.

### 2. A handler that logs, allocates, reads a file or draws entropy cannot be served

**Status: CONFIRMED. Reproduces at head.**

**Severity: high** (blocks users; freezes into the signature).

`http.serve`, `rpctest.run`, `rpctest.unary` and `rpctest.http_call` take
`(Request) -> rpcstatus.Code effects { Os.Syscall, Thread.Block }`
(`http.oak:53`, `rpctest.oak:43, 64, 74`). The row is closed and Oak has no effect
polymorphism, so any other effect is rejected. The standard library's printing function
carries `Host.Write` (`stdlib/host.oak:42`).

```oak
write_out: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long effects { Host.Write } = c.extern("write")
logging: (req: http.Request): rpcstatus.Code {
  line: []u8 = str_bytes("request\n")
  _ = write_out(c.Int(2), c.span_of(line))
  http.text(req, u32(200), "ok\n")
}
run: (server: http.Server): i32 {
  code: rpcstatus.Code = http.serve(server, logging)
  i32_bits_u32(rpcstatus.number(code))
}
```
```text
error[OAK-E0105]: main.oak:16:45: run: the value for parameter handler of
github.com/sckelemen/oak/lib/rpc/http.serve, whose type allows effects
{ Os.Syscall, Thread.Block }, performs Host.Write: logging -> write_out
```

The same function passed to a parameter typed `(u32) -> u32` with no row is accepted
(`$WORK/probes/unrowed`). This is the first callback-taking library API in the tree, and
the choice between a closed row, a wide row, no row, or row polymorphism has to be made
before any such signature is frozen, in the standard library as well.

### 3. The externs declare fewer effects than they perform, so `forbids` and `steady` pass falsely

**Status: CONFIRMED. Reproduces at head.**

**Severity: high** (a checked guarantee is void for every dependent; correcting it later
breaks callers).

All 57 externs declare `Os.Syscall`, some with `Thread.Block`. The Go side also allocates
on a garbage-collected heap on every call (`abi.go:162, 234`; `transport.go:35`), reads
files (`network.go:53, 165`) and writes to standard error (finding 13). The spec says
effects "enter a program only through declared externs" and that a clause on an extern is
the author's assertion (`60-effects-allocation.md` §2). This compiles:

```oak
steady_send: (stream: grpc.Stream, message: []u8): rpcstatus.Code
    forbids { Memory.Allocate, Host.Read, Host.Write } = grpc.send(stream, message)
no_files: (): Bool forbids { Memory.Allocate, Host.Read, Host.Write } =
    http.listen_tls("127.0.0.1:0", "cert.pem", "key.pem") ? | .Ok(s) => true | .Err(e) => false
```
```text
Built . -> .../bin/effalloc
```

Adding the missing effects later makes such callers, and every handler row, fail to
compile, so the clauses have to be right before a freeze.

### 4. The library cannot be built or tested on tier-1 targets other than the build host

**Status: CONFIRMED (the linux/arm64 executable was linked, not run). Reproduces at head.**

**Severity: high.**

- **Wasm:** `oak build --target wasip1/wasm32` fails at link with
  `undefined symbol: oak_rpc_accept`. A Go c-archive cannot target Wasm, so the library
  cannot exist there in this form.
- **linux/arm64:** `make native` has no cross recipe. The obvious attempt
  (`GOOS=linux GOARCH=arm64 CC="zig cc -target aarch64-linux-musl" go build -buildmode=c-archive`)
  prints no error and leaves a 96-byte archive, because the Go linker calls the host
  `ar`. Adding `-ldflags=-extar=<a wrapper around zig ar>` produces a 49.3 MB archive,
  and `oak build --target linux/arm64` then links a 32.5 MB static musl executable. It
  has never been run, here or in CI.
- **CI:** one job on `ubuntu-latest`, which is linux/amd64 (`oak-libraries.yml:16`).
  `gh run list --commit c627dfb0` returns no run at all. Every push run on
  `specification` for `ccdd88de`, `6152059b`, `2c9142b8`, `f1f963e1` and `40d236d3` shows
  `cancelled`. The only completed run that contains the library is pull-request run
  46197800126 on `sam/v1-roadmap` (success; this step took 2 min 41 s).
- **darwin/arm64:** my local run is the only evidence.

### 5. An HTTP/1.1 client that half-closes after sending gets 503 in 60% of requests

**Status: CONFIRMED. Reproduces at head.**

**Severity: medium.**

Go cancels an HTTP/1.x request's context when the client's sending side reaches
end-of-file. The dispatcher treats that as fatal, both before the handoff and while
waiting for operations (`transport.go:146-158, 173-180`), and `ServeHTTP` then writes
`503 server unavailable` (`transport.go:136-138`). `nc`, simple health checkers and
HTTP/1.0-style clients behave this way.

```python
import socket, collections                      # $WORK/scripts/halfclose.py
seen = collections.Counter()
for _ in range(200):
    s = socket.create_connection(("127.0.0.1", 50051)); s.settimeout(5)
    s.sendall(b"GET /healthz HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n")
    s.shutdown(socket.SHUT_WR)                  # omit this line for the control
    seen[s.recv(4096).split(b"\r\n")[0].decode()] += 1; s.close()
print(dict(seen))
```
```text
with shutdown:      {'HTTP/1.1 503 Service Unavailable': 120, 'HTTP/1.1 200 OK': 80}
without shutdown:   {'HTTP/1.1 200 OK': 200}
plain Go net/http server, same settings, with shutdown: {'HTTP/1.1 200 OK': 200}
```

### 6. A server that ends a stream with gRPC status 17 makes the Oak client report a clean end of stream

**Status: CONFIRMED. Reproduces at head.**

**Severity: medium** (an aborted stream is reported as complete).

The native layer returns the negated status code and uses `-17` for end of stream
(`transport.go:47-53`). grpc-go passes the peer's numeric `grpc-status` through unchanged
(`internal/transport/http2_client.go:1557-1564`), and `grpc.receive` maps `-17` to `.End`
before looking at errors (`lib/rpc/grpc/grpc.oak:48-49`).

Server (Go, built against grpc-go 1.84.0): each method reads one message, sends one, then
returns the status whose number follows `/C` in the method name.

```go
type raw struct{}                               // pass serialized bytes through, as the library does

func (raw) Name() string                  { return "proto" }
func (raw) Marshal(v any) ([]byte, error) { return *v.(*[]byte), nil }
func (raw) Unmarshal(d []byte, v any) error { *v.(*[]byte) = append([]byte(nil), d...); return nil }

func main() {
	ln, _ := net.Listen("tcp", "127.0.0.1:50941")
	s := grpc.NewServer(grpc.ForceServerCodec(raw{}), grpc.UnknownServiceHandler(func(_ any, st grpc.ServerStream) error {
		m, _ := grpc.MethodFromServerStream(st)
		code, _ := strconv.Atoi(m[strings.LastIndex(m, "/C")+2:])
		var in []byte
		_ = st.RecvMsg(&in)
		out := []byte("partial")
		_ = st.SendMsg(&out)
		return status.Error(codes.Code(code), "stream aborted by server")
	}))
	_ = s.Serve(ln)
}
```

Client (Oak; prints 001 for `.End`, 002 for `.Message`, 100 plus the code for `.Failed`):

```oak
kind: (r: grpc.Received): u32 = r ? | .End => u32(1) | .Message(n) => u32(2) | .Failed(e) => u32(100) + rpcstatus.number(e)
probe: (channel: grpc.Channel, method: string): Result[Bool, rpcstatus.Code] {
  stream: grpc.Stream = try grpc.server_stream(channel, method, str_bytes(""), u32(3000))
  buf: [16]u8
  report(kind(grpc.receive(stream, span(&buf))))
  report(kind(grpc.receive(stream, span(&buf))))
  grpc.close_stream(stream)
  .Ok(true)
}
```
```text
/probe.P/C13:  002 113        message, then Failed(Internal)
/probe.P/C17:  002 001        message, then End
unary C17:     102            Failed(Unknown)
```

Full sources: `$WORK/probes/status17/main.oak` and `$WORK/probes/status17/server/main.go`.

### 7. After `http.read_body` reports a too-small buffer, a retry returns the unread tail as a complete body

**Status: CONFIRMED. Reproduces at head.**

**Severity: medium** (silent truncation on the natural "retry with a bigger buffer" path).

The read consumes `min(capacity, 4 MiB) + 1` bytes before failing (`abi.go:93-98`), and
nothing records that the body is spoiled. The README does not say what a short buffer does
for bodies.

```oak
twice: (req: http.Request): rpcstatus.Code {
  small: [4]u8
  first: Result[u32, rpcstatus.Code] = http.read_body(req, span(&small))
  first_code: u32 = first ? | .Ok(n) => u32(0) | .Err(e) => rpcstatus.number(e)
  second: Result[u32, rpcstatus.Code] = http.read_body(req, span(&small))
  value: []u8 = view(&small)
  second ?
    | .Ok(n) => http.respond(req, u32(200) + first_code, "text/plain", subslice(value, u32(0), n))
    | .Err(e) => http.text(req, u32(500), "second read failed")
}
TestRetryAfterOverflowReturnsTail: (): () {
  out: [8]u8
  r: Result[rpctest.Response, rpcstatus.Code] = rpctest.http_call(twice, "POST", "/x", str_bytes("01234567"), span(&out))
  tail: Bool = r ? | .Ok(reply) => reply.status == u32(208) && reply.size == u32(3) && out[0] == u8(53) && out[1] == u8(54) && out[2] == u8(55) | .Err(code) => false
  test_check(tail, u32(301))
}
```
```text
PASS .../probes/bodytail/TestRetryAfterOverflowReturnsTail      (snapshot and head)
```

Status 208 with body `567`: the first read failed with `ResourceExhausted`, the second
succeeded with the last three of eight bytes.

### 8. The security-critical Go code is built with whatever Go satisfies a floor, here four patch releases behind

**Status: CONFIRMED. Unchanged at head.**

**Severity: medium.**

`lib/rpc/native/go.mod:3` says `go 1.27.0` and has no `toolchain` line; `Makefile:6` runs
plain `go build`. On this machine that selects Go 1.27.0 (2026-08-18), while the
repository root selects 1.27.1, CI pins 1.27.1 (`oak-libraries.yml:21`), and 1.27.4
(2026-11-02) is already in the local cache. Between 1.27.0 and 1.27.4, ten non-test files
of `net/http` differ, including the HTTP/2 server's flow-control error handling and HPACK
table-size handling, and three of `crypto/x509`, including `verify.go`. I did not classify
those changes. There is no vulnerability scan and no update policy.

### 9. The gRPC server depends on an upstream API marked experimental and removable

**Status: CONFIRMED by reading the pinned upstream source. Unchanged at head.**

**Severity: medium.**

Every inbound RPC goes through `s.rpc.ServeHTTP(w, r)` (`transport.go:133`). grpc-go
1.84.0 documents it as "EXPERIMENTAL and may be changed or removed in a later release"
and says it "does not support some gRPC features available through grpc-go's HTTP/2
server" (`server.go`, the comment on `ServeHTTP`). quic-go is a 0.x module.

### 10. Timeouts: zero means "already expired", there is no "no deadline", and the server side has none

**Status: CONFIRMED. Reproduces at head.**

**Severity: medium** (and a freeze risk).

- `timeout_ms = 0` yields `DeadlineExceeded` even for a dial to a live local listener
  (`transport.go:257-259`, `network.go:177`; `$WORK/probes/misc`).
- The value passed to `grpc.open_stream` bounds the whole life of the stream, not the
  open (`abi.go:184-190`). A `u32` of milliseconds caps a stream at 49.7 days.
- `http.accept`, `tcp.accept`, `http.read_body`, `http.respond`, and server-side
  `grpc.receive`, `grpc.send` and `grpc.read_unary` take no timeout at all.

### 11. Packaging: unversioned, one path for all targets, a host binary inside the archive

**Status: CONFIRMED. Reproduces at head.**

**Severity: medium.** Evidence in A5: `oak mod pack` refuses ("oak.mod declares no
`version`"); `link` is unconditional; the cross-target failure is a list of undefined
symbols; a packed copy carries the 39.6 MB host archive. The README tells users to write
`require github.com/sckelemen/oak/lib/rpc 0.1.0` (`lib/rpc/README.md:43`) for a module that
declares no version; it works only because `replace` skips the check.

### 12. The commit title and READMEs claim more than was done

**Status: CONFIRMED. Unchanged at head.**

**Severity: medium**, given that verification is the stated point of v1.

"With protocol verification" (commit `c627dfb0`) and "provides Oak gRPC clients and
servers, HTTP/1.1–3, TLS 1.2–1.3, TCP, UDP, and QUIC" (root `README.md:243-248`) read as Oak
implementations with verified protocols. The delegation to Go is stated once, at the
bottom of `lib/rpc/README.md` (lines 201-203). "Executes Go coverage-guided fuzzing" is
three seconds on one 20-line function; "seeds four implementation faults" is section A2's
first qualification.

### 13. Peers can write to the application's standard error; process environment changes behavior

**Status: CONFIRMED for the log lines; the environment items are SUSPECTED. Reproduces at head.**

**Severity: low.**

Go's HTTP server logs failed handshakes to standard error, and Oak has no hook. Three
OpenSSL probes produced:

```text
2026/11/29 00:30:54 http: TLS handshake error from 127.0.0.1:56819: tls: no cipher suite supported by both client and server; client offered: [c023]
2026/11/29 00:30:54 http: TLS handshake error from 127.0.0.1:56824: tls: client offered only unsupported versions: [302 301]
```

SUSPECTED, from upstream code and not reproduced: gRPC channels honor `HTTPS_PROXY`
(`grpc internal/resolver/delegatingresolver/delegatingresolver.go:41-42`) while the HTTP
client ignores proxies (`network.go:88`); `GODEBUG` and, on Linux, `SSL_CERT_FILE` change
TLS behavior and the trust store; with `-tags netgo` name resolution on macOS bypasses the
system resolver. Confirm with a non-loopback target and a proxy listener.

### 14. Every client failure is `Unavailable`

**Status: CONFIRMED. Reproduces at head.**

**Severity: low.** Untrusted certificate, wrong host, expired certificate, version
mismatch and connection refused all return code 14 (probe table, section 2). gRPC treats
`Unavailable` as retryable, so a possible interception looks like a transient outage, and
the application has no detail to log.

### 15. TLS 1.2 accepts a CBC SHA-1 suite; nothing about TLS is configurable

**Status: CONFIRMED. Reproduces at head.**

**Severity: low.** `openssl s_client -tls1_2 -cipher ECDHE-ECDSA-AES128-SHA` completes a
handshake with the Oak server. This is Go's default. The library exposes no cipher, curve,
revocation, session or certificate-reload setting (`network.go:164-175`).

### 16. Test fixtures and examples are part of the production module and binary

**Status: CONFIRMED. Reproduces at head.**

**Severity: low.** `oak mod api` lists `rpctest` (14 names), `grpc.test_unary_channel`
and the four `examples/*` packages as packages of the module. The archive links
`net/http/httptest` and exports eleven `oak_rpctest_*` symbols into every program
(`record.go:10`, `record_abi.go`).

### 17. `http.header` returns only the first of repeated header fields

**Status: CONFIRMED by reading. Unchanged at head.**

**Severity: low.** `abi.go:292-296`. A handler cannot see a second `Authorization`,
`Cookie` or `X-Forwarded-For` field.

### 18. Handles can be minted by application code

**Status: CONFIRMED. Reproduces at head.**

**Severity: low** (encapsulation; freeze risk F3). `http.Request` and `netstream.Stream`
are transparent (`http.oak:6`, `netstream.oak:5`), so
`netstream.read(netstream.Stream { id: i64(424242) }, ...)` compiles and reaches the
native table (`$WORK/probes/misc`). The API snapshot records their layout.

## 4. Freeze risks

Each is a decision; none applies if the library is outside the promise (F1).

| # | Surface | Why it hurts to keep | Recommendation |
| --- | --- | --- | --- |
| F1 | Whether `lib/rpc` is covered by 1.0 | everything below | No. Mark `direction`. |
| F2 | Module path `github.com/sckelemen/oak/lib/rpc` | named "rpc", contains HTTP, TLS, sockets and QUIC; lower-case while the Go module is `SCKelemen`; a path cannot be renamed compatibly | Choose the path when it gets its own repository. |
| F3 | Handles as copyable `struct { id: i64 }`, two of them transparent | moving to linear resources later breaks every caller | Decide now whether handles are resources with protocols (A2 item 2). |
| F4 | Two error conventions | `send`, `finish`, `respond`, `close_send` and the header setters return `rpcstatus.Code` including `Success`, so `try` does not work on them; the rest return `Result` | One convention: `Result[T, Code]` everywhere. |
| F5 | Handler type and its effect row | finding 2 | Decide the callback effect contract for all library APIs. |
| F6 | Effect clauses on the externs and wrappers | finding 3 | Audit before freezing. |
| F7 | `timeout_ms: u32`, zero meaning expired | finding 10 | A duration type or an explicit "none"; reject zero. |
| F8 | `tls.Version = Negotiate, Tls12, Tls13`; `http.Protocol`; `Response.protocol` and `tls_version` as bare numbers | a new protocol version adds a variant, which breaks exhaustive matches; `.Tls12` is a way to forbid 1.3 | Minimum-version semantics; one representation. |
| F9 | The private call interface between `.oak` files and the archive, including the `-17` sentinel | a packed module ships both, but a rebuilt archive and older Oak files can drift undetected | Version symbol checked at first call; NET-14. |
| F10 | Generated names (`svc_<service>`, `is_`, `call_`, `open_`, `finish_`, `put_`, `get_`) | generated code lives in users' repositories; unsupported field kinds are skipped silently (`main.go:128-130`); two services with one name collide | Version the generator output; error on unsupported fields. |
| F11 | `oak.mod` `link` with no target qualifier | finding 11; this is part of the manifest format that 1.0 freezes | Decide the qualified form before the freeze. Adding it later is additive but older toolchains reject it. |
| F12 | 4 MiB limit as a constant (`transport.go:27`); credentials only as file paths | both become behavior | Make limits configuration; accept PEM bytes. |

## 5. Gaps against a 1.0 user's expectations

| # | Gap | Compatible to add later? |
| --- | --- | --- |
| G1 | **No way to authenticate a gRPC caller or to send credentials.** `http.header` on an RPC returns `FailedPrecondition` (`abi.go:275`; `$WORK/probes/misc`), there is no client metadata, no client certificate, no peer address | yes |
| G2 | Concurrent request handling, or an event-driven accept that never blocks on one peer | yes, but it changes how every server is written |
| G3 | Server-side deadlines, connection and queue limits, graceful shutdown (`http.serve` returns only when the listener fails; `http.close` drops connections) | yes |
| G4 | Streaming request and response bodies; anything over 4 MiB | yes |
| G5 | Error detail: `grpc-message`, TLS failure reason | yes |
| G6 | Certificate reload, revocation, cipher policy, keep-alive and idle settings (QUIC connections die after 30 s idle by quic-go's default) | yes |
| G7 | gRPC reflection, interceptors, compression, deadline propagation to handlers | yes |
| G8 | Generator coverage beyond `string`, `bytes`, `bool`, `uint32`, `uint64` | yes |
| G9 | Wasm; a documented linux/arm64 build | needs a different design for Wasm |
| G10 | A simulated realization for deterministic tests, as `iosim` gives the IO port. `rpctest` replays one request against a handler, not a network | yes |

## 6. Debt and maintainability

- **Tests share an implementation with the code under test** (A2). No negative TLS test
  for a wrong host name or an expired certificate exists in the suite; my probe
  (`$WORK/probes/tlsprobe`) is a starting point.
- **No drift check between Oak externs and Go exports.** 57 hand-written signatures; a
  mismatch is silent undefined behavior under `92-ffi.md` §2.3.
- **Mutation testing covers one function** of the library and one of the standard library.
- **Fixtures in production** (finding 16), and examples are importable packages:
  `testdata/client.oak` imports `examples/svc_echo` from the library module.
- **Polymorphic lookups by trial.** `oak_net_port` tries three tables
  (`network_abi.go:211-223`); `oak_rpc_recv` and `oak_rpc_send` try two
  (`abi.go:215-225, 235-241`). It works because identifiers are globally unique.
- **`serve` never returns in normal operation**, so the examples' `http.close(server)` is
  reached only on failure.
- **Makefile:** no cross recipe, no strip, `cli` writes a 45 MB binary under
  `native/.build/`. SUSPECTED: `oak mod pack` would include it, since it packed the
  git-ignored archive.
- **CI:** one runner, one architecture, a floor-pinned toolchain, and push runs that are
  cancelled by the next push.
- **Cost of the Go runtime in tests:** about 80–140 ms per case, 52 s for the integration
  test, and about 1.1 s added to every build of a dependent program.
- **Module unversioned** while its README tells users to require `0.1.0`.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| NET-01 | Scope and label the library | F1, finding 12 | `STABILITY.md` has a row for `lib/rpc` marked `direction`; the root README says "Go transport bindings" and names what is bound; `lib/rpc/README.md` opens with the delegation and lists tests, not "verification" | S | P0 | maintainer decision Q1 |
| NET-02 | Decide the effect contract for callback-taking APIs | finding 2, F5 | a spec paragraph in `60-effects-allocation.md`; `http.serve(server, h)` compiles for a handler that calls `host.host_write_all`; a test pins the diagnostic for the excluded case | M | P0 | effects owner |
| NET-03 | Audit extern effect clauses | finding 3 | the `forbids { Memory.Allocate, Host.Read, Host.Write }` program in finding 3 fails with `OAK-E0101`; every extern into the archive declares `Memory.Allocate` | S | P1 | NET-02 |
| NET-04 | Remove the single-client stall | finding 1 | with `h2_headers_only.py` holding a unary call open, 100 sequential `GET /healthz` finish in under 1 s; a stalled stream ends with `DEADLINE_EXCEEDED` after the configured server deadline; with 3,000 waiting connections the excess get 503 within 1 s and memory stays under a stated bound | L | P1 | maintainer decision Q4 |
| NET-05 | Do not fail requests on half-close | finding 5 | `halfclose.py` reports 200 of 200 | S | P1 | — |
| NET-06 | Separate the end-of-stream sentinel from status codes | finding 6 | the status-17 probe prints `002 102`; an `oak prove` law states that no status maps to `.End` and that `from_native` inverts `number` | S | P1 | — |
| NET-07 | Make an overflowed body read sticky | finding 7 | in the `bodytail` probe the second read returns `.Err`; documented in the README | S | P1 | — |
| NET-08 | Pin and watch the toolchain and modules | finding 8 | `go.mod` has a `toolchain` line; CI runs `govulncheck` and fails on a reachable finding; an update bot is configured | S | P1 | — |
| NET-09 | Tier-1 CI | finding 4 | `make -C lib/rpc test` green on darwin/arm64 and linux/arm64 runners on the default branch; the Makefile has a documented cross target whose archive is not empty | M | P1 | — |
| NET-10 | Independent interoperability | A2 | CI runs `h2spec` against the server, the gRPC interop client and server, an OpenSSL version and certificate matrix, and one non-quic-go HTTP/3 peer | M | P1 | NET-09 |
| NET-11 | Handles as resource protocols | A2 item 2, F3 | `Request`, `Stream`, `Server`, `Channel` and `Exchange` have `protocol` declarations; a handler that returns without responding, a double `respond`, and an unreleased stream are compile errors with tests | L | P1 | spike on `via` across packages |
| NET-12 | Authentication surface | G1 | a handler reads `authorization` from an RPC; a client sets per-call metadata; `listen_tls` can require client certificates; the peer address is readable; loopback tests for each | M | P1 | — |
| NET-13 | Timeouts redesign | finding 10, F7 | zero is rejected with `InvalidArgument` or means "none" by documented choice; every blocking call takes a deadline; the stream-open timeout is separate from the stream lifetime | M | P1 | — |
| NET-14 | Extern and export drift check | section 6 | a test compares every `c.extern` in `lib/rpc` with `liboakrpc.h` and fails on a difference; the archive exports a version symbol the Oak side checks | S | P1 | — |
| NET-15 | Target-qualified native inputs | finding 11, F11 | `83-modules.md` §4.6 specifies a per-target `link` form; a cross build with only a host archive fails with one diagnostic naming the target; a test pins it | M | P1 | module-format owner |
| NET-16 | Split fixtures and examples from the production module | finding 16 | `oak mod api` of the library lists no `examples/*` package; `rpctest` is a separate module or archive; `nm` shows no `oak_rpctest_*` in a production link | M | P2 | — |
| NET-17 | Version and publish through the module tools | finding 11 | `oak.mod` has `version`; `oak mod pack`, `download` and `verify` round-trip in CI; the archive carries the third-party notices | S | P2 | NET-15 |
| NET-18 | Native TCP and UDP over the IO port | A6, G9, G10 | `tcp` and `udp` in Oak over libc sockets with a simulated realization; they link with `--link oak` on linux/arm64; no Go | L | P2 | `120-io.md` socket design |
| NET-19 | Error detail and logging hook | findings 13, 14 | a certificate failure is distinguishable from a refused connection; nothing is written to standard error unless the application asks | M | P2 | — |

## 8. Open questions for the maintainer

1. **Is `lib/rpc` inside the 1.0 compatibility promise?** Recommended: no; `direction`.
2. **Same repository or its own?** Recommended: its own, versioned 0.x, consumed through
   `oak mod pack` and `download`; keep a small C-archive fixture here for `link`.
3. **Is a Go runtime inside Oak processes acceptable as the long-term transport?**
   Recommended: acceptable for a `direction` library, not for anything inside the promise
   or the verified profile. The costs are in A5.
4. **How should servers handle more than one request at a time: threads in Oak, or an
   event-driven accept where Go buffers complete requests before Oak sees them?**
   Recommended: the second first. It removes the stall for unary calls and plain HTTP
   without a threading model; streams then need deadlines and a concurrency cap.
5. **What effects may a handler perform?** Recommended: an unrowed handler type for the
   general `serve`, plus a rowed variant for steady-state programs, unless row
   polymorphism is planned before the library APIs freeze.
6. **Should handles become resources with protocols now?** Recommended: yes, as the pilot
   for natively checked library protocols; it is the cheapest real test of the direction.
7. **Who owns security updates for the linked Go code, and at what cadence?**
   Recommended: a pinned toolchain line, an update bot, a vulnerability gate in CI, and a
   stated support window, all in the library's own repository.
8. **What is the long-term source of "Oak networking": bindings, or Oak
   implementations?** Recommended: both, labeled. Native TCP and UDP in the standard
   library soon; TLS, HTTP, gRPC and QUIC stay foreign until Oak has the cryptography and
   a native replacement for the handshake proofs.

## Outside my scope

- **Compiler (code generation): an ADT match used as the argument of a call statement
  emits invalid C.** `codegen/codegen.go:3916-3918` writes the literal comment
  `/* match expression */` in place of the expression. Reproduces at snapshot and head.
  ```oak
  package main
  import(std)
  sink: (x: u32): () { }
  r: (): Result[u32, u32] = .Ok(u32(1))
  main: (): i32 {
    sink(r() ? | .Ok(n) => u32(0) | .Err(e) => u32(100) + e)
    i32(0)
  }
  ```
  ```text
  program.c:16544:36: error: expected expression
  16544 | oak_sink( ( /* match expression */ ) )  ;
  oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
  ```
  Binding the match to a local first compiles.
- **Module tooling: `oak mod api` spells one type two ways in a single signature**, a path
  form for parameters and a mangled form for results:
  `fn(github.com/sckelemen/oak/lib/rpc/http.Request)->github_dcom_ssckelemen_soak_slib_srpc_srpcstatus__Code`.

## Appendix: reproduction files

Directory `probes/lib-networking`:

| Path under that directory | Purpose |
| --- | --- |
| `tree/lib/rpc`, `tree/examples/networking` | the private copy, with the darwin/arm64 archive built |
| `tree-pack/rpc` | a copy with `version 0.1.0` added and a linux/arm64 archive |
| `bin/`, `bin-head/` | binaries built with `$OAK` and `$OAK_HEAD` |
| `scripts/h2_headers_only.py`, `scripts/pileup.py`, `scripts/halfclose.py` | findings 1 and 5 |
| `probes/status17` | finding 6 |
| `probes/bodytail` | finding 7 |
| `probes/effrow`, `probes/effalloc`, `probes/unrowed` | findings 2 and 3 |
| `probes/misc` | RPC metadata, zero timeout, forged handles |
| `probes/tlsprobe`, `probes/tlsserver`, `certs/` | TLS tables in section 2 |
| `probes/consumer`, `pack/rpc.tar.gz` | module packing and consumption |
| `probes/goplain` | the plain Go `net/http` control for finding 5 |
| `probes/matcharg` | the out-of-scope compiler issue |
| `rpc-api.json` | `oak mod api` output for the library |

Hermetic archive build used throughout:

```sh
GOTC=$(go env GOMODCACHE)/golang.org/toolchain@v0.0.1-go1.27.0.darwin-arm64
PATH=$GOTC/bin:$PATH GOTOOLCHAIN=local GOMODCACHE=$WORK/gomodcache GOCACHE=$WORK/gocache \
GOFLAGS=-modcacherw GOPROXY=file://$(go env GOMODCACHE)/cache/download,https://proxy.golang.org \
make -C $WORK/tree/lib/rpc native
```
