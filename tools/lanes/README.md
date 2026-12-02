# Lane matrix

`go run ./tools/lanes` builds every program of a corpus through each backend
lane and checks that the lanes that run it agree on both exit status and
captured standard output bytes. It is the end-to-end differential gate across
Oak's own backends and the external ones:

| Lane | Route | Default? | Runs here? |
| --- | --- | --- | --- |
| `c` | C backend, host C compiler (default `--opt 1`) | yes | yes |
| `c-opt0` | C backend with `oak build --opt 0` | opt-in (`--lanes`) | yes |
| `c-opt2` | C backend with `oak build --opt 2` | opt-in (`--lanes`) | yes |
| `c-sanitize` | C backend with `oak build --sanitize` (ASan + UBSan) | opt-in (`--lanes`) | yes |
| `native` | Oak's native AArch64 lowering, bodies outside its subset left to C, system linker | yes | yes |
| `oak-link` | every body native, Oak's own linker, host target | yes | yes, once the host has an Oak executable format |
| `verified` | the verified profile: every reached body proven, Oak's linker, host target | yes | as `oak-link` |
| `oak-link-linux`, `verified-linux` | the same for `linux/arm64` (static ELF) | yes | build only, unless the host is Linux AArch64 |
| `wasm` | Oak's direct `core/wasm32` emitter | yes | yes, under Deno or Node |
| `wasip1` | `oak build --target wasip1/wasm32`: the C backend's output compiled against wasi-libc by Zig | yes | yes, with Zig and a Wasm engine |

The reference status is the `NN` of a `.exitNN.oak` file name, else the `c`
lane's (or the first comparable lane when `c` is not selected). Every executed
lane records a normalized outcome:

- `N` — normal numeric exit status (`0`..`255`) plus bounded standard output bytes (up to 1 MiB) and their SHA-256
- `trap` — a runtime trap (`SIGTRAP`, `SIGILL`, or `SIGABRT` on native; WebAssembly trap under `run.mjs`)
- `crash` — another signal (e.g. `SIGSEGV`) or failed process start
- `sanitize` — a sanitizer runtime (ASan/UBSan) reported an error on `c-sanitize`
- `timeout` — the program did not finish within `--timeout`
- `refuse` / `ok` / `-` — refused build, build-only target, or unavailable lane (admission info unless `--require-execution` is set)

A lane that runs a program and diverges — different exit status, differing
standard output bytes when both lanes capture guest stdout, a trap where the
reference exited normally (or vice versa), or a sanitizer report — prints
`DISAGREE` with a diagnostic naming the lane and cause, and makes the command
exit 1. A diverging reference (`timeout`) agrees with a lane that also produces
no value (`timeout`, `trap`, or `crash`), and never agrees with a sanitizer
report or a normal exit status.

Use `--require-execution` to fail on a missing reference, a refused build, a
build-only lane, or an unavailable engine. WASI CI requires execution for
every example, golden program and syntax execution fixture. The default
matrix also compares frontend-only `.parse.oak` and `.check.oak` fixtures
when they run. Explicitly naming a file with `--require-execution` always
requires it to run.

```sh
go build -o build/oak .
go run ./tools/lanes --oak build/oak            # default corpus, table
go run ./tools/lanes --oak build/oak --json     # machine-readable (includes outcomes, stdout_sha256, disagreements)
go run ./tools/lanes --oak build/oak --keep /tmp/lanes golden/records_0_source.oak
go run ./tools/lanes --oak build/oak --lanes c,c-opt0,c-opt2,c-sanitize examples/stdlib_ring.oak
go run ./tools/lanes --oak build/oak --lanes c,wasm,wasip1   # a subset of lanes
```

`--keep` retains every artifact, a `.log` per refused build naming the refusal
(`wasm: scalar profile supports function declarations only`, `link: main stayed
with the C backend`, ...), and a `.stderr.log` for sanitizer reports.
`OAK_WASM_TEST_ENGINE=deno|node` picks the Wasm engine; otherwise Deno, then a
Node that starts, is used. The WASI host in `run.mjs` is minimal and stated: an
empty environment, no arguments, `fd_write`, and `proc_exit`; any other call
returns ENOSYS, so a program whose C needs more of WASI fails visibly rather
than running on a pretend host. When invoked with `--json` (used by
`tools/lanes`), `run.mjs` captures WASI `fd 1` (stdout) separately from `fd 2`
(stderr) and returns structured JSON on stdout; without `--json` it preserves
its plain exit-status-only output for existing callers.

`--require c,wasm,...` names lanes that must run at least one program on
this host: a required lane that is unavailable (no Zig, no Wasm engine) or
refuses everything makes the command exit 2, so CI cannot pass a lane that
agreed by running nothing. CI runs the matrix in two places: the x86-64 WASI
job in `wasm.yml` checks `c` and `wasip1`, and the `lanes` job of
`arm64-hosts.yml` runs every lane each arm64 host can execute (Oak's Mach-O
link on darwin/arm64, the static ELF lanes on linux/arm64) for pushes to
`specification` and the nightly run.

The default corpus is `golden/*_0_source.oak`, `examples/*.oak` and the
`compiler/testdata/syntax` programs that declare `main`. Agreement here is
execution evidence on this corpus, not a translation proof for any lane.
