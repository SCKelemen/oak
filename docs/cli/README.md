# Oak CLI Manual

`oak` is a single binary covering compilation, execution, testing, formal
theorem proving, protocol projection, module management, formatting,
documentation inspection, an interactive REPL, and the Language Server Protocol
server.

Every command is **offline by default** unless explicitly noted (`oak mod
download`). External tools (`cc`, `zig`, `wasmtime`, `qemu-*`, `lean`, `tlc`)
are invoked directly with fixed argument lists and no shell interpolation.

For the normative tooling specification, see
[docs/spec/115-tooling.md](../spec/115-tooling.md).

## Invocation and flag rules

```sh
oak <command> [flags] [arguments]
```

Special root invocations:

- `oak` (no arguments) — starts the interactive REPL (same as `oak repl`).
- `oak <file.oak>` — compiles a single `.oak` file to C beside it (legacy
  single-file mode; prefer `oak build --emit-c`).
- `oak help [command | environment | exit-codes]` — prints help for any command
  or built-in topic.
- `oak -v` / `oak --version` — prints the version stamped into the binary.
- `oak -h` / `oak --help` — prints help for the root or current command.

Flag conventions:

- Long flags use two dashes (`--target linux/arm64`, `--opt 2`, or
  `--opt=2`). Single-dash long flags (`-target`) are rejected with exit code
  `2`.
- A few common flags have one-letter short forms (`-o`, `-l`, `-w`, `-v`,
  `-h`).
- Flags may appear before or after positional arguments up to `--`. Everything
  after `--` is passed literally as positional arguments (for example,
  `oak run hello.oak -- --verbose`).
- A command-line flag always overrides the corresponding environment variable.

Generic packages:

- A package whose clause declares parameters (`package pair[T]`) is a
  template: it is built where a package imports it with arguments, and not by
  itself. The commands that go through every package of a module (`oak vet
  ./...`, `oak doc`, and `oak mod api`, `diff`, `bump`, `pack`, `compat`,
  `upgrade`, `try` and `why`) leave it out and name it in one line on standard
  error; their exit code is what the other packages give. `oak list` lists it
  from its source.
- A command that names the package itself (`oak vet ./pair`, `oak build
  ./pair`, `oak run ./pair`), and `oak build ./...`, refuse it with
  `OAK-M0305`.

---

## Commands

### `oak build`

Compile a package, single source file, or package pattern (`./...`, `dir/...`)
to an executable, C source, C header, Lean extraction, Metal Shading Language,
or WebAssembly module.

```sh
oak build [flags] [dir|file.oak|pattern]...
```

A pattern such as `./...` builds every matching package that declares `main`
and type-/borrow-/effect-checks library packages without linking them. Naming a
package directly requires it to declare `main` (or `--entry`).

| Flag | Default | Description |
| --- | --- | --- |
| `-o`, `--output <path>` | derived | Output file: an executable, or C source when ending in `.c` |
| `--target <os/arch>` | `$OAKOS/$OAKARCH` or host | Target platform (e.g. `darwin/arm64`, `linux/riscv64`, `freestanding/arm`, `wasip1/wasm32`, `core/wasm32`) |
| `--cpu <name>` | `$OAKCPU` or target default | Processor for `-mcpu` (e.g. `cortex_m0`, `cortex_m4`) |
| `--opt <0..3>` | `$OAKOPT` or `1` | C compiler optimization level |
| `--entry <name>` | `main` | Process entry function of type `(): i32` |
| `--profile <default\|strict>` | `default` | Discipline profile (`docs/spec/85-discipline.md`) |
| `--emit-c` | `false` | Write generated C instead of compiling an executable |
| `--header` | `false` | Write the C header for the package's exported surface (`docs/spec/92-ffi.md`) |
| `--lean` | `false` | Write the Lean 4 extraction of the package (`docs/spec/95-extraction.md`) |
| `--lean-namespace <ns>` | `Oak.<pkg>` | Namespace used with `--lean` |
| `--lean-floats <mode>` | default | Float rendering for `--lean` (`bits` uses `Oak.FloatOps` bit-level operations) |
| `--metal` | `false` | Emit Metal Shading Language for package `kernel` declarations |
| `--metal-check` | `false` | With `--metal`, compile emitted kernels on the local GPU device |
| `--wasm-exports <names>` | none | Comma-separated function names to export from `core/wasm32` |
| `--asm <native\|c>` | target default | Assembly unit realization: `native` companion object or inline C `__asm__` |
| `--native` | `false` | Lower Oak bodies through the native ARM64/RV64 backend where supported |
| `--link <c\|oak\|oak-image>` | `c` | Linker mode: `c` links emitted C + companion object via C compiler; `oak` uses Oak's own assembler/linker (implies `--native`: static ELF64 on Linux, ad-hoc signed Mach-O on `darwin/arm64`, object on freestanding); `oak-image` emits a standalone freestanding image |
| `--verified` | `false` | Require every body to lower natively with a `proven` verdict (refuses C fallback, `witnessed`, and `trusted`; implies `--link oak`) |
| `--verify-fresh` | `false` | Bypass the native verdict cache (`OAK_VERIFY_CACHE=0` does the same) |
| `--opt-report` | `false` | Print native optimization candidate search decisions (`OAK_OPT_REPORT=1` does the same) |
| `--lines` | `false` | Emit `#line` directives so C diagnostics point at Oak source |
| `--debug` | `false` | Emit DWARF debug info (`-g` + absolute `#line`, `.dSYM` on macOS; implies `--lines`) |
| `--sanitize[=list]` | off | Enable sanitizers: bare enables `address,undefined`; accepts comma-separated `address`, `undefined`, `thread`, `memory`, `leak`, `hwaddress`, and `elision` (retains compiler-elided checks) |
| `--generated` | `false` | Internal: the one input file is a file `oak` itself wrote (the prover's witness driver), so its identifiers may contain the reserved sequence `__`; builds through C; not for a program (`docs/spec/83-modules.md` section 7) |

### `oak run`

Compile and execute a package directory or standalone `.oak` file.

```sh
oak run [flags] [dir|file.oak] [-- program arguments]
```

- Foreign Linux targets (`linux/arm64`, `linux/riscv64`, etc.) run through
  `qemu-<arch>` or `$OAK_EMULATOR` (with optional `$OAK_EMULATOR_ARGS`).
- `wasip1/wasm32` targets run through `wasmtime`.
- `oak run` exits with the child program's exit status (or `128 + signal` when
  terminated by a signal, printing the signal name to stderr).

Flags: `--profile`, `--target`, `--cpu`, `--opt`, `--asm`, `--native`,
`--sanitize` (same semantics as `oak build`).

### `oak install`

Compile a package and install the resulting executable into `$OAKBIN` (default
`$HOME/.oak/bin`). Foreign targets install into `$OAKBIN/<os>_<arch>`.

```sh
oak install [--profile default|strict] [--target os/arch] [--cpu name] [--opt 0..3] [dir]
```

### `oak vet`

Type-check, borrow-check, effect-check, and discipline-check one or more
packages, files, or patterns without emitting code, printing what the checker
recorded.

```sh
oak vet [--profile default|strict] [dir|file.oak|pattern]...
```

### `oak test`

Discover and run tests in `*_test.oak` files across files, package directories,
or `./...` patterns. Theorems declared in test files are listed by `--list` and
counted in the summary; use `oak prove` to discharge them.

```sh
oak test [flags] [path ...]
```

| Flag | Default | Description |
| --- | --- | --- |
| `--run <regex>` | all | Filter unit/property tests by regular expression |
| `--fuzz <regex>` | off | Select fuzz target(s) and enable mutation |
| `--sim <regex>` | off | Select deterministic simulation test(s) |
| `--list` | `false` | List matching tests and theorems without compiling |
| `-v`, `--verbose` | `false` | Print output from passing tests |
| `--json` | `false` | Emit one JSON result object per test |
| `--cc <path>` | `$OAK_CC` or `cc` | C compiler for the host test harness |
| `--target <os/arch>` | `$OAKOS/$OAKARCH` or host | Target platform; `wasip1/wasm32` executes under Wasmtime, other foreign targets are build-checked |
| `--cpu <name>` | `$OAKCPU` or target default | Processor for `-mcpu` |
| `--profile <default\|strict>` | `default` | Discipline profile |
| `--sanitize[=list]` | off | Run tests under sanitizers (including `elision`) |
| `--runs <N>` | `100` | Accepted generated cases per property, simulation, or fuzz campaign |
| `--seed <N>` | `1` | Reproducible root seed |
| `--max-bytes <N>` | `256` | Maximum input/choice-tape bytes (`0..1048576`) |
| `--shrink <N>` | `200` | Maximum minimization executions (`0` disables shrinking) |
| `--max-discards <N>` | `1000` | Maximum rejected generated cases |
| `--timeout <dur>` | `2s` | Per-case process timeout |
| `--timeout-retries <N>` | `2` | Solo retries for low-CPU timeouts (`0..16`) |
| `--build-timeout <dur>` | `1m0s` | Per-package C compiler timeout |
| `--shrink-timeout <dur>` | `10s` | Minimization time budget |
| `--workers <N>` | `1` | Concurrent case executions (`1..64`; deterministic across worker counts) |
| `--preemptions <N>` | `2` | Maximum scheduler preemptions in concurrent tests (`0..16`) |
| `--stale-reads <N>` | `1` | Maximum stale-read relaxations in concurrent tests (`0..16`; `0` = sequentially consistent only) |
| `--cover <spec>` | none | Required coverage class sample counts (e.g. `10:5,20:1`) |
| `--campaign <dir>` | none | Resumable campaign state directory (rerun with larger `--runs` to continue) |
| `--replay <file>` | none | Replay a saved failure artifact against its exact build |
| `--adapter <file>` | none | Trusted deterministic native adapter manifest (also required for replay) |
| `--emit-fuzz-harness <file>` | none | Export one `--fuzz` target as a libFuzzer C harness |
| `--resident` | `true` | Fork cases from resident harness workers (`--resident=false` spawns one process per case) |
| `--device` | `true` | Replay recorded kernel launches on the local GPU and compare with host |
| `--trace-processes` | `false` | Trace spawned compiler/test argv, cwd, environment, and exec mode to stderr |

### `oak prove`

Discharge `theorem` declarations and protocol obligations in a package or single
source file, reporting each verdict as `decided`, `proved` (by Lean),
`refuted` (with counterexample), or `open`.

```sh
oak prove [flags] [dir|file.oak]
```

Exit status is `0` when every theorem is decided/proved, `1` when any theorem
is refuted or open, `2` on usage or compilation errors, and `124` when
`--timeout` expires before every theorem has a verdict.

| Flag | Default | Description |
| --- | --- | --- |
| `--solver <mode>` | `oak` | Decider backend: `oak` (Go ladder + Oak solver in `prove/solver`), `self` (frontend-checked source, decisions in Oak), `wasm` (Oak bit-level solver under WASI), `go` (Go ladder only), or `sat` (Go ladder + external SAT solver LRAT certificate verified in Go and Oak) |
| `--solver-module <file>` | beside `oak` | Path to `solver.wasm` for `--solver wasm` |
| `--cross <go\|none>` | `go` | With `--solver oak\|self\|wasm`, cross-check decisions against Go (`go`) or skip (`none`) |
| `--json` | `false` | Emit structured JSON proof verdicts (with source spans, verdict, evidence class, and certification status) |
| `--require <none\|certificate>` | `none` | Require an independently verified proof certificate for every decided row (`none` or `certificate`; exits `1` on uncertified rows) |
| `--cases <N>` | `65536` | Largest parameter domain enumerated exhaustively |
| `--conflicts <N>` | `0` | Conflict limit on the SAT certificate rung (`0` = max(200,000, 100/clause)) |
| `--timeout <dur>` | none | Wall-clock deadline (e.g. `30s`, `5m`); exits `124` on expiry and terminates child solvers |
| `--lean <out.lean>` | none | Write Lean 4 projection of the package's theorems |
| `--check` | `false` | With `--lean`, invoke Lean on the projection and report proved theorems |
| `--lean-binary <path>` | `lean` | Lean executable used with `--check` |
| `--cnf <dir>` | none | Dump each bit-level obligation as DIMACS `<name>.cnf` |
| `--witness` | `false` | Cross-evaluate exhaustively decided theorems inside the compiled program |
| `--certify <name>` | none | Emit replayable JSON proof evidence for one theorem in a self-contained file |
| `--replay <evidence.json>` | none | With `--certify`, verify an evidence file against the named theorem |
| `--synthesize <name>` | none | Infer a checked inductive strengthening of a protocol theorem (single file, `--solver go`) |
| `--candidates <file>` | none | JSON array of candidate predicate strings for `--synthesize` or `--certify` |
| `--synthesis-rounds <N>` | `0` | Candidate-pruning rounds (`0` = candidate count + 1) |
| `--synthesis-json` | `false` | With `--synthesize`, emit structured evidence and candidate feedback |
| `--explore` | `false` | Explore declared protocols with the compiled packed-state explorer (`prove/explore`) for safety invariants, deadlocks, and liveness |
| `--max-states <N>` | `1000000` | With `--explore`, deterministic reachable-state budget (`0` = default); fails closed as `open` when exceeded |
| `--deadlock` | `false` | With `--explore`, check for reachable deadlock states |
| `--replay-trace <path>` | none | With `--explore`, write verified counterexample trace JSON and `testrunner`-compatible replay artifact(s) to this file or directory |

### `oak protocol`

Project a `protocol` declaration to TLA+ (and an optional TLC `.cfg`), or check
a hand-written TLA+ module for conformance against the projection.

```sh
oak protocol --tla Name [-o out.tla] [--cfg out.cfg] file.oak
oak protocol --conform Name --against module.tla [--against-cfg module.cfg] [--map a=b,...] [--tlc] [--out-dir dir] [--json] file.oak
```

| Flag | Description |
| --- | --- |
| `--tla <Name>` | Protocol name to render as a TLA+ module |
| `-o`, `--output <file>` | Write TLA+ output to file instead of stdout |
| `--cfg <file>` | Also write a TLC configuration file |
| `--conform <Name>` | Check whether a hand-written TLA+ module conforms to `Name`'s projection |
| `--against <module.tla>` | Hand-written TLA+ module to check (with `--conform`) |
| `--against-cfg <module.cfg>` | Hand-written TLC configuration whose constants carry into the refinement check |
| `--map <spec>` | Refinement variable mapping (`state=st`, TLA+ expressions, `<-` accepted for `=`, or `@file`) |
| `--out-dir <dir>` | Directory for generated refinement modules (default: temporary directory) |
| `--tlc` | Run TLC refinement checking even when normal-form checking already judged |
| `--json` | Emit conformance report as JSON |

### `oak list`

List packages in a module, directory, pattern, or the standard library (`std`)
along with their imports.

```sh
oak list [--json] [--deps] [dir|pattern|std]
```

Examples:

```sh
oak list ./...          # packages in the current module
oak list std            # all standard library packages from any directory
oak list bytes          # one standard library package and its imports
oak list --deps --json  # transitive dependency graph as JSON
```

### `oak doc`

Print the public declarations of a module, package, standard library package,
or specific symbol.

```sh
oak doc [--package P] [dir|package] [name]
```

Examples:

```sh
oak doc bytes           # public declarations of stdlib/bytes
oak doc bytes.equal     # single declaration (qualified form)
oak doc bytes equal     # single declaration (two-argument form)
oak doc std             # prelude / bootstrap surface
oak doc ./pkg           # public declarations of a local package
```

### `oak fmt`

Canonicalize whitespace in Oak source files without changing the parsed syntax
tree. `oak fmt` is a meaning-preserving whitespace canonicalizer, not a
general line-reflowing pretty-printer.

```sh
oak fmt [-l] [-w] [file.oak|dir|pattern]...
```

- `-l`, `--list` — list files whose formatting differs from canonical output.
- `-w`, `--write` — write formatted output back to files in place.
- Exits `1` if a file cannot be formatted safely and is left untouched.

### `oak env`

Print Oak's resolved environment variables as `NAME="value"`, or print the raw
values of specific variables when named on the command line.

```sh
oak env [NAME...]
```

### `oak version`

Print the compiler version (same as `oak --version` / `oak -v`).

```sh
oak version
```

### `oak clean`

Remove Oak's caches. At least one flag is required.

```sh
oak clean [--cache] [--modcache]
```

- `--cache` — removes the build cache (`$OAKCACHE`, including `build/` and
  front-end `frontend/` manifests) and the proof caches (`proof/verdict/` and
  `proof/solver/` under `$OAKCACHE` or `$OAKPROOFCACHE`).
- `--modcache` — empties the module cache named by `$OAKMODCACHE`.

### `oak autocomplete` (alias `oak completion`)

Generate a dynamic shell completion script that queries `oak` itself for
commands, flags, and values.

```sh
oak autocomplete [bash|zsh|fish|powershell]
```

### `oak repl`

Start the interactive Oak REPL (also started by running `oak` with no
arguments). Supports interactive evaluation and `:lean check` (using
`$OAK_LEAN_DIR`).

```sh
oak repl
```

At an interactive terminal, one `Ctrl-C` cancels the current input or evaluation
and keeps the session open; a second immediate `Ctrl-C` exits with status `130`.
When reading from a pipe or file, errors exit `1` and signals terminate
immediately.

### `oak lsp`

Run the Oak Language Server Protocol server over standard input/output. Editors
launch this command automatically; see [docs/editors.md](../editors.md).

```sh
oak lsp [--stdio] [--clientProcessId <pid>]
```

- `--stdio` — accepted for standard LSP clients (stdio is the only transport).
- `--clientProcessId` — accepted for client compatibility.

### `oak help`

Show help for `oak`, any command, any `oak mod` subcommand, or the built-in
topics `environment` and `exit-codes`.

```sh
oak help [command [subcommand] | environment | exit-codes]
```

### `oak mod`

Module manifest, dependency cache, vendoring, API snapshot, semantic
versioning, and sealed-import compatibility commands.

```sh
oak mod <subcommand> [flags] [arguments]
```

| Subcommand | Usage | Purpose |
| --- | --- | --- |
| `init` | `oak mod init <module-path> [dir]` | Create `oak.mod` for a new module (first path segment must contain a dot) |
| `download` | `oak mod download [dir]` | Fetch pinned requirements into `$OAKMODCACHE`, verifying digests and carried `api.json` (the only networked command; refuses unpinned requirements) |
| `tidy` | `oak mod tidy [-w] [dir]` | Reconcile `require` directives in `oak.mod` with imports (`-w` writes changes) |
| `edit` | `oak mod edit [--require p@v] [--droprequire p] [--replace p=>dir] [--dropreplace p] [--module-version v] [--profile p] [dir]` | Edit `oak.mod` directives in command-line order. `--require` keeps a pinned requirement at the version it states and refuses another version; only `--droprequire` drops a digest pin, and it reports it |
| `graph` | `oak mod graph [dir]` | Print the module requirement graph |
| `why` | `oak mod why <import-path> [dir]` | Show which packages import a package or module path |
| `vendor` | `oak mod vendor [dir]` | Copy dependencies into `vendor/` so builds need no module cache |
| `verify` | `oak mod verify [dir]` | Check cached dependencies in `$OAKMODCACHE` against their download records and tree hashes |
| `api` | `oak mod api [dir]` or `oak mod api --package P [--package-version V] <dir\|file.oak>` | Print the public API snapshot as JSON |
| `diff` | `oak mod diff previous.json [dir\|current.json]` | Classify the API change since an earlier snapshot (none, patch, minor, major) |
| `bump` | `oak mod bump previous.json [dir\|current.json]` | Enforce the exact semantic version bump required by the API diff |
| `compat` | `oak mod compat dep-api.json [dir]` | Check the module's sealed imports against a dependency's API snapshot |
| `pack` | `oak mod pack [-o out.tar.gz] [--previous prev.json] [--url location] [dir]` | Build a module archive carrying `api.json` and print its `require` line (refuses unresolved `replace` directives) |
| `upgrade` | `oak mod upgrade [--dir dir] dep-api.json...` | Pick the highest candidate dependency snapshot satisfying all sealed imports |
| `try` | `oak mod try [--dir dir] <path> <candidate-dir>` | Build every package with `<path>` replaced by `<candidate-dir>` to decide unsealed imports |

---

## Environment variables

Run `oak env` to inspect the resolved values of all standard variables, or
`oak help environment` for the built-in summary.

### Core variables (`oak env`)

| Variable | Default | Purpose |
| --- | --- | --- |
| `OAKMODCACHE` | unset | Module cache directory; when unset, external dependencies resolve only through `replace` directives or `vendor/` |
| `OAKBIN` | `$HOME/.oak/bin` | Installation directory for `oak install` (foreign targets go under `$OAKBIN/<os>_<arch>`) |
| `OAKCACHE` | User cache dir (`oak/`) | Root directory for build caches (`build/`, `frontend/`) and default proof caches (`proof/`); set to `off` to disable both |
| `OAKPROOFCACHE` | `$OAKCACHE/proof` | User-private proof caches: native verdicts (`verdict/`) and the built Oak solver (`solver/`); set to a path to keep proof caches when `OAKCACHE=off`, or `off` to disable |
| `OAK_LEAN_DIR` | discovered above cwd | Path to `spec/lean` used by REPL `:lean check` |
| `OAKOS` | host OS | Default target OS when `--target` is omitted |
| `OAKARCH` | host arch | Default target architecture when `--target` is omitted |
| `OAK_CC` | auto-resolved | C compiler targeting `OAKOS`/`OAKARCH` and `oak test --cc` (default: host `cc`, else `zig cc`, `clang` with `OAK_SYSROOT`, or a GNU cross compiler) |
| `OAK_CFLAGS` | empty | Extra C compiler arguments (whitespace-split), used with `OAK_CC` |
| `OAK_CC_ENV` | empty | Additional whitespace-separated environment variable names that the C compiler reads, folded into build-cache keys |
| `OAKOPT` | `1` | Default C compiler optimization level (`0`..`3`) when `--opt` is omitted |
| `OAKCPU` | target default | Default processor for `-mcpu` when `--cpu` is omitted (e.g. `cortex_m4` for `freestanding/arm`) |
| `OAK_SYSROOT` | empty | Sysroot passed to cross `clang` targeting a hosted platform or WASI |
| `OAK_EMULATOR` | `qemu-<arch>` | User-mode emulator `oak run` uses for foreign Linux targets (`OAK_EMULATOR_ARGS` appends extra arguments) |
| `OAK_EMULATOR_ARGS` | empty | Extra whitespace-separated arguments passed to `OAK_EMULATOR` |
| `OAK_BACKTRACE` | `0` | When set to anything other than `0`, prints the compiler's Go stack trace on internal compiler errors (`OAK-I0001`) |
| `OAK_STATS` | `0` | When set to anything other than `0`, a command prints one line of counters of the work it did on standard error when it ends (`oak stats: files=… tokens=… type-checks=… c-bytes=…`); the counts depend on the program, not on the machine |
| `OAKROOT` | derived | Enclosing module root (directory containing `oak.mod`) for the working directory; read-only derived value in `oak env` |

### Additional solver and native diagnostic variables

| Variable | Effect |
| --- | --- |
| `OAK_SAT_SOLVER` | External LRAT-capable SAT solver executable for `oak prove --solver sat` |
| `OAK_VERIFY_CACHE` | Set to `0` to bypass the native verdict cache (same as `oak build --verify-fresh`) |
| `OAK_OPT_REPORT` | Set to `1` to print native optimization search reports (same as `oak build --opt-report`) |
| `OAK_SOLVER_NATIVE` | Set to non-empty to build the Oak solver natively when supported |

---

## Caches

Oak stores reusable build artifacts under `$OAKCACHE` and proof artifacts under
`$OAKPROOFCACHE` (default `$OAKCACHE/proof`), with user-private permissions:

- `build/` — compiled executable and object artifacts keyed by compiler inputs,
  target, flags, C compiler identity, and `OAK_CC_ENV`.
- `frontend/` — fail-closed front-end compilation manifests keyed by exact
  file SHA-256 digests, resolved symlinks, directory listings, environment
  variables, and verified cached-module tree hashes.
- `proof/verdict/` — Merkle-keyed native body semantic verification verdicts
  (bypass with `--verify-fresh` or `OAK_VERIFY_CACHE=0`).
- `proof/solver/` — compiled `prove/solver` binaries built for `oak prove`.

Run `oak clean --cache` to clear both `$OAKCACHE` and `$OAKPROOFCACHE`. Set
`OAKCACHE=off` (and `OAKPROOFCACHE=off` if set independently) for completely
stateless runs.

---

## Exit codes

Run `oak help exit-codes` for the built-in summary.

| Exit code | Meaning |
| --- | --- |
| `0` | Success (all checks passed, tests passed, or every theorem decided/proved). |
| `1` | Build/check failure: compilation error, refuted or open theorem (`oak prove`), failing test (`oak test`), unformattable file (`oak fmt`), or failing piped input (`oak repl`). |
| `2` | Usage error: unknown command or flag, single-dash long flag (`-target`), invalid flag or environment variable value, wrong arguments, or a package that fails to compile under `oak prove` or `oak test`. |
| `70` | Internal compiler error (`OAK-I0001`). Prints the failing phase and compiler version; set `OAK_BACKTRACE=1` to include the Go stack trace. |
| `124` | `oak prove --timeout` expired before every theorem had a verdict. |
| `129` | Terminal hangup (`SIGHUP`). |
| `130` | Interrupted (`SIGINT` / `Ctrl-C`). |
| `143` | Terminated (`SIGTERM`). |

On termination signals (`SIGHUP`, `SIGINT`, `SIGTERM`), `oak build`, `oak run`,
`oak install`, `oak prove`, `oak test`, and `oak protocol` stop any child
processes they launched (C compiler, executed program, solver, test workers,
Java and TLC) and remove temporary files before exiting. Saved `oak test`
failure replay files and campaign state directories are preserved.

A `SIGINT` or `SIGHUP` that `oak` was started ignoring stays ignored: a command
that a shell script runs in the background is not ended by `Ctrl-C` in the
terminal, and a command run under `nohup` is not ended by a hangup. The command
continues, as do the programs it launched. `SIGTERM` ends a command whatever it
was started with.

`oak run` propagates the executed program's own exit code. When a signal ends
the child program, `oak run` exits with `128 + signal` (for example `133` for
`SIGTRAP` on ARM64 failed runtime checks) and prints the signal name to stderr.
