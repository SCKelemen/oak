# Language server and editor support: v1.0.0 readiness review (`lsp-editors`)

Snapshot: `specification` @ `6152059b`. Every reproduction was re-run with `$OAK_HEAD` (`40d236d3`).
`git diff 6152059b origin/specification -- lsp editors internal/lspcmd docs/spec/115-tooling.md` is empty, so the server and extension code are identical at the newest `specification`. **Every finding below reproduces at head** unless it says otherwise.

Load on the machine was 100 to 440 on 16 cores during this review. Wall-clock times are given as ranges, and CPU time per analysis (from `ps`) is given where the number matters.

## Summary

The language server is a single 968-line file with two tests, written on 2026-09-11 and not touched since 2026-09-12. Its coordinate handling and framing are correct. Almost everything else falls short of what a 1.0 user would rely on:

1. The VS Code extension starts `oak lsp --stdio`, which `oak` rejects with exit status 2. The only editor integration cannot start the server.
2. Ordinary typing and hovering kill the server (two distinct panics plus a stack overflow), and nothing recovers.
3. The editor shows a clean file while `oak vet`, `oak build` or `oak test` fail: in flat directories (the standard library, `examples/`), in test files, for errors in files that are not open, in dependencies, and for a broken `oak.mod`.
4. Every keystroke re-checks the whole program on the request loop: 1.4 s of CPU for a five-line file that says `import(std)`, with no debounce, no cancellation and no cache.
5. The proof system is absent from the editor: a refuted theorem produces no diagnostic, and a theorem is presented as an ordinary function.

## 1. Scope covered

**Read in full:** `lsp/server/server.go` (968 lines), `lsp/server/server_test.go`, `lsp/position.go`, `lsp/position_index.go`, `internal/lspcmd/lspcmd.go`, the five files of `editors/vscode`, `docs/spec/115-tooling.md` §1 and both sections numbered 4, and the diff of PR #829 (800 lines).

**Read in part:** `compiler/compilation.go:396-700` (`Parse`, `check`, `gate`), `compiler/modules.go:370-480, 503-545, 640-1020` (overlay and loader), `compiler/asm_units.go`, `scanner/scanner.go`, `token/token.go`, `prove/prove.go:25-135`, `modules/manifest.go`, `modules/fetch.go`, `15-diagnostics.md` §10, `125-verification.md` §2, `10-syntax.md` §4, the production plan (G8, P7), `STABILITY.md`, and the CI workflows (by search).

**Ran:** a python3 JSON-RPC driver (`lspdriver.py`, appendix) against `$OAK lsp`, `$OAK_HEAD lsp` and a binary built from PR #829's head (`d1ecdb4e`, built from a `git archive` copy under `$WORK`):

- a full session on a copy of `examples/modules`;
- 9 lifecycle cases, 22 framing cases, 30 URI forms, 5 text encodings, 6 out-of-range positions and 7 odd documents;
- 27 LSP methods probed for support;
- latency by import and by size, a 30-change burst, memory over 16 package directories and over 120 repeated analyses;
- a hostile workspace with every external tool replaced by a logging shim and a listener on the manifest's archive URL;
- special files beside a source file (named pipe, `/dev/zero` symlink, symlink loop);
- mutation fuzzing: 17,287 mutated documents on the snapshot, 7,658 at head and 8,205 on the PR binary, each followed by 12 requests (17 on the PR binary);
- `oak prove` on a five-theorem probe with two solvers.

**Not done:** the extension was not run inside VS Code (no working Node and no VS Code on this machine); `vsce package` was not run; the TextMate grammar was not executed; Windows was not tested; latency was not measured on an idle machine; editing `.oakasm` units was not tested; PR #829 was tested on its own base commit, not rebased onto head.

## 2. What is solid

Only things I checked.

- **UTF-16 positions.** Diagnostics, hover ranges, definitions and semantic tokens are exact after astral characters, in CRLF documents, with tabs and after a multi-byte string literal (`t13_positions.py`). The scanner counts UTF-16 units itself (`scanner/scanner.go:57-90`).
- **Framing.** None of 22 malformed-frame or malformed-JSON cases hangs or panics. Each ends the session with one line on stderr and exit status 1, as `115-tooling.md` §4 specifies. LF-only header terminators, extra headers and a lower-case header name are accepted. The 16 MiB body limit holds.
- **URIs.** Spaces, percent-encoding, Unicode (NFC and NFD), a literal `%`, `#` and `?` when encoded, and a symlinked directory all resolve to the right file. Non-`file:` schemes are refused with `-32602`.
- **Out-of-range and negative positions** return `null`.
- **No execution, no network, no writes.** Confirmed by reading the pipeline and at run time (section 3, finding 10, and the answer to question 4 below).
- **The overlay.** Unsaved text of a file that exists on disk is what the checker sees.
- **No leak across repeated analyses of one package:** 120 analyses kept the resident size between 141 and 152 MB.
- **The server's own request handlers** are linear and fast: on a 20,004-line document hover took 86 ms, definition 212 ms, symbols 198 ms and tokens 210 ms. They survived the mutation fuzzing except for the one nil dereference in finding 2.
- **Typed phase errors keep their positions:** protocol, `try` and layout-claim errors arrive at the right line and column (`t60_misc.py` part A).

## Answers to the assignment's questions

**Question 1: methods.** From the dispatch (`lsp/server/server.go:194-290`) and by probing 27 methods:

| Baseline feature | `specification` | With PR #829 |
|---|---|---|
| `publishDiagnostics` | yes, with the holes of findings 3 to 5 | same |
| hover | yes, weak (finding 9) | same |
| definition | same package only, no members | same |
| documentSymbol | top level only, no children | same |
| semanticTokens | `full` only; no range, no delta | same |
| completion | no (`-32601`) | yes, with the defects of finding 14 |
| references, rename, signatureHelp, workspaceSymbol, formatting, codeAction, inlayHints | no | no |
| codeLens, documentHighlight, foldingRange, selectionRange, typeDefinition, pull diagnostics | no | no |

Eight of the thirteen baseline features are missing on `specification` and seven with #829.
`115-tooling.md` §4 promises exactly what exists: stdio only, frames bounded at 16 MiB, a malformed frame ends the session, `file:` URIs only, an overlay, diagnostics on open, change and save "for every open document of that package", and the four requests. It calls cross-package definition "direction". Two of its sentences are not true as written: diagnostics are not published for every open document (finding 4), and hover gives the checked type only while the whole package checks (finding 9).

**Question 3: architecture.** One goroutine reads a frame and handles it to completion (`server.go:85-107`). Each `didOpen`, `didChange` and `didSave` runs `compiler.New().WithPackageDir(dir).WithOverlay(all open documents).SemanticModel()` from scratch (`server.go:370`): the module loader, the standard library, protocol and derive lowering, type checking, borrow checking, discipline, effects and kernel analysis for the root package and everything it imports. Nothing is cached between analyses. `$/cancelRequest` is accepted and ignored (`server.go:210`). There is no debounce. A model that fails any phase is stored as `nil` (`server.go:372`), so there is no last-good model on `specification`. PR #829 adds one, for completion only. Parsing is not error-tolerant in the compile path: any syntax error in any file of the package or of a dependency ends the analysis in the "modules" phase. The server's own syntactic features call the parser and ignore its errors, so they keep working, but the parser's recovery is weak (finding 9).

**Question 4: what runs when a workspace is opened.** Only the in-process front end. Stated plainly:

- *Runs:* scanner, layout and parser; the module loader; the embedded standard library; protocol, literal, derive, `try` and operator lowering; assembler-unit parsing, the seam checker, and `asm.Verify` for a unit that has an Oak fallback body (`compiler/asm_units.go:163`, in process); type checking; borrow checking; discipline; effects; kernel analysis.
- *Reads:* the enclosing `oak.mod`; the manifests and `.oak` files of every package the document reaches, through `vendor/`, a `replace` path (absolute or relative, not confined to the workspace) or `$OAKMODCACHE`; every `*.oakasm` in the document's directory.
- *Does not run:* the C compiler, a linker, tests, the `oak prove` deciders, Lean, TLC, a SAT solver, Metal tooling, a module download, any cache write. `modules.Fetcher` is constructed only in `internal/modcmd/deps.go:27`. The `exec.Command` sites reachable from the `compiler` package are in `protocol_refine.go` (TLC, behind `oak protocol --conform --tlc`) and the checked-bundle commands; `check` reaches neither.
- *Run-time confirmation* (`t40_security.py`, snapshot and head): with `PATH` holding only logging shims for 33 tools, `CC` pointed at a shim, a manifest that requires a module at `https://127.0.0.1:<port>/…`, and a second workspace with `link`, `framework`, `replace`, a protocol, two theorems, `import(std)` and `import("host")`:

  ```
  external programs executed (shim log): none
  TCP connections to the manifest's archive URL host: none
  files created or modified under the workspace, TMPDIR, OAKCACHE, OAKBIN, OAKMODCACHE during the session: none
  ```

The property is not enforced by structure or by a test: the server's package graph links `os/exec` and `net/http` through `compiler` and `modules`. Two denial-of-service cases remain (finding 10), and the extension's `oak.serverPath` setting is a separate execution path (finding 12).

Questions 2, 5, 6 and 7 are answered by the findings, section 5 and section 7.

## 3. Findings

### 1. The VS Code extension cannot start the server: it runs `oak lsp --stdio`, which is a usage error

**Severity:** high. **Status:** CONFIRMED in both halves; not run end to end inside VS Code.

`editors/vscode/src/extension.js:13-17` passes `transport: TransportKind.stdio` with `args: ["lsp"]`. For a command executable with that transport, `vscode-languageclient` 9.0.1 (the version `package.json` pins with `^9.0.1`) appends a flag. From `client/src/node/main.ts` at tag `release/client/9.0.1`:

```ts
const args: string[] = json.args !== undefined ? json.args.slice(0) : [];
const transport = json.transport;
if (transport === TransportKind.stdio) {
    args.push('--stdio');
```

The server rejects it:

```
$ $OAK lsp --stdio </dev/null; echo "exit=$?"
unknown flag: --stdio
exit=2
$ $OAK_HEAD lsp --stdio </dev/null; echo "exit=$?"
unknown flag: --stdio
exit=2
```

The launch line has been the same since the server landed (`ed56b3eb`). At that commit `oak lsp` parsed its arguments with a Go flag set (`cli.go:522-526`), which also refuses an undefined flag, so the extension has probably never started the server (SUSPECTED for the history; it would be confirmed by installing the extension at `ed56b3eb`). No CI job packages, loads or launches the extension, and `server_test.go` drives `Serve()` over in-memory pipes, never the binary with the extension's argument list.

**Why it matters:** this is the only editor integration, and README line 292 points users to it. The fix is one line on either side; do both, because other clients also pass `--stdio` by convention.

### 2. Ordinary typing and hovering kill the server, and nothing recovers

**Severity:** high. **Status:** CONFIRMED at snapshot, head and on the PR #829 binary.

`frames.py` (10 lines, appendix) writes `initialize`, `didOpen` and an optional hover as Content-Length frames.

(a) A nil dereference in the server's own code. Hover renders an untyped declaration with `d.Value.String()` without checking `d.Value` (`lsp/server/server.go:617`; the same at `:573` for a local):

```
$ python3 frames.py 'a := (x: u8)\n' 0 0 | $OAK lsp >/dev/null; echo "exit=$?"
panic: runtime error: invalid memory address or nil pointer dereference
  lsp/server.declaredSignature   lsp/server/server.go:617
  lsp/server.(*Server).hover     lsp/server/server.go:533
exit=2
```

`a:= theorem (x: u8) { x == x }` (one stray `=`) does the same, and so does hovering the local in `main: (): i32 = {\n  a := (x: u8)\n  0\n}`. Mutation fuzzing found this; it is not covered by PR #822.

(b) The parser panic that `syntax-frontend` reported, reached by typing. The file must exist on disk:

```
$ mkdir -p ws && printf 'package main\n' > ws/main.oak
$ DIR=$PWD/ws python3 frames.py 'package main\n\nmain: (): i32 = {\n  buf: [0x\n' | $OAK lsp >/dev/null; echo "exit=$?"
panic: interface conversion: ast.Expression is nil, not *ast.IntegerLiteral
exit=2
```

Because the server receives the whole document on every keystroke, writing any hexadecimal or binary array length (`buf: [0x10]u8`) passes through this state and kills the server each time. Fuzzing 7,658 single-token insertions hit it exactly at `[0x`.

(c) Two million unclosed `[` overflow the Go stack inside the parser (`runtime: goroutine stack exceeds 1000000000-byte limit`). That cannot be recovered in Go and needs a depth limit.

(d) There is no `recover()` anywhere in `lsp/server` (`grep -c 'recover()' lsp/server/server.go` prints 0). The whole compiler runs in the server's process on text that is incomplete by definition, so every compiler panic is a server death. `vscode-languageclient`'s default error handler stops restarting a server that keeps crashing, so one bad line under the cursor disables the server for the session.

**Why it matters:** a language server must survive every byte sequence a user can type. Fix (a) and add a boundary for (d) in the server; (b) is PR #822; (c) is `syntax-frontend` SF-11.

### 3. In a flat directory of single-file programs the editor shows nothing at all; the standard library and `examples/` are such directories

**Severity:** high. **Status:** CONFIRMED.

The server's unit of analysis is the directory (`server.go:359-370`). The command line has a second rule: a single file stands for a package (`115-tooling.md` §1). The repository's own Oak sources depend on the second rule. `stdlib/` holds 57 files with 52 different `package` clauses, and `examples/` holds 14 unrelated programs.

Copy of `stdlib/`, with a type error injected into the open buffer (`pub utf32_width: (value: u32): u32 = true`):

```
$ python3 t03_stdlib_err.py $OAK stdlib_copy/strings.oak
open with an injected type error (u32 function returns true): 311 ms -> {"diagnostics": [], …}
hover on ascii_lower: … "ascii_lower: (value: u8): u8"        # syntax only: no checked model
```

The command line, on the same content as a single file, reports it:

```
$ $OAK vet strings.oak
error[OAK-T1101]: strings.oak:26:5: [type error] function utf32_width: expected return type u32, got Bool
```

The same in a copy of `examples/` (`t04_examples.py`): appending `broken_fn: (): i32 = true` to `stdlib_ring.oak` publishes zero diagnostics, while `oak vet stdlib_ring.oak` reports `OAK-T1101`.

The cause is in two steps. Compiling the directory as one package fails in the module phase (`OAK-M0103: package clause "array_list" disagrees with "arena" in a sibling file`, or a parse error in an unrelated sibling). Those diagnostics carry no file, and `lspDiagnostics` drops a file-less diagnostic unless the directory holds exactly one `.oak` file (`server.go:405`, `diagnostics` finding 5).

**Why it matters:** nobody can develop the standard library with the language server, the maintainer included. A new user who keeps two scratch programs in one folder gets an editor that looks dead. The server and the command line must agree on what a package is before 1.0 (freeze risk 2).

### 4. Test files are never checked

**Severity:** high. **Status:** CONFIRMED.

The server never calls `WithTestFiles`, and the loader skips `*_test.oak` unless tests are included (`compiler/modules.go:892`). Package `mf2` (`t18_multifile2.py`), with `bad: i32 = true` injected into `main_test.oak`:

```
server after injecting the error (unsaved): {'main.oak': [], 'main_test.oak': []}
server after saving it:                     {'main.oak': [], 'main_test.oak': []}
oak test: exit 2: ERROR  (0 cases, 0 discarded, seed 1) / typecheck failed:
hover in the test file: helper: 'helper: fn() -> i32' | test_check: None
```

Names from `import(testing)` have no hover, and theorems in test files (`testing-infra` TI-03) are invisible too.

**Why it matters:** the maintainer wants the testing infrastructure to be very good; in the editor, tests are unchecked text.

### 5. Errors outside the open document are invisible, and what is shown goes stale

**Severity:** high. **Status:** CONFIRMED (`t18_multifile2.py`, `t17_multifile.py`). This extends `diagnostics` finding 5.

With `main.oak` open and clean, and one fault at a time introduced on disk elsewhere:

| Fault | Server publishes | `oak build` |
|---|---|---|
| type error in sibling `util.oak`, not open | `{'main.oak': []}` | exit 1, `OAK-T1101` |
| type error in dependency `geo/geo.oak`, not open | `{'main.oak': []}` | exit 1, `OAK-T1101` |
| syntax error in the dependency | `{'main.oak': []}` | exit 1, `OAK-P0000` |
| broken `oak.mod` (`modul example.com/mf`) | `{'main.oak': []}` | exit 1, `OAK-M0112` |

Diagnostics are published only for open documents of the directory being analyzed (`server.go:363-390`). In every row above hover also loses the names that sibling files declare (`hover limit: None | helper: None`), because the model is discarded.

Staleness:

- With `geo/geo.oak` and `main.oak` both open, a breaking edit to `geo.oak` re-publishes only `geo.oak`. `main.oak` keeps its clean state until it is edited itself; then three errors appear.
- Closing `geo.oak` without saving leaves `main.oak` with the errors computed from the discarded buffer.
- The extension registers a watcher for `**/*.oak`, and the server ignores `workspace/didChangeWatchedFiles` (it falls to the default case, `server.go:284`). A change made on disk by `git checkout` or another tool is not seen until the next edit or save.
- `publishDiagnostics` carries no document version, so a client cannot discard a result computed for an older text.
- A file that is new and not yet on disk gets no analysis: the loader lists the directory and the overlay only replaces files that exist.

**Why it matters:** the invariant a user relies on is "if the build would fail, the editor shows at least one error". It does not hold for any of these cases.

### 6. Every keystroke re-checks the whole program on the request loop: no cache, no debounce, no cancellation

**Severity:** high. **Status:** CONFIRMED.

CPU time per analysis, measured over repeated `didChange` (`t21_cpu.py`), and wall-clock ranges:

| Document | Lines | CPU per analysis | Wall | Resident |
|---|---|---|---|---|
| no imports | 3 | 1 ms | 0 to 1 ms | 34 MB |
| `import(std)` and nothing else | 5 | **1,415 ms** | 1.4 to 2.7 s | 350 MB |
| `import("strings")`, one call | 5 | 502 ms | 0.56 to 0.88 s | 158 MB |
| 1,000 one-line functions | 1,004 | 118 ms | 0.12 to 0.19 s | 74 MB |
| 2,000 | 2,004 | 350 ms | 0.37 to 0.74 s | 108 MB |
| 4,000 | 4,004 | 1,098 ms | 1.2 to 1.4 s | 171 MB |
| 8,000 | 8,004 | 4,373 ms | 6.4 to 10.1 s | 277 MB |
| 20,000 | 20,004 | not measured | 60 to 90 s | 404 MB |
| `stdlib/strings.oak` as its own package | 1,286 | 708 ms | 0.67 to 1.5 s | 171 MB |
| `stdlib/json.oak` as its own package | 948 | not measured | 0.96 to 1.3 s | 179 MB |
| `stdlib/math.oak` as its own package | 1,199 | not measured | 0.13 to 0.29 s | 70 MB |

Doubling the size multiplies the cost by three to four (`compiler-pipeline` F7). `oak vet` on the same inputs takes the same time (2.8 s for the `import(std)` file, 14.2 s for 10,000 functions), so the server adds nothing and saves nothing. One line holding `1 + 1 + …` with 10,000 terms takes 2.2 s and with 100,000 terms 268 s, during which the server answers nothing.

A burst of 30 `didChange` notifications on a 1,504-line document (`t19_storm.py`):

```
publishDiagnostics received: 30 (one per change => no coalescing/debounce); carries a document version: False
hover answered after 4289 ms (= 15.9 x one analysis)
```

A hover that needs no analysis waits behind all of them, and `$/cancelRequest` changes nothing (`t10_lifecycle.py` A5: the cancelled hover returned its result after 2.2 s).

**Why it matters:** 32 of the 62 `.oak` files under `examples/` say `import(std)`. For such a file, typing a 20-character line queues about 28 CPU-seconds of analysis before the diagnostics describe the current text. The maintainer's "that needs to be fast" applies first to the edit loop.

### 7. The proof system is invisible in the editor

**Severity:** high against the maintainer's direction; a gap, not a defect. **Status:** CONFIRMED.

Probe `thm/main.oak` holds five theorems; `oak prove` decides three, refutes one and leaves one open. In the server (`t20_theorems.py`):

```
open thm/main.oak: 2 ms, diagnostics: []
line 13  hover(name)='never_zero: fn(u8) -> Bool'  hover('theorem')=None
symbols: [… ('never_zero', 12), ('mul_commutes', 12), …]            # kind 12 = Function
tokens line 6: [('function', 'add_commutes'), ('function', 'theorem'), …]
textDocument/codeLens -> error -32601     workspace/executeCommand -> error -32601
```

A refuted theorem has no diagnostic. A theorem is a function in hover and in the outline. The word `theorem` is colored as a function name by the server and by the TextMate grammar.

What an integration can build on, and what is missing:

- `prove.Theorems(model, cases)` (`prove/prove.go:95`) takes the semantic model the server already holds and decides in process, with no external program.
- `prove.Result` carries a name, a status and a prose `Detail`. It has no source location and no structured counterexample, and `oak prove` has no machine-readable output (`cli-dx`, `diagnostics` finding 17).
- Speed: `oak prove --solver go` took 1.5 to 1.7 s for the five theorems. The default solver took 36 s on first use, because it compiles the Oak-written solver with the C compiler, and 2.8 s afterwards. An editor path must not need a C compiler (finding 10's guarantee), so it needs the Go ladder or a solver shipped built (`cli-dx` CLI-09).
- The decider starts a worker per CPU and takes no context, so it cannot be cancelled or budgeted from an editor.
- The two solvers print different text for the same verdict (`counterexample x=255` and `counterexample x = 255`), so nothing can parse it reliably.

A good integration is described in section 5, and its work items are LE-12 to LE-14.

### 8. A five-line file that says `import(std)` receives 25 diagnostics at lines 3,580 to 7,661

**Severity:** medium. **Status:** CONFIRMED.

```
$ python3 t15_stddiags.py $OAK
5-line document with import(std): 25 diagnostics after 3144 ms; document has 5 lines
  by (severity, code): {(3, 'OAK-T0701'): 25}
  start lines: [3579, 3590, 3641, 4290, …, 7660]
same document after adding a sibling file other.oak: 0 diagnostics
```

They are information diagnostics about the spliced standard library. They carry no file, so the "only document of its directory" rule (`server.go:405`) pins them on the user's file at lines that do not exist. An editor clamps them to the last line. With a second file in the directory they vanish.

**Why it matters:** the first program a user writes shows 25 problems that are not theirs. The same rule is what hides real errors in finding 3.

### 9. Hover and definition answer few of the questions a user asks, and lose what they have on any error

**Severity:** medium. **Status:** CONFIRMED (`t01_basic.py`, `t17_multifile.py`, `t61_midedit.py`).

On `examples/modules/main.oak`, which compiles:

| Cursor on | Hover | Definition |
|---|---|---|
| `p` in `p := geo.make(-20, 15)` | `p := (geo.make)((-20), 15)` (a tree dump, no type) | the declaration |
| `make` in `geo.make` | `make: member` | `null` |
| `geo` (import alias) | `null` | `null` |
| `i32`, a keyword, an import path | `null` | `null` |
| `.Line` (variant) | `Line: member` | `null` |
| `main` | `main: fn() -> i32` | the declaration |

- The checker already answers the missing questions: `TypeChecker.ExpressionTypeAt(token)` (`typechecker/mono.go:259`) and `TypeEnvironment.CheckedDeclarationType(decl)` (`typechecker/borrow_storage.go:42`) exist and the server does not call them.
- Definition never leaves the package, and it returns `null` for anything after a dot (`server.go:759`). The standard library is embedded in the binary, so there is no file to jump to; that needs a decision (open question 6).
- On any error in the package, the model is `nil`. Hover on a top-level name falls back from `fn(i32) -> i32` to the source spelling `(v: i32): i32`, and names declared in sibling files return `null`.
- Parser recovery is weak. Typing `k *` or `k.` at the end of a statement inside a function makes every later declaration disappear from the outline (`symbols: ['first', 'second']` instead of four) and from hover.
- Every syntax error arrives at line 1, column 1 with the absolute path in the message (`syntax-frontend` finding 2):

  ```
  ('OAK-P0000', '1:1', "<path>: expected operand after \"*\"")
  ```

- There is no documentation in hover because there is no doc-comment form (`cli-dx` CLI-10).

### 10. A named pipe or a device symlink beside a source file hangs the server or exhausts memory

**Severity:** medium. **Status:** CONFIRMED (`t41_dos.py`).

The loader reads every `*.oak` entry of the directory with `os.ReadFile`, with no file-type check and no size limit (`compiler/modules.go:840-852, 881-915`). The manifest has a 1 MiB limit; sources have none.

```
sibling .oak is a FIFO (mkfifo pipe.oak)   diagnostics=None | hover: NO ANSWER within 20 s (server blocked) | peak rss 33 MB
sibling .oak is a symlink to /dev/zero     diagnostics=None | hover: KILLED by the test at rss 1560 MB after 0.5 s (still growing)
sibling .oak is a symlink loop             diagnostics=[]   | hover: answered                                # the read error is dropped
```

A git repository can carry `x.oak -> /dev/zero`. Opening any file in that directory is enough; no build is requested. `oak build` has the same exposure but is an explicit act.

### 11. The server keeps one semantic model per directory forever

**Severity:** medium. **Status:** CONFIRMED (`t22_memory.py`).

`didClose` deletes the document text and never the entry in `s.models` (`server.go:244-255`).

```
 1 directories opened and closed, 0 documents open: rss 381 MB
 8 directories opened and closed, 0 documents open: rss 866 MB
16 directories opened and closed, 0 documents open: rss 1343 MB
5 s later, idle: rss 1343 MB
```

That is about 80 MB per package that uses `import(std)`, with nothing open. PR #829 adds a second retained model per directory (`checked`).

### 12. The VS Code extension is a development stub: nothing builds, tests or publishes it, and several details are wrong

**Severity:** medium (beyond finding 1). **Status:** CONFIRMED by reading, except where marked.

- **No pipeline.** No workflow mentions `editors/`, `vsce` or `ovsx`. There is no lockfile, no `.vscodeignore`, no `repository` field, no icon and no changelog. The dependency is unbundled and floats (`"vscode-languageclient": "^9.0.1"`).
- **`"license": "MIT"`** in `package.json:7` contradicts the decision that the project has no license. A Marketplace listing would state MIT. This needs a decision, not a file.
- **Publisher `oak-lang`** and name `oak-language` form the permanent identifier `oak-lang.oak-language`. Whether the publisher exists on the Marketplace and on Open VSX was not checked (SUSPECTED unregistered).
- **`oak.serverPath` can be set by a workspace.** It has no `scope`, so a repository's `.vscode/settings.json` can point it at an executable in the repository, which a trusted workspace then runs. The usual protection is `"scope": "machine-overridable"`.
- **No workspace-trust declaration.** An extension with a `main` that does not declare `capabilities.untrustedWorkspaces` is disabled in Restricted Mode (VS Code's documented default; not run here), so an untrusted folder gets no highlighting either.
- **`oak.mod` is mapped to language `oak`** (`package.json:18`). The manifest is sent to the server as an Oak document and receives Oak semantic tokens (`t17_multifile.py` case 12 returns 8 tokens for a two-line manifest). An unsaved manifest edit is not used, and a manifest error is not shown (finding 5).
- **No version coupling.** `serverInfo` is `{"name": "oak"}` with no version (`server.go:208`); the extension does not check `oak version`; changing `oak.serverPath` needs a window reload.
- **`context.subscriptions.push(client.start())`** pushes a Promise, which is not a disposable (`extension.js:23`).
- **The grammar and the server's word lists have drifted from the language.** `oak.tmLanguage.json` lacks the reserved words `try` and `return` (`token/token.go:91-92`), block comments (`scanner/scanner.go:243`), `u128`, `ptr`, `string`, `f8e4m3` and `f8e5m2`, the radix form `16rFF`, hexadecimal floats, and every contextual word of the proof and protocol surface (`theorem`, `protocol`, `forall`, `exists`, `tag`, `literals`, `kernel`). Identifiers are matched as ASCII although the scanner admits XID_Start letters (`util/util.go:14`). The server's `builtinTypes` (`server.go:851`) lacks `ptr`, `f8e4m3` and `f8e5m2`; PR #829 adds a third list.
- **`language-configuration.json`** has no block comment, and its indentation rule knows only `{`, so a layout-style body does not indent.
- **Nothing else exists:** no tree-sitter grammar, no linguist entry, no configuration or documentation for Neovim, Helix, Zed or Emacs (searched by file name and by word).

### 13. In an indentation-style document the outline, hover and definition are wrong

**Severity:** medium, low if layout is excluded from 1.0 (`syntax-frontend` SF-09). **Status:** CONFIRMED (`t16_layout.py`).

The compile path parses through `layout.New(scanner.NewFile(file))` (`compiler/compilation.go:414`, `compiler/modules.go:826`). The server's own features parse with `parser.New(scanner.New(text))` (`server.go:551, 586, 763, 831, 865`), without the layout pass. For a program that `oak vet` accepts and `oak run` executes:

```
== layout/main.oak
   symbols (name, kind, startLine, endLine): [('twice', 12, 2, 3), ('count', 12, 5, 5), ('total', 13, 6, 6), ('i', 13, 7, 7), ('main', 12, 13, 13), ('k', 13, 14, 14)]
   ( 8,12) n (use in condition)   hover=None   def=None
== layout_braces/main.oak                       # the same program with braces
   symbols: [('twice', 12, 2, 2), ('count', 12, 4, 12), ('main', 12, 14, 17)]
   ( 7,12) n (use in condition)   hover='n: i32 (parameter)'   def=(4, 8)
```

Locals appear as top-level variables, function ranges cover one line, and a parameter is not found. No `.oak` file in the repository uses layout bodies today, so the practical effect is small; the spec calls both styles first-class.

### 14. PR #829 (completion) works for the cases its test covers and fails for the main use of completion

**Severity:** medium, because P7 names it as the remaining language-server work. **Status:** CONFIRMED on a binary built from `d1ecdb4e` (`t50_completion.py`).

Works: `geo.` lists seven exported members with types; a prefix filters; `(.` lists variants.

Fails:

- **A newly added import offers nothing, and cannot.** Completion reads imported members from the last model that compiled. An unused import is an error (`OAK-M0107`), so a file with a new import does not compile until a member is used, and the member cannot be completed until the file compiles.

  ```
  `strs.` right after adding strs := import("strings")   -> 0 items
  ```

- A call-result receiver gets the wrong list: `geo.origin().` offers the variants `Dot` and `Line`.
- Comments and strings are not excluded: `// see geo.` offers seven items.
- A removed member is still offered while the document is mid-edit (`still offers the removed make: True`); the stale model has no bound.
- An inferred local in a document that has not compiled yet offers nothing (`q.` gives 0 items).
- A parameter inside a layout body offers nothing (finding 13).
- With `import(std)` the empty prefix returns 727 items with `label`, `kind` and `detail` only: no `sortText`, so locals are sorted among the prelude's names.
- The identifier test is ASCII-only (`isIdentifierByte`).
- It is not rebased: its base is older than the snapshot.

### 15. Protocol conformance gaps

**Severity:** low. **Status:** CONFIRMED (`t10_lifecycle.py`, `t11_framing.py`, `t12_uris.py`, `t13_positions.py`).

- Requests are served before `initialize`; a second `initialize` succeeds; requests are served after `shutdown`; `exit` without `shutdown` exits 0. The protocol asks for `-32002`, `-32600`, `-32600` and exit status 1.
- A client response (an `id` with `result` and no `method`) is answered with an error response for the same id (`method not found: `). This will matter as soon as the server sends any request of its own.
- Well-framed invalid JSON, or a JSON array, ends the session instead of returning `-32700` or `-32600`. The spec section and a test pin this.
- A `didChange` that carries a `range` is treated as a full replacement: the document becomes the inserted text. The server advertises full sync, so a conforming client never sends one, but nothing rejects it.
- Published URIs are rebuilt from the path, so they differ from the client's spelling for reserved characters that VS Code encodes (`+ @ : ; = &`) and for `file://localhost/`. Clients that decode URIs cope; one that compares strings would not.
- A document with lone-CR line endings is one line to the scanner. In a CRLF document a line comment's token includes the `\r`.
- Header lines are unbounded; only bodies have the 16 MiB limit.
- No `positionEncoding` negotiation, no progress, no `window/showMessage`, no `serverInfo.version`.
- On Windows, `uriPath` and `fileURI` would produce wrong paths and URIs (`server.go:330-347`; SUSPECTED, read only).

### 16. Semantic tokens are lexical guesses, and quadratic in the number of multi-line tokens

**Severity:** low. **Status:** CONFIRMED.

- `main` in `package main` is a function; `theorem` is a function; `larger` in `geo.larger[i32](…)` is a property; a variant constructor `.Line(3)` is a function (`t01_basic.py`). The checked model is not consulted.
- `lineLength` splits the whole document for each multi-line token (`server.go:957-963`). With two-line block comments (`t60_misc.py` part C):

  ```
  1000 comments: 0.05 s CPU    2000: 0.22 s    4000: 0.85 s    8000: 3.49 s
  ```

- Only `full` is offered, so every edit re-sends every token.

### 17. Documentation defects

**Severity:** low. **Status:** CONFIRMED.

- `115-tooling.md` has two sections numbered 4 (lines 132 and 142), and code comments cite "section 4".
- The failure code `OAK-LSP` (`server.go:385`) is outside the code grammar (`diagnostics` finding 5).
- `STABILITY.md` has no row for `oak lsp` or for editor support.

## 4. Freeze risks

| # | Surface | Why it is hard to change later | Decision needed | Recommendation |
|---|---|---|---|---|
| 1 | The `oak lsp` invocation | Every editor configuration hard-codes the argument list | Which flags exist | Accept `--stdio`; accept and ignore `--clientProcessId=<n>`; refuse socket and pipe transports with a clear message. State it in `115-tooling.md`. |
| 2 | What a package is, for tools | The server says "the directory"; the CLI also says "one file" | One rule for both | Give the loader one function that maps a file to its package and use it in the CLI and the server (`compiler-pipeline` CP-07). Either move each standard-library package into its own directory or define "a file whose `package` clause no sibling shares is its own package". |
| 3 | Extension identity | Publisher and name are permanent on the Marketplace and Open VSX | Publisher id, extension name, the `license` field | Register the publisher on both before 1.0; publish a `0.x` pre-release from CI; settle the `license` field in line with the no-license decision. |
| 4 | Setting names | `oak.serverPath` and `oak.trace.server` become user configuration | The namespace | `oak.server.path` (machine-overridable), `oak.server.extraEnv`, `oak.prove.onSave`, `oak.trace.server`. Decide before first publication. |
| 5 | Language ids and file associations | Themes, snippets and other extensions key on them | Ids for `.oak`, `oak.mod`, `.oakasm` | `oak`, `oak-mod`, `oak-asm`; scope names `source.oak`, `source.oak-mod`, `source.oak-asm`. |
| 6 | Proof verdicts as diagnostics | Editors and CI will match the codes and the data shape | Codes and the counterexample schema | Reserve the `V` family numbers now (`diagnostics` DG-20) and define one JSON shape shared by `oak prove --json` and the diagnostic's `data`. |
| 7 | Whether editor support is in the 1.x promise | Users will assume it is | A `STABILITY.md` row | "The capability set only grows within 1.x; diagnostics codes follow the code policy; the extension follows its own semver." |
| 8 | Doc comments | Hover documentation needs a comment form, and the standard library's comments must follow it before its freeze | The form | Decide with `cli-dx` CLI-10 before the v1 package cut. |
| 9 | Go packages `lsp` and `lsp/server` | Exported and importable today | Whether they are API | Move under `internal/` (`compiler-pipeline` CP-06). |

## 5. Gaps against a 1.0 user's expectations

Every gap in this table can be closed compatibly after 1.0, because LSP capabilities are negotiated per session. None of them forces a freeze decision except through section 4.

| Gap | Notes |
|---|---|
| Completion | PR #829, with finding 14 fixed |
| Typed hover for locals, members and expressions; hover documentation | The checker APIs exist; documentation needs doc comments |
| Definition across packages and into the standard library | Needs a place for the embedded sources (open question 6) |
| References and rename | Needs a resolved-name index; the current name-matching approach cannot be extended to it |
| Signature help, inlay hints for inferred types | From the checked model |
| Formatting | `fmtcmd.CanonicalWhitespace` and `SameSyntax` exist (`internal/fmtcmd`); wiring is small |
| Code actions | Needs machine-applicable fixes on diagnostics (`diagnostics` gap) |
| Workspace symbols; nested document symbols (fields, variants, methods) | |
| Diagnostics for the whole module, related locations, notes and help, links from codes | `diagnostics` DG-09, DG-19 |
| Folding and selection ranges, document highlights | From the syntax tree |
| Tests in the editor (run, debug, results) | Needs `oak test --json` and source locations (`testing-infra` TI-06) |
| Other editors | Each is a short configuration once `--stdio` works; highlighting outside VS Code needs a tree-sitter grammar |
| GitHub highlighting | Linguist accepts a new language only once it is in wide use; plan for it after 1.0 |

**The proof integration the maintainer's direction calls for** (question 6):

- **Diagnostics.** A refuted theorem is an error at the theorem's name, with the counterexample as text and as structured `data`, and each parameter of the counterexample as a related location. An open theorem is a warning that names the rung that gave up and its budget. A decided theorem has no diagnostic.
- **Code lens above each theorem:** `decided: 65,536 cases, 12 ms`, `refuted: x = 255`, or `open: node budget exceeded`, with actions "Prove", "Prove with a larger budget", "Copy counterexample as a test" and "Write the Lean statement".
- **Triggers.** On save and on demand, never per keystroke; cancelled when the document changes; progress reported through `$/progress`.
- **A verdict cache** keyed per theorem on the theorem, the callees it reaches and the compiler, so an unchanged theorem costs nothing.
- **Presentation.** `theorem`, `protocol`, `forall` and `exists` are keywords in both grammars; a theorem has its own entry in the outline with `detail: theorem`; hover on a theorem shows its status and when it was last decided.
- **Protocols.** The same lens for invariants and liveness, and a counterexample trace shown as a sequence of states.
- **Native verification.** The semantic model already carries `NativeVerdicts` and `NativeFallbacks` (`compiler/compilation.go:223-224`); a lens per function can show proven, trusted or left to C when native lowering is requested.

**What the native replacement of Lean, TLA+, Apalache and Stateright needs from this area.** Nothing in the editor depends on those tools today. To make native proofs usable in the edit loop the prover needs: an in-process entry point that takes a context and a budget; structured verdicts with source spans and counterexamples or traces; no C compiler on the default path; and a per-theorem cache. A state-space explorer that replaces TLC needs the same verdict and trace shape so that one editor view serves both.

**Minimum editor experience recommended for 1.0** (question 7):

1. The published extension starts the server, and CI proves it on every commit.
2. The server never dies on user input.
3. Diagnostics agree with `oak vet` for the document's package, tests included, with real positions, for every file of the module.
4. Diagnostics follow typing within 300 ms at the 95th percentile for a 2,000-line package that imports the standard library, on the reference machine, with stale work cancelled.
5. Hover shows checked types everywhere; definition crosses packages and reaches the standard library; completion works on a newly added import; formatting calls `oak fmt`.
6. Theorem verdicts appear as diagnostics and code lenses on save.
7. A VS Code extension on the Marketplace and Open VSX built by CI, plus documented configurations for Neovim, Helix, Zed and Emacs.

References, rename, signature help, inlay hints, code actions, the test explorer and a tree-sitter grammar can follow in 1.x.

## 6. Debt and maintainability

- **One file, two tests.** `server_test.go` has one happy-path test and one framing test. Nothing tests a multi-file package, a test file, a syntax error, a dependency, a crash, latency or the extension.
- **Three hand-kept word lists** (TextMate grammar, `builtinTypes`, PR #829's `primitiveTypeNames`) plus the contextual keywords in `semanticTokens`. All have drifted. They should be generated from `token` and `typechecker`.
- **Name matching instead of resolution.** Hover, definition and completion find a declaration by comparing identifier text within a function or a file (`server.go:555-580, 765-820`). References and rename cannot be built on that.
- **Repeated parsing.** Each hover scans the document once and parses it up to twice (`tokensOf`, `localDeclaration`, `declaredSignature`), with no parsed-document cache.
- **A vestigial mutex.** `s.mu` guards maps that only one goroutine touches. The server has no concurrency design to protect.
- **Map-order dependence.** A failure without diagnostics is attached to `open[0]` before `open` is sorted (`server.go:385-387`), so the document that receives it can change between analyses (SUSPECTED; no input that takes this branch was found).
- **`uriOf` re-marshals** the decoded parameters to read the URI (`server.go:317-326`), and `decode` ignores its fourth parameter.
- **`truncate` cuts at a byte offset** (`server.go:636`), which can split a multi-byte character.
- **CI coverage.** `stdlib.yml:43` runs `go test -race ./lsp`, which is the position package only, not `./lsp/server`. Whether another shard runs the server's tests under the race detector was not checked; it will matter once the server is concurrent.
- **Stale for 11 weeks.** The server directory has three commits (2026-09-11 and 2026-09-12) while the language changed daily.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| LE-01 | Make the extension start the server | Finding 1 | `oak lsp --stdio` serves; `--clientProcessId=1` is accepted; `extension.js` drops `transport`. A CI job launches the built binary with the extension's exact argument list through `vscode-languageclient` and receives a `publishDiagnostics`. | S | P0 | none |
| LE-02 | A crash boundary and the hover nil fix | Finding 2 | `python3 frames.py 'a := (x: u8)\n' 0 0 \| oak lsp` exits 0 with a `null` hover. A panic injected into the checker yields one `OAK-I0001` diagnostic and the next request is answered. `FuzzServerSession` (mutated corpus documents, all requests) runs 60 s in CI without a death. | S | P0 | DG-02, CP-12 |
| LE-03 | Parser cannot kill the server | Finding 2 (b), (c) | The `buf: [0x` and two-million-`[` sessions end with diagnostics and a live server. | S | P0 | SF-03 (#822), SF-11 |
| LE-04 | One package rule for the CLI and the server | Finding 3, freeze risk 2 | Opening `stdlib/strings.oak` and `examples/stdlib_ring.oak` with an injected type error publishes `OAK-T1101` at the right line. A test asserts that `oak vet <file>` and the server agree on the file set for every `.oak` file in the repository. | M | P0 | CP-07 |
| LE-05 | Check test files | Finding 4 | In `mf2/`, `bad: i32 = true` in `main_test.oak` publishes `OAK-T1101`; hover on `test_check` shows its type; the non-test files' diagnostics are unchanged. | S | P0 | none |
| LE-06 | Publish every diagnostic of the module, with positions, and keep them current | Findings 5, 8, 9 | For each row of finding 5's table the server publishes at least one error on the faulty file, open or not. The `import(std)` probe publishes zero diagnostics on the user's file. A dependent open package is re-published after a dependency edit, after `didClose` and after `didChangeWatchedFiles`. `publishDiagnostics` carries `version`. A syntax error's range is the offending token. | M | P0 | DG-01, DG-06, DG-09, SF-02 |
| LE-07 | Analysis off the request loop, debounced and cancellable | Finding 6 | In the 30-change burst at most three analyses run and the hover is answered within 50 ms. `$/cancelRequest` returns `-32800`. `go test -race ./lsp/...` passes. | M | P0 | CP-13 |
| LE-08 | A front-end cache for unchanged packages | Finding 6 | Repeated `didChange` on the five-line `import(std)` file costs at most 50 ms of CPU per analysis. A 2,000-line package importing `strings` stays under 300 ms at the 95th percentile on the reference machine; a benchmark in CI holds the threshold. | L | P0 | CP-05 |
| LE-09 | Bound what the server reads and keeps | Findings 10, 11 | A FIFO, a device or a file over a stated limit beside a source yields one diagnostic within 1 s. After 16 packages are opened and closed the resident size returns to within 50 MB of the baseline. A test runs a session with `PATH` set to failing shims and asserts that nothing was executed. | S | P0 | none |
| LE-10 | Hover and definition from the checked model | Finding 9 | On `examples/modules/main.oak`: hover on `p` shows `p: geometry.Point`, on `make` its signature, on `geo` the package path. Definition on `geo.make` opens `geometry/point.oak:9`. Definition on a standard-library name opens its source. Hover keeps checked types while another function has a type error. | M | P0 | LE-08, open question 6 |
| LE-11 | Land completion with its defects fixed | Finding 14 | `strs.` directly after a new `import("strings")` lists exported members. `geo.origin().` offers no variants. Nothing is offered inside comments and strings. Locals sort before prelude names. Rebased on head. | M | P0 | DG-10 or a tolerant loader |
| LE-12 | Structured proof results | Finding 7 | `prove.Result` carries the theorem's span and a typed counterexample; `prove.Theorems` takes a context and a budget and stops within 100 ms of cancellation; `oak prove --json` prints the same structure; both solvers print one text form. | M | P0 | DG-20, CLI-08, TI-11 |
| LE-13 | Theorem verdicts in the editor | Finding 7 | On save, `thm/main.oak` shows an error on `never_zero` with `x = 255`, a warning on `mul_commutes`, and a code lens on each theorem. No C compiler is invoked (shim test). An unchanged theorem is not re-decided (cache hit counted in a test). | M | P0 | LE-07, LE-12, CLI-09 |
| LE-14 | Keywords, outline and grammar for the proof and protocol surface | Findings 7, 12, 16 | Word lists are generated from `token` and `typechecker`. A grammar test tokenizes the syntax corpus and finds no unscoped reserved word. `theorem` is a keyword in both layers and theorems have `detail: theorem` in the outline. | S | P0 | none |
| LE-15 | Build, test and publish the extension from CI | Finding 12, freeze risks 3 to 5 | A workflow runs `npm ci` from a lockfile, packages a `.vsix`, runs an extension-host smoke test and publishes tagged releases to both registries. `oak.server.path` is machine-overridable. `capabilities.untrustedWorkspaces` is declared so highlighting works in Restricted Mode. `oak.mod` and `.oakasm` have their own language ids. The extension warns when `serverInfo.version` is older than it supports. | M | P0 | LE-01 |
| LE-16 | Layout-aware syntax features | Finding 13 | The `layout/main.oak` session returns the same symbols and hovers as `layout_braces/main.oak`. | S | P0 if layout is in 1.0, otherwise drop | SF-09 |
| LE-17 | Formatting through `oak fmt` | Section 5 | `textDocument/formatting` returns the edits `oak fmt` would make and none when the result would not parse to the same tree. | S | P1 | none |
| LE-18 | Lifecycle conformance | Finding 15 | Table-driven test: `-32002` before `initialize`, `-32600` after `shutdown`, exit 1 without `shutdown`, responses ignored, `-32700` for invalid JSON, a `range` change rejected, client URIs echoed. | S | P1 | none |
| LE-19 | Other editors | Section 5 | `docs/editors.md` has tested configurations for Neovim, Helix, Zed and Emacs; a CI job starts the server from Neovim headless and reads a diagnostic. | S | P1 | LE-01 |
| LE-20 | Tree-sitter grammar | Section 5 | A grammar parses every file of the syntax corpus without an error node, with highlight queries. | M | P1 | SF-05 |
| LE-21 | References, rename, signature help, inlay hints, nested and workspace symbols | Section 5 | Each has a server test on `examples/modules`; rename of `make` edits both packages and the result compiles. | L | P2 | LE-10 |
| LE-22 | Tests in the editor | Section 5 | A code lens on each `Test…` function runs it and reports pass or fail at the failing line. | M | P2 | TI-06 |
| LE-23 | Incremental tokens and linear `lineLength` | Finding 16 | 8,000 two-line comments tokenize in under 100 ms of CPU; `semanticTokens/range` is offered. | S | P2 | none |
| LE-24 | Documentation corrections | Finding 17 | `115-tooling.md` has unique section numbers and states the diagnostics that are and are not published; `STABILITY.md` has an editor row. | S | P1 | freeze risk 7 |

## 8. Open questions for the maintainer

1. **Is editor support part of the 1.0 promise, or a companion with its own version?** Recommended: part of it at the level of section 5's minimum list, with a `STABILITY.md` row that says the capability set only grows.
2. **What is a package when a directory holds unrelated files?** Recommended: one loader rule shared by the CLI and the server, and the standard library moved to one directory per package so that its own sources follow the rule users follow.
3. **Is the indentation style in 1.0?** If yes, LE-16 is required. If no, mark it "direction" and the server can ignore it (`syntax-frontend` SF-09).
4. **Should an unused import stay an error?** It makes completion on a new import impossible without special handling. Recommended: a warning by default and an error under the strict profile (`diagnostics` DG-10).
5. **When do proofs run in the editor, and with what budget?** Recommended: on save and on demand, a default budget of about one second per theorem, the in-process Go ladder until the Oak solver ships built, and never the C compiler.
6. **Where do standard-library sources live for go-to-definition?** Recommended: `oak` writes them read-only under `$OAKROOT/stdlib` on first use, or serves them under an `oak-stdlib:` scheme; decide together with `oak doc` for the standard library (`cli-dx` CLI-10).
7. **Which publisher id and license statement does the extension carry?** Recommended: register one publisher on both registries now and settle the `license` field before the first upload.
8. **Which editors are supported at 1.0?** Recommended: VS Code as the supported one; Neovim, Helix, Zed and Emacs documented and smoke-tested; others through plain LSP.
9. **Should PR #829 merge as it is?** Recommended: merge after the new-import case, the comment and string exclusion and the call-receiver case are fixed, since those are what a user meets first.

## Outside my scope

- `oak vet` accepts an empty file and a file that contains only `true`, with no `package` clause (`probe1/main.oak`: "no recorded assumptions"). `syntax-frontend` SF-04 covers file mode.
- `oak build` reports a type error that is in `util.oak` as `main.oak:7:13: variable __inl2_r` (`t18_multifile2.py` case 1). This is `diagnostics` finding 3.
- A parse message names the identifier token `IDENTITY` (`expected next token to be 'IDENTITY'`).
- `oak vet` prints a diagnostic of a single-file program with no file name (`error[OAK-T1101]: 13:1: …`).

## Appendix: reproduction material

All under `probes/lsp-editors/`. Run each as `python3 -u <script> $OAK` after sourcing the environment script.

`frames.py`, used in findings 1 and 2:

```python
# usage: python3 frames.py '<document text>' [hoverLine hoverChar]   -> writes initialize, didOpen (and hover) frames to stdout
import json, sys
def f(o):
    b = json.dumps(o).encode(); sys.stdout.buffer.write(b"Content-Length: %d\r\n\r\n" % len(b) + b)
import os; u = "file://" + os.path.join(os.environ.get("DIR", "/nonexistent-dir"), "main.oak"); text = sys.argv[1].encode().decode("unicode_escape")
f({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}})
f({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": u, "languageId": "oak", "version": 1, "text": text}}})
if len(sys.argv) > 3:
    f({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {"textDocument": {"uri": u}, "position": {"line": int(sys.argv[2]), "character": int(sys.argv[3])}}})
```

| Script | Covers |
|---|---|
| `lspdriver.py` | The JSON-RPC driver every script imports |
| `t01_basic.py` | Full session on `examples/modules`; findings 9, 15, 16 |
| `t03_stdlib_err.py`, `t04_examples.py` | Finding 3 |
| `t10_lifecycle.py`, `t11_framing.py`, `t12_uris.py`, `t13_positions.py` | Finding 15 and section 2 |
| `t14_latency.py`, `t19_storm.py`, `t21_cpu.py` | Finding 6 |
| `t15_stddiags.py` | Finding 8 |
| `t16_layout.py` | Finding 13 |
| `t17_multifile.py`, `t18_multifile2.py` | Findings 4, 5 |
| `t20_theorems.py` | Finding 7 and the method table |
| `t22_memory.py` | Finding 11 |
| `t30_fuzz.py`, `t31_known_crashes.py`, `t32_min.py` | Finding 2 |
| `t40_security.py`, `t41_dos.py` | Question 4, finding 10 |
| `t50_completion.py` | Finding 14 (needs `./oak-pr829`) |
| `t60_misc.py`, `t61_midedit.py` | Findings 9, 16; section 2 |

Raw outputs are beside the scripts (`t10.out`, `t11.out`, `t12.out`, `t13.out`, `t16.out`, `t17.out`, `t18.out`, `t20.out`, `cpu.out`, `mem.out`, `cmp.out`, `misc.out`, `lat/`, `fuzz/`, `crash/`, `sec/out.txt`, `dos/out.txt`, `head/recheck.out`).
