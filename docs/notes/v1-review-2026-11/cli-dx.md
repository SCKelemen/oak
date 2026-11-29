# cli-dx: the `oak` command line and the first-hour developer experience

Reviewer `cli-dx`. Snapshot `specification` @ `6152059b` (`$OAK`); every reproduction was re-run with
`$OAK_HEAD` (built 23:52, i.e. at or after `40d236d3`, before `df791979` = #826). In the files of this
area, `git diff 6152059b origin/specification` shows only `cbuild.go` (+4 lines, SDK link resolution)
and the README networking paragraph; #826 (read, not rebuilt) touches record placement, section
spelling and export names, none of the paths below. **Every finding in section 3 reproduces at head**
unless it says otherwise. Probe files and scripts are under
`probes/cli-dx/`
(`headcheck.sh` re-runs 27 of the reproductions against any binary; `gs/` is the README walk).

## 1. Scope covered

**Read in full:** `main.go`, `app.go`, `build_cmd.go`, `run_cmd.go`, `install_cmd.go`, `cbuild.go`,
`internal/{cliapp,cleancmd,envcmd,doccmd,vetcmd,listcmd,pkgargs,replcmd}`, `repl/repl.go` (line editor
and loop), `repl/session.go`, `buildcache/buildcache.go`, `toolchain/toolchain.go`,
`docs/spec/115-tooling.md`, README, `REPL_FEATURES.md`, clix `app_main.go` (signal contract).
**Read in part:** `prove_cmd.go` (command, output, witness), `oaksolver.go` (solver cache),
`compiler/verdict_cache.go`, `prove/witness.go` (`ApplyWitness`), `evaluator/evaluator.go` (integer
operators), `compiler/modules.go` (duplicate check), `app_test.go`/`main_test.go` (what is pinned).

**Ran:** the README "Getting started", "Compilation and targets", "Verification" and "Tools and tests"
commands literally; `oak help` and `oak help <command>` for all 18 commands and both topics; about 250
invocations covering no arguments, bad arguments, missing files, no `oak.mod`, paths with spaces and
Unicode, output overwriting, stdin, flag/environment precedence (through a logging C compiler wrapper),
exit codes, signals (a Python harness with separate process groups), concurrent builds (240 builds into
one output), completion scripts (bash 3.2 functional, zsh load), the REPL through a pipe and a
pseudo-terminal, 62 REPL-versus-compiled expression probes, and, after the coordinator's update,
`oak prove` and `oak protocol` as first-class commands.

**Not covered:** fish and PowerShell completion (neither shell is installed); anything on a Linux host
(the GNU `ld` concurrency case and the shared-`/tmp` exposure in finding 2 are inferred, and marked);
`oak lsp`, `oak test`, `oak mod`, `oak fmt` beyond flags and exit codes (other reviewers); `--metal`,
`--header`, `--lean` output content; a rebuild at `df791979`.

## 2. What is solid

- The README's main path works: build, run, `--emit-c`, `hello.oak`, `oak run examples/modules`, the
  three `--verified` targets, `core/wasm32`, `oak prove laws.oak`, `oak vet`, `oak test --run/--list`.
- Flag parsing is strict and uniform: unknown flags and commands exit 2, `-target` is refused with the
  right spelling, `--opt`/`--profile`/`--asm`/`--link` values are validated, no abbreviations, no
  config file, no implicit `OAK_<FLAG>` variables (`internal/cliapp/cliapp.go:33`).
- Precedence is as specified and verified through the wrapper: `--opt` over `OAKOPT` over 1; `--cpu`
  over `OAKCPU`; `--target` over `OAKOS`/`OAKARCH`, and a bad `OAKOS` is ignored when `--target` is given.
- External programs get argv, never a shell: paths with spaces, accents and CJK build and run.
- Toolchain-missing messages are actionable: `OAK_CC=/nonexistent` names the variable; an empty `PATH`
  gives `no C compiler (cc, zig, clang) on PATH; use --emit-c to write C instead, or set OAK_CC`; a
  missing cross toolchain lists zig, clang plus `OAK_SYSROOT`, and the GNU prefixes. `--verified`
  builds work with no C compiler at all.
- Build-cache lookups are digest-checked and publication is atomic; 240 concurrent builds into one
  output on macOS produced no corrupt output or cache entry (question 9; caveat in finding 18).
- Completion is generated from the live command tree: bash 3.2 completes commands, subcommands, flags
  and help topics; the zsh script loads and binds.
- No color is emitted anywhere outside the REPL, so `NO_COLOR` and non-TTY output are moot.
- Wrapping arithmetic, signed division and remainder, `MIN / -1`, narrowing and bit conversions agree
  between the REPL's evaluator and compiled code: 52 of 62 probes give the same value, the same
  compile-time rejection, or a run-time failure on both sides. The other ten are five shift
  divergences (finding 7) and five `int`/`uint` programs that do not compile (finding 5).

## 3. Findings

### 1. `oak prove` reports `decided` for a theorem whose compiled body traps
**critical (unsound verdict) · CONFIRMED · reproduces at head · owner: prove/evaluator (found through the REPL probes)**

```sh
printf 'shl8: theorem (x: u8, s: u8) { s != u8(8) || (x << s) == u8(0) }\n' > shl8.oak
oak prove shl8.oak            # decided   shl8: all 65536 cases        exit 0
oak prove --witness shl8.oak  # decided   shl8: all 65536 cases        exit 0
# the same shape over u32 goes to the bit-level rung and is right:
#   refuted   shl32: the body traps (a shift count at the width, ...) at s=32, x=0
```
Compiled, `holds(1, 8)` with that body exits 133 (SIGTRAP). `10-syntax.md` §3b says a variable count
reaching the width traps; `125-verification.md` says a theorem whose body traps is `refuted` at the
trapping input. The exhaustive rung (every `u8`/`i8`/`u16`/`i16`/`Bool` theorem) runs the tree-walking
evaluator, whose shift only rejects counts of 64 and above; the comment at
`evaluator/evaluator.go:913` states the mismatch. `--witness` cannot catch it: the compiled witness
dies from a signal, `ExitError.ExitCode()` is -1, and `prove.ApplyWitness` (`prove/witness.go:214`)
handles only `exit > 0` and `exit >= 0`, so the verdict stays `decided` with no note. Two rungs of one
prover disagree on one statement, and the wrong one says "decided".

### 2. Proof verdicts and the solver executable are taken from unauthenticated files in the temp directory
**critical (security hole where the temp directory is shared) · mechanism CONFIRMED, Linux `/tmp` exposure SUSPECTED · reproduces at head · owner: prove/native verifier; the cache locations, `oak clean` and the spec sentence are CLI surface**

(a) `oak prove` (default `--solver oak`) runs `$TMPDIR/oak-solver-<key>/solver-<digest>`
(`oaksolver.go:722`, lookup at `:794`). The key is a hash of public inputs (the `oak` binary, the C
compiler, the embedded solver sources), identical for every user of the same installation; the only
integrity check compares the binary with a digest stored in `manifest.json` in the same directory;
`os.MkdirAll(dir, 0o700)` does nothing when the directory already exists, and ownership and mode are
never checked.
```sh
TMPDIR=$PWD/t oak prove laws.oak            # creates t/oak-solver-4c70dcdc…/{manifest.json,solver-9492…}
# "another user": replace the binary with a script, write its sha256 into manifest.json
TMPDIR=$PWD/t oak prove laws.oak            # the script ran 5 times, as the invoking user; exit 2
TMPDIR=$PWD/t2 oak prove laws.oak; ls t2    # same directory name: the path is predictable
```
(b) `oak build --native/--verified` reads `$TMPDIR/oak-verify-cache/<key>.verdict`
(`compiler/verdict_cache.go:55`, `:201`), plain JSON `{"version":2,"kind":1,...}`.
```sh
oak build --verified -o v divz.oak   # verified profile: 1 bodies are not proven … trusted: every path traps: main   exit 1
sed -i '' 's/"kind":0/"kind":1/' $TMPDIR/oak-verify-cache/*.verdict
oak build --verified -o v divz.oak   # Built divz.oak -> v (linked by the Oak assembler)                          exit 0
```
`--verify-fresh` restores the refusal; `oak clean --cache` does not touch either cache. The verdict
key's compiler identity is the executable's size and mtime (`verdict_cache.go:75`), weaker than the
build cache's content hash and constant under mtime-normalizing packagers. `oak prove --witness`
compiles to, and executes, the predictable path `$TMPDIR/oak-witness-<pid>` (`prove_cmd.go:277`).
On macOS `$TMPDIR` is per-user, so the exposure there is same-user only. On Linux `os.TempDir()` is
`/tmp`: a second local user (shared build host, multi-tenant CI runner) who pre-creates the solver
directory gets code execution as the victim and can forge verdicts; whoever owns `oak-verify-cache`
decides what `--verified` admits. Confirming on Linux: as user A create `/tmp/oak-solver-<key>/` with
a manifest and script, as user B run `oak prove`. `115-tooling.md:51` ("nothing is written outside
the paths a command names or the module cache") is false as written.

### 3. `oak build -o /dev/null` poisons the build cache: later builds deliver a 0-byte executable with exit 0
**critical (wrong artifact reported as success; narrow trigger) · CONFIRMED · reproduces at head**

```sh
export OAKCACHE=$PWD/cache
oak build -o /dev/null demo.oak   # Built demo.oak -> /dev/null
oak build -o demo demo.oak        # Built demo.oak -> demo (cached)      exit 0
ls -l demo                        # -rwxr-xr-x … 0 … demo
./demo; echo $?                   # 0   (a shell runs an empty file as an empty script)
oak run demo.oak                  # oak run: fork/exec …/program: exec format error
```
A good entry is replaced the same way (build, then `-o /dev/null`, then build: 0 bytes). It persists
until `oak clean --cache`; it bit this review an hour later in an unrelated probe. Cause:
`compileC` stores the cache entry by copying whatever is at the user's output path after the C
compiler exits (`cbuild.go:227`, `buildcache.Store`), and `Lookup` checks only that the blob matches
its own recorded digest and has an execute bit. `go build -o /dev/null` is the standard "does it
compile" idiom, and the README's `demo.oak` reports success by exit status 0, exactly what the empty
file returns. Same root: `OAK_CC=/usr/bin/true oak build -o x demo.oak` prints `Built demo.oak -> x`,
exit 0, and no file exists.

### 4. `oak build ./...`, and `build`/`run`/`install` on a library package, fail in the linker
**high · CONFIRMED · reproduces at head · spec says X, implementation does Y**

```sh
cp -R examples/modules m && oak build ./m/...
# Built …/m -> hello
# Undefined symbols for architecture arm64:  "_main", referenced from: <initial-undefines>
# clang: error: linker command failed …      oak build: C compilation for darwin/arm64 failed     exit 1
```
`115-tooling.md:35` promises that `oak build ./...` does what its Go counterpart does. Every
multi-package module has library packages, so the pattern form is unusable for executables. The only
test (`main_test.go:543`) uses `--emit-c`, which never links.

### 5. Programs the front end accepts fail in the C compiler, and the user gets raw clang output about a deleted temp file
**high (first hour) · CONFIRMED · reproduce at head · owner: type checker/codegen/diagnostics**

- **Duplicate function definitions are not diagnosed.** The README has the reader save `demo.oak` and
  `hello.oak` in one directory; `oak build .` there gives
  `…/oak-build-…/program.c:1589:5: error: redefinition of 'oak_main'`, and `oak vet .` exits 0.
  `compiler/modules.go:1343` exempts `KindValue` from the duplicate check; in one file a second `f`
  with another signature silently replaces the first.
- **`int`, `uint` and `uptr` annotations do not compile.** `main: (): i32 { a: int = 5 … }` gives
  `error: use of undeclared identifier 'oak_int'`; a parameter `x: int` gives `unknown type name`.
  The README says `int`/`uint` are 32-bit on C targets; the checker names untyped literals `int`; no
  `.oak` file in `compiler/testdata`, `examples` or `stdlib` declares one.
- **C warnings on valid programs.** `x == x ? 1 | 0` and `_ = f(1)` print `-Wtautological-compare` and
  `-Wunused-value`. The first `oak prove` on a machine prints four clang warnings about Oak's own solver.

#826 covers three other C-stage failures, not these. Needed: a gate ("no accepted program fails in C")
plus a wrapper that reports any C failure as an internal compiler error with the Oak position.

### 6. One SIGTERM or SIGINT to `oak` does not stop `oak run` or `oak build`; the child is orphaned; a trapping program is reported as exit 255 with no message
**high · CONFIRMED · reproduces at head**

```
run,  SIGTERM to oak only    : signals sent=2 exit=-15 after 6.0s orphaned-children=1 leaked-temp-dirs=1
run,  SIGINT  to oak only    : signals sent=2 exit=-2  after 6.0s orphaned-children=1 leaked-temp-dirs=1
run,  SIGINT  to process group: signals sent=1 exit=130 after 0.0s orphaned-children=0 leaked-temp-dirs=0
build (slow cc), SIGTERM oak : signals sent=2 exit=-15 after 6.0s orphaned-children=1 leaked-temp-dirs=2
```
clix cancels the command context on the first signal, but `runPackage` and `compileC` use
`exec.Command`, not `CommandContext`, and never read the context (`run_cmd.go:130`, `cbuild.go:222`).
`timeout 60 oak run srv.oak`, a supervisor, or an editor task runner therefore leaves the program
running at full CPU and `oak-run-*`/`oak-build-*` directories behind. Ctrl-C in a terminal works
(130/143) because the kernel signals the group. Separately, `./divz` exits 133 and the shell prints
"trace trap"; `oak run divz.oak` exits **255** and prints nothing (`run_cmd.go:141` returns
`ExitCode()`, -1 for a signal death), against "oak run exits with the status of the program it ran".

### 7. The REPL runs a second implementation of the language that disagrees with compiled code, and its line handling fails on the first typo
**high for a 1.0 promise · CONFIRMED · reproduces at head**

Execution is the tree-walking interpreter in `evaluator/` (`repl/session.go:138`), not compile-and-run;
the same evaluator is `oak prove`'s exhaustive rung (finding 1).

| Input | REPL | Compiled (C backend, darwin/arm64) |
|---|---|---|
| `b := 2147483647` then `b + 1`, `(b + 1) < 0` | `2147483648`, `false` | wraps: `(b + 1) < 0` is true (emitted as `i32`) |
| `u32` `1 << 32`, `1 << 33`, `x >> 32`; `u8` `1 << 8`, `255 << 9` (variable counts) | `0` | trap (SIGTRAP) |
| `u64` `1 << 64` | `ERROR: shift count out of range: 64` | trap |
| `w: u64 = 0` then `w - 1` | `-1` | 18446744073709551615 |
| `a: int = 2147483647` then `a + 1` | `2147483648` (`:intsize()` says 64 bits) | does not compile (finding 5) |
| `x / 0`, `x % 0` | `ERROR: division by zero` | trap, no message |

Robustness, through a pipe and a pseudo-terminal:
- **A syntax error bricks the session.** After `1 +* 2` every later line, `:exit` included, is appended
  as a continuation and no error is ever printed; Ctrl-C prints `^C` and stays in continuation
  (`repl/repl.go:323` continues the read loop without clearing the pending input; `suggestsIncomplete`
  at `:634` treats almost any "expected … token" error as incomplete input). Only Ctrl-D leaves, losing
  the session. `printf '1 +* 2\nundefined\n1/0\n' | oak repl` prints three bare prompts and exits 0.
- **A line over 64 KB loops forever.** `oak repl < file` with a 200 KB line produced more than 1 MB of
  prompts before `head` stopped it: `bufio.Scanner` fails with "token too long" and the loop retries
  (`repl.go:83`). Bare `oak < file` does the same, so a redirect mistake can fill a disk.
- **Non-ASCII input is dropped at a terminal:** typing `"héllo 木"` evaluates `"hllo "`.
- **A runaway evaluation cannot be interrupted:** the first Ctrl-C is ignored, the second kills the REPL.
- The greeting says "Type Oak code or 'exit' to quit"; `exit` gives
  `error[OAK-T1001]: repl.oak:1:19: … undefined variable: exit` (the column is in the hidden wrapper).
  The REPL refuses to start when `user.Current()` fails, only to greet by name. All errors go to
  stdout and the exit status is always 0.

### 8. `oak doc` cannot show the standard library, has no documentation text, and prints mangled names
**high for 1.0 documentation · CONFIRMED · reproduces at head**

```
$ oak doc bytes            → oak doc: .: open …/oak.mod: no such file or directory
$ oak doc --package bytes  → (no public declarations)                       exit 1
$ oak doc examples/modules
package example.com/hello/counter
    pub scaled_length: fn(example_dcom_shello_sgeometry__Shape)->i32
package example.com/hello/geometry
    pub make: fn(i32,i32)->Point
```
It prints the API snapshot (`packageapi.Export` has `Kind`, `Type`, `ABI` only): no parameter names, no
effects clauses, no positions, no comments, and a cross-package type is the mangled symbol (`oak vet`
demangles, `doc` does not). `docs/spec` defines no doc-comment form and the AST keeps no comments.
`--package` needs both the full import path and that package's own directory, and otherwise prints
"(no public declarations)" on stdout. `oak list std` fails too, so no command enumerates the embedded
library; `stdlib/README.md` is hand-maintained. A generated, browsable reference is not reachable from
here without a language-level decision (section 4, D9).

### 9. `oak prove` and `oak protocol` are not yet CI-grade commands
**high given "verification is the point of v1" · CONFIRMED · reproduces at head**

- **No package patterns, one target:** `oak prove ./...` gives `oak prove: open ...: no such file or
  directory` (exit 2); two arguments are a usage error. `oak protocol` reads one file only.
- **A third "single file" meaning:** `oak prove f.oak` uses `WithSource` (`prove_cmd.go:133`), so a law
  file with `import("endian")` fails with `import: unsupported module "endian"` while `oak vet`/`build`
  accept it (`pkgargs.Compilation`). The legacy `oak f.oak` has the same limitation.
- **No machine-readable verdicts** (only `--synthesis-json`); lines are prose that varies for the same
  evidence ("lowered and decided in Oak); the Go lowering and decider agree (4531 nodes)" against "the
  Oak solver); the Go decider agrees"). The cross-check itself is selected by
  `strings.Contains(r.Detail, "the Oak solver")` and three similar tests (`prove_cmd.go:182`): rewording
  a message silently disables the comparison.
- **Cold start and toolchain:** the first `oak prove laws.oak` after the temp directory is cleared took
  **33 s** (27 s CPU, the solver compiled through `cc`) and printed 13 lines of clang warnings; warm it
  takes 0.24 s. With no C compiler it fails with a hint that does not apply
  (`use --emit-c to write C instead`; the working answer is `--solver go`).
- **Vacuous success:** a package with no theorems prints `oak prove: no theorems` and exits 0;
  `--cases -1` is accepted; `oak protocol --tla X --json` ignores `--json`.
- Exit codes match the help (0/1/2) and `oak protocol --conform --json` is clean JSON.

### 10. `-v` means `--version` on every command except `oak test`, so `oak build -v` and `oak run prog -v` print the version and exit 0 without doing the work
**high (silent no-op, frozen spelling) · CONFIRMED · reproduces at head**

```
$ oak build -v           → oak version v0.0.0-20261128223123-6152059ba905     exit 0   (nothing built)
$ oak run hello.oak -v   → oak version …                                      exit 0   (program not run)
$ oak vet -v hello.oak   → oak version …                                      exit 0
```
`oak build -v ./... && deploy` succeeds having built nothing. `oak test -v` is `--verbose`.

### 11. `oak env NAME...` prints in table order, not argument order, and drops unknown names
**medium · CONFIRMED · reproduces at head**

`oak env OAKOPT OAKBIN` prints the `OAKBIN` path first and `1` second; `oak env OAKBIN BOGUS OAKOPT`
prints two lines for three names (`internal/envcmd/envcmd.go:94` iterates the table). `go env A B`
answers positionally. No `--json`. `oak env OAK_CC` prints an empty line when resolution fails.

### 12. `-o` may name the input, and the legacy mode overwrites a neighbouring `.c`
**medium (source loss by typo) · CONFIRMED · reproduces at head**

`oak build -o src.oak src.oak` exits 0 and `src.oak` is now a Mach-O executable; `--emit-c -o src.oak`
turns it into C. `gcc` and `go build` both refuse. `oak mine.oak` overwrites an existing hand-written
`mine.c` without notice; `foo.oak` beside a `foo.c` shim is the normal FFI layout.

### 13. Default output names collide with the package directory, and the rule differs from the spec
**medium · CONFIRMED · reproduces at head**

`oak build my-app` from the parent directory gives `ld: open() failed, errno=21 (Is a directory) for
'my-app'`. The same happens for a module directory named after its module (`hello/` holding module
`example.com/hello`), the usual layout, and for `-o` naming a directory; a missing output directory
gives `ld: open() failed, errno=2`. Go says `build output "hello" already exists and is a directory`.
The spec says the executable is "named after the package directory" (`115-tooling.md:56`, `:58`); the
code uses the last segment of the import or module path (`cbuild.go:281`), so `examples/modules`
builds `hello`.

### 14. Exit statuses disagree with `oak help exit-codes` and with each other
**medium · CONFIRMED · reproduces at head**

| Case | Status | Note |
|---|---|---|
| `oak help bogus` | 1 | the topic lists "an unknown command" under 2; pinned at 1 by `TestExitCodes` |
| missing path: `oak build x.oak`, `oak vet x.oak` | 1 | |
| missing path: `oak run x.oak`, `oak prove x.oak` | 2 | |
| `oak build --cpu bogus` | 1 | clang's error, not a usage error |
| `oak run` on a signal-killed program | 255 | finding 6 |
| `oak doc` with nothing to show | 1, message on stdout | |

Messages are unprefixed in places (`unknown flag: --bogus`, `invalid value for opt: …`,
`modules failed:` without `oak build:`), and there is no "did you mean" for `oak buidl`.

### 15. `oak list` and `oak doc` work only at the module root
**medium · CONFIRMED · reproduces at head**

Inside `examples/modules/geometry`, `oak list` and `oak doc` fail with
`open …/geometry/oak.mod: no such file or directory`; `oak build`, `oak vet` and `oak env OAKROOT`
walk up. `oak list examples/modules/geometry` fails, `oak list ./examples/modules/geometry/...` works.
`oak doc laws.oak` and `oak list laws.oak` treat the file as a filter or a directory and print an
`oak.mod` error. `--json` prints one indented array; help and spec say "one JSON object per package".

### 16. First-hour error rendering
**medium · CONFIRMED · reproduces at head · owner: diagnostics**

- Parse errors carry no file, line, column or code:
  `parse failed: expected next token to be ')', received IDENTITY`. A missing initializer (`x: i32 = `)
  parses, and the only report is `function main: expected return type i32, got ()`, without a position.
- Single-file builds print `2:12:` with no file name; package builds print an absolute path; neither is
  the path the user typed.
- Phase names lead every failure (`typecheck failed:`, `modules failed:`, `discipline failed:`), and a
  strict-profile rejection is still labelled `warning[OAK-D0103]`.
- Hosted traps (division by zero, shift, bounds) are a bare `__builtin_trap()`; only assertions print.

### 17. `oak vet` reports the standard library's assumptions as the user's and has no lints
**medium · CONFIRMED · reproduces at head**

`oak vet hello.oak` (the README program) prints three `warning[OAK-D0103]` entries, all in
`stdlib.oak` and `<stdlib>/host.oak`, then "3 recorded assumption(s); the strict profile rejects
them", yet `oak build --profile strict hello.oak` succeeds because profiles are per module
(`compiler/compilation.go:676`). Vet reports nothing for unused locals, parameters or functions, or
`x == x`. Answer to question 5: vet is `SemanticModel()` without code generation, printing
non-error diagnostics, declared laws, measured constants, refinement counts and theorem counts; under
the default profile every warning is a "recorded assumption" that does not fail the build and that
`oak build` never prints, and `oak vet` exits 0 with them.

### 18. Cache hits ignore the umask, and the cache is filled from the user-visible output
**medium · CONFIRMED (umask), SUSPECTED (non-atomic linkers) · reproduces at head**

With `umask 077` a fresh build is `-rwx------` and a cached one `-rwxr-xr-x`
(`buildcache.Copy` forces 0755, `buildcache.go:200`). Because `Store` reads the output path, two
concurrent builds with a linker that writes in place (GNU `ld.bfd` unlinks and rewrites) can cache a
partial file; ld64 and lld rename atomically, which is why macOS showed nothing. Compiling into a
private staging file and copying from there fixes this and finding 3. The cache has no size bound or
trim (`buildcache.go:146`: "retained until Clean").

### 19. Thirty-four `OAK_*` variables change compiler, verifier and prover behavior and appear in no help
**medium (freeze) · CONFIRMED · reproduces at head**

`oak help environment` lists 13. Non-test code also reads `OAK_VERIFY_ONLY`, `OAK_VERIFY_OFF`,
`OAK_VERIFY_BUDGET`, `OAK_VERIFY_CACHE`, `OAK_NATIVE_ONLY`, `OAK_OPT_SKIP`, `OAK_OPT_BEAM`,
`OAK_SAT_SOLVER`, `OAK_SOLVER_NATIVE`, `OAK_TLA2TOOLS_JAR`, `OAK_JAVA`, `OAK_MEASURED_*` and 22 more,
mostly trace and dump switches (counted from literal `os.Getenv` names, so a lower bound). Several
select what machine code is emitted or which proof technique runs. With
`OAK_CC` set, `--cpu`/`OAKCPU` are not passed to the C compiler (`toolchain.go:90`), which the spec's
`OAKCPU` row does not say.

### 20. Positional arguments are also accepted as flags, and the root's `--file` is accepted by every command
**medium (accidental frozen surface) · CONFIRMED · reproduces at head**

`oak build --packages demo.oak`, `oak run --package demo.oak --args a`, `oak env --names OAKOPT`,
`oak help --command build`, `oak autocomplete --shell zsh`, `oak --file demo.oak` all work and are
listed in help and completion. `oak build --file demo.oak -o x demo.oak` and
`oak clean --file demo.oak --cache` accept and ignore `--file`.

### 21. `core/wasm32` writes `out.wasm` and prints no `Built` line; side outputs are written before a failing build
**low · CONFIRMED · reproduces at head**

Every other target names the output after the source (`build_cmd.go:190`). `--header api.h --lean
out.lean` with a failing C compile leaves both files and exits 1.

### 22. Completion offers no values for enumerated flags
**low · CONFIRMED · reproduces at head**

`--target`, `--opt`, `--link`, `--profile`, `--asm`, `--solver` and `oak env <NAME>` fall back to file
names, although `oak help autocomplete` promises "values for flags and arguments".

### 23. Text that disagrees with behavior
**low · CONFIRMED**

- README: `oak run examples/modules` exits 42 and prints nothing, unexplained; "the arguments after the
  file or package … go to the program" holds only for words not starting with a dash
  (`oak run p.oak -x` is `unknown flag: -x`; `oak run p.oak --opt 2 a` consumes `--opt 2`).
- Help: flags cite repository paths an installed user does not have; no value placeholders, so
  switches and valued flags look alike; clix's built-ins are capitalized and oak's are not; the
  `autocomplete, completion` row is misaligned; `install` spells its flags in USAGE, `build` says `[flags]`.
- `115-tooling.md`: two sections numbered 4; the written-paths sentence (finding 2); the naming rule
  (finding 13); the `./...` promise (finding 4).
- `-` is a file name everywhere (`oak build -`, `-o -` writes a file called `-`); `/dev/stdin` works.
- `REPL_FEATURES.md` (last touched 2025-12-04) documents `fn add(...)`, `let … = if`, `go run main.go`.

### 24. Small hazards
**low · CONFIRMED unless marked**

- `oak clean --modcache` deletes every entry of whatever directory `OAKMODCACHE` names, and
  `oak clean --cache` removes `$OAKCACHE/build` whatever it holds; neither checks a marker.
- `oak version` prints `version = dev` with no commit when built without VCS data (`$OAK_HEAD` does);
  `release.yml` relies on VCS stamping, so tarball or packager builds are anonymous.
- `oak fmt -l` exits 0 when files differ and there is no `--check`.
- `oak install` takes a directory only and has no PATH hint.

## 4. Freeze risks

Each row is a decision that cannot be changed compatibly after 1.0.

| # | Surface as it is | Decision | Recommendation |
|---|---|---|---|
| D1 | `oak file.oak` writes C beside the input through a different loader (cannot import packages), overwrites `x.c`; `--file` is a global flag | Keep or remove | Remove both; `oak build --emit-c` covers it. If kept, route through `pkgargs.Compilation` and refuse to overwrite a file oak did not generate |
| D2 | `oak` with no arguments starts a REPL that reads stdin | REPL or help | Print help. A build tool that blocks on stdin when run bare in CI is a hazard; keep `oak repl` |
| D3 | `-v` = `--version` globally, `--verbose` in `oak test` | One meaning | Drop the global short; keep `--version` and `oak version` |
| D4 | REPL semantics come from the evaluator | Inside the 1.0 promise? | No. Mark experimental until it executes compiled code or passes a differential suite against it |
| D5 | Success prints `Built a -> b [(cached)\|(linked by …)]` on stdout; `native:` verdict lines and the Wasm notice on stderr | What is contract | Declare human text non-contractual, move status to stderr, add `--quiet` and `--json` |
| D6 | `oak build` defaults: output in the working directory named after the module path's last segment; `--opt 1`; cache on, unbounded | Confirm each | Keep location and naming but fix the spec and the collision error; choose the default level deliberately (I recommend 2 for `build`/`install`, since performance is a stated priority and benchmarks will be run at the default); add a cache trim |
| D7 | `oak version` is `key = value` lines and a `v0.0.0-<date>-<sha>` pseudo-version; `dev` without VCS | Format | Freeze `oak version` (first line `oak version vX.Y.Z`), add `--json`, stamp with `-ldflags -X` in `release.yml` |
| D8 | Positional pseudo-flags (`--packages`, `--package`, `--args`, `--names`, `--command`, `--shell`) | Public or not | Hide and reject them |
| D9 | No doc-comment form; stdlib comments are plain `//` blocks | Convention | Go-style: the contiguous `//` block immediately before a declaration, first sentence as summary. Decide before the stdlib v1 cut, because those comments become the published reference |
| D10 | `oak protocol` is entirely TLA+/TLC (`--tla`, `--cfg`, `--conform`, `--against`, `--map`, `--tlc`); `oak prove --lean/--check/--lean-binary`, `oak build --lean*`, REPL `:lean`, `OAK_LEAN_DIR`, the `proved` verdict ("Lean checked") and `open` text ("stated for Lean") | Frozen surface or interop | With native proofs replacing Lean and TLA+, freeze only `oak prove [packages] [--json]` and its verdict vocabulary; move the Lean and TLA+ projections to an explicitly unstable export form (`oak export lean\|tla`) |
| D11 | 34 undocumented `OAK_*` switches | Which are stable | The documented 13 plus `OAK_EMULATOR_ARGS`; put the rest under one unstable `OAKDEBUG=name=value,…` |
| D12 | `oak run pkg args`: oak consumes dash-words before `--` | Keep | Keep (new oak flags stay compatible because unknown flags are errors) and fix the README sentence |
| D13 | Exit statuses (finding 14) and `oak env` output order | Normalize | Missing input and unknown help topic are 2; `oak env A B` answers positionally |
| D14 | `oak vet` = recorded assumptions, not lints; warnings never shown by `build` | Name and visibility | Add `oak check` (gates only, quiet); keep `vet` for assumptions and future lints, scoped to the root module by default |
| D15 | `STABILITY.md` has no row for the CLI; only `oak test` flags and the TLA+ projection are marked | Classify | Add a per-command, per-flag stability column to `115-tooling.md` and pin `oak help` output with a golden test |
| D16 | `-` is an ordinary file name | Reserve | Reserve `-` for stdin/stdout now (`oak fmt -`, `--emit-c -o -`) |

## 5. Gaps vs. a 1.0 user's expectations

| Gap | Compatible to add after 1.0? |
|---|---|
| `oak init`/`oak new` scaffold (`oak mod init` writes only `oak.mod`) | yes |
| `oak check` (fast gate without listing) | yes |
| `oak fmt --check` with exit 1 | yes |
| `oak explain OAK-T1001` (codes exist in `15-diagnostics.md`) | yes |
| `--json` diagnostics for `build`/`vet`; `--json` for `prove`, `env`, `version` | yes, if D5 is settled first |
| `oak doc` for the standard library, doc text, HTML or JSON reference | the command yes; the doc-comment convention (D9) no |
| `oak prove` over packages and patterns, native proof artifacts, prebuilt solver | yes for patterns; D10 gates the flag set |
| `oak bench` (benchmarks are Go programs under `benchmarks/`) | yes |
| `--quiet`/`--verbose`, color with `NO_COLOR` | yes |
| `--debug` (PR #828), `--release` or named build profiles | yes, but tied to D6 |
| Self-update, installer, PATH hint for `$OAKBIN` | yes |
| Cache trim, `oak clean` for the verdict and solver caches, `oak clean --all` | yes |
| Stdin/stdout forms (`-`) | only if reserved now (D16) |
| Windows: PowerShell completion exists; no Windows target | yes |

**What a native replacement for the external tools needs from this area:** a verdict vocabulary with no
Lean rung in it (`proved` and `open` are worded around Lean today); proof artifacts the CLI can emit,
re-check and cache with integrity (`--certificate`, `oak prove --check-certificates`) instead of
`--lean … --check`; one prover front end for theorems, invariants and liveness (the explicit-state
results `oak prove` already prints for protocols) so `oak protocol` can become an export; a solver that
ships built (33 s and a C compiler on first use is not "fast"); one evaluator-free semantics for the
exhaustive rung, or a differential gate on it (finding 1); and caches that an adversary cannot write.

## 6. Debt and maintainability

- **Four loaders for "a file or a directory".** `pkgargs.Compilation` (build/run/vet), `WithSource`
  (legacy mode, prove), `WithPackageDir` only (install, doc, list), file-only (protocol). Each command
  re-implements "default `.`" and the missing-path error, hence findings 9, 14, 15.
- **Process-global state:** `cOptLevel` in `cbuild.go:103` is a package variable set per command.
- **Stringly typed prover evidence** (`prove_cmd.go:182`) and three verdict wordings for one fact.
- **Three caches, three locations, three identity schemes:** build cache (`$OAKCACHE`, content hash),
  verdict cache (`$TMPDIR`, size+mtime), solver cache (`$TMPDIR`, content hash, self-referential
  manifest). One package with one policy would remove finding 2 and most of 3 and 18.
- **`repl/repl.go`:** 250 lines of hand-written raw-mode editing, byte-wise and ASCII-only, with no
  test; `suggestsIncomplete` decides by substrings of error text; `Start` silently falls back to
  `os.Stdin` when given a non-file reader. `repl/lean.go` (1817 lines) and `leancheck.go` (469) are
  Lean projection living in the REPL package.
- **Missing tests, by name:** `TestBuildPatternLinksOnlyMainPackages`;
  `TestBuildCacheIgnoresDevNullOutput`; `TestRunForwardsSignalsAndCleansUp`;
  `TestReplSyntaxErrorIsReportedAndCleared`, `TestReplLongLine`; `TestEvaluatorMatchesCompiledShifts`
  (differential, feeding the prove rung); `TestEnvPrintsInArgumentOrder`; `TestHelpGolden` for every
  command; `TestReadmeGettingStarted` (executes the README blocks, including both files in one directory).
- `main_test.go:543` writes `app.c`/`util.c` into the repository root and removes them.
- `REPL_FEATURES.md` and the stale top-level design files should move out of the root.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| CLI-01 | Exhaustive rung respects traps; witness treats a signal as refutation | Finding 1 | `oak prove shl8.oak` prints `refuted … s=8` and exits 1; a witness that dies from a signal yields `refuted` ("the compiled program trapped"); `TestEvaluatorMatchesCompiledShifts` covers `<<`, `>>` at and past the width for u8–u64 | S | P0 | prove owner |
| CLI-02 | One integrity-checked cache root for verdicts, solver and witness | Finding 2 | Nothing is created under `$TMPDIR` except `MkdirTemp` directories; solver and verdicts live under `$OAKCACHE` created 0700; a cache directory not owned by the user or writable by others is refused; editing a `.verdict` file does not change a `--verified` outcome; `oak clean --cache` removes all three | M | P0 | — |
| CLI-03 | Compile into a private staging file; store and copy from it | Findings 3, 18 | `TestBuildCacheIgnoresDevNullOutput`: `-o /dev/null` then `-o x` gives a non-empty `x` that exits 42; `OAK_CC=/usr/bin/true` exits 1 with "the C compiler produced no output"; a cache hit under `umask 077` yields mode 0700 | S | P0 | — |
| CLI-04 | `build` of a package without `main` checks and does not link; `run`/`install` say so | Finding 4 | `oak build ./...` in `examples/modules` exits 0 and writes exactly `hello`; `oak run examples/modules/geometry` exits 1 with "package geometry has no main"; test added without `--emit-c` | M | P0 | — |
| CLI-05 | No accepted program may fail in the C compiler | Finding 5 | Duplicate top-level functions are `OAK-T1003` with both positions; `a: int = 5` either compiles or is a coded error; a corpus gate shows that the C emitted for every accepted test program compiles with no diagnostics under the flags `oak build` passes; any remaining C failure prints "internal compiler error" with the Oak position | M | P0 | type-system and codegen owners |
| CLI-06 | Signal and exit-status handling for child processes | Finding 6 | `TestRunForwardsSignalsAndCleansUp`: SIGTERM to `oak run` ends the child within 1 s, exits 143, leaves no `oak-run-*`; a signal-killed program yields 128+n and one stderr line naming the signal | S | P0 | — |
| CLI-07 | Decide and record the 1.0 CLI contract | D1–D16 | `115-tooling.md` has a stability mark per command and flag; legacy mode, `--file`, global `-v` and pseudo-flags are gone or rejected; bare `oak` prints help; `TestHelpGolden` pins all help output | M | P0 | maintainer decisions |
| CLI-08 | `oak prove` as a CI command | Finding 9 | `oak prove ./...` proves every package and exits by the worst verdict; a file with `import("endian")` is accepted; `--json` emits one versioned object per theorem (name, status, rung, evidence, counterexample); no `strings.Contains` on detail text; no theorems under a pattern is a stated outcome | M | P0 | CLI-07 (D10) |
| CLI-09 | Ship the solver built | Finding 9 | First `oak prove laws.oak` on a clean machine with no C compiler succeeds in under 2 s and prints no compiler output | M | P0 | CLI-02 |
| CLI-10 | Doc comments and `oak doc` for the standard library | Finding 8, D9 | Spec defines the comment form; `oak doc bytes` and `oak doc bytes equal` print signatures with parameter names, effects and text; no mangled names; `oak doc --format json` is the input of a generated reference checked in CI against `stdlib/README.md` | L | P0 (convention), P1 (generator) | parser owner |
| CLI-11 | REPL: experimental mark, then parity and line handling | Finding 7, D4 | Help and spec mark it experimental; a syntax error prints once and clears the input; Ctrl-C clears a pending input; a 1 MB line is an error, not a loop; UTF-8 input survives; `exit` works or the greeting changes; untyped integers and unsigned 64-bit values match compiled results in a differential test | M | P1 | CLI-01 |
| CLI-12 | Output-path safety | Findings 12, 13 | `-o` equal to an input, or an existing directory, or under a missing directory, is a usage error with a one-line message before any compiler runs | S | P1 | — |
| CLI-13 | Exit statuses and message prefixes | Finding 14 | Table in `oak help exit-codes` matches `TestExitCodes` for every row of finding 14; every error line starts with `oak <command>:` | S | P1 | CLI-07 |
| CLI-14 | `oak env` | Finding 11, D11 | `TestEnvPrintsInArgumentOrder`; an unknown name prints an empty line; `--json`; debug switches listed as unstable or folded into `OAKDEBUG` | S | P1 | CLI-07 |
| CLI-15 | `oak list` and `oak doc` anywhere in a module | Finding 15 | Both work from a subdirectory and on a package directory; a file argument is a clear error; `--json` documented as an array | S | P1 | — |
| CLI-16 | `oak vet` scope and honesty; `oak check` | Finding 17, D14 | `oak vet hello.oak` reports "no recorded assumptions in this module" and counts dependency ones under `--deps`; `oak check` runs the gates and prints only errors | S | P1 | CLI-07 |
| CLI-17 | README and spec corrections, executed | Findings 13, 23 | `TestReadmeGettingStarted` runs the README blocks; spec sections renumbered; naming rule and written paths stated as implemented | S | P1 | CLI-04, CLI-05 |
| CLI-18 | Version stamping and `oak version --json` | Finding 24, D7 | A build from a source archive reports the release version and commit | S | P1 | — |
| CLI-19 | Scaffold and CI conveniences: `oak init`, `oak fmt --check`, `oak explain`, `--json` diagnostics | Section 5 | Each command exists with help and a test; `oak fmt --check` exits 1 on a difference | M | P2 | CLI-07 |
| CLI-20 | Completion values, cache trim, `oak clean` markers | Findings 22, 24 | `oak build --target <TAB>` lists the 12 targets; `oak clean` refuses a directory without its marker; cache size is bounded | S | P2 | CLI-02 |

## 8. Open questions for the maintainer

1. **Is the REPL part of the 1.0 promise?** Recommended: no; experimental until it runs compiled code.
2. **Remove `oak file.oak` and `--file`?** Recommended: yes.
3. **Bare `oak`: REPL or help?** Recommended: help.
4. **`-v`?** Recommended: no global short; `--version` only.
5. **Are `oak protocol` and the Lean flags frozen surface, given native proofs are the direction?**
   Recommended: no; unstable export namespace, freeze `oak prove` and its verdict words.
6. **Default optimization level and whether there are named profiles.** Recommended: `--opt 2` for
   `build`/`install`, 1 for `run`/`test`, no `--release` alias.
7. **Should `oak build` mention recorded assumptions?** Recommended: one stderr line with the count for
   the root module, pointing at `oak vet`.
8. **Which environment variables are stable?** Recommended: the documented 13 plus
   `OAK_EMULATOR_ARGS`; the rest under `OAKDEBUG`.
9. **Doc-comment convention.** Recommended: Go's, decided before the stdlib v1 cut.
10. **Is the solver compiled on first use or shipped built?** Recommended: shipped (embedded per host
    or in the release archive), with compile-on-demand as the fallback.
11. **Does `--verified` ever trust a cached verdict?** Recommended: only from an owner-checked 0700
    cache; a release build (`--verified` in CI) should verify fresh by default.
12. **Is success output on stdout part of the contract?** Recommended: no; status to stderr, data to
    stdout, `--json` for tools.

## Outside my scope (evidence above; another reviewer owns the fix)

- **Prove/evaluator:** finding 1 (unsound `decided`), and the evaluator is also used by
  `codegen/globals.go` and `compiler/native_bodies.go`.
- **Native verifier:** finding 2(b), and the size+mtime compiler identity in the verdict key.
- **Type checker/codegen:** finding 5 (duplicate functions, `int`/`uint`/`uptr`); `a: i64 =
  -9223372036854775808` is rejected ("does not fit in type i64") while the `i32` minimum is accepted;
  `fn main() -> i32 { return 0; }` builds and runs, though the README says there is no `fn` form.
- **Parser:** 2,000,000 nested parentheses (a 4 MB file) kill any command with Go's unrecoverable
  `fatal error: stack overflow` after using 1 GB of stack; 20,000 is fine. `oak lsp` accepts 16 MiB
  messages, so one document can take the server down.
- **Diagnostics:** finding 16; a failed conversion argument cascades into `undefined variable: i32`.
- **Standard library/codegen:** the solver's emitted C draws `-Wincompatible-pointer-types-discards-qualifiers`.
