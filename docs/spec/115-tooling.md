# The oak command

Status: normative for the command-line interface; the compiler, module
system, test runner, and REPL it drives are specified in their own chapters
(`83-modules.md`, `82-package-semver.md`, `110-testing.md`, `85-discipline.md`).

## 1. Shape

One binary, the shape of the Go tool:

```text
oak <command> [flags] [arguments]
oak help [command]
```

`oak` with no arguments starts the REPL; `oak file.oak` compiles one file to
C beside it (the original single-file mode). **Flags** follow the clix
conventions (github.com/SCKelemen/clix): a long flag takes two dashes,
`--target linux/riscv64` or `--target=linux/riscv64`, and a few have a
one-letter short, `-o` for `--output`, `-l`/`-w` for `oak fmt`'s
`--list`/`--write`, `-v` for `oak test`'s `--verbose`; shorts cluster
(`-lw`). A flag that takes a value says what it takes in the help of its
command, after its name: `--metal <file>`, `--target <os/arch>`, `--runs
<n>`; a flag that shows nothing there is a switch, and a word after it is
not its value (section 1c). Flags may stand before or after positional
arguments; `--` ends them, and everything after it is positional. The Go flag package's
single-dash long spelling (`-target`) is retired: it is a usage error that
names the two-dash spelling. Every command answers `-h`/`--help` and `oak
help <command>` with its usage and flags, a group such as `oak mod` shows
its help when it is given no subcommand, and an unknown flag, command, or
extra argument is a usage error. **Environment**: a flag that has a
variable (section 3) reads it only when the flag is absent from the command
line, and its default only when both are absent; no flag reads any other
variable or a configuration file. **Package patterns**: where a command
takes package directories, `./...` and `dir/...` expand to every package
under the directory — the module's packages when an `oak.mod` is above it,
otherwise every directory holding `.oak` files (hidden, `vendor`, and
`testdata` directories excluded) — so `oak vet ./...`,
`oak list ./util/...`, `oak fmt -l ./...`, and `oak test ./...` do what
their Go counterparts do. `oak build` over a pattern builds every package
it reaches that declares `main` (or the function `--entry` names), each to
the executable a build of that package alone writes, where `go build`
discards them; like `go build` it links no package without one. Such a
package is checked instead: it is lowered completely, so the build fails
for it on every error `oak vet` reports, and one line names it as checked.
This holds under every link (`--link c`, `--link oak`, `--verified`,
`--link oak-image`); output that needs no entry (`--emit-c`, the object of
a freestanding target) is written for every package. A package that an
argument names itself is a program, a pattern beside it or not: without
`main` its build fails with `OAK-C0201` (`90-backend.md` §3a). Whenever
`oak build` or `oak vet` is given several packages, each is built or
checked whatever became of the others, and the status is 0 only when none
failed. `oak run` and `oak install` take one package, and a pattern is a
usage error. **Generic packages**: a package whose clause declares
parameters (`83-modules.md` §6.7) is a template that an import
instantiates, and it cannot be the root of a build (`OAK-M0305`). A
command that builds each package of a module as a root leaves a generic
package out of those roots and says so on standard error, one line a
package, under its own name:

```text
oak mod api: example.com/hello/pair (pair) is a generic package and is left out: it is built where a package imports it with arguments (docs/spec/83-modules.md section 6.7)
```

The line names the package's import path and its directory, relative to
the working directory when it lies in it. The commands are `oak mod api`,
`diff`, `bump`, `pack`, `compat`, `upgrade`, `try` and `why`, `oak doc`,
and `oak vet` for a package that only a pattern reaches. The status is
what the other packages give: 0 when none of them fails. The package is
checked where a package of the module imports it with arguments, as the
instance that import makes, and by none of these commands when no package
of the module does. `oak list` builds no such root either and lists the
package from its source, as it lists a standard library package: its
path, its directory, the module, and the imports its files write. An
instance that a package of the module imports is listed beside it under
its own path (`example.com/hello/pair@u8`, `83-modules.md` §7), without
a directory. A generic package whose files import with arguments or
declare a nested module is left out of the listing with the line, since a
build makes those paths. What names the package itself asks for it as a
root, and is refused: `oak vet ./pair`, `oak doc --package
example.com/hello/pair`, `oak build ./pair` and `oak run ./pair`. `oak
build` over a pattern refuses it too. A package with a file the parser
refuses is not left out: it is refused with its syntax errors, whatever
its clause declares. Outside a module no package can import a generic
package, and nothing is left out there. **A single file** stands for a
package where a
command takes `file.oak`: it is the root package of that one file
(`83-modules.md` §2), loaded as the directory that holds it is loaded,
with the one file for its sources. Its imports resolve through the module
enclosing its directory and the standard library, it may declare nested
modules (`83-modules.md` §3.5), and the loader that holds the files of a
directory to the rules of a file holds it to them: its package clause
(`OAK-M0103`), its imports before its declarations (`OAK-M0111`), no
import it does not use (`OAK-M0107`). So a file and the directory that
holds only that file have one answer on every command: both are accepted
or both refused, with the same codes at the same places, and the program
built is the same. What a directory has beside its files is not the
file's: sibling files are not part of it, nor are `*_test.oak` files, nor
the assembler units beside it (`94-assembler.md` §7). Whether those units
should join a file given alone is not settled; they do not. A file used to
compile without the loader when its only imports were `import(std)` and
`import(testing)`: a nested module in it was refused with the fallback
code where its directory built, its package clause was not read, and the
manifest above it did not apply. **The data model** of a
command that checks, evaluates or documents a program is its target's
(`90-backend.md` §2a): `int`, `uint`, `ptr`, and `uptr` have the widths of
the target `--target` names where the command has the flag, and the
host's otherwise. `oak vet`, `oak prove`, `oak doc`, `oak mod api`, `oak
repl`, `oak lsp`, and the single-file mode therefore check what `oak
build` builds for the host: they reject the literals it rejects, and a
theorem is decided at the width the program runs with. `oak run [dir|file.oak]
[arguments]` passes the arguments after the package or file to the
program, and every argument after `--` unchanged, flags included (`oak run
. -- -v input`). Every command exits 0
on success, 1 on a failed check or build, 2 on a usage error, and 70 on an
internal compiler error (`15-diagnostics.md` §13.1); `oak run`
exits with the program's status, and `oak prove` and `oak test` with their
verdicts (`125-verification.md`, `110-testing.md`). Every command is
offline unless this chapter says otherwise; external programs (the C
compiler, Lean) are invoked with fixed argument lists and never through a
shell. A command writes to the paths it names, the module cache, and the
cache root and proof-cache directory (section 3); the runner for Metal
kernels is kept under the user cache directory (`56-kernels.md` §9). It
writes none of those paths over a file it read (section 1b).
Anything else is scratch: a file or directory created under a fresh name,
in the system temporary directory unless this chapter places it elsewhere,
and removed before the command exits (a file that a debugging variable
asks to keep stays).

| Command | Go counterpart | What it does |
|---|---|---|
| `oak build [-o out] [--entry name] [--emit-c] [--header out.h] [--lean out.lean] [--lean-namespace Name] [--lean-floats bits] [--metal out.metal] [--metal-check] [--native] [--verified] [--verify-fresh] [--opt-report] [--asm native\|c] [--link c\|oak\|oak-image] [--target os/arch] [--cpu name] [--opt 0..3] [--profile p] [--lines] [--debug] [--sanitize[=list]] [--generated] [dir\|file.oak\|pattern]...` | `go build` | Compile a package (or one file) to an **executable**, named after the package directory unless `-o` (`--output`) says otherwise. A pattern builds the packages under it that declare `main` and checks the others without linking them (above, "Package patterns"). `--entry name` selects a top-level `(): i32` function as the process entry for a C or Oak-linked executable. Calls to `main` retain their source meaning, and native entry reachability starts at the selected function. `--emit-c`, or an `-o` ending in `.c`, writes the C instead. `--link oak` realizes a program whose every body the native backend lowered with the Oak assembler alone — a static ELF on Linux, an ad-hoc signed Mach-O executable that dyld enters at `main` on darwin/arm64, a relocatable object on a freestanding target, no C compiler, no system linker (`94-assembler.md` §9); `--link oak-image` writes a standalone freestanding image with Oak's start stub (refused for darwin); the default `--link c` drives the target's C compiler, and on a freestanding target with native asm units it partially links (`-r`) the C object and the Oak companion object into the one object the build promises. `--header` and `--lean` write the exported C header and the Lean extraction alongside (`--lean-namespace Name` chooses its full namespace; `--lean-floats bits` renders `f32` arithmetic through `Oak.FloatOps`'s bit-level operations, `95-extraction.md` §3); `--metal` writes the Metal Shading Language of the package's kernels (`56-kernels.md`), an error when it declares none. `--native` lowers the bodies the native backend reaches and verifies each against its Oak body; the verdicts are cached per body in the proof-cache directory (section 3.2; `compiler/verdict_cache.go`, keyed on the lowered assembly, the Oak body, the callees it reaches, the program's declarations, and the compiler itself), and `--verify-fresh` bypasses the cache for the full check (`OAK_VERIFY_CACHE=0` does the same). `--lines` puts `#line` directives in the C so C diagnostics name Oak lines; `--debug` also writes DWARF debug information that maps the executable to Oak source lines for lldb and gdb: absolute `#line` files and the C compiler's `-g`, the `.dSYM` bundle beside the executable on macOS, debug sections kept on WASI (`90-backend.md` §10). `--debug` needs the C link: with `--link oak` or `--verified` it is refused, since the Oak assembler writes no DWARF yet. `--sanitize` instruments the executable with sanitizers (section 1a). `--generated` is internal: it says that the one input file is a file `oak` itself wrote, as the prover's shell writes its witness driver, so that its identifiers may contain the reserved sequence `__` (`83-modules.md` §7); it takes one file, builds through C, and is not for a program. |
| `oak run [--profile p] [--target os/arch] [--cpu name] [--opt 0..3] [--asm native\|c] [--native] [--sanitize[=list]] [dir\|file.oak] [-- arguments]` | `go run` | Build into a temporary directory and run with this process's stdio and the arguments after the package; the program's exit status is propagated. A foreign Linux target runs through its user-mode emulator, a `wasip1/wasm32` module through Wasmtime (section 3). `--sanitize` runs the program under sanitizers (section 1a). |
| `oak install [--profile p] [--target os/arch] [--cpu name] [--opt 0..3] [dir]` | `go install` | Build the executable into `$OAKBIN` (default `$HOME/.oak/bin`), named after the package directory. |
| `oak vet [--profile p] [dir\|file.oak\|pattern]...` | `go vet` | Run every semantic gate without generating code and print what the checker recorded: errors, and the assumptions it could not discharge (the same list as the REPL's `:obligations`). The program is also held to what the code generator lowers (`90-backend.md` §5a and §5b) and lays out (`40-records.md` §6, `90-backend.md` §6b) and to the lengths its lanes hold (`90-backend.md` §6d), so a program vet accepts is not one a build then refuses for a match shape, a value, a record the backend lacks, a type too large for the host, a length that is no `u32` or a static initializer that is no constant or has no value (`OAK-T0501`, `60-effects-allocation.md` §10a). One of them is also the build's to say: `oak build`, `oak run` and `oak install` print a tail cycle the backend left as calls (`OAK-D0102`, `85-discipline.md` §2) on standard error, once the build has succeeded. |
| `oak test [flags] [dir\|pattern]...` | `go test` | Run the package's tests (`110-testing.md`); `--target os/arch` builds them for a target and reports `built`, not run; `--device=false` records `Launch` targets' kernel launches without replaying them on the GPU; `--sanitize` runs the cases under sanitizers (section 1a). Theorems in the test files are listed (`--list`) and counted, not discharged. |
| `oak protocol --tla Name [-o out.tla] [--cfg out.cfg] file.oak` | — | Project a protocol declaration to its TLA+ module and TLC configuration (`112-protocols.md` §4), invariant theorems included. |
| `oak protocol --conform Name --against module.tla [--against-cfg m.cfg] [--map a=b,...] [--tlc] [--out-dir dir] [--json] file.oak` | — | Check a hand-written module against the projection (`112-protocols.md` §4a); a module outside the normal form, or any module on `--tlc`, is checked by TLC refinement with the generated modules written to `--out-dir`. |
| `oak prove [--lean out.lean [--check]] [--cases n] [--solver oak\|go\|sat\|self] [--cross go\|none] [--witness] [--cnf dir] [dir\|file.oak]` | — | Decide the package's theorems and protocol invariants (`125-verification.md`), those of a directory's `*_test.oak` files included (§4.2 there). |
| `oak doc [--package P] [dir\|package] [name]` | `go doc` | The public declarations of the module's packages, of the packages under `dir`, or of one package (`--package` takes its import path), with their canonical types, from the API snapshot; a name filters, and a method answers to `Type::method` and to its own name. A standard library package is documented from any directory, in a module or not: `oak doc bytes`, `oak doc --package bytes`, either with a name (`oak doc bytes equal`), and `oak doc std` for the prelude. Its declarations are printed as the library's source spells them, with parameter names and effects clauses, each under the comment that precedes it. A qualified name is a declaration of a package, as source spells a use of it: `oak doc bytes.equal`, and in a module `oak doc geometry.make` for the one package of that name or `oak doc example.com/hello/geometry.make` by import path. Where a name could be either, a directory comes before a declaration of the module, and that before a standard library package. Only what is asked for is built: `oak doc dir` builds the packages under `dir`, so a package elsewhere in the module that does not check does not stop it, and a generic package among those asked for is left out with a line (above, "Generic packages"). |
| `oak fmt [-l] [-w] [file\|dir]...` | `gofmt` | Canonicalize whitespace: CRLF to LF, trailing whitespace removed, blank-line runs collapsed, one final newline. A file is rewritten only when the result parses to the same syntax tree, so formatting cannot change meaning; a file that does not parse is reported and left alone, with exit status 1, whether or not formatting would change it. `-l` (`--list`) lists, `-w` (`--write`) writes, neither prints. Layout-sensitive indentation is never touched. |
| `oak list [--json] [--deps] [dir\|pattern\|std]` | `go list` | The packages of the module with their imports; `--deps` includes every package a build reaches (dependencies and standard library), `--json` emits one object per package with `path`, `dir`, `module`, `imports`. `oak list std` lists the packages of the standard library with their imports, from any directory, in a module or not, and the name of one of them (`oak list bytes`) lists that one; their `module` is `std` and they have no `dir`. A generic package is listed from its source, and an instance of one under its own path without a `dir` (above, "Generic packages"). |
| `oak mod <subcommand>` | `go mod` | Module maintenance, section 2; `oak mod` alone lists the subcommands. |
| `oak clean [--cache] [--modcache]` | `go clean -cache/-modcache` | `--cache` removes the build cache and the proof caches (sections 3.1 and 3.2); `--modcache` empties the module cache; one of the two is required. Only an explicit `$OAKMODCACHE` that is a directory is touched; the tool never guesses a location to delete. |
| `oak env [NAME...]` | `go env` | Print the environment oak reads (section 3) with the value each resolves to, and the derived `OAKROOT` (the module root of the working directory); `oak help environment` describes them. |
| `oak repl` | — | The session (`83-modules.md` section 10; "The session" below): interactive at a terminal, a line at a time from a pipe or a file. |
| `oak lsp` | `gopls` | The language server over stdio (section 4). |
| `oak version`, `oak --version` | `go version` | The module version, VCS revision and time, and Go version the Go toolchain recorded in the binary; `--version` prints `oak version <version>` alone. |
| `oak help [command...]` | `go help` | Usage and flags of a command, or a topic: `oak help environment`, `oak help exit-codes`. |
| `oak autocomplete bash\|zsh\|fish\|powershell` | — | A shell completion script (`oak completion` is the same command). The script asks `oak` itself for candidates through a hidden command, so completion follows the installed command tree — commands, the flags in scope, values — and no name or description from it ever becomes shell code. |

**Signals.** `oak build`, `oak run`, `oak install`, `oak prove`, `oak
test` and `oak protocol` start other programs: the target's C compiler,
the program, the solver, an external SAT solver, Lean, the test program
and its resident workers, the runner of Metal kernels and the compiler
that builds it, Java and TLC. None of them outlives the command. On SIGINT,
SIGTERM or SIGHUP the command stops whatever it is doing. It sends the
signal to every program it started and kills what is still running half a
second later, or at once when a second signal arrives; it removes its
scratch files and directories; and it exits with 128 plus the signal's
number, the status a shell reports for a command the signal killed: 130
for SIGINT, 143 for SIGTERM, 129 for SIGHUP. A program oak runs
on its own behalf gets a session of its own, so the signal reaches its
whole process group (a compiler driver's subprocesses) and the terminal's
signals and job control do not reach it. The program of `oak run` stays in
oak's process group and keeps the terminal; oak passes the signal on to
that program alone, and what the program started is the program's to end.
When oak is killed in a way it cannot act on (SIGKILL), the programs it
started are killed all the same, by a watchdog process (`oak
--ends-children-of <pid>`) that reads the end of a pipe to it; the scratch
files stay. The watchdog starts once a program has run for a quarter of a
second.

**A signal the command was started ignoring.** A SIGINT or a SIGHUP that a
command was started ignoring stays ignored for the life of the command. A
shell without job control starts a command of the background ignoring
SIGINT, so that the terminal's interrupt key ends what is in the
foreground and nothing else (an `oak build` that a script puts in the
background), and `nohup` starts its command ignoring SIGHUP. Such a
command does not end on that signal; the programs it starts are started
ignoring it as well, and oak sends it to none of them; and the command's
exit status is the one it has without the signal. That is so for every
command of oak: the six above, the session, and the commands that start
no program. A second, different signal is not ignored with it: a command
that goes on after the SIGINT it was started ignoring ends on SIGTERM with
143. SIGTERM itself ends a command whatever it was started with, since the
language runtime oak is built with replaces that disposition before the
program runs.

**What an ended command leaves.** Of its scratch, nothing, wherever the
signal or the limit finds it: while it waits for a program, or in its own
code. A scratch file or directory is made and recorded for removal in one
step, which no signal and no limit comes between, and a command that has
begun to end makes no scratch: the step that would make one ends the
command there, as the start of a program does, and once the recorded
scratch is being removed that step waits for the exit. So a scratch path
is made before the end began, and is removed with the rest, or it is not
made. What a command makes by name inside such a path it makes only while
the path is there: the directory of a solver built for one run is not made
again once it has been removed. Two places still make a directory and
record it in two steps, and a signal or a limit that comes between the two
leaves it: the directory an external SAT solver is run in (`oak-sat-*`)
and the work directory of `oak prove --explore` (`oak-explore-*`).

A command that is still at work in its own code may write a file by name
into a scratch directory while that directory is being removed. A write
that lands after the directory's entries were removed, and before the
directory is, makes that removal fail on a directory that is not empty;
the removal is then made again, four times at most, and the command does
not wait for a writer that keeps writing: it exits, and what the last
write made stays.

**What an ended command ends.** Every program it started, whichever part
of the command started it: each is started through the one supervisor,
which knows it from its start, signals it, kills what is left of its
process group and collects it. A session does the same for the program it
starts (`:lean check`). The only programs started any other way are those
of the bitwise checker, which no command reaches.

Found after the review. The making and the record were two steps
everywhere, and the command that ends removes what is recorded and exits.
A command whose own compilation was still under way when a limit expired
or a signal came made a directory after that removal, or between the
making and the record: `oak prove --solver self --timeout 3s` left an
`oak-build-*` directory in the temporary directory once in some hundreds
of runs, when the limit expired a moment before the solver's build stage
began. Three places recorded nothing, and removed their path in a deferred
call, which does not run for a command that is ended in its own code: the
directory of a Metal check (`oak build --metal-check`), the directory of a
Metal run (`oak test` with a launch), and the file a verdict of the native
lane is written through.

Found after that. Nine calls that a command reaches started a program
without the supervisor: the compiler that builds the runner of Metal
kernels and the runner's four runs (`oak build --metal-check`, `oak
test`), the C driver asked for its version (`oak prove`, where the driver
is the platform's compiler launcher), Lean in a session, and Java and TLC
(`oak protocol --conform`). A signal or a time limit ended the command
and left its program running to its own end. `oak protocol` took no
signal of its own: on SIGINT and SIGTERM it ended when its program did,
after as long as TLC's limit of five minutes, went on meanwhile and
printed its report; SIGHUP killed it and left the program. It takes the
three signals now as the other commands do, with the statuses it had, and
prints nothing after one. A removal of the sweep that a late write made
fail was not made again, and the directory stayed with the file in it.

Found beside those rows. A command that was started ignoring SIGINT
ended on it: at once and with 130 where it is one of the six or a session,
and with 130 once it had returned where it is any other, whose own status
that replaced. The command-line library notes SIGINT and SIGTERM for
every command before the command runs, and a signal that is noted is no
longer ignored; oak asked after that whether the signal was ignored, and
was told that it was not. What the process was started ignoring is now
read once, before anything has noted a signal, and asked there; and a
process that was started ignoring SIGINT does not enter through the
library's entry point, which would note it.

A process group is ended as a whole. Where the system can miss a process
that is being forked while its group is signaled (Darwin does; Linux
delivers the signal to both sides of the fork), a group that oak ends is
looked at again until nothing of it is alive, and its leader is not
collected before, so that the group's number cannot have passed to another
process.

For `oak test` the programs are the C compiler, the process of a case, and
the resident workers with the case each one forks (`110-testing.md`,
"Resident workers"); a worker leads a process group of its own. Its scratch
is the build directory of a package's test program, which holds the report
file of every case, and the temporary file a result is written through.
The results themselves are not scratch and stay, each one complete because
it is renamed into place: a replay artifact recorded for a failing test
under `testdata/oak/`, and the state of a campaign (`--campaign`). A case
that the signal ended is not a failure: the run gives no verdict on it and
records nothing for it.

**A program that a signal ended.** `oak run` then exits with 128 plus the
signal's number, as a shell reports the program run directly: 133 where a
failed runtime check ends it with SIGTRAP (arm64), 132 where the trap is
SIGILL (x86-64). It names the signal in one line on standard error (`oak
run: the program was terminated by SIGTRAP (trace/BPT trap): exit status
133`), except for SIGINT and SIGPIPE, which a shell does not report
either.

**A time limit.** `oak prove --timeout d` ends the command as a signal
does, after the duration `d`: with exit status 124, one line on standard
error, and no verdict for what was undecided (`125-verification.md` §4).

**The session.** `oak repl` reads its input a line at a time and answers
each input on standard output: the value of an expression, the type of what
a declaration binds, the lines of a directive. An input is one line, or
several when a line ends in a backslash or stops inside a construct: a
block that is still open, a string that is not closed, an operator without
its operand. An input that does not parse or check, and an expression that
does not evaluate, is reported once, on standard error. It changes nothing
in the session, and the next line starts a new input. A declaration or a
statement that passes the checks joins the session without being run: the
session's program runs from its start for each expression (`83-modules.md`
§10), so an error in running one is reported by every expression entered
after it, until `:reset`. A line is read whole up to 1 MiB; a longer one is
one error. A value is printed as its type reads it, which is how the built
program computes it: an unsigned integer is unsigned at its width wherever
it stands in the value (a field, an element, a payload), and a float is
spelled as `float_format` spells it. What traps in the built program is an
error in a session. A call in tail position takes no frame of the
interpreter's stack (`85-discipline.md` §2), so a tail recursion of any
length runs. A session admits 10,000 calls in progress beside those, the
calls that have not returned and were not made in tail position, and an
evaluation that would exceed the bound is an error. The discipline gate
admits no recursion outside tail position (`OAK-D0101`), so the bound is a
backstop behind it.

A session is **interactive** when standard input is a terminal. An
interactive session exits 0 when it ends, by `:exit`, `:quit` or the
end-of-input key on an empty line: each error was shown to the person who
made it. Any other session reads on after an error and exits 1 if an input
failed. At an interactive prompt the interrupt key drops the input typed so
far, a continuation included. While an input is being checked and evaluated
the key is SIGINT: the evaluation stops, the session says `interrupted` and
prompts again. A second SIGINT that comes before the first has stopped
anything ends the session with 130, as a second signal hurries the other
commands. SIGTERM and SIGHUP end an interactive session with 143 and 129,
the terminal left as it was found. A session that is not interactive ends
on SIGINT, SIGTERM or SIGHUP as the other commands do, with 128 plus the
signal's number. A signal that ends a session ends the program the session
had started for `:lean check`, and removes the directory that check was
made in.

### 1a. Sanitizers

`--sanitize` on `oak build`, `oak run` and `oak test` instruments the
emitted C with the C compiler's sanitizers. These are the LLVM compiler-rt
runtimes; `docs/notes/sanitizers-2026-11.md` records why Oak reuses them
rather than writing its own. A sanitizer reports what a program does wrong
and changes nothing a correct program means (`90-backend.md` §2b). Safe Oak
already checks its indexes, defines its arithmetic and checks its borrows,
so the sanitizers find what is left:
- unsafe and foreign-function assumptions, such as a `c.own` length longer
  than the allocation behind it;
- C undefined behavior in the emitted C, which is an emitter bug;
- data races where Oak memory is shared with foreign threads.

A bare `--sanitize` selects `address,undefined`; `--sanitize=list` names
them; `--sanitize=false` turns them off. As a switch the flag never takes
the next argument, so `oak test --sanitize ./...` keeps its pattern.

| Sanitizer | Finds | darwin/arm64, darwin/amd64 | linux/arm64 | linux/amd64 |
| --- | --- | --- | --- | --- |
| `address` | out-of-bounds access, use after free, double free, use of a returned frame | yes | yes | yes |
| `undefined` | C undefined behavior | yes | yes | yes |
| `thread` | data races, lock-order inversions | yes | yes | yes |
| `memory` | reads of uninitialized memory | no | yes | yes |
| `leak` | memory never freed | no | yes | yes |
| `hwaddress` | what `address` finds, through pointer tags | no | yes | no |
| `elision` | an unsound check elision, a compiler bug | yes | yes | yes |

**Combinations.** At most one of `address`, `hwaddress`, `thread` and
`memory` instruments a program, since each owns its memory layout. `leak`
combines only with `address` and `undefined`.

**The elision audit.** `elision` is Oak's own sanitizer and needs no
runtime. Every element check the checker proved unnecessary stays in the
program, in every backend: the C reads through the checked helper instead
of the direct access, and native bodies keep their guards and still verify.
A correct program means the same. If a check fails where the plain build
elided it, the proof was unsound, which is a compiler bug; this is the bug
class behind #838, #846 and #884. The audit is compiled in, so it combines
with every sanitizer and every target, including `core/wasm32`, `--native`,
`--link oak` and `--emit-c`. The refusals below apply to the runtime
sanitizers only.

**Other targets.** Besides `elision`, a foreign target, a freestanding image
or a WASI module offers `undefined` only, in trap mode with no runtime. A failed check
there ends the program as a failed Oak check does. `core/wasm32` emits Wasm
directly and has no C to instrument.

**Refusals.** A sanitized build refuses natively lowered bodies
(`--native`, `--link oak`, `--verified`): machine code is not instrumented,
and a partly instrumented program gives `thread` and `memory` false
results. `thread` and `memory` take asm units inline (`--asm c`), and an
explicit `--asm native` is refused. `oak build --sanitize` writes an
executable, so `--emit-c` is refused.

**Compile flags.** The C is compiled with these flags after the dialect's:
- `-fsanitize=<list>`, `-fno-sanitize-recover=all` (every report stops the
  program) and `-fno-omit-frame-pointer`;
- `-fno-inline`, `-fno-optimize-sibling-calls` and `-DOAK_INLINE=extern
  inline`, so every Oak function keeps its frame;
- with `undefined`, `-fstrict-flex-arrays=3`, so an owned array that is a
  struct's last member is checked;
- with `memory`, `-fsanitize-memory-track-origins=2`.

A sanitized build is also a debug build (`--debug`), so a report names Oak
files and lines.

**Running.** `oak run` and `oak test` set each runtime's options variable
(`ASAN_OPTIONS`, `UBSAN_OPTIONS`, `TSAN_OPTIONS`, `MSAN_OPTIONS`,
`LSAN_OPTIONS`, `HWASAN_OPTIONS`) when the environment does not. The
defaults stop at the first report and exit without Apple's crash reporter,
check the use of a returned frame, and leave leak detection off unless
`leak` is selected. `oak run` exits with the runtime's status and names the
runtime on standard error, for example `oak run: AddressSanitizer reported
an error in the program: exit status 1`. `oak test` fails the case with the
report, and gives a sanitized case ten times the default timeout, at least
20 seconds, unless `--timeout` is set.

### 1b. A command does not write over what it read

A command writes the paths it is asked to write, and never one of the
files it read. Before it writes, replaces or removes a path, it asks one
function, `Inputs.Check` of `internal/outpath`, whether the path is one
of its inputs:

- the sources and the assembler units of the packages it loaded and the
  manifests it consulted, which the loader tells it of as it reads them;
- the objects and archives that those manifests link (`83-modules.md`
  4.6);
- a file it was given alone, whatever the file is called;
- a file that another flag names and the command reads: the snapshot of
  `oak mod pack --previous`, and the module, the configuration and the
  mapping file of `oak protocol --conform`.

The answer is about the file and not about its name. A path is an input
when it names the same file by any spelling: `p.oak`, `./p.oak`,
`d/../p.oak`, the absolute path, `P.OAK` on a volume that ignores case, a
symbolic link to the file and a hard link to it. A path that is a
directory is refused when an input lies under it, by any spelling of the
directory. A path at which nothing is replaces nothing.

The path that is asked about is the path that is written, however the
command came by it:

| How the path is named | The paths |
|---|---|
| A flag names it. | `oak build -o`, `--header`, `--lean`, `--metal`; `oak protocol -o`, `--cfg`; `oak prove --lean`, in every mode of `--solver`; the trace file of `oak prove --explore --replay-trace`; `oak mod pack -o`. |
| No flag names it. | What `oak build` names after the package when `-o` is absent (`prog`, `prog.c`, `prog.o`, `prog.wasm`, `out.wasm`), which for one file without the `.oak` suffix is the name of the file; the C that `oak file.oak` writes beside the file; the archive that `oak mod pack` names after the module and its version; the executable of `oak install` in `$OAKBIN`. |
| The command makes it from a flag's value. | The executable of `--link oak -o name.o`, which is written as `name`, and the image of `--link oak-image -o name`, written as `name.elf`; the debug map `<output>.dSYM` that a `--debug` build on macOS removes and writes again; the replay artifact beside a trace file (the trace's name with `.replay.json` for its suffix) and each file of a trace directory; the file `<theorem>.cnf` of each theorem in the directory of `oak prove --cnf`; the four modules in the directory of `oak protocol --out-dir`. |
| An environment variable names it. | `OAK_SOLVER_DUMP`, a debugging variable of the solver's shell, which appends to its file. It is not one of the variables `oak help environment` lists. |
| A directive of a session names it. | `:lean <file>` and `:lean check [file]` of `oak repl`: the session's inputs are what its imports made it read. |

A path that is refused is reported as a diagnostic with the code
`OAK-C0501` (`15-diagnostics.md` §2.1), on one line of standard error. The
line names the path as it was given and says which input it is, by that
input's own name where the two differ:

```text
error[OAK-C0501]: --metal kernels.oak is a source file this command reads; nothing is written
error[OAK-C0501]: -o alias is the source file p.oak, which this command reads; nothing is written
error[OAK-C0501]: the default output prog is a source file this command reads; nothing is written
error[OAK-C0501]: the executable t.oak of -o t.oak.o is a source file this command reads; nothing is written
error[OAK-C0501]: the debug map ../prog.dSYM of -o ../prog is a directory that holds the manifest oak.mod, which this command reads; nothing is written
```

The command then writes nothing and removes nothing. A command that
writes several files (`oak build --header h --lean l -o prog`) asks about
each of them before it writes the first, once it has read its program,
and its exit status is the one it has for a path it cannot write: 1, and
2 from `oak prove`, whose 1 is a verdict. In a session the directive
fails as any other input does. A build that the cache serves is held to
what the recorded build read, so it is refused as the build that
compiles is. Two things are narrower than the rule. The default name of a
package that only a pattern reached is asked about when the build knows
that the package is linked and not just checked (section 1), which is
after a `--header`, `--lean` or `--metal` of the same command has been
written. And `oak protocol --out-dir d` puts the hand-written module into
`d` under its own name, beside the three modules it generates. Where `d`
is the directory the module lies in, that file is the module itself: the
check reads it where it lies and does not write it, since a write of the
bytes just read from a file truncates the file before it fills it, and
the report says so (`Door.tla is the module that was given: it is read
where it lies and was not written`).

A link to an input is refused whether the write would follow it or
replace it. A file that is written in place (the C, the header, the Lean
and Metal texts, an archive, a trace) follows a symbolic link and a hard
link, and destroyed the input behind either. An executable is delivered
by a rename (section 3.1), which replaced the link and left the input:
that is refused too, so that the answer does not depend on how a command
happens to write.

What is not asked, because the path cannot be an input or is meant to
be one:

- `oak fmt -w`, `oak mod edit`, `oak mod tidy -w` and `oak mod vendor`
  rewrite what they are given, which is what they are for.
- `oak test --emit-fuzz-harness` creates its file and refuses a path at
  which anything is; `oak mod init` refuses a directory that has an
  `oak.mod`; the state of `oak test --campaign` and a replay artifact
  under `testdata/oak/` are renamed into place under names that hold a
  digest.
- The caches (section 3) and scratch (section 1) are written under names
  the command makes.

**Not settled.** These are as they were, and each is the maintainer's to
decide.

- *An existing file that is no input is replaced without a word* by every
  path of the table but `--emit-fuzz-harness`: `oak build -o notes.txt`
  replaces `notes.txt`. Section 3.1 says so for an executable; no chapter
  says it for the other outputs. `go build` refuses to replace a file that
  is not an object file; a C compiler replaces it.
- *A directory at `<output>.dSYM` that holds no input* and is no debug map
  of an earlier build is removed with what it holds by `oak build --debug`
  on macOS, before the new map is copied.
- *`oak mod pack` carries every regular file of the module's tree*, the
  archive of an earlier run among them when it lies in the tree, as the
  default name does. Its inputs here are the manifests and the sources in
  the archive and the snapshot of `--previous`. So `oak mod pack -o
  notes.txt` over a carried file that is no source still replaces it;
  refusing every carried file would refuse the second `oak mod pack` in a
  directory. And the archive of that second run holds the first, which is
  a defect of its own.
- *Three debugging variables of the native lane's verifier* name a file
  that is created, appended to or truncated: `OAK_VERIFY_OBLIGATION_DUMP`,
  `OAK_VERIFY_CONJUNCT_DUMP` and `OAK_VERIFY_CULPRIT_DUMP`. They are not
  asked about.

Found after the review. `oak build -o p.oak p.oak` replaced the source
with the executable and `oak build --emit-c -o p.oak p.oak` with the C,
each with exit status 0 and `Built p.oak -> p.oak`; `oak build --lean
p.oak .`, `--header` and `--metal` replaced it and then reported the
syntax of what they had written. `oak build --metal kernels.oak`, with no
package named, took the file for the path to write and the working
directory for the package. Of 260 commands that were run with a path set
to a source of the package, a source of an imported package, the manifest,
a directory, another file, a new path and six other spellings of the
source, 121 left an input with other bytes or without the file, 86 of
them with exit status 0: 77 of `oak build`, 17 of `oak prove`, 14 of `oak
protocol`, 11 of `oak mod pack` and 2 of the single-file mode. One removed
the package: `oak build --debug -o ../prog .` in a directory named
`prog.dSYM`.

### 1c. What a flag takes

The help of a command lists each flag by its names and, for a flag that
takes a value, by what the value is: `-o, --output <file>`, `--target
<os/arch>`, `--runs <n>`. A switch shows no such word, and what follows a
switch on a command line is an argument and not its value: `oak build
--emit-c out.c` builds the package `out.c`. An argument can be given by
its name as well, and is listed there with the word the ARGUMENTS section
has for it: `--dir <dir>`.

The word is part of the flag's declaration: the usage text of a flag that
takes a value begins with it, `<file> output file: ...`, and the help
prints it after the names and the rest of the text beside them. A flag of
one name may take another kind of value in another command (`oak mod edit
--require <path@version>`, `oak prove --require <mode>`), and each is shown
as its own command declares it.

The command-line library has no name for a flag's value. A row of its
help is the flag's names and the usage text; a flag's declaration has no
field for the word, and the row no hook that is given the flag. What the
library does have is a style for each column of the row, a function from
the text of the column to the text that is printed, and one for the usage
line of the command, which it prints first. `internal/cliapp` installs
three: the style of the usage line notes which command's help is being
printed, the style of the names adds the word, and the style of the usage
text leaves it out. A value name on the flag in the library would make
the three unnecessary.

`TestEveryFlagThatTakesAValueShowsIt` renders the help of every command
and fails for a flag that takes a value and declares or shows no word for
it, for a switch that shows one, and for an argument that is not shown by
its name; `TestHelpShowsAValueNameEitherWay` holds `oak help build` to
`oak build --help`.

Found after the review, with section 1b: the help of `oak build` listed
`--metal`, `--lean` and `-o, --output` as it lists a switch.

## 2. Module maintenance

| Subcommand | Go counterpart | Chapter |
|---|---|---|
| `oak mod init <module-path> [dir]` | `go mod init` | Create `oak.mod` with `module` and `oak` directives; refuses to overwrite and rejects standard-library paths. |
| `oak mod download [dir]` | `go mod download` | Fetch pinned requirements into the cache, verifying digests and carried `api.json` (`83-modules.md` 4.4). **Network.** |
| `oak mod tidy [-w] [dir]` | `go mod tidy` | Reconcile `require` directives with imports (`83-modules.md` 4.5). |
| `oak mod edit [--require p@v] [--droprequire p] [--replace p=>dir] [--dropreplace p] [--module-version v] [--profile p] [dir]` | `go mod edit` | Rewrite directives line by line, in command-line order; the result must parse (a `replace` without its `require` is rejected, as always); `--droprequire` also drops the module's `replace`. No edit drops a pin without saying so (below). |
| `oak mod vendor [dir]` | `go mod vendor` | Copy the dependency modules a build would locate (replace directives, then the cache, at the versions minimal version selection picks) into `vendor/<module path>/` — regular `.oak` files, `oak.mod`, `api.json` only, every destination checked to lie under `vendor/` — and write `vendor/modules.txt`. A vendored module takes precedence over replace directives and the cache when the loader locates it (`83-modules.md` 4.3), so the tree builds with neither. |
| `oak mod verify [dir]` | `go mod verify` | Every download writes a record beside the cached module (`.oakdigest`: the verified archive digest and a hash over the extracted files). `verify` recomputes the tree hash of each cached requirement and reports `modified`, `missing`, or `unrecorded` entries. |
| `oak mod graph [dir]` | `go mod graph` | The requirement graph reachable from the module, one `module requirement@version` line per edge, root first, following `replace` directives and the cache. |
| `oak mod why <import-path> [dir]` | `go mod why` | For each package of the module that reaches the path, a shortest import chain. An import of a generic package with arguments is an import of that package: the chain ends at the instance, `path@arguments` (`83-modules.md` §7). |
| `oak mod api`, `diff`, `bump`, `compat`, `pack`, `upgrade`, `try` | — | API snapshots and semver (`82-package-semver.md` sections 6–8). |

**Not settled: a new version of a pinned requirement.**
`oak mod edit --require path@version` leaves a `require` line that already
states the version as it is, with its archive URL and digest
(`83-modules.md` 4.4) and its comment. At another version the digest is of
another archive, and the flag has no way to state the new one. Whether the
edit should then drop the pin and say so, take the new location and
digest, or stay refused is an open decision. Until it is decided the tool
refuses: it writes nothing and names the line of `oak.mod`. The pin moves
by writing the line that `oak mod pack` printed for the new version, and
it goes by `--droprequire` followed by `--require`; `--droprequire`
reports the pin of a line it removes.

## 3. Environment

| Variable | Meaning |
|---|---|
| `OAKMODCACHE` | The module cache, `<cache>/<path>@v<version>`. Unset means dependencies resolve only through `replace` directives; `oak mod download` and `oak clean --modcache` require it. |
| `OAKBIN` | Where `oak install` puts executables. Default `$HOME/.oak/bin`, created on demand. |
| `OAK_LEAN_DIR` | The `spec/lean` directory for the REPL's `:lean check`; default: found above the working directory. |
| `OAKCACHE` | The cache root: compiled executables under `build/` (section 3.1) and the proof caches under `proof/` (section 3.2). Default: the user cache directory, `oak/`; `off` disables both. |
| `OAKPROOFCACHE` | The proof-cache directory (section 3.2): native verdicts under `verdict/`, the solver `oak prove` builds under `solver/`. Default: `proof/` under the cache root. A directory named here keeps the proof caches when `OAKCACHE=off`; `off` disables them alone. |
| `OAKOS`, `OAKARCH` | The target platform when `--target` is not given (`90-backend.md` §2a); each defaults to the host's component. |
| `OAKOPT` | `--opt`'s variable: the C compiler optimization level for executables when `--opt` is not given, `0`..`3`; default `1`; another value is a usage error. `oak build --opt 0` against `--opt 2` on a hot loop measures what the C compiler expressed and Oak did not (`05-ergonomics-and-cost.md`, the mechanical backend); `oak run` and `oak install` take `--opt` too. |
| `OAKCPU` | `--cpu`'s variable: the processor when `--cpu` is not given, spelled for the C compiler that is found (`90-backend.md` §2a, "The processor, for each driver") and read by the asm lane (`94-assembler.md` §9), never passed to a `core/wasm32` build; default: the target's (`cortex_m4` for `freestanding/arm`, soft-float `generic_rv32`/`generic_rv64` for freestanding RISC-V, the toolchain baseline elsewhere). |
| `OAK_OPT_REPORT` | Set (to any value), the native lane prints its optimization report for every compilation, as `oak build --opt-report` does; the compiler reads it itself. |
| `OAK_CC` | A C compiler that already targets `OAKOS/OAKARCH`, taken over every discovered one; `OAK_CFLAGS` adds arguments (split on whitespace), which the dialect and, for a Linux target, the request for stack probes follow (`90-backend.md` §2b, §2c). Unset: `cc` for the host, else `zig cc`, a cross `clang` with `OAK_SYSROOT`, or a GNU cross compiler. It is also `oak test --cc`'s variable, the host compiler of the test harness. |
| `OAK_CC_ENV` | Names of environment variables the C compiler reads besides those the build cache knows compilers to read (section 3.1), separated by white space. The cache's key holds each named variable's value, so a compiler with settings of its own (a wrapper script named by `OAK_CC`) is not served what it built under other settings. |
| `OAK_SYSROOT` | The sysroot a cross `clang` needs for a hosted target. |
| `OAK_EMULATOR`, `OAK_EMULATOR_ARGS` | The user-mode emulator `oak run --target` executes a foreign Linux program or a WASI module with (default: `qemu-<arch>`, then `qemu-<arch>-static`, on PATH for Linux; `wasmtime run --dir=.` for `wasip1/wasm32`), and its arguments split on whitespace. |
| `OAK_BACKTRACE` | Set to anything but the empty string or `0`, an internal compiler error prints the Go stack of the compiler after its one line (`15-diagnostics.md` §13.1). Unset, the line is all it prints. |
| `OAK_STATS` | Set to anything but the empty string or `0`, a command prints one line of counters of the work it did on standard error when it ends (section 3.3). Unset, nothing is printed. |

### 3.1 The build cache

**Object output.** `oak build -o name.o` on a hosted target compiles the
emitted C to one relocatable object instead of linking an executable —
the C compiler's `-c`, no link inputs, no `-lm` — with asm units inlined
(`--asm c`; `--asm native` is refused, since it would need a second
object). A host harness links the object against its own driver: the
native backend's differential test on the host, the OS pilot's N5
(`docs/notes/os-language-requests-2026-09.md`). Freestanding targets
already produce an object; `-o name.c` still emits the C.

**Staged output.** The C compiler is never given the output path. `oak
build`, `oak run` and `oak install` compile into a staging file in a private
directory (mode 0700) in the temporary directory, never beside the output,
and write the output path only once the compile has succeeded. It has
succeeded only if it left a regular, non-empty file: a C compiler that exits
0 without one fails the build (`the C compiler produced no output`, naming
the compiler). The staged file is what the cache stores, and what is then
delivered. An output path that is absent or a regular file is replaced
atomically, by a rename from a temporary file beside it that exists for the
length of the copy (a symbolic link to a regular file is itself replaced),
so a failed build leaves the previous output and two builds of one output
never see each other's partial file. An output path that is one of the
build's inputs is refused before the compile, a link to one included
(section 1b). An output that is a device or a FIFO is
written through and never replaced: `-o /dev/null` checks that a program
compiles, and stores the executable for the next build. A directory is
refused. The delivered file has the mode the C toolchain gives its own
output under the invoking user's umask — an executable's, or a plain file's
for an object — whether it was compiled or came from the cache. The `.dSYM`
bundle of a macOS `--debug` build is delivered beside an output that is a
file. A build puts nothing else in the output's directory, and one whose
compile fails changes nothing in it. A cache entry that is not a regular,
non-empty file is never a hit: it is removed and the program is compiled
again.

`oak build`, `oak run`, `oak install`, and `oak test` keep the executables
they compile under `$OAKCACHE/build/`, keyed by a SHA-256 over the declared build inputs: the target (`os/arch`), the emitted C (which
already captures the Oak compiler's lowering), the asm companion object,
the resolved C compiler driver's identity (path and executable-content SHA-256)
and its target-selecting arguments, the exact flag list, and the variables the
compiler reads from its environment (below); the test runner additionally keys on its engine version
and adapter identity. A hit copies the cached binary to the requested
output (`oak build` reports `(cached)`), a miss compiles and stores. Entries
use content-named executables and atomically published digest manifests.
Lookup verifies the executable digest and rejects corrupt, legacy, symlinked
or non-executable entries as misses. Any cache failure is a miss, never a
failed build. This development cache does not authenticate artifacts or make
system headers, libraries and compiler subtools hermetic; storage must remain
stable between lookup and use. `oak clean --cache` removes the entries;
`OAKCACHE=off` bypasses the cache entirely.

**The compiler's environment.** A C compiler reads more than its command
line: under one argument list clang targets the macOS release that
`MACOSX_DEPLOYMENT_TARGET` names and builds against the SDK that `SDKROOT`
names, and GCC searches `CPATH` for headers. The key therefore holds the
variables the driver in use reads, each by name and value, and a variable
that is not set is told apart from one that is empty. They are fixed lists:
what the manuals of each compiler, and of the linker it runs, name as
changing what is written for one command line, and for a tool with no such
manual (Apple's linker, zig) what it is known to read.

| Driver | Variables in the key |
|---|---|
| a cross `clang` | `CPATH`, `C_INCLUDE_PATH`, `MACOSX_DEPLOYMENT_TARGET`, `IPHONEOS_DEPLOYMENT_TARGET`, `TVOS_DEPLOYMENT_TARGET`, `WATCHOS_DEPLOYMENT_TARGET`, `XROS_DEPLOYMENT_TARGET`, `DRIVERKIT_DEPLOYMENT_TARGET`, `CCC_OVERRIDE_OPTIONS`, `COMPILER_PATH`, `LIBRARY_PATH`, `SOURCE_DATE_EPOCH`; and `DEVELOPER_DIR`, `TOOLCHAINS`, `SDKROOT`, by which macOS's `/usr/bin` launcher chooses the compiler it starts and that compiler its SDK |
| a GNU cross compiler | `CPATH`, `C_INCLUDE_PATH`, `COMPILER_PATH`, `GCC_EXEC_PREFIX`, `LIBRARY_PATH`, `SOURCE_DATE_EPOCH`, `GCC_COMPARE_DEBUG` |
| `zig cc` | clang's, and `ZIG_LIB_DIR`, `ZIG_LIBC`, `NIX_CFLAGS_COMPILE`, `NIX_CFLAGS_LINK`, `NIX_LDFLAGS` |
| each of these, for its linker | `GNUTARGET`, `LDEMULATION`, `LD_RUN_PATH` (GNU ld); `LLD_VERSION` (lld); `ZERO_AR_DATE` (Apple's) |
| `cc` on `PATH`, and `OAK_CC` | every variable above: which compiler that is is not known |

`OAK_CC_ENV` names more variables, separated by white space, and they are
keyed the same way. A compiler that reads a variable no list has (a wrapper
script named by `OAK_CC` with settings of its own, a later release of a
driver) is served from the cache across that variable's values until
`OAK_CC_ENV` names it.

Not in the key: where temporary files go (`TMPDIR`); the locale and whatever
else changes only what a compiler prints; a variable that makes it write
another file beside its output (`DEPENDENCIES_OUTPUT`); `PATH` and the
working directory; and the rest of the environment, which would make every
new terminal miss. Nor is the compiler behind a launcher. On macOS
`/usr/bin/cc` starts the compiler of the active developer directory, and the
key holds the launcher's own content: a change of that directory that no
variable makes (`xcode-select --switch`, an update of the tools) is not
seen by `oak build`, `oak run` and `oak install`, which serve what the
earlier compiler built until `oak clean --cache`. `oak test` sees it where
the compiler's `--version` report changes: it asks for that report on every
run, and its key holds the answer. A compiler replaced at its own path is
seen, since its content is what the key holds.

### 3.2 The proof caches

Two caches hold results that a later run takes as found, so they are kept
for the current user alone, apart from the executables of section 3.1.
They are two directories in the **proof-cache directory**, which is
`$OAKPROOFCACHE` when that names one and otherwise `proof/` under the cache
root `$OAKCACHE`.

- `verdict/` holds the native verifier's verdict for each lowered body
  (`oak build --native` and `--verified`, `94-assembler.md` §9), one
  `<key>.verdict` file each. The key is a SHA-256 over what the verdict
  depends on. The compiler enters it as the SHA-256 of its executable's
  contents, read once per process, so two builds of the compiler never
  share a verdict, whatever their sizes and modification times.
- `solver/<key>/` holds the solver written in Oak (`125-verification.md`
  §7), which `oak prove` compiles on first use: an executable named by its
  digest and the manifest that names it. The key covers the contents of
  the compiler executable, the solver's sources, the target, the C
  compiler's flags, and the C compiler: the contents of its driver and,
  where the driver only launches a compiler installed elsewhere (the stubs
  under `/usr/bin` on macOS), what that compiler prints for `--version`.

**Who may write them.** Every directory from the one the variable names
(the cache root, or `$OAKPROOFCACHE`) down to an entry is created with mode
0700 when it is missing. Before a verdict is read or the solver is
executed, each of those directories and the file itself must be owned by
the current user and writable by neither its group nor others, and must be
a directory or a regular file, not a symbolic link. What fails is not
used, and one line on standard error names the path and the reason. For a
directory that fails, the bodies are verified and no verdict is written
there, and the solver is built in a private directory, as when the caches
are off. A file that fails in a directory that passes is replaced by the
result of verifying or building again. The test reads owners and
permission bits, not access control lists; it is not made on a platform
without them; and it stops at the directory the variable names, so the
directories above that one are the user's to protect.

**Off.** `OAKCACHE=off` turns the proof caches off with the build cache
unless `OAKPROOFCACHE` names a directory, and `OAKPROOFCACHE=off` turns
them off alone. Every body is then verified, as under `--verify-fresh` and
`OAK_VERIFY_CACHE=0`, and `oak prove` builds the solver once for the run,
in a directory it creates under a fresh name in the system temporary
directory and removes when it ends. A proof cache that cannot be used (its
directory cannot be created, for instance) is treated the same way and is
never a failed build or a failed proof. `oak clean --cache` removes
`verdict/` and `solver/`.

**What an entry is worth.** These are development caches. An entry is not
authenticated: whoever can write the directory as the current user decides
what a later build accepts, and `oak build --verified` reads cached
verdicts unless `--verify-fresh` is given. Entries are not trimmed; those
of an earlier compiler stay until `oak clean --cache`.

### 3.3 The counters

The compiler counts its work in units that depend on the program it
compiles and not on the machine or its load. With `OAK_STATS` set, a
command prints the counts of its process on one line of standard error
when its handler returns:

```text
oak stats: files=6 tokens=9307 nodes=4784 library-packages=1 export-parses=0 type-checks=2 generalization-walks=115 capture-bindings=2485 literal-only-visits=595 inline-call-site-scans=73 inline-candidate-checks=27 inline-caller-scopes=5 c-functions=22 c-bytes=65038 return-copies=0 condition-derivations=12 call-checks=143 scope-steps=0 alloc-bytes=14747720 mallocs=83095
```

Each field is `name=value`, the value a decimal count; fields are
separated by single spaces and a later compiler may add fields at the end
of either group. A command that runs another `oak` (the solver `oak prove`
builds) prints its own line and the child prints its own.

| Counter | What is counted |
|---|---|
| `files` | Source texts parsed: the files of the program, each library package it loads, the core prelude, and text the compiler generates and parses. |
| `tokens` | Tokens the parser read from them. Comments and white space are not tokens. |
| `nodes` | Syntax nodes the parser built: the statements of each program and block, and the expressions. |
| `library-packages` | Standard library packages loaded because the program imports them, directly or through another package. |
| `export-parses` | Library packages parsed to say which of them exports a name the program does not declare (the advice to add an import, `83-modules.md` §9). |
| `type-checks` | Programs type checked. A build that inlines calls checks the source as written and then the program it inlined into, so the count is more than one. |
| `generalization-walks` | Types walked for their free variables when a binding is generalized (`25-type-inference.md` §13). |
| `capture-bindings` | Names entered into a set of bound names by capture analysis. |
| `literal-only-visits` | Nodes visited to answer whether an operand is built from literals alone (`25-type-inference.md` §3a), by the checker, the C backend and the static assertions. |
| `inline-call-site-scans`, `inline-candidate-checks`, `inline-caller-scopes` | The inliner's: call sites looked at, callees considered, and scopes of callers built. |
| `c-functions`, `c-bytes` | Functions the C backend emitted with a body, and bytes of C it produced. |
| `return-copies` | Syntax nodes the lowering of early returns copied (`10-syntax.md` §2e): the rest of a block, once before it is moved into the arm that goes on and once more for each further arm that goes on, and the deferred statements each return runs. |
| `condition-derivations` | Conditions whose facts were derived (`50-borrowing.md`, "Extent facts and proof-based bounds-check elision"): each comparison, each Bool binding and each conjunction, once for each time it is asked. |
| `call-checks` | Calls type checked. A call that is checked twice is counted twice: a uniform call `x.f()` is checked as written and as the call `f(x)` it is rewritten into (`10-syntax.md` §13). |
| `scope-steps` | Scopes passed on the way to the binding of a name, by the lookups that passed more than 8: a body is as deep in scopes as it has early returns in a row (`10-syntax.md` §15), and a lookup that passed more than 32 leaves what it found for the next one. Counted by the checker, by the call graph and by the effect analysis, each over its own scopes. |
| `alloc-bytes`, `mallocs` | The bytes and the objects the process allocated, as the Go runtime counts them. |

The counters repeat exactly from run to run. The runtime's two do not
(a hash table grows when its seed says so) and are close: on three inputs
from a hello world to the largest package of this repository,
`alloc-bytes` repeated within 0.3 percent and `mallocs` within 0.05
percent. Counting is always on and is an addition; `OAK_STATS` decides
only whether the line is printed.

These are not the counts of `tools/retirement`
(`docs/notes/retirement-counts.md`), which count what v1 is to retire in
the repository, not what a compile costs.

The counts are how the compiler holds its own cost, where a clock cannot:
a cost that enters with a change shows in them whatever the machine is
doing. `compiler/counters_test.go` holds three things in every run of the
tests.

- **Growth.** Six generated programs (`internal/scaling`) are compiled
  with 500 functions and with 2,000; no count may be more than 4.4 times
  as large for four times the program. Ten more grow one function by
  what stands in a row in the source and nests nothing (guard clauses,
  whichever branch returns; conditionals both of whose paths go on; the
  operands of a line of `&&`; the calls of `x.f().f()`; propagations;
  the arms of a match): each is checked, as
  `oak vet` checks it, at 50, 200 and 650 terms, and what the 600 terms
  after the first 50 cost may be at most 4.5 times what the 150 after
  them do. A pass that reads the row once for each of its terms costs
  eleven times as much.
- **A baseline.** `compiler/testdata/counters/baseline.txt` records, for a
  hello world, a program that imports one library package, and the
  package `prove/solver`, the number of type checks and what each
  thousand tokens of source cost in every count of 1,000 or more. A value
  may not differ from its line by more than the margin the file states.
  A rise is a cost that entered with the change under test; a fall is a
  gain, which is recorded so that a later rise is seen. A change that is
  meant to move a count moves the file with it:
  `OAK_COUNTERS=update go test ./compiler -run TestCounterBaseline`
  writes it again, the file is never edited by hand, and the pull request
  says, line by line, why the number moved. A change that is not meant to
  is repaired, and the line stays. The runtime's two counts are compared
  on the host the file names and on no other.
- **Budgets.** On the same inputs, no library package is loaded that the
  program does not import, each is loaded once, and none is parsed for
  advice when the program is accepted. A command that compiles nothing
  counts nothing (`oak env` prints every counter as zero).

## 4. Not provided, and why

- `oak get` — Oak has no registry and the compiler never fetches. Adding a
  dependency is `oak mod edit --require path@version` (or a pinned `require`
  line with a location and digest) followed by `oak mod download`.
- A pretty-printing `oak fmt` — the whitespace canonicalizer above is what a
  layout-sensitive syntax admits safely; reflowing tokens needs a
  comment-preserving printer for both surfaces, recorded as direction.
- `oak generate`, `oak work`, `oak fix` — no counterpart yet.

## 5. The language server

`oak lsp [--stdio]` speaks the Language Server Protocol — JSON-RPC 2.0 in
Content-Length frames, bounded at 16 MiB per message — over stdin and
stdout only; it never opens a socket. `--stdio` and `--clientProcessId`
are accepted for language-client compatibility. A malformed frame ends the
session with an error rather than being partially processed, and only
`file:` URIs are accepted.

The server answers from the same compiler every other tool uses. Open
documents are compiled through an **overlay** (`Compilation.WithOverlay`):
the editor's unsaved text stands in for the file on disk of the same
absolute path, and nothing is ever written. On open, change, and save the
document's package is compiled and the semantic model's diagnostics —
errors and the recorded assumptions alike, with their codes — are published
for every open document of that package; closing a document clears them.

A diagnostic is published in the document that is its file, whichever
phase found it, the module loader's included (`15-diagnostics.md` §10). One
that names neither a file nor a package is about the build as a whole and
is published once, in the first open document of the package. A defect of
a manifest is at a line of `oak.mod`: with the manifest open it is
published there, and otherwise in the first open document, with
`oak.mod:line:column:` at the head of its message, so a package that does
not build is never shown as clean. A cause inside the standard library
(`<stdlib>/...`) is in no document of the editor and is not published.

Every field of a diagnostic that the protocol has a place for is published:

| Field of the diagnostic | Published as |
|---|---|
| Range of the primary cause | `range`, in UTF-16 units |
| Severity | `severity`: 1 error, 2 warning, 3 information, 4 hint |
| Code | `code`; `source` is `oak` |
| Link that explains the code | `codeDescription.href` |
| Title | The first line of `message` |
| What the primary label says, when the title does not say it | The next line of `message` |
| Notes and help | A line of `message` each, `note: ...` and `help: ...` |
| Secondary labels | `relatedInformation`, each with the document and its own range |
| Related locations | `relatedInformation`, each with its own document |
| Tags | `tags` |

| Request | Answer |
|---|---|
| `textDocument/hover` | The checked type of a top-level name (`twice: fn(i32)->i32`), or the declaration of a parameter or local of the enclosing function. |
| `textDocument/definition` | The declaration: a local or parameter of the enclosing function, a top-level declaration of the document, or one of another file of the same package. Cross-package definitions are direction. |
| `textDocument/completion` | Triggered by `.` or typing. After `alias.`, the imported package's exported members with their checked types (never a private one). After `name.`, the fields of the record type the parameter, local or binding has (none for another package's `pub(opaque)` type) and the methods the document declares on it. After a `.` with no name before it, the variants of the sum types in scope (`.Line(3)`). Elsewhere, the enclosing function's parameters and the locals above the cursor, the package's declarations, the import aliases, the names the checked program binds (the standard library prelude among them), the builtin types and the keywords. Items are filtered by the identifier before the cursor and sorted by label. A document being typed rarely compiles at the cursor, so types and imported members come from the package's last version that compiled; a local the parser could not recover is still offered, found from its tokens. |
| `textDocument/documentSymbol` | The document's top-level declarations with LSP kinds (function, method, variable, struct, enum, interface, module, property for tag schemas). |
| `textDocument/semanticTokens/full` | Every scanner token classified — keyword, function, variable, type, string, number, comment, operator, namespace (import aliases and nested modules), property (after `.`) — as LSP relative deltas. |

**Editors.** `editors/vscode` is a Visual Studio Code extension: a TextMate
grammar for `.oak` and `oak.mod` (highlighting without the server) and a
client that starts `oak lsp` with a fixed argument list (`oak.serverPath`
names the executable). Any LSP client can start `oak lsp` the same way.
