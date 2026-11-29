# Compiler diagnostics: summary (reviewer `diagnostics`)

Diagnostics are not ready for 1.0. The diagnostic model is sound, and borrow, match and module-visibility messages are good. But of 105 rejected single-mistake programs, 38 never reach that model: 31 print a bare `parse failed:` line, 6 print raw C compiler or linker output, and 1 panics. Mean quality over 113 scored cases is 5.1 out of 10. Every finding below reproduces at head (`40d236d3`).

**Most important findings**

1. **high, CONFIRMED.** Syntax errors lose their position, code and structure on the way to the user (`compiler/compilation.go:417-419`, `compiler/modules.go:829-832`). The `OAK-P1xxx` codes from #824 never reach a command.
2. **high, CONFIRMED.** `oak build` panics on a valid program (`compiler/inline.go:194`). There is no `recover`, `OAK-I0000` is never emitted, and the crash exits with status 2 (documented as "usage error").
3. **high, CONFIRMED.** `oak build` runs the inliner before the type checker. A wrong argument reads `variable __inl1_arg1: expected type i32, got Bool`; `oak vet` prints the correct message for the same file.
4. **high, CONFIRMED.** A missing `main`, a duplicate top-level function and `main: (): int` produce raw linker or C errors. PR #826 (merged after head) does not cover them.
5. **high, CONFIRMED.** In a multi-file package the language server publishes nothing for syntax errors or module-phase errors, and it never sends related locations, notes or help.
6. **high (freeze), CONFIRMED.** `OAK-F0110`, `OAK-M0301` and `OAK-T0601` each have two meanings, in code and in the spec. There is no registry and no uniqueness test, and codes are already in `oak.mod` through `admit`.
7. **medium, CONFIRMED.** 427 of 722 emission sites (59%) use a fallback code. 17 of 98 structured errors print no position. 36 of 105 rejections report two or more errors for one mistake.
8. **medium, CONFIRMED.** No targeted help for `if`, `else`, `let`, `for` and similar habits. `for i in 0..4` prints `parse failed: ..`; a bad indent prints "unknown REPL command".

**Top freeze risks**

- **Code numbering.** Renumber the three collisions once, now.
- **Output contract.** With no JSON output, the text format freezes by use.
- **Strict profile.** It rejects every warning, so each warning added in 1.x breaks strict builds.
- **Unused import.** An error in directory builds, accepted in single-file builds, and it hides all type errors.
- **Unreserved words.** `if`, `else`, `let`, `for`, `match` are ordinary identifiers today (one use in the repository).
- **REPL directives.** `:help` compiles inside a source file.
- **Effect names.** A misspelled effect in `forbids` is accepted and checks nothing.

**Top P0 work items**

- DG-01: carry parser diagnostics through the pipeline (S).
- DG-02: internal-error path and the `inline.go:194` fix (S).
- DG-03: type-check before inlining (M).
- DG-04: entry-point and duplicate-definition checks (M).
- DG-05: one code registry with a uniqueness test (M).
- DG-06: total, optional positions and one path form (M).
- DG-08: `--diagnostics json` (M).
- DG-09: language server publishes every diagnostic (S).
- DG-10: lint levels, including unused import (M).
- DG-11, DG-12, DG-13: remove REPL directives from files, reserve foreign keywords, reject undeclared effect names (S each).

---

# Full report: compiler diagnostics

Snapshot `specification` @ `6152059b`; every reproduction was re-run with `$OAK_HEAD` (`40d236d3`). PR #826 merged as `df791979` after `$OAK_HEAD` was built; I read its diff but could not run it. All `path:line` references are relative to `$REPO`.

Probe programs, raw outputs and scripts are in `probes/diagnostics` (`probes/`, `probes2/`, `mods/`, `uni/`, `out/snap/`, `out/head/`, `run.sh`, `scores.py`, `lspdrive.py`).

**Headline numbers**

- 124 distinct `OAK-…` code strings in non-test Go: 115 specific codes in 12 families and 9 fallback codes. No registry. Three codes have two meanings.
- 427 of 722 emission sites in `typechecker`, `parser` and `borrowchecker` (59%) emit a fallback code.
- Of 129 single-mistake programs, 105 were rejected: 67 as structured diagnostics, 31 as `parse failed: …` with no position or code, 6 as raw C or linker output, 1 as a Go panic.
- Mean quality over 113 scored cases is 5.1 out of 10. 87 offer no fix; 55 have no usable position.
- At head, 5 of 129 single-file probes and 1 of 35 follow-up targets print something different; none of those differences touches a finding.

## 1. Scope covered

**Read in full:** `diagnostic/diagnostic.go`; `docs/spec/15-diagnostics.md`; `typechecker/diagnostics.go`; `parser/diagnostics.go`; `compiler/diagnostic_error.go`; `compiler/diagnostic_contract_test.go`, `diagnostic_inventory_current_test.go`, `diagnostic_corpus_test.go`, `type_codes_test.go`; `parser/codes_test.go`; `playground/diagnostics.go`; `compiler/testdata/diagnostics/README.md`.

**Read in part:** `compiler/compilation.go` (`Parse`, `check`, `gate`, `phaseError`); `compiler/modules.go` (`report`, `reportAt`, `parseFile`); `compiler/inline.go:180-200`; `compiler/effects.go`; `parser/parser.go` (statement dispatch, error helpers, `illegalTokenMessage`); `typechecker/typechecker.go` (`addError`, assignment narrowing); `borrowchecker/diagnostics.go`; `lsp/server/server.go:340-470`; `docs/spec/10-syntax.md` §1-§9; `83-modules.md` §3 and §8; `60-effects-allocation.md` §2; the diagnostics rows of `STATUS.md` and `STABILITY.md`; commit `fae9db89` (#824); PR #826's description and its `compilation.go` diff.

**Ran, at snapshot and head:** 129 single-file probes, 13 module projects, 19 Unicode probes and about 25 follow-ups; the language server over stdio on 3 projects; 8 repeated builds of 2 multi-package projects; a 400-error file; `oak vet`, `--profile strict`, `oak prove`.

**Did not get to:** `oak test` and REPL rendering; probes for the F (foreign interface), K (kernels) and R (layout) families and most of E (effects), whose codes I only counted; `--lines` mapping of C diagnostics; Wasm-target diagnostics; Windows paths. I ran no Go tests.

## 2. What is solid

- **The model.** `diagnostic.Diagnostic` carries a code, a category, exactly one primary label, secondary labels, notes and help; `Validate()` checks the shape (`diagnostic/diagnostic.go:118-297`).
- **Borrow diagnostics.** Five borrow probes scored 7 to 9. `OAK-B0102`, `B0103` and `B0106` name the owner, the conflicting borrow and a way out.
- **Match exhaustiveness.** `OAK-T0201` gives the uncovered case and a fix (10 of 10).
- **Module visibility.** Missing `pub` (`OAK-M0106`) and a package alias used as a value (`OAK-M0107`) scored 10; an import cycle (`OAK-M0104`, which names the cycle) scored 8.
- **Deterministic ordering.** Two multi-package projects with 27 and 7 errors gave byte-identical output over 8 runs each. The order is package (dependency order), file, position.
- **No mangled names.** Across about 170 runs no `pkg__name` symbol reached the output. The one internal name that leaked comes from the inliner (finding 3).
- **Positions are exact where they exist.** Columns were correct on lines with Latin-1, CJK, astral characters, a zero-width-joiner sequence and combining marks (appendix D). CRLF files report correct lines.
- **Targeted messages are good where they were written:** `~x`, a bitwise `|` in a bare `?` arm, invalid string escapes, a missing or extra closing brace.
- **Exit status** is 1 for every compile failure I produced, except the panic.

## 3. Findings

### 1. Syntax errors reach the user with no position, no stable code and no structure

**Severity:** high. **Status:** CONFIRMED; reproduces at head.

The parser records each error with a code (`OAK-P1001`…`P1006`) and a range, and `parser/codes_test.go` asserts both. The pipeline discards both:

- **Single file.** `compiler/compilation.go:417-419` takes `p.Errors()` (message strings) and returns `phaseError("parse", errors)`, which is `fmt.Errorf("%s failed: %s", phase, strings.Join(errors, "; "))` (`compilation.go:1195`).
- **Package build.** `compiler/modules.go:829-832` reports each string as `l.report("OAK-P0000", nil, "%s: %s", path, message)`: the fallback code, a nil node, and the path inside the title.

```oak
add: (a: i32, b: i32): i32 = a + b

main: (): i32 = {
  n: i32 = add(1, 2
  n - 3
}
```

```text
$ oak build -o out/x probes/l06_unclosed_paren.oak
parse failed: expected next token to be ')', received IDENTITY

$ oak build -o out/x mods/syntax          # the same mistake in a package file
modules failed:
error[OAK-P0000]: /…/mods/syntax/geometry/shape.oak: expected next token to be ')', received IDENTITY
```

31 of the 105 rejected probes took this path. Several errors are joined on one line with `; `. Production gate G8 asks for stable parser codes and #824 added them, but no command shows them.

**Why it matters for 1.0:** a syntax error without a line number is the first thing a new user meets, and editors cannot place it (finding 5).

### 2. `oak build` panics on valid programs, and there is no internal-error path

**Severity:** high. **Status:** CONFIRMED; reproduces at head.

```oak
total: i32 = 0

bump: (n: i32): () = {
  total = total + n
}

caller: (n: i32): () = bump(n)

main: (): i32 = {
  caller(3)
  total - 3
}
```

```text
$ oak vet probes2/ice_valid_unit2.oak
probes2/ice_valid_unit2.oak: no recorded assumptions
$ oak build -o out/x probes2/ice_valid_unit2.oak
panic: interface conversion: ast.Statement is *ast.AssignmentStatement, not *ast.ExpressionStatement

goroutine 1 [running]:
github.com/SCKelemen/oak/compiler.inlineHelpers(0x…, {0x0, 0x0, 0x0})
	…/compiler/inline.go:194 +0xb34
… about 30 more lines …            (exit status 2)
```

The cause is an unchecked type assertion at `compiler/inline.go:194`. It fires for an expression-bodied function that calls a helper whose block body ends in a declaration or an assignment. A newcomer who forgets a function's result gets the same crash (`probes/c06_missing_result.oak`).

The wider problem is the format:

- No non-experimental package calls `recover()`.
- `diagnostic.CategoryInternal` and `OAK-I0000` are never used by an emitter.
- The three internal conditions that are reported go out as `[type error]` under `OAK-T0000` (`typechecker/memory.go:195`, `:197`; `typechecker/typechecker.go:1842`). `15-diagnostics.md` §13 forbids disguising an internal failure as a type error.
- The crash exits with status 2, which `oak help exit-codes` defines as a usage error.

**Why it matters for 1.0:** a crash on ordinary code, shown as a Go stack trace with build-machine paths, with an exit status scripts will read as "bad flags".

### 3. `oak build` type-checks an inlined tree, so it reports different diagnostics than `oak vet` and the language server

**Severity:** high. **Status:** CONFIRMED; reproduces at head.

`compiler/compilation.go:527` runs the source-level inliner before the type checker when a command emits code. Errors in an inlined call are then reported against names the inliner invented.

```oak
add: (a: i32, b: i32): i32 = a + b

main: (): i32 = add(1, true)
```

```text
$ oak vet probes/c03_wrong_arg_type.oak
error[OAK-T1101]: 3:24: [type error] argument 2: expected i32, got Bool
$ oak build -o out/x probes/c03_wrong_arg_type.oak
error[OAK-T1101]: 3:20: [type error] variable __inl1_arg1: expected type i32, got Bool
```

It also invents errors. For `is_even: (n: i32): i32 = n == 0` and `main: (): i32 = is_even(2)`, `oak vet` reports the one real error; `oak build` adds `function main: expected return type i32, got Bool`, although `main` is correct as written (`probes/c08_wrong_return_type.oak`).

`compiler/type_codes_test.go` uses `Check()`, which does not inline, so the tests assert wording that users of `oak build` never see. In four targeted probes the accept-or-reject verdict agreed between the two commands; only wording, span and count differed. Finding 2 has the same root cause: the inliner runs on programs nobody has checked.

**Why it matters for 1.0:** the most common type error names a compiler-internal variable in the most common command.

### 4. Missing front-end checks surface as raw C compiler and linker output

**Severity:** high. **Status:** CONFIRMED; reproduces at head. PR #826 fixes three other causes (an unplaceable record, an ELF section spelling on darwin, an export that spells an internal name) and its diff does not touch these.

| Mistake | Output |
|---|---|
| No `main` (also an empty file, `Main`, or `main: (argc: i32): i32`) | `Undefined symbols for architecture arm64: "_main", referenced from: <initial-undefines>` … `oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1` |
| Two definitions of one top-level function (`probes2/dup_fn.oak`) | `…/oak-build-2541488077/program.c:494:16: error: redefinition of 'oak_helper'` |
| `main: (): int = 0` | `program.c:476:1: error: unknown type name 'oak_int'` |
| `n == 4` as a statement, where `=` was meant | the build succeeds and prints `program.c:485:5: warning: expression result unused [-Wunused-value]` |

The type checker rejects a redeclared local (`OAK-T1003`) but not a redeclared top-level function. In my runs the C warning was printed by the build that compiled the C and not by a later build served from the build cache.

**Why it matters for 1.0:** a first program without `main` produces a linker error that never mentions Oak.

### 5. The language server hides whole classes of errors

**Severity:** high. **Status:** CONFIRMED; reproduces at head.

Module-phase diagnostics and syntax errors carry no `File`; `reportAt` pastes the path into the title (`compiler/modules.go:494-500`). `lspDiagnostics` drops a diagnostic without a file unless the directory holds a single `.oak` file (`lsp/server/server.go:405`).

Project `lsp2/`: `main.oak` has an unused import, and `helper.oak` ends in `n +`.

```text
$ oak build -o out/x lsp2
modules failed:
error[OAK-P0000]: /…/lsp2/helper.oak: expected an expression, found end of input
$ python3 lspdrive.py $OAK lsp2/main.oak lsp2/helper.oak
PUBLISH main.oak          (no diagnostics)
PUBLISH helper.oak        (no diagnostics)
```

In a one-file directory the syntax error is published at line 0, character 0, with the absolute path in the message. For diagnostics it does publish, the server sends the title plus the text of the first label only:

- no `relatedInformation`, so `writable span "w" keeps exclusive access here` has no "here";
- no notes and no help;
- no `codeDescription`.

A failure without diagnostics is sent with the code `OAK-LSP` (`server.go:385`), which is outside the code grammar.

**Why it matters for 1.0:** in any multi-file package the editor shows a clean file while the build fails on a syntax error, an unused import, a missing `pub` or an import cycle.

### 6. Code identity is not unique, and there is no registry

**Severity:** high (freeze). **Status:** CONFIRMED by reading; unchanged at head.

Three codes are assigned to two conditions each, in the code and in the spec:

| Code | Meaning 1 | Meaning 2 |
|---|---|---|
| `OAK-F0110` | `CodeCStringArgument`, `typechecker/ffi.go:60`; `92-ffi.md:313` | `CodeExternCustody`, `typechecker/ffi.go:24`; `92-ffi.md:893` |
| `OAK-M0301` | `CodeGenericPackageArity`, `compiler/modules.go:103`; `83-modules.md` §8 | `CodeProtocolShape`, `compiler/protocols.go:33`; `112-protocols.md:162`, `15-diagnostics.md` §2 |
| `OAK-T0601` | `CodeAssertOperands`, `typechecker/diagnostics.go:27`; `85-discipline.md:209` | `CodeEqualityUndefined`, `typechecker/equality.go:23`; `30-adts-patterns.md:271` |

Method: collect every `Name = "OAK-…"` constant in non-test Go (127 definitions, 122 distinct codes) and group by value.

Other identity defects:

- **Scattered definitions.** Constants sit in about 30 files across 6 packages (typechecker 62, compiler 33, borrowchecker 14, diagnostic 9, parser 6, discipline 3). Descriptions live in comments and in 21 spec chapters. `CodeDescription.Href` is never set.
- **No uniqueness test.** `TestStableLanguageDiagnosticsHaveCompilerWitnesses` skips a code it has already seen (`compiler/diagnostic_contract_test.go:86-92`), and the inventory test keys a map by code.
- **Undeclared families.** `K` (kernels, 4 codes) and `V` (verification, 1 code) are emitted but missing from the prefix table in `15-diagnostics.md` §2.
- **A code that exists only as text.** `OAK-S0401` appears inside a message string (`typechecker/scalable.go:25`); the diagnostic's code is `OAK-T0000`. The spec defines `S` as source and encoding.
- **Wrong family.** A source file that is not valid UTF-8 is reported under `OAK-M0112`, the manifest code (`compiler/modules.go:821`). `OAK-M0304` and `OAK-M0401` are module-family codes for lowering conditions, as the spec itself notes.
- **Spec drift.** `OAK-T0102` and `OAK-T0103` are emitted and appear in no spec chapter.

**Why it matters for 1.0:** codes are already in a file format the promise covers. `oak.mod` accepts `admit` for `OAK-B0110`, `B0122`, `D0102` and `D0103` (`modules/manifest.go:82-85`). A code with two meanings cannot be admitted, documented or explained unambiguously, and renumbering after the freeze breaks manifests.

### 7. Positions are missing or invented in structured diagnostics

**Severity:** medium. **Status:** CONFIRMED; reproduces at head.

17 of the 98 structured error lines in the study printed no position. There are three causes.

1. **Line 1, column 1 means "unknown".** `PlainText` prints a position only when `Range.Start` is not (0, 0) (`diagnostic/diagnostic.go:306-316`). A real error at 1:1 loses its position, and an unknown position with a known file prints as `file:1:1`.
   ```text
   # probes/n01_misspelled_var.oak: `main` is declared at 1:1
   error[OAK-T1101]: [type error] function main: expected return type i32, got ()
   # probes2/effect_forbidden2.oak: `step` is on line 7, the offending call on line 8
   error[OAK-E0101]: effect_forbidden2.oak:1:1: step forbids Host.Write, which host.host_write_all performs: step -> log -> host.host_write_all
   ```
2. **`NodeToRange` handles 26 of the 48 AST node types** (`diagnostic/diagnostic.go:420-477`). The other 22 get the zero range, among them `BreakStatement`, `ReturnStatement`, `DeferStatement`, `ImportStatement`, `FloatLiteral`, `FieldAccessorExpression`, `IndexAssignmentStatement`, `LiteralPattern`, `WildcardPattern`, `UnsafeBlock` and `TypeParameter`. `15-diagnostics.md` §2 says every node a lowering can report on has a range there. Example: `error[OAK-T0000]: [type error] break outside a while loop`.
3. **Nil nodes.** 18 `bc.addError(msg)` sites pass no node (`borrowchecker/borrowchecker.go:136`), 15 typechecker sites pass `nil`, and 29 sites in `compiler/modules.go` do. An unused import, an import after a declaration, an unresolvable import and an import cycle all print without a line.

Paths come in three forms:

- none, for a single file without imports;
- the base name only (`e01_forbidden_effect.oak:3:1` for `oak build probes/e01_….oak`), which does not resolve from the working directory;
- absolute, for package builds.

Module diagnostics print `line:col: path: message`; everything else prints `path:line:col: message`. Standard-library locations print as `stdlib.oak:830:5` or `<stdlib>/host.oak:45:3`.

### 8. Fallback codes cover most specialized errors, including common ones

**Severity:** medium. **Status:** CONFIRMED by measurement (appendix A); unchanged at head.

Common conditions that still emit `OAK-T0000` (nine probes in the study):

- mixed signedness, `cannot mix signed and unsigned types` (`typechecker/typechecker.go:2206`);
- a match arm of the wrong type (`:4031`);
- a non-`Bool` condition of `?` (`:4133`), for which the spec assigns `OAK-T1102`;
- `break` outside a loop (`:1721`);
- narrowing in an assignment, and a failed widening conversion (`:3296`).

29 constructor calls in `compiler/native_bodies.go` and `compiler/asm_units.go` use the sources `native` and `asm`, which map to no category and so emit `OAK-0000`. A forgotten `=` before a function body is reported that way: `asm failed: error[OAK-0000]: function add is declared without a definition and no asm unit provides its body`.

The `compiler` package also returns 300 plain `fmt.Errorf` values with no code and no position. About 50 are user-facing codec messages (`compiler/codecs.go:72-219`).

### 9. One mistake often produces several errors

**Severity:** medium. **Status:** CONFIRMED; reproduces at head. `STATUS.md` lists "broader cascade suppression" as pending; this quantifies it.

36 of 105 rejected probes report two or more errors. The patterns:

- **Return-type echo.** An error in a function's tail expression is followed by `function X: expected return type T, got ()` (`typechecker/typechecker.go:5216`). It follows another error in 14 probes.
- **Exact duplicates.** `n ? 1 | 0` with `n: i32` prints `pattern literal type Bool does not match expected type i32` twice at one position.
- **A type name read as a value.** `u32(big)` with `big: i64` reports the conversion error and then `undefined variable: u32`.
- **Joined parse errors.** `match s { … }` yields six.
- **New at head.** Returning a view of a local now adds a second `OAK-B0109` at the caller: `cannot establish the backing owner of this view or span`.

### 10. No targeted help for habits from other languages

**Severity:** medium. **Status:** CONFIRMED; reproduces at head. Details in appendix C.

`fn`, `return`, `!x`, `&&`, `||` and `;` are accepted. `if`, `else`, `let`, `var`, `const`, `for`, `match`, `switch`, `continue`, `null`, `not`, `and`, `or`, `x++`, `x += 1`, `c ? a : b` and `Type::Case` get no targeted message.

None of those words is reserved: `if: i32 = 1` compiles (`probes2/kw_ident.oak`). The repository's own `.oak` files use one of them as a name once (`match: Bool = …` in `lib/rpc/native/testdata/client.oak:45`).

The parser also accepts two expressions on one line as two statements. So `let n = 3` parses, and the type checker reports four errors: `undefined variable: let`, `n`, `n` again, and the return-type echo. `if n > 2 { … }` reports only `undefined variable: if`.

### 11. An illegal character is reported as the character itself

**Severity:** medium. **Status:** CONFIRMED; reproduces at head.

`illegalTokenMessage` returns the token's text for anything but `~` (`parser/parser.go:731-739`). Its comment says such tokens name their position.

| Input | Entire output |
|---|---|
| `for i in 0..4 {` | `parse failed: ..` |
| `# entry point` | `parse failed: #` |
| `text_literal('hi')` | `parse failed: '; '` |
| a no-break space used for indentation | `parse failed:` followed by two invisible characters |
| a UTF-8 byte-order mark at the start of the file | `parse failed:` followed by the invisible mark |
| curly quotes pasted from a document | `parse failed: “; ”` |

Neither the syntax chapter nor the strings chapter mentions a byte-order mark, so rejecting one is unspecified behavior.

### 12. REPL directives are part of the grammar of source files

**Severity:** medium (freeze). **Status:** CONFIRMED; reproduces at head.

`parseStatement` treats `:` followed by an identifier as a REPL command in every mode (`parser/parser.go:255-265`). This file builds and runs (`probes2/repl_in_file.oak`):

```oak
:help
:strict
main: (): i32 = {
  :typeof 3
  0
}
:exit
```

It is also why layout mistakes mention the REPL. An over-indented line (`probes/l01_bad_indent.oak`) and `Shape::Empty` both report `unknown REPL command: … (valid: exit, quit, help, clear, reset, typeof, ptrsize, intsize, obligations, strict, lean)`.

### 13. Whether a program is valid depends on how the build is invoked, and a lint hides real errors

**Severity:** medium (freeze). **Status:** CONFIRMED; reproduces at head.

```oak
import("host")
import("strings")

main: (): i32 = {
  host.host_write_all(host.host_stdout(), text_literal("hi\n"))
  0
}
```

```text
$ oak build -o out/x u01dir/main.oak
Built u01dir/main.oak -> out/x
$ oak build -o out/x u01dir
modules failed:
error[OAK-M0107]: /…/u01dir/main.oak: import "strings" is unused
```

The unused-import check runs in the modules phase, before type checking, and phases gate each other. With two type errors added to that file (`gate/main.oak`), the directory build reports only the unused import. Commenting out the one line that uses an import therefore replaces every other error with this one.

### 14. Warnings exist, but the default build never shows them and there is no lint-level mechanism

**Severity:** medium. **Status:** CONFIRMED; reproduces at head.

- `oak build` in the default profile prints no warnings. `oak vet` lists them; for a 34-line program, three of its four warnings were inside the standard library, which the user cannot change.
- Under `--profile strict` a warning rejects the build and is still printed as `warning[OAK-D0103]` beneath `discipline failed:`.
- The only control is `admit <code>` in `oak.mod`, limited to four codes.
- There is no diagnostic for an unused variable, parameter, function or call result (`OAK-D0104` is specified as planned), and none for a constant division by zero.

### 15. A misspelled effect in `forbids` is accepted and checks nothing

**Severity:** medium (freeze). **Status:** CONFIRMED; reproduces at head. The behavior is unspecified: `60-effects-allocation.md` §2 defines an effect as any `Namespace.Name` and declares no closed set. The effects reviewer owns the rule.

`step: (n: u32): u32 forbids { Host.Wirte } = { log(); n + 1 }`, where `log` writes to standard output, builds cleanly (`probes2/effect_typo.oak`). Spelled `Host.Write`, the same program is rejected with `OAK-E0101`.

### 16. An unknown type name produces misleading type errors

**Severity:** medium. **Status:** CONFIRMED; reproduces at head. This is the visible side of known decision (b); I add only what the user sees.

| Source | Output |
|---|---|
| `count: int32 = 3` | `variable count: expected type int32, got int` |
| `ready: bool = true` | `variable ready: expected type bool, got Bool`, then `pattern literal type Bool does not match expected type bool` twice |
| `double: (n: Integer): Integer = n + n` | `operator + requires numeric types or strings, got Integer and Integer` |

`OAK-T1002` ("a type position names no type") is specified, but it fires only when a variant is resolved against the unknown name.

### 17. `oak prove` results are not diagnostics

**Severity:** medium. **Status:** CONFIRMED at the snapshot; not re-run at head.

```text
$ oak prove prove1
decided   add_commutes: all 65536 cases; enumerated in Oak; the Go interpreter agrees
refuted   sub_commutes: counterexample x = 0, y = 1 (enumerated in Oak); the Go interpreter agrees
oak prove: 1 decided, 1 refuted
```

A refutation has no file, no line, no code and no structured counterexample. An editor cannot mark the theorem, and a continuous-integration job has to parse prose. The `V` family has one code (`OAK-V0001`, theorem shape). `oak prove` also exits 2 when the package does not compile, where `oak build` exits 1.

**Why it matters for 1.0:** the maintainer's direction makes proof outcomes a primary product of the toolchain. A native replacement for Lean and the model checkers needs refuted, open and trusted outcomes to carry the same identity, position and machine-readable form as type errors.

### 18. The text renderer is minimal

**Severity:** medium. **Status:** CONFIRMED. `STATUS.md` lists code frames as pending.

- No source excerpt and no caret.
- Secondary labels print their text without their location.
- Every type error repeats its category: `error[OAK-T1101]: 3:20: [type error] …` (`typechecker/typechecker.go:847`, `typechecker/diagnostics.go:72`).
- No count of errors, no limit (a 400-error file prints 401 lines) and no color.
- Three projections (`PlainText`, the language server, the playground's JSON) each drop different fields. Only the playground caps the count, at 64.

### 19. Message text defects

**Severity:** low. **Status:** CONFIRMED; reproduce at head.

- **Garbled help.** `help: call a pub function of package example.com/hello/geometry that read a field ofs the value for you` (`typechecker/modules.go:238` appends `s` to a multi-word action).
- **Unfilled-looking template.** `… reinterpret at one width with {target}_bits_{source} and narrow or widen within one signedness` (`typechecker/typechecker.go:3296`). Both types are known, so the exact expression could be printed.
- **Stale note.** `note: only the bootstrap standard library imports std and testing exist today` (`compiler/modules.go:1087`); `host`, `strings`, `json` and others import.
- **Self-contradiction.** `expected next token to be '{', received {` and `expected next token to be 'IDENTITY', received IDENTITY` (`parser/parser.go:1317`). `IDENTITY`, `STRING` and `INT` are token-kind names.
- **Wrong code.** `"hello " + name` is rejected as `OAK-B0109: string binding requires a literal or a tracked string borrow`. The code means "a borrow escapes"; the cause is that runtime strings have no `+`.
- **Inconsistent help.** A narrowing assignment suggests `u8_trunc_u32(...)`; the same narrowing in a declaration suggests nothing (`typechecker/typechecker.go:4969-4985`).
- **Spec wording.** `15-diagnostics.md` §2 describes `OAK-T1102` as a condition of `if`, which Oak does not have.

### 20. The column unit of command-line output is unspecified

**Severity:** low (freeze decision). **Status:** CONFIRMED (appendix D).

`15-diagnostics.md` §10 specifies UTF-16 for editor coordinates and says nothing about the number printed in `line:column`. The command line prints 1-based UTF-16 code units, and a tab counts as one. After two astral characters the column is 35, where code points give 33 and bytes give 39. `scanner/location_test.go` and `lsp/position_test.go` cover the scanner and the server; no test covers command-line output on such a line.

## 4. Freeze risks

| Surface | Why it is hard to change later | Decision needed | Recommendation |
|---|---|---|---|
| Code namespace | Codes are in `oak.mod`, tests and the spec; three collide today. | Renumber once, now. | Keep each colliding number for one meaning and give the other a new number. Add `K` and `V` to the family table. Never reuse a number. |
| What is promised about a diagnostic | Tools will parse whatever ships. | Which of code, wording, position, severity, order and format are stable. | Stable: the code and its meaning, the primary position, the JSON schema. Not stable: wording, text layout, the number of labels. |
| Text as the only machine interface | Without JSON, scripts parse `error[CODE]: path:line:col: …`, which freezes it in practice. | Ship JSON before 1.0 or accept a frozen text format. | Ship `--diagnostics json` on `build`, `vet`, `run`, `test` and `prove`. |
| Strict profile rejects every warning | Any warning added in 1.x breaks strict builds. | How new warnings enter. | Strict rejects a versioned set of codes tied to the `oak` line of `oak.mod`. |
| Unused import as an error | Relaxing an error is compatible; the file-versus-directory disagreement is not a stable state. | One rule for both modes. | A warning by default, rejected under strict, checked after types, identical in both modes. |
| Foreign keywords are ordinary identifiers | Reserving `if`, `else`, `let`, `for`, `match` after 1.0 breaks programs that use them. | Reserve them or not. | Reserve the set now; the repository needs one rename. |
| REPL directives in source files | Removing them later rejects files that contain them. | Whether `:name` is file syntax. | Parse directives only in REPL mode. |
| Open effect names | Rejecting unknown names later breaks programs that use arbitrary ones. | Closed set or declared effects. | Reject a `forbids` or `effects` name that nothing in the build declares. |
| Column unit and path form | Editors, problem matchers and golden logs depend on both. | The unit of `column`; relative or absolute paths. | Keep 1-based UTF-16 in text and state it in §10; carry byte offsets in JSON. Print paths relative to the working directory. |
| Exit status of an internal error | Scripts branch on it. | A status distinct from 1 and 2. | Add and document one. |
| `diagnostic` package shape | (0, 0) doubles as "unknown"; coordinates are `lsp.Range` only, with no byte span, against §10. | Whether the Go API is public at 1.0. | Make the range optional and add byte spans before any public promise. |

**Current state of the policy questions**

| Property | Today |
|---|---|
| Code stability | `STABILITY.md:15` allows "a diagnostic code" to move while a feature is stabilizing. |
| Message text | `15-diagnostics.md` §2: wording may improve. Nothing says tools must not parse it. |
| Levels | Error, warning and information are used; hint is defined and unused. |
| Error limit | None on the command line; 64 in the playground. |
| Ordering | Deterministic in every run I made; §11 requires it. Unused imports sort by path text, not position. |
| Internal error | A Go panic and stack trace, exit status 2. |

## 5. Gaps against what a 1.0 user expects

| Gap | Can it be added compatibly after 1.0? |
|---|---|
| Source excerpts with carets | Yes, if the text format is not promised. |
| `oak explain <code>` and an index page of codes | Yes, but the registry it needs must precede the freeze. |
| JSON diagnostics | Technically yes; see freeze risks for why it should not wait. |
| "Did you mean" for names, fields, variants, members and types | Yes. |
| Machine-applicable fixes and editor code actions | Yes. |
| Related locations, notes and help in the language server | Yes. |
| An error limit and a summary line | Yes. |
| Warnings for unused variables, parameters, results and unreachable code | Only under a lint policy; otherwise each one breaks strict builds. |
| Independent errors from later phases (borrow errors beside type errors) | Yes. |
| Proof outcomes as diagnostics with counterexample data | Yes, if the `V` numbers are reserved now. |

## 6. Debt and maintainability

- **String projections on the main path.** `Parser.Errors()` is labelled "for backward compatibility" (`parser/parser.go:107`) and is the only route for syntax errors.
- **Three scraped inventories instead of a registry.** Three tests find codes by regular expression, each over a different set of packages. None covers `parser`; none checks uniqueness.
- **The corpus asserts little.** `compiler/testdata/diagnostics` has 44 cases. The file name encodes only phase and code, and the phase can only be `typecheck`, `borrowcheck` or `discipline`. No case covers parsing, modules or effects, and there are no rendering snapshots through the command line, which §12 requires.
- **Tests bypass the build path.** `TestCoreTypeCodes` calls `Check()`, so the inliner's rewording is untested.
- **`NodeToRange` is a hand-kept switch**, and `NodeOrigin` finds a token by reflection to depth 3 (`diagnostic/diagnostic.go:503-547`).
- **Presentation inside messages.** `[type error] ` is baked into 382 typechecker messages; file paths are baked into module titles.
- **The Lean model is thin.** `spec/lean/Oak/Diagnostics.lean` proves five identities: retitling and adding context keep the code and the primary label. A native replacement is five theorems over a small record; it needs nothing from `oak prove` beyond record parameters, which protocol theorems already use. Neither model says anything about uniqueness of codes or totality of positions, which are the properties that fail today.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| DG-01 | Carry parser diagnostics through `Parse` and the module loader | Finding 1 | For each case in `parser/codes_test.go`, `oak build` on a file and on a package prints `error[OAK-P1xxx]: <path>:<line>:<col>:`; no output contains `parse failed:` or `OAK-P0000` | S | P0 | none |
| DG-02 | Internal-error path | Finding 2 | A panic injected in each phase prints one `error[OAK-I0001]` naming the phase and compiler version, exits with a new documented status, and shows the Go trace only on request; `probes2/ice_valid_unit2.oak` builds | S | P0 | none |
| DG-03 | Type-check before inlining | Findings 2, 3 | A test compiles every corpus case through `Check()` and `EmitC()` and requires identical diagnostics; no output contains `__inl` | M | P0 | none |
| DG-04 | Entry-point and duplicate-definition checks; wrap residual C failures | Finding 4 | A missing `main`, a wrong `main` signature, an empty file and a duplicate top-level name each give a coded Oak error; any remaining C failure is reported through DG-02 with the C output attached | M | P0 | DG-02 |
| DG-05 | One code registry | Finding 6 | One Go table lists code, family, name, default severity, summary and spec anchor; tests fail on a duplicate code, on a code literal outside the table, and on an entry without a corpus case; the three collisions are resolved; the spec's family table lists `K` and `V` | M | P0 | none |
| DG-06 | Total, optional positions and one path form | Finding 7 | A reflection test proves `NodeToRange` handles every `ast` node type; `Diagnostic` distinguishes "no position" from 1:1; module diagnostics set `File`; every corpus case prints `path:line:col` with a path relative to the working directory | M | P0 | DG-01 |
| DG-07 | Write the stability policy | Freeze risks | `15-diagnostics.md` and `STABILITY.md` state what is stable, the column unit, the levels, how warnings enter strict, and the exit statuses | S | P0 | maintainer decisions |
| DG-08 | `--diagnostics json` | Freeze risks | A versioned schema carries code, severity, file, byte span, line and column, labels with spans, notes and help; a golden test covers the corpus | M | P0 | DG-05, DG-06 |
| DG-09 | Language server publishes every diagnostic | Finding 5 | For `lsp2/`, both files receive their diagnostics at the right ranges; secondary labels arrive as `relatedInformation`; notes and help are in the message | S | P0 | DG-01, DG-06 |
| DG-10 | Lint levels | Findings 13, 14 | An unused import is a warning by default, rejected under strict, reported after type checking, and identical for `oak build file.oak` and `oak build dir`; `oak build` prints warnings for the root module only | M | P0 | DG-07 |
| DG-11 | Remove REPL directives from file parsing | Finding 12 | `probes2/repl_in_file.oak` is rejected with a syntax error; no file-mode message mentions the REPL | S | P0 | none |
| DG-12 | Reserve foreign keywords and add targeted messages | Finding 10 | Each "not accepted" row of appendix C produces exactly one error that names the Oak form | S | P0 to reserve, P1 for messages | maintainer decision |
| DG-13 | Reject undeclared effect names | Finding 15 | `probes2/effect_typo.oak` produces a diagnostic at the name | S | P0 | effects owner |
| DG-14 | Cascade suppression | Finding 9 | Every single-mistake program in `probes/` yields exactly one error; identical diagnostics are deduplicated | M | P1 | DG-03 |
| DG-15 | Retire fallback codes on reachable paths | Finding 8 | No corpus or probe case prints `OAK-T0000`, `OAK-B0000` or `OAK-0000` | M | P1 | DG-05 |
| DG-16 | Illegal-character messages and a byte-order-mark rule | Finding 11 | Each row of finding 11's table names the character by code point and position; the spec states whether a leading mark is skipped | S | P1 | DG-01 |
| DG-17 | Unknown type names report `OAK-T1002` | Finding 16 | `int32`, `bool` and `Integer` each produce one `OAK-T1002` at the name | M | P1 | decision (b) |
| DG-18 | Source excerpts in text output | Finding 18 | Golden snapshots for the corpus show the line and a caret under the primary range, correct on the lines of appendix D | M | P1 | DG-06 |
| DG-19 | `oak explain` and a generated index | Gap | `oak explain OAK-T1101` prints the registry entry; a generated page lists every code | S | P1 | DG-05 |
| DG-20 | Proof outcomes as diagnostics | Finding 17 | A refuted or open theorem is a `V`-family diagnostic at the theorem, with the counterexample as structured data, in text, JSON and the language server | M | P1 (reserve numbers under DG-05) | DG-05, DG-08 |
| DG-21 | Suggestions for near-miss names | Gap | Probes n01, n02, n06, n07, n08, h37 and h38 each include the intended name | S | P1 | none |
| DG-22 | Fix the text defects of finding 19 | Finding 19 | Each listed message is corrected and pinned by a test | S | P1 | none |
| DG-23 | Presentation snapshots through the command line | Debt | Corpus naming admits `parse`, `modules` and `effects`; each case has a golden rendering produced by the `oak` binary | M | P1 | DG-01, DG-06 |
| DG-24 | Error limit and summary line | Gap | A default limit with a flag to change it; the last line counts errors and warnings | S | P2 | none |

## 8. Open questions for the maintainer

1. **Is the text layout of a diagnostic part of the 1.0 promise?** Recommended: no. Promise codes, primary positions and a JSON schema.
2. **May codes be renumbered once before the freeze?** Recommended: yes, for the three collisions only, with the freed meanings given new numbers.
3. **Is an unused import an error?** Recommended: a warning that strict rejects, checked after types, the same in file and directory builds.
4. **How do new warnings reach strict-profile users after 1.0?** Recommended: through the `oak` version line in `oak.mod`.
5. **Should `if`, `else`, `let`, `var`, `const`, `for`, `match`, `switch`, `continue` and `null` be reserved?** Recommended: yes, before the freeze.
6. **Which unit is `column` in text output?** Recommended: keep 1-based UTF-16 and document it; put byte offsets in JSON.
7. **What exit status does an internal error use?** Recommended: a new one, listed in `oak help exit-codes`.
8. **Should `oak build` show warnings?** Recommended: yes, for the root module only, never for the standard library.
9. **Is a leading byte-order mark accepted?** Recommended: skip one at the start of a file; reject it elsewhere with a named message.

## Outside my scope

- **Quadratic build time on nested expressions** (lowering or code generation). For `main: (): i32 = ` followed by N unary minus signs and `1`, `oak build --emit-c` takes 0.20 s at 4,000, 0.53 s at 8,000, 1.89 s at 16,000 and 7.41 s at 32,000; `oak vet` takes 0.31 s at 32,000. At 200,000 the build ran for over two minutes at 1 GB before I killed it.
- **`main: (): int = 0`** passes checking and emits the undeclared C type `oak_int` (C backend).
- **`->` is accepted in match arms** (`probes/m03_arrow_in_arm.oak` builds), although `10-syntax.md` §1 says it is not a match-arm spelling.
- **A constant division by zero** (`v / 0`) compiles and traps at run time, while a constant shift count is checked.
- **`main: (): Bool = true`** is accepted as an entry point and exits with status 1.

## Appendix A: code inventory and emission sites

Method for the inventory: `git grep -ohE 'OAK-[A-Z]?[0-9]{4}' -- '*.go' ':!*_test.go' | sort -u`.

| Family | Meaning | Specific codes | Fallback | Defined in |
|---|---|---|---|---|
| P | parsing | 6 (P1001-P1006) | P0000 | `parser/diagnostics.go` |
| T | types | 31 | T0000 | `typechecker/diagnostics.go` (26) and five other files |
| B | borrowing | 22 (B0101-B0122) | B0000 | `borrowchecker/diagnostics.go`, `typechecker/resource_diagnostics.go` |
| E | effects | 5 (E0101-E0105) | E0000 | `compiler/effects.go` |
| F | foreign interface | 15 (F0101-F0115) | none | `typechecker/ffi*.go` |
| D | discipline | 3 (D0101-D0103) | none | `discipline/` |
| M | modules | 25 | none | `compiler/modules.go`, `derive.go`, `protocols.go`, `literals.go`, `try.go`, `typechecker/modules.go` |
| K | kernels (not in the spec table) | 4 (K0101-K0104) | none | `compiler/kernels.go` |
| V | verification (not in the spec table) | 1 (V0001) | none | `typechecker/theorems.go` |
| R | representation | 1 (R0301) | R0000 | `compiler/layout_claims.go` |
| C | compiler pipeline | 1 (C0101) | C0000 | `compiler/codec_binary.go` |
| S | source | 1 (S0401, in message text only) | S0000 | `typechecker/scalable.go` |
| I | internal | 0 | I0000, never emitted | `diagnostic/diagnostic.go` |
| none | | | `OAK-0000` | `diagnostic/diagnostic.go` |

Emission sites, counted with `git grep -hE '<pattern>' -- '<pkg>/*.go' ':!*_test.go'`:

| Package | Patterns | Sites | Specific code | Fallback or none | No position |
|---|---|---|---|---|---|
| typechecker | `tc\.addError\(` against `tc\.addCodedError\(`, `tc\.addTypeDiagnostic\(`, `tc\.addTypeWarning\(`, `tc\.addTypeInformation\(`, `tc\.addResourceDiagnostic(WithCode)?\(` | 505 | 203 | 302 (`OAK-T0000`, 60%) | 15 |
| parser | `p\.addErrorAt(Token\|CurrentToken\|PeekToken)\(` against `p\.peekError\(`, `p\.addCodedErrorAtToken\(` | 155 | 54 | 101 (`OAK-P0000`, 65%) | all, at the command line |
| borrowchecker | `reportBorrow\(`, `bc\.addError\(`, `reportUnsafeAssumption\(`, `reportForeignFunctionAssumption\(` | 62 | 38 | 24 (`OAK-B0000`, 39%) | 18 |
| discipline | `NewDiagnosticFromNodeWithCode\(` | 3 | 3 | 0 | 0 |
| compiler, module loader | `l\.report\(`, `l\.reportAt\(` | 88 | 87 | 1 (`OAK-P0000`) | 29 |
| compiler, uncoded constructors | `diagnostic\.New(Diagnostic\|Warning\|Information)…\(` without a code | 30 | 0 | 29 (`OAK-0000`), 1 set afterwards | not measured |
| compiler, plain errors | `fmt\.Errorf\(` | 300 | 0 | 300 | 300 |
| codegen, plain errors | `fmt\.Errorf\(` | 145 | 0 | 145 | 145 |

I did not count per call the coded helper closures in `compiler/effects.go`, `derive.go`, `try.go`, `protocols.go`, `literals.go`, `layout_claims.go` and `kernels.go`.

## Appendix B: message-quality study

**Rubric.** Each of five properties scores 0 to 2, for a total out of 10.

- **S, span:** 2 if the primary position is on the mistake; 1 if present but off; 0 if absent or wrong.
- **C, clarity:** 2 if a newcomer can tell what is wrong; 1 if it needs Oak knowledge; 0 if misleading or empty.
- **F, fix:** 2 if the fix is stated; 1 if hinted; 0 if absent.
- **K, cascade:** 2 for exactly one diagnostic; 1 for one extra; 0 for more, or for duplicates.
- **L, leak:** 2 for no internals; 1 for jargon such as token-kind names; 0 for internal names, C output, REPL text or a stack trace.

**Result.** 113 cases, mean 5.1, median 5. Means per property: span 0.85, clarity 0.89, fix 0.35, cascade 1.51, leak 1.53. Distribution: 22 cases at 0-2, 28 at 3-4, 19 at 5-6, 37 at 7-8, 7 at 9-10.

| Category | Cases | Mean | Totals per probe |
|---|---|---|---|
| Names | 12 | 6.7 | n01 7, n02 6, n03 7, n04 4, n05 3, n06 7, n07 8, n08 8, n09 5, n10 10, n11 8, n12 7 |
| Calls and results | 11 | 4.8 | c01 6, c02 6, c03 3, c04 3, c05 6, c06 0, c07 5, c08 3, c10 7, c11 7, c12 7 |
| Match | 5 | 6.6 | m01 10, m02 8, m04 9, m05 4, m06 2 |
| Borrowing | 5 | 8.2 | b01 9, b02 8, b03 9, b04 8, b05 7 |
| Effects | 1 | 6.0 | effect violation 6 |
| Imports | 7 | 5.3 | i01 5, i02 5, i03 3, i04 7, i05 4, i06 10, i08 3 |
| Modules | 5 | 7.6 | missing `pub` 10, no such member 8, unused import 8, cycle 8, syntax error in a package 4 |
| Numeric | 11 | 7.5 | x01 7, x02 8, x04 8, x05 8, x07 7, x08 6, x10 8, x11 8, x13 8, x14 8, `\|` in an arm 7 |
| Habits | 35 | 3.8 | h01 6, h02 2, h03 2, h05 4, h06 5, h07 4, h08 3, h10 3, h11 2, h13 7, h15 7, h17 1, h18 2, h19 5, h20 5, h21 2, h22 4, h23 3, h24 7, h25 7, h26 4, h27 1, h28 1, h29 1, h30 4, h33 6, h34 4, h35 3, h36 2, h37 7, h38 2, h39 1, h41 2, h42 6, h43 7 |
| Layout and lexical | 16 | 4.1 | l01 1, l02 1, l03 8, l04 8, l05 5, l06 5, l07 3, l08 3, l09 3, l10 8, l11 2, l12 3, l13 4, l14 5, byte-order mark 4, no-break space 3 |
| Entry point | 5 | 2.2 | z01 2, z02 2, z03 2, z05 2, z06 3 |

The per-property breakdown for every probe is in `probes/diagnostics/scores.py`. Sixteen further probes were accepted without a diagnostic and are not scored; the ones that matter are in findings 4, 14 and 15.

**The worst ten, verbatim.** All ten reproduce at head.

1. **c06, missing result (0).**
   ```oak
   twice: (n: i32): i32 = {
     doubled: i32 = n + n
   }

   main: (): i32 = twice(2)
   ```
   ```text
   panic: interface conversion: ast.Statement is *ast.VariableDeclaration, not *ast.ExpressionStatement

   goroutine 1 [running]:
   github.com/SCKelemen/oak/compiler.inlineHelpers(0x74439ed340a0, {0x0, 0x0, 0x0})
   	…/compiler/inline.go:194 +0xb34
   ```
2. **z01, missing `main` (2).** Source: `add: (a: i32, b: i32): i32 = a + b`
   ```text
   Undefined symbols for architecture arm64:
     "_main", referenced from:
         <initial-undefines>
   ld: symbol(s) not found for architecture arm64
   clang: error: linker command failed with exit code 1 (use -v to see invocation)
   oak build: C compilation for darwin/arm64 failed (/usr/bin/cc): exit status 1
   ```
3. **h39, `main: (): int = 0` (1).**
   ```text
   /var/folders/…/oak-build-2440182304/program.c:476:1: error: unknown type name 'oak_int'
     476 | oak_int oak_main( void );
         | ^
   ```
4. **h29, `s: Shape = Shape::Empty` (1).**
   ```text
   parse failed: unexpected : ':': not a statement; unknown REPL command: Empty (valid: exit, quit, help, clear, reset, typeof, ptrsize, intsize, obligations, strict, lean)
   ```
5. **l01, an over-indented line (1).**
   ```oak
   main: (): i32 =
     n: i32 = 3
       m: i32 = 4
     n + m - 7
   ```
   ```text
   parse failed: unknown REPL command: i32 (valid: exit, quit, help, clear, reset, typeof, ptrsize, intsize, obligations, strict, lean); expected an expression, found '='
   ```
6. **h27, `match s { .Circle(r) => r, .Empty => 0, }` (1).**
   ```text
   parse failed: expected next token to be 'IDENTITY', received IDENTITY; expected an expression, found '=>'; unexpected , ',': not a statement; expected an expression, found '=>'; unexpected , ',': not a statement; unexpected '}': no block is open here (one closing brace too many?)
   ```
7. **h17, `n = 3 ? 0 | 1` where `==` was meant (1).**
   ```text
   error[OAK-T0000]: 3:9: [type error] pattern literal type Bool does not match expected type int
   error[OAK-T0000]: 3:9: [type error] pattern literal type Bool does not match expected type int
   error[OAK-T1101]: [type error] function main: expected return type i32, got ()
   ```
8. **h02, `if n > 2 { 1 } else { 0 }` (2).**
   ```text
   parse failed: expected next token to be 'IDENTITY', received }; unexpected '}': no block is open here (one closing brace too many?)
   ```
9. **h10, `for i in 0..4 {` (3; the emptiest message in the study).**
   ```text
   parse failed: ..
   ```
10. **c03, `add(1, true)` (3).**
    ```text
    error[OAK-T1101]: 3:20: [type error] variable __inl1_arg1: expected type i32, got Bool
    ```

Close behind: h18 (a raw C warning for `n == 4`), m06 and h38 (duplicate "pattern literal" errors), l12 (`asm failed: error[OAK-0000]` for a missing `=`), h35 (`expected next token to be '{', received {`), z06 (C `redefinition of 'oak_main'`), h30 (`parse failed: #`).

## Appendix C: habits from other languages

| Habit | Accepted | What the compiler says | Targeted help |
|---|---|---|---|
| `fn name(…) -> T { … }` | yes, a documented alias | | not needed |
| `return e` | yes (`10-syntax.md` §2e) | | not needed |
| `!x`, `&&`, `\|\|` | yes | | not needed |
| `;` | yes, a statement separator | | not needed |
| `while (c) { … }`, `/* … */` | yes | | not needed |
| `if c { … }` | no | `undefined variable: if` | no |
| `if … else …`, `? { } else { }` | no | `expected next token to be 'IDENTITY', received }; unexpected '}': no block is open here …` | no |
| `let n = 3`, `var`, `const` | no | three `undefined variable` errors and a return-type echo | no |
| `for i in 0..4` | no | `parse failed: ..` | no |
| `for (…; …; …)` | no | three joined parse errors | no |
| `not`, `and`, `or` | no | `undefined variable: not` | no |
| `n++` | no | `unknown operator "+" in prefix position: expected an expression` | no |
| `n += 1` | no | `expected an expression, found '='` | no |
| `c ? a : b` | no | `expected next token to be '->', received :; unexpected : ':': not a statement` (`'=>'` at head) | no |
| `match`, `switch` | no | four to six joined parse errors | no |
| `continue` | no | `undefined variable: continue` | no |
| `null` | no | `undefined variable: null` | no |
| `Type::Case` | no | `unknown REPL command: Empty …` | no; the spec calls it legacy |
| `#` comment, `'text'` | no | the character itself | no |
| `True`, `bool`, `int32` | no | `undefined variable: True`; `expected type bool, got Bool` | no |
| `println(…)` | no | `undefined variable: println` | no |
| `struct P { … }`, `enum E { … }` | no | `expected next token to be '{', received {` | no |
| `Point(1, 2)` | no | `attempting to call non-function type: Point` | no |
| `"a" + s` | no | `OAK-B0109: string binding requires a literal or a tracked string borrow` | no |
| `~x` | no | `bitwise complement is the prefix operator ^ in Oak (Go style), e.g. x & ^mask` | yes |
| `a \| b` in a bare `?` arm | no | `a ? conditional has two arms and this \| would start a third … write a bitwise or as (a \| b)` | yes |

## Appendix D: columns on lines with tabs and multi-byte text

Each line holds a prefix and then the undefined name `cuont`. The table gives the 1-based column of that name in four units and what `oak build` printed.

| Prefix before the error | Bytes | Code points | UTF-16 | Display | Printed |
|---|---|---|---|---|---|
| ASCII string literal | 34 | 34 | 34 | 34 | 34 |
| string with `é` | 33 | 32 | 32 | 32 | 32 |
| string with three CJK characters | 40 | 34 | 34 | 37 | 34 |
| string with two U+1F600 | 39 | 33 | 35 | 35 | 35 |
| string with a four-person sequence joined by U+200D | 56 | 38 | 42 | 39 | 42 |
| `e` followed by U+0301 | 34 | 33 | 33 | 32 | 33 |
| one tab | 2 | 2 | 2 | 9 | 2 |
| two tabs | 3 | 3 | 3 | 17 | 3 |
| block comment with three CJK characters | 19 | 13 | 13 | 16 | 13 |
| block comment with one U+1F600 | 14 | 11 | 12 | 12 | 12 |

The printed column is always the UTF-16 count. The language server reports the same position zero-based. Other observations:

- **CRLF** files report correct lines; a lone CR is not a line terminator (the error lands at `1:38`).
- **Invalid UTF-8** gives `source failed: source is not valid UTF-8 at byte offset 44`, with no line and no code; in a package build it is reported under `OAK-M0112`.
- **Non-ASCII identifiers** (`größe`) are accepted.
- **A byte-order mark, a no-break space and curly quotes** are rejected with the character as the whole message (finding 11).

## Appendix E: what `15-diagnostics.md` requires and what exists

| Requirement | Exists | Evidence |
|---|---|---|
| Structured value with code, category, one primary label (§1) | Yes, in the model | `diagnostic/diagnostic.go:118-297` |
| Stable codes (§2) | Partly | 59% of sites use a fallback; three collisions |
| Secondary labels (§3) | Model yes; 16 call sites use them (typechecker 12, borrowchecker 3, discipline 1) | The command line prints their text without a location; the server sends the first as text |
| Notes and help (§1, §8) | 114 `AddNote` and 72 `AddHelp` call sites; none in the parser | Printed by the command line; dropped by the server |
| Causal labels (§3, §6) | For borrow conflicts | The view-escape error points at the return type and shows no "storage ends here" label |
| Programmer concepts, not internals (§4) | Violated | `pattern literal type Bool…`, `__inl1_arg1`, token-kind names, REPL commands |
| Cascade suppression (§9) | No | 36 of 105 |
| Exact locations and links (§10) | Positions exact where present | No code frames, no editor links; parser positions are discarded |
| Determinism (§11) | Yes | 8 identical runs on 2 projects |
| Structural and presentation tests (§12) | Structural only | Codes for 44 corpus cases; positions for 17 type and 8 syntax cases; no command-line snapshots |
| Internal compiler errors (§13) | No | Finding 2 |
| JSON output (§1) | No on the command line | The playground has a reduced JSON form; `oak test` and `oak list` have `--json`, `build` and `vet` do not |
| Related information in the language server | No | `lsp/server/server.go:413` |
| Suggested fixes | No | Help is prose only |
| Per-code documentation, `oak explain` | No | `oak explain` is an unknown command; `CodeDescription.Href` is never set |
