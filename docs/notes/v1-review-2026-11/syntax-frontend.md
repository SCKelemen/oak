# Oak v1.0.0 readiness review: lexing, layout, parsing, formatter

Reviewer `syntax-frontend`. Snapshot `6152059b` (`$OAK`); every reproduction was re-run at
`specification` head `40d236d3` (`$OAK_HEAD`). The only front-end change between the two is
`2c9142b8` (#831) in `parser/parser.go` and `docs/spec/10-syntax.md`; `scanner/`, `layout/`,
`token/`, `source/`, `util/`, `diagnostic/` and `internal/fmtcmd/` are byte-identical.
Each finding carries a head status. PR #822 (open, unmerged) is referenced where it applies.

## 0. Answers to the assigned questions (index)

| Question | Short answer | Where |
| --- | --- | --- |
| 1. Is the grammar complete and unambiguous relative to the parser? | No. `10-syntax.md` is prose with no lexical grammar, no precedence table and no statement-termination rule; the parser accepts at least 14 forms the spec does not define and rejects 4 it does. | F13, §4 |
| 2. Robustness | No scanner failure in 209 hostile files, 1.5M random token soups and 5,000 mutants. Two parser panics (both fixed by #822, which is not merged, so both reproduce at head), uncatchable stack overflows on four inputs (two inside the parser), and quadratic time in layout and in the parser's error path: 80 KB inputs take more than 30 s. | F3, F8, F9 |
| 3. Error recovery | Independent errors are reported in one run, 1 to 4 diagnostics per typo. The CLI and the LSP then discard every position and code. Several malformed constructs produce no error at all. | F2, F4, F18 |
| 4. Freeze risks | Statement termination, the lexical surface (digits, identifiers, radix form, strings), layout and tabs, legacy spellings, reserved words. Precedence is sound; the "parenthesize masks" advice is stale. | §4 |
| 5. `oak fmt` | Idempotent and token-preserving, but it is a line-based whitespace trimmer, not a formatter. | F16 |
| 6. Legacy syntax | Eight superseded or duplicate spellings are still accepted; six shipped examples use spellings that are no longer accepted and do not parse. | F13, F17, §4.11 |

## 1. Scope covered

**Read.** `scanner/scanner.go`, `util/util.go`, `token/*.go`, `source/*.go`, `layout/layout.go`,
`layout/headers.go`, `internal/fmtcmd/fmtcmd.go` in full. `parser/parser.go`: statement dispatch,
the Pratt core, literals, match and patterns, function definitions, every lookahead helper,
imports, REPL commands (about 60% of 5,619 lines); the protocol, record and ADT sub-grammars
were skimmed. `parser/return.go` (head), `separated.go`, `lookahead.go`, `diagnostics.go`.
`docs/spec/10-syntax.md` in full, `113-literals.md`, `docs/SYNTAX_DIRECTION.md`,
`VARIABLE_SYNTAX.md`, `STABILITY.md`, the syntax parts of `15-diagnostics.md`, `85-discipline.md` §6,
`115-tooling.md`. `spec/lean/Oak/StatementBoundary.lean`, outline of `Layout.lean`. The #822 and
#831 diffs for my packages.

**Ran.**
- 209 generated hostile inputs through `oak vet` and `oak fmt` under a 20 s kill timer
  (`$WORK/tools/gen.py`, `$WORK/h/`, results in `$WORK/results_part1.txt`, `results_part2.txt`).
- A parse-only driver (`$WORK/fe/main.go`) built against the snapshot and against head sources
  (`git archive origin/specification` into `$WORK/head-src`), timing scanner, layout and parser
  separately; it also has a token-deletion mode, a random-token-soup mode and a same-line-statement counter.
- 1.5M random token soups; single-token deletion over four stdlib files and a 46-line program,
  with `oak vet` and execution of the survivors.
- About 250 targeted snippets (`$WORK/sn/*.txt`): precedence, layout, literals, legacy forms, imports.
- `oak fmt -l` and `-w` twice on copies of `stdlib/`, `examples/`, `lib/` (142 files); vet before and after.
- A parse census of all 250 non-testdata `.oak` files; all 42 `oak` blocks of `10-syntax.md`.
- Three LSP sessions over stdio.

**Not covered.** Go tests were read, not run. #822's fuzzers were not executed. The semantics of
the `defer` and `return` lowerings, the protocol/tag/literals/kernel sub-grammars beyond smoke
tests, `ast/` beyond what failed, the REPL, serialization goldens, and the pattern grammar in
`30-adts-patterns.md`.

## 2. What is solid

- **The scanner is total and linear.** 1 MB identifiers, strings, comments and whitespace runs
  scan in at most 70 ms; no panic or hang in any run.
- **Invalid UTF-8 fails closed at ingestion** with a byte offset (`source.ValidateUTF8`): bad lead
  bytes, truncation, overlongs, surrogates, UTF-16 input.
- **Unterminated strings and block comments** are detected, with the span starting at the opener.
- **Numeric overflow** is detected: 20-digit and 1 MB integers, huge radix and float literals are
  rejected with `OAK-P1006`; `18446744073709551615` is accepted.
- **Precedence is implemented consistently** as Go's model (table in §4.2). `flags & kind != u32(0)`
  parses as `(flags & kind) != u32(0)`, type-checks and runs. The advice in the brief to
  parenthesize masks is out of date; no precedence change is needed.
- **The `?` arm rule** works: a third bare `|` is a hard error with a usable message; brackets and
  braces restore `|`; `c ? a | d ? e | f` right-nests.
- **The §4a line-break rule** for `(`, `[`, `-` is implemented as specified.
- **Deep valid nesting parses in linear time**: 1M nested parentheses in 0.9 s, 100k-deep types,
  blocks, calls and patterns in under 0.3 s.
- **`oak fmt`** is idempotent on 142 files and refuses any rewrite that changes a token; vet exit
  codes are unchanged after formatting.
- **Several independent syntax errors are reported in one run.**
- **Keywords are reserved consistently**; `~`, `@`, `#`, `$`, `'`, backtick, `..` and `\` are illegal,
  so they remain available.
- **At head** the bounded-lookahead cliffs are gone and six parser test files that never ran now run (F20).

## 3. Findings

### F1. Statements need no terminator, so a deleted operator or `=` silently yields a different program
**high · CONFIRMED · reproduces at head**

`parseBlockStatement` (`parser/parser.go:234-240`) and `ParseProgram` (`:1213-1264`) start the next
statement wherever the expression parser stops. Nothing requires a newline or `;` between two
statements. The unused-result rule that would catch the fallout (`OAK-D0104`) is "planned"
(`85-discipline.md` §6).

```sh
cat > j06.oak <<'EOF'
main: (): i32 {
  a: i32 = 1
  b: i32 = 2
  c: i32 = a b
  c
}
EOF
$OAK vet j06.oak                    # j06.oak: no recorded assumptions      (rc 0)
$OAK vet --profile strict j06.oak   # j06.oak: no recorded assumptions      (rc 0)
$OAK build -o j06 j06.oak && ./j06; echo $?   # 1: c = a, and `b` is a dead statement
```

`x: i32 = 1 y: i32 = 2` and `x = 1 x = 2` on one line are accepted the same way.

Measured on a 46-line program (`$WORK/mut/prog.oak`, 344 tokens), deleting one token at a time:

| | snapshot | head | `--profile strict` |
| --- | --- | --- | --- |
| deletions accepted by the parser with zero diagnostics | 104 (30.2%) | 104 | 104 |
| of those, `oak vet` exit 0 | 43 | 43 | 41 |
| of those, the built program behaves differently | 11 | 11 | 9 |

Two of the eleven are infinite loops: `i = i + u32(1)` with `=` or `+` deleted becomes two dead
expression statements. Others: `dx + dy` to `dx  dy` (returns `dy`); `total = total + i` to
`total  total + i`. Some survivors are legitimately equivalent programs (deleting `u32` from
`u32(0)`, a leading `|`). On stdlib files the parser-only rate is the same: `bytes.oak` 27.8%
(198/713), `varint.oak` 30.5%, `utf8.oak` 34.2% (842/2461), `hash_table.oak` 31.2%.

Is it specified? The normative text does not say. §4a and §5 say `;` "remains available to put two
statements on one line". `docs/SYNTAX_DIRECTION.md` specifies virtual separators at newlines; the
normalizer emits none. `Oak.StatementBoundary.same_line_continues` proves "a token on the same
line never begins a statement", which the parser contradicts. One test depends on the behavior:
`layout/coherence_test.go:142` uses `"f: (): u32 { x: u32 = 42 x }\n"`.

Cost of fixing: a reflective walk over every parsed statement list finds **zero** same-line
statement pairs without `;` in `stdlib/` (61 files), `lib/` (19), `examples/` (62), `spec/oak/` (21)
and `benchmarks/` (21). The corpus already writes `{ a; b }` (62 lines in stdlib and lib). The single
occurrence in `compiler/testdata` is `import(math) as m`
(`syntax/packages/import.parse.oak`), a positive test that passes only because it is three statements.

Why it matters: this is the one grammar property that cannot be tightened after the freeze without
breaking the promise, and it turns ordinary typos into programs that compile. It also underlies F7,
and it makes `"""a"""` and `1u32` valid today, which closes off those spellings for later.

### F2. Syntax errors reach the user with no position and no code
**high · CONFIRMED · reproduces at head · also reported by reviewer `diagnostics`**

```sh
printf 'main: (): i32 {\n  x: u32 = (1 + \n  y: u32 = 2\n  0\n}\n' > typo1.oak
$OAK vet typo1.oak
# parse failed: expected next token to be ')', received :; unknown REPL command: u32 (valid: exit, quit, ...); expected an expression, found '='
```

`oak build`, `oak run` and `oak fmt` print the same line. In package mode each message becomes
`error[OAK-P0000]: <absolute path>/main.oak: <message>` with no line. Through the LSP
(`$WORK/tools/lspdiag.py`) every syntax error is published at `1:1-1:1` with code `OAK-P0000`.

The parser has the data: its diagnostics carry ranges and the codes `OAK-P1001` to `OAK-P1006`
that `15-diagnostics.md` specifies. `compiler/compilation.go:416-418` and
`compiler/modules.go:829-831` take `p.Errors()` (message strings) and drop the rest. No CLI path
ever prints an `OAK-P1xxx` code.

### F3. Parser panic on a malformed array length kills `oak vet`, `oak fmt` and the language server
**high · CONFIRMED · reproduces at head · fixed by #822 when it merges**

```sh
printf 'x: [0b]u8\n' > a.oak; $OAK_HEAD vet a.oak
# panic: interface conversion: ast.Expression is nil, not *ast.IntegerLiteral
#   parser.(*Parser).parseArrayType  parser/parser.go:3565   (snapshot: 3558)
```

`x: [99999999999999999999]u8` does the same. Opening a document that contains `buf: [0x`, the
state every hex array length passes through while it is typed, makes `oak lsp` exit 2 with this
panic at snapshot and head (`$WORK/tools/lsp.py OAK_HEAD $WORK/q/lsp_typing.oak 1 9`). My token
soups found exactly two panics, this one and the nil loop condition (`while ) {`, accepted by the
parser and reported later as "nil expression encountered (parser error)" with no position).
#822 fixes both.

### F4. Malformed constructs are dropped with no diagnostic and the file passes `oak vet`
**medium · CONFIRMED · reproduces at head · #822 fixes only the `while` instance**

`parseExpression` returns nil without a diagnostic when it starts on `,` `;` `)` `}` `]` `:` `:=`
(`parser/parser.go:464-470`); callers that then `return nil` delete the construct.

```sh
printf 'Small: type = u32 where ,\nmain: (): i32 = 0\n' > s01.oak;  $OAK_HEAD vet s01.oak   # rc 0
printf 'f: (c: Bool): i32 {\n  c ? { return , }\n  7\n}\nmain: (): i32 = f(true) == 7 ? 0 | 1\n' > s02.oak; $OAK_HEAD vet s02.oak   # rc 0
printf 'fn helper(): i32 ,\nmain: (): i32 = 0\n' > s03.oak;         $OAK_HEAD vet s03.oak   # rc 0
printf 'main: (): i32 {\n  return := 1\n  0\n}\n' > j12.oak;        $OAK_HEAD vet j12.oak   # rc 0
```

Sites: `parser/return.go:52-55` (the `return` vanishes), `parser/parser.go:5382-5385` (the whole
type declaration vanishes), `:5012-5015` (legacy `fn` body). Related: `x = ` leaves an
`AssignmentStatement` with a nil `Value` in the tree after its error, and `ast.String()` then
dereferences nil (`ast/ast.go:789`); any tool that walks the tree of an erroneous buffer inherits
that. The inputs are junk, but a front end for a verification-first language should never discard
source text silently.

### F5. REPL directives are part of the file grammar
**high for the freeze, small fix · CONFIRMED · reproduces at head · also reported by `diagnostics`**

`parseStatement` routes `:` followed by an identifier to `parseREPLCommand` in every mode
(`parser/parser.go:260-265`, `:4111-4240`).

```sh
printf ':exit\n:strict\n:typeof(1)\nmain: (): i32 = 0\n' > j11.oak; $OAK_HEAD vet j11.oak   # rc 0
printf 'main: (): i32 {\n  : exit\n  0\n}\n' > s05.oak;             $OAK_HEAD vet s05.oak   # rc 0
```

Inside a function, `:typeof(1 + 2)` also swallows the statement after it. The production is the
source of the "unknown REPL command: u32" message that appeared in 3 of my 12 single-typo cases.

### F6. Top-level expression statements are accepted in files and silently not executed
**high for the freeze · CONFIRMED · reproduces at head**

```sh
cat > j08.oak <<'EOF'
import("host")
host.host_write_all(host.host_stdout(), text_literal("top\n"))
main: (): i32 = 0
EOF
$OAK_HEAD vet j08.oak; $OAK_HEAD run j08.oak    # vet rc 0; run prints nothing
```

A 1 MB file consisting of 524,288 `""` literals vets clean (`$WORK/h/092_many_quotes.oak`).
Either the statement means something or it is an error; today it is neither.

### F7. Invalid numeric spellings lex as a different number followed by a stray identifier
**medium · CONFIRMED · reproduces at head**

The scanner stops a number where it stops making sense and lets the rest become an identifier
(`scanner/scanner.go:395-406`, `:408-434`); F1 then accepts the pair.

| Source | Parsed as | Why |
| --- | --- | --- |
| `a: u32 = 0r1` | `a: u32 = 0` then `r1` | radix 0 is out of range, so `r` is not consumed |
| `a: u32 = 1r0`, `17rG`, `36rZ` | `1`, `17`, `36` then an identifier | radix must be 2..16 |
| `a: u32 = 1u32`, `1.0f32`, `1.5f` | the number, then `u32` / `f32` / `f` | no suffixes exist |
| `x: u32 = 0o755` | `0` then `o755` | no `0o` prefix |
| `c: f64 = 1e` | `1` then `e` | |
| `x: u32 = 0755` | decimal 755 | leading zeros are allowed |

```sh
printf 'main: (): i32 {\n  r0: u32 = 7\n  a: u32 = 1r0\n  _ = a\n  0\n}\n' > j05.oak
$OAK_HEAD vet j05.oak     # j05.oak: no recorded assumptions   (a is 1)
```

When the stray name is not in scope the user gets `undefined variable: u32`, which does not say what is wrong.

### F8. Quadratic time in layout and in the parser's error path; small files hang the front end
**medium · CONFIRMED · reproduces at head**

Parse-only driver, snapshot (head within noise unless noted):

| Input | Size | Phase | Time |
| --- | --- | --- | --- |
| `x := fn(fn(fn(…)))`, n = 2.5k / 5k / 10k / 20k | 10 to 80 KB | layout | 0.10 / 0.36 / 1.44 / 6.03 s |
| same | | parser | 0.32 / 1.18 / 4.12 / 14.6 s |
| `a: (a: (a: (…`, n = 2.5k to 20k | 10 to 80 KB | layout | 0.05 / 0.23 / 1.03 / 3.31 s |
| `x: struct { a: struct { a: …`, n = 2.5k to 20k | 30 to 240 KB | layout | 0.15 / 0.55 / 2.10 / 9.40 s |
| `&&&&…y`, 5k errors / 50k errors | 10 / 100 KB | parser | 0.23 / 18.8 s |
| `x := a ? a ? … 1`, n = 500 / 4k / 10k | 2 / 16 / 40 KB | parser, snapshot | 0.61 / 6.6 / 21.9 s (linear, 1.6 ms per `?`) |
| same, n = 4k / 10k / 100k | | parser, head | 0.33 / 1.9 / more than 60 s (quadratic) |
| `"a" + "a" + …`, 175k joins | 1 MB | parser | 1.6 s |

Through `$OAK_HEAD vet` with a 30 s cap: the 400 KB `?` chain, 80 KB of `fn(`, 80 KB of `a: (`,
100 KB of `&`, 1 MB of `)`, 1 MB of `/*` and 1 MB of `a ? ` all time out; 240 KB of `struct {` takes 21.9 s.

Causes:
1. `layout.normalize` calls `callableHeaderEnd` on every `fn` token and `declaredTypeEnd` on every
   `struct`, `type` and `:` token (`layout/layout.go:160-180`); each scans forward to the matching
   delimiter or EOF, and a failed scan is repeated by the next candidate.
2. `DiagnosticCollector.Errors()` builds a filtered copy (`diagnostic/diagnostic.go:356-364`) and
   the parser calls `len(p.diagnostics.Errors())` per statement, operand and list item
   (`parser/parser.go:436`, `:1359`, `:1378`; `separated.go:43`, `:69`). Time is statements times
   errors, and there is no error limit: 50,000 diagnostics are produced and printed.
3. After an error at file scope `ParseProgram` advances one token and re-parses, so a nested
   unclosed construct is re-descended from every depth.
4. `positionalArmsAhead` at the snapshot costs 512² token peeks per `?`; at head (#831) the scan
   is unbounded, so nested conditionals in an erroneous file are quadratic.
5. The literal `+` fold concatenates both `Literal` and `Value` pairwise (`parser/parser.go:1451-1458`).

Of 23 `oak vet` timeouts in the hostile run, 12 are in the front end and 11 downstream (see §9).
The language server re-parses on every change, so these are editor hangs, and a large generated
file with one early syntax error reaches cause 2 without any adversary.

### F9. No nesting limit: uncatchable Go stack overflows
**medium · CONFIRMED · reproduces at head**

| Input | Size | Where the overflow happens |
| --- | --- | --- |
| 3,000,000 nested parentheses | 6 MB | `parser.parseExpressionGroup` |
| 2,000,000 unary `-` | 2 MB | `parser.parseOperatorOperand` |
| `a.a.a.…`, 524k links | 1 MB | `compiler.(*syntaxVisitor).walk`, `compiler/modules.go:2266` |
| 1,000,000 nested `{` | 2 MB | same walker (the parser finishes in 0.57 s) |

`fatal error: stack overflow` cannot be recovered, so the process dies; in the LSP that is the
server. A left-deep chain makes AST depth equal to chain length, so a limit on parser recursion
alone is not enough: the limit has to be on tree depth.

### F10. Indentation: tabs count as one column, dedent is unchecked, a lone CR is not a line break
**medium, high if layout is frozen · CONFIRMED · reproduces at head**

- `docs/SYNTAX_DIRECTION.md` says "Tabs in leading indentation are rejected by the layout
  normalizer. This removes editor-dependent semantics." `layout/layout.go:102` uses
  `tok.Column`, where a tab is one column, and `layout/coherence_test.go:140` pins tab prefixes as
  accepted. For `f: (c: Bool): i32⏎\twhile c⏎\t\tg()⏎        h()⏎\t0` the normalizer puts `h()`
  inside the loop (`~{ while c ~{ g() h() ~} 0 ~}`); at a tab width of 8 it is displayed outside it.
- A dedent to a column that matches no enclosing block is accepted (`while` at column 5, body at 9,
  next line at 7).
- `util.IsWhitespace` treats `\r` as blank and only `\n` ends a line or a `//` comment:

```sh
printf 'x: u32 = 1 // note\r y: u32 = "not compiled"\nmain: (): i32 = 0\n' > cr.oak
$OAK_HEAD vet cr.oak      # cr.oak: no recorded assumptions; `y` (a type error) is inside the comment
```

- Layout bodies exist only for function bodies, `while` and `unsafe`. A `?` arm, quantifier body,
  `order` block or bare block cannot be written in layout style, although `SYNTAX_DIRECTION.md`
  lists "block-valued match arms" in its initial scope.
- Forgetting `{` after `while cond` silently switches that loop to layout style; the only error is
  "unexpected '}': no block is open here" four lines later.

Usage: layout bodies appear in 0 of 61 stdlib files, 0 of 19 `lib/`, 0 of 21 `spec/oak/`, 0 of 21
`benchmarks/`, 0 of 129 `compiler/testdata/` files, and in 5 of 62 examples (9 blocks). No `.oak`
file in those corpora contains a tab.

### F11. Lexical security and Unicode: accepted, unspecified
**medium · CONFIRMED · reproduces at head**

| Input | Result |
| --- | --- |
| U+202E / U+202C in a comment or string, U+2066..2069 in a block comment | accepted, no diagnostic |
| `a` + U+200D (ZWJ) + `b` and `ab` declared together | accepted as two identifiers |
| `café` in NFC and in NFD declared together | accepted as two identifiers |
| Latin `a` and Cyrillic `а` | two identifiers |
| `a: u32 = ٣`, `b: u32 = 1٣`, full-width `１２`, Bengali `৪` | accepted: 3, 13, 12, 4 (verified at run time) |
| U+FEFF at the start of the file | `parse failed: ` followed by the invisible character |
| U+200B, U+00A0, U+000C, U+202E outside a string | the message is the raw character, so it is blank or invisible |
| raw NUL inside a string or comment | accepted (pinned by `scanner/raw_nul_test.go`) |

```sh
printf 'a\xe2\x80\x8db: u32 = 1\nab: u32 = 2\nmain: (): i32 = 0\n' > zwj.oak; $OAK_HEAD vet zwj.oak   # rc 0
```

`util.IsDigit` admits every Unicode `Nd` digit (`util/util.go:9-11`), pinned by
`compiler/testdata/syntax/literals/unicode_radix.exit242.oak` (`١٦rF_٢`). Identifiers use
`uax31.IsXIDStart` and `IsValidIdentifierContinue` with no normalization. None of this is stated in
`docs/spec`. In `stdlib/`, `lib/`, `examples/`, `spec/oak/` and `benchmarks/` no identifier and no
numeric literal uses a non-ASCII character.

### F12. The line-break rule omits `{`, `&` and `^`
**medium · CONFIRMED · reproduces at head**

`peekPrecedence` (`parser/parser.go:1530-1533`) applies the rule to `(`, `[` and `-` only.

- `x := a⏎^mask` parses as `x := a ^ mask`, and `x := a⏎&b` as `x := a & b`; both tokens have prefix
  readings (complement, address-of), exactly like `-`.
- A `{` on the next line after a line that ends in an identifier becomes a typed record literal, so a
  §4c bare block cannot follow such a statement:

```sh
printf 'main: (): i32 {\n  x: u32 = 1\n  y := x\n  {\n    x = 2\n  }\n  0\n}\n' > e01.oak
$WORK/fe-head/fe-head e01.oak
#  [OAK-P1001] 5:7-5:8 expected next token to be ':', received =     (plus two more)
```

A same-line rule already exists for `pkg.Type {` (`qualifiedTypeReceiver`, `:1180-1188`) but not for a bare identifier.

### F13. Spec and parser disagree in both directions; the lexical grammar is not specified at all
**medium · CONFIRMED · head status per row**

Accepted by the parser, not defined in `10-syntax.md`:

| Form | Head |
| --- | --- |
| Statement juxtaposition (F1); REPL directives (F5); top-level expressions (F6) | same |
| `->` in match arms (the snapshot spec said it "is not a match-arm spelling") | head spec now documents it as accepted |
| Leading pipe on an inline ADT, `T: type = \| A \| B` | head spec documents it |
| Legacy `fn` with a bare expression body, `fn add(a: i32, b: i32): i32 a + b` | same |
| Prefix forms `type Name: type = …` and `interface Name: interface = …` | same |
| `struct { a: 1 }` as an expression | same |
| Bare capitalized and qualified variant patterns, `Some(y)`, `Option.Some(y)` | same |
| `import(host)` as a synonym for `import("host")` for any single-segment path (`83-modules.md` documents only `import(std)` and `import(testing)`); `import` in any expression position | same |
| Record type fields with no separator on one line, `struct { x: u32 y: u32 }` | same |
| Raw newline inside `"…"`; raw NUL inside strings and comments | same |
| `//` and non-nesting `/* */` comments (the spec never defines comments) | same |
| Unicode digits; `0X`/`0B`/`16R`; `_` anywhere in decimal, `0x` and float literals | same |

Defined by the documents, rejected by the parser:

| Document | Form | Result |
| --- | --- | --- |
| `10-syntax.md` §10 | `unsafe { p.* = value }` | "expected next token to be 'IDENTITY', received =" (there is no `p.*` and no `*T`) |
| `SYNTAX_DIRECTION.md` | `x := foo(⏎ a,⏎ b,⏎)` | "expected list item": trailing commas are rejected in calls |
| `SYNTAX_DIRECTION.md`, `10-syntax.md` §4 | layout bodies for conditional arms | parse error |
| `10-syntax.md` §11 | `oak fmt --style=layout\|explicit` | no such flag |

Of the 42 `oak` blocks in `10-syntax.md`, 37 parse; 4 failures are `...` placeholders or fragments
and 1 is the §10 example. No test parses the spec's examples. `STABILITY.md` has no row for
identifiers, literals, comments, operators and precedence, layout or statement termination.

### F14. Literal validation is inconsistent
**medium · CONFIRMED · reproduces at head**

- Digit separators are validated only in the `NrDDD` form (`validateDigitSeparators`,
  `parser/parser.go:835-854`): `16r_FF` and `16rFF_` are rejected; `1__0`, `1_`, `0x_FF`, `0xFF_`,
  `1_.5` (read as 1.5) and `1.5_` are accepted, because `stripUnderscores` runs first
  (`scanner/scanner.go:359`, `:434`).
- `0x1p` and `0xp1` report "floating-point literal out of range".
- `a: i64 = -9223372036854775808` is rejected ("does not fit in type i64"); the minimum has no literal.
- Patterns accept non-negative integer, string and Bool literals only; `| -1 =>` is a parse error.
- `try` takes the whole expression: `try f() + 1` is `try (f() + 1)` (`:1760-1769`).

### F15. Capitalization is semantic but not enforced at declaration
**medium · CONFIRMED · reproduces at head**

```sh
printf 'Color: type = red | green\nc: Color = .red\nmain: (): i32 = 0\n' > m04.oak; $OAK_HEAD vet m04.oak
# error[OAK-T0000]: [type error] field accessor .red requires a unary function context, got Color
```

A lowercase variant can be declared but `.red` is a field accessor. In a pattern a bare lowercase
`green` is a binding, so `| green => …` is a catch-all and vets clean. The two sides use different
tests: `unicode.IsLower` for `.x` expressions (`parser/parser.go:643`), ASCII `A`..`Z` for bare
variant patterns (`:4508`).

### F16. `oak fmt` is a line-based whitespace trimmer
**medium · CONFIRMED · reproduces at head**

Guarantees I verified: idempotent on 142 files; token kinds and literals are compared before any
rewrite; vet exit codes unchanged. It performs four edits (`internal/fmtcmd/fmtcmd.go:139-166`):
CRLF to LF, trailing blanks, blank-line runs, final newline.

Shortfalls:
- It does not touch indentation, spacing, wrapping or alignment, and does not rewrite aliases;
  mixed tab and space indentation passes through.
- It works on lines, not tokens. A multi-line string with trailing blanks on a line, or any CRLF
  file with a multi-line string, makes it refuse the whole file forever:
  `printf 'x: string = "a   \nb"\ny: u32 = 2   \n' > mls.oak; $OAK fmt mls.oak` prints
  "left alone: formatting would change the syntax tree", exit 1.
- It edits the inside of block comments (trailing blanks, blank-line runs).
- A whitespace-canonical file is never parsed: `x: u32 = (1 +` is printed with exit 0.
- No stdin, `--check` or diff mode; no LSP formatting request; `--style` (spec §11) is absent.
- Four stdlib files are not fmt-clean (`causal_frontier`, `json`, `reduce`, `std`); nothing gates it.
- The parser never attaches comments: `attachPendingTrivia` and `collectTrailingTrivia` have no
  callers, so a printer that keeps comments has nothing to print from.

Stable enough to freeze? Today's output is a subset of what any formatter would produce, so
freezing it costs nothing, but the first real formatter will reformat every file. The promise has to
exclude formatter output explicitly.

### F17. Six shipped examples and two golden sources do not parse
**medium · CONFIRMED · reproduces at head**

`examples/bytes/bytes.oak` (30 diagnostics), `examples/io/io.oak` (87),
`examples/intrusive_scheduler.oak` (55), `examples/record_composition.oak` (14),
`examples/unicode/unicode.oak` (1), `examples/unicode/runes/runes.oak` (17),
`golden/adt_with_values_0_source.oak`, `golden/package_import_0_source.oak`. They use `import io`,
`package unicode/runes`, `*Self`, `Name: type = ()`. Last touched 2025-12-07 (`f9f329d6`).
The other 242 non-testdata files parse.

### F18. Diagnostic quality in the parser
**low to medium · CONFIRMED · reproduces at head unless noted**

Twelve single-typo edits of a 19-line file (head parser):

| Typo | Diagnostics | First diagnostic |
| --- | --- | --- |
| missing `)` on line 4 | 1 | `5:3` (next line): expected ')' |
| missing `}` | 1 | `3:30`, the unclosed opener (found only at EOF) |
| extra `)` | 2 | `4:19`, correct |
| `whlie` for `while` (line 10) | 3 | `11:7` expected ':', received `=` |
| missing `,` in parameters | 3 | `3:16`; then "unknown REPL command: u32" |
| missing `:` in a parameter | 3 | `8:12`; then "unknown REPL command: u32" |
| unterminated string on line 17 | 3 | `17:16-20:1`, correct |
| missing `{` after `while` (line 10) | 1 | `14:1` unexpected '}' |
| stray `@` | 1 | message is `@` |
| two independent errors | 5 | both are reported |
| missing `]` in a type | 2 | `16:16`; then the REPL message |
| missing `=` in a declaration | 4 | "the clause after a declaration's type is (section: …)" |

- `parseFieldAccess` and two pattern sites call `peekError` after testing the current token
  (`parser/parser.go:985-987`, `:4541`, `:4564`), so `h: f64 = 1.5.5` reports
  "expected next token to be 'IDENTITY', received IDENTITY" at the first token of the next line.
- The token name `IDENTITY` (`token/token.go:102`) appears in messages.
- `import` inside a function: "unknown expression type: *ast.ImportExpression", no position.
- Many parser errors still carry `OAK-P0000`.
- EOF-anchored errors are placed at `0:0` (`T: type = A | B |`); #822 fixes that.

### F19. Reserved and generated names
**low to medium · CONFIRMED · reproduces at head**

`83-modules.md` reserves identifiers containing `__` (`OAK-M0108`), but single-file mode accepts
`a__b: u32 = 2`. The return lowering's cells are ordinary names, so this user program fails with a
message about a name it never wrote:

```sh
printf 'find: (n: u32): u32 {\n  return__done: Bool = true\n  i: u32 = u32(0)\n  while i < n {\n    i == u32(3) ? { return i }\n    i = i + u32(1)\n  }\n  return__done ? u32(100) | u32(200)\n}\nmain: (): i32 = 0\n' > h01.oak
$OAK_HEAD vet h01.oak
# error[OAK-T1003]: 2:3: [type error] variable return.done already declared; cannot redeclare with type annotation. Use assignment (x = value) instead
```

### F20. Fixed at head by `2c9142b8` (#831)
- **Lookahead cliffs.** At the snapshot `positionalArmsAhead` stopped after 512 tokens
  (`parser/parser.go:4282`), so `x: u32 = c ? g(1, …300 arguments…) | 0` failed with "expected next
  token to be '->'"; other helpers stopped at 4096, 256, 64 or 16. Head scans without a bound
  (see F8 item 4 for the cost).
- **Tests that never ran.** `parser/parser_test_{adt_routing,array_types,interface,numbers,slice,zoo}.go`
  did not end in `_test.go`, so 880 lines of tests were compiled into the parser package and
  never executed. Head renames them and repairs the testdata they exposed.
- `T: type = A | Some(u8)` is now "expected ':' before a variant payload type" instead of an ADT
  followed by a stray `(u8)` statement. This is a point fix for one instance of F1.

## 4. Freeze risks

**4.1 Statement termination (F1).** Decide whether a statement must end at a newline, `;` or `}`.
Recommendation: yes, before the freeze. It costs nothing in existing Oak code and is the only
tightening on this list that cannot be done later.

**4.2 Operator precedence.** Freeze it as implemented, and put the table in the spec, which today
has only prose (`parser/parser.go:1333-1347`, `:1490-1514`):

| Level, loosest first | Operators | Notes |
| --- | --- | --- |
| 1 | postfix `?` | the scrutinee is the whole expression to its left |
| 2 | `\|>` | left |
| 3 | `\|\|` | left |
| 4 | `&&` | left |
| 5 | `==` `!=` | left |
| 6 | `<` `<=` `>` `>=` | left; `a < b < c` parses and fails in the checker |
| 7 | `+` `-` `\|` `^` | left |
| 8 | `*` `/` `%` `&` `<<` `>>` | left |
| 9 | prefix `-` `!` `^` `&` | |
| 10 | call `(…)` | not across a line break |
| 11 | `.` and `[…]` | `[` not across a line break |

Not a C trap: bitwise operators bind tighter than comparisons. Three decisions remain:
(a) shifts bind tighter than `+`, so `a << 1 + 2` is `(a << 1) + 2`, unlike C, Rust and Zig; keep,
and state it. (b) Make comparison chains a parse error rather than a type error. (c) `try` takes the
whole expression; if `try` is ever allowed as an operand that reading is frozen, so decide now
whether it should bind as a prefix operator.

**4.3 `?` and `|`.** Sound as implemented. Freezing it means `|` in a bare arm is a separator
forever and or-patterns (`| .A | .B =>`) need a different spelling or a parenthesized form. Keep.

**4.4 Layout.** Recommendation: do not include indentation-delimited bodies in the 1.0 promise.
The project's own code does not use them (9 blocks in 5 example files), they cover three body
kinds, tab handling contradicts the design note, dedent is unchecked, the normalizer is quadratic,
and `oak fmt` cannot touch indentation. Adding layout later is compatible; removing or tightening
it later is not. If it stays: reject tabs in indentation, reject inconsistent dedent, cover every
block kind.

**4.5 Reserved words.** Reserved today (15): `type interface struct true false package import
while break defer unsafe fn pub try return`. Everything else is contextual and usable as an
identifier; I verified 67 words as both local and global names, including `if else for match let var const continue enum mut in as
is extern asm operator kernel effects forbids laws dispatch theorem protocol literals forall exists
order module open export where via`. Recommendation: reserve the control and binding words other
languages make users expect (`if else for match in as is let var const mut continue enum union`)
and use them for targeted messages; list the contextual words normatively.

**4.6 Literals.**
- `NrDDD` radix form: called canonical by the spec, used 0 times in the corpus against 531 uses of
  `0x`, and the cause of F7's `0r1` cases. Recommendation: remove it; keep `0x`, `0b`, add `0o`.
- One digit-separator rule for all forms; ASCII digits only; reject leading zeros in decimals.
- Decide whether `"…"` may contain a raw newline. Recommendation: no; that keeps unterminated-string
  errors on their own line, lets the formatter work per line, and leaves room for an explicit
  multi-line form.
- Escapes are `\n \t \r \0 \\ \" \xHH`. `\u{…}`, char or byte literals and raw strings can be added
  later, since `'` is illegal today; the corpus spells `u8(NN)` 1,903 times.
- Give `i64` a spelling for its minimum.

**4.7 Comments and doc comments.** The spec does not define comments. The scanner has `//` and
non-nesting `/* */` (2 uses in the corpus against 4,259 line comments). There is no doc-comment
syntax: `oak doc . add` prints `pub add: fn(u32,u32)->u32` and ignores the `//`, `///` and `/** */`
comments above it. Recommendation: specify `//`; drop block comments or make them nest; adopt the
Go convention (the `//` lines directly above a declaration) so no new token is frozen.

**4.8 Separators and trailing commas.** Accepted in record literals and struct fields; rejected in
call arguments, array and typed-array literals, parameters, type arguments, type parameters.
Allowing them everywhere is additive. Requiring `,` or a newline between record type fields is a
tightening; do it now.

**4.9 Attributes.** There is no general syntax; the surface is a closed set of clauses
(`(kernel)`, `(section: "…")`, `(measured: lo, hi)`, `(threadgroup)`, `struct(packed)`, `operator(+)`,
`export("sym")`, `effects {}`, `forbids {}`, `laws {}`, `dispatch {}`). `@` and `#` are illegal
characters, so a general form remains possible. Keep them illegal and document the clause order (#113).

**4.10 Imports.** `import("host")` and `import(host)` are the same statement; the corpus has 121
quoted and 67 unquoted, the latter almost all `import(std)` (36) and `import(testing)` (30). Pick one
spelling per meaning: either quoted always, or unquoted reserved for the built-in flat surfaces and
rejected otherwise. The parser also accepts `import` in any expression position; make that a parse error.

**4.11 Duplicate and superseded spellings (question 6).** Still accepted:

| Spelling | Corpus use | Recommendation |
| --- | --- | --- |
| `->` in match arms | 4, against 557 `=>` | remove |
| `->` as a declaration's return (`f: (a: u8) -> u8 = a`) | 24, against 1,831 `:` | remove; keep `->` for function types |
| colon-less definition `add(l: u32, r: u32): u32 = …` | 0 | remove |
| `fn name(…)`, `fn [T] name(…)`, bare-expression `fn` body | 58, mostly receiver methods | keep only the receiver-method form, or give methods an identifier-first spelling |
| prefix `type Name: type =`, `interface Name: interface =` | not counted | remove |
| untyped `fn(a, b) { … }` with parameters defaulting to `i32` | 0 | move to REPL mode |
| leading `\|` on an inline ADT; bare `Some(x)` patterns | not counted | decide, then document |

`Type::Case`, `import io`, `package a/b` and `*T` are already rejected; the sentence about
`Type::Case` in §1 can go. `VARIABLE_SYNTAX.md` still says uninitialized variables are `NULL` and
that type checking is not implemented.

**4.12 Other surfaces that freeze as they are.**
- `X: type = Name` is an alias when `Name` is a type and a one-variant sum otherwise (known decision (b)).
- Lowering temporaries are spellable (F19).
- Case is semantic (F15).
- The policy for BOM, lone CR, NUL, bidi controls and identifier normalization (F10, F11).

## 5. Gaps against what a 1.0 user expects

| Gap | Can it follow 1.0 compatibly? |
| --- | --- |
| A grammar in the spec (lexical rules, EBNF, precedence table) | No: it defines what is frozen |
| Syntax errors with a file, line, column and code | Yes, but it blocks ordinary use (F2) |
| A real formatter, `--check`, stdin, editor formatting | Yes, if formatter output is excluded from the promise |
| Doc comments shown by `oak doc` and hover | Yes, with the comment-above-declaration convention |
| Byte or char literals, `\u{…}`, raw or multi-line strings | Yes, provided F1 and the string newline rule land first |
| Or-patterns, negative literal patterns | Yes; both are parse errors today |
| Trailing commas in every list | Yes |
| Layout bodies for every block kind | Yes, if layout is not frozen now |
| A shebang line for `oak file.oak` | Yes; `#` is illegal today |
| Recovery that yields one diagnostic per mistake | Yes |

## 6. Debt and maintainability

- `parser/parser.go` is one 5,619-line file with at least nine hand-written forward scans that
  decide what a construct is. Each is a separate copy of delimiter matching; each was a cliff and
  is now a quadratic risk.
- More than twenty call sites assemble scanner, layout and parser by hand. Seven omit layout:
  `lsp/server/server.go:551`, `:586`, `:763`, `:815`, `:831`, `:865` and `compiler/module_tidy.go:176`
  (also `repl/session.go:186`). A layout-style file is read differently by those tools.
- Dead code: the branches for identifiers that begin with `.` (`parser/parser.go:575`, `:667`,
  `:4553`); `attachPendingTrivia` and `collectTrailingTrivia`; `pendingTrivia` grows for the whole
  file and is never read.
- `parseExpression` signals "nothing here" and "error" with the same nil. Every caller has to know
  which one it wants; F3 and F4 are the callers that got it wrong.
- `ast.String()` is not concrete syntax and is not nil-safe, so there is no parse, print, parse
  round trip, which a formatter needs.
- Missing tests: one that parses the spec's examples; one that parses every `examples/**/*.oak`; a
  scaling test; the fuzzers are in an unmerged PR. Tab acceptance and statement juxtaposition are
  pinned by tests rather than by the spec.
- The Lean models for this area are not connected to the code. `Oak.Layout` proves balance for an
  abstract stream of push and pop events and leaves the indentation trigger "pending";
  `Oak.StatementBoundary` proves a property the parser does not have (F1); `source/utf8.go` is a
  hand transliteration of `Oak.Utf8Validity`.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| SF-01 | Require a statement separator | F1, F7 | A statement that begins on the line where the previous one ended, without `;`, is a coded parse error at its first token, in blocks and at file scope. `parser/statement_separator_test.go` rejects `x: i32 = 1 y: i32 = 2`, `c: i32 = a b`, `a: u32 = 1u32`, `a: u32 = 0r1`, `import(math) as m`; accepts `x = 1; y = 2`. Every file in `stdlib/ lib/ examples/` parses unchanged. Re-running the deletion study on `$WORK/mut/prog.oak` leaves no survivor that both passes vet and changes behavior. | M | P0 | none |
| SF-02 | Carry parser ranges and codes to the CLI and LSP | F2 | `oak vet typo1.oak` prints one `error[OAK-P1001]: typo1.oak:L:C: …` line per diagnostic in single-file and package mode; LSP ranges equal the parser's; one case per code `OAK-P1001`..`P1006` under `compiler/testdata/diagnostics`. | S | P0 | none |
| SF-03 | Merge #822 and strengthen its oracle | F3, F4 | #822 merged. `FuzzParse` also asserts: no diagnostics implies no nil child in the tree; diagnostics imply `String()` does not panic. Seeds `return ,`, `T: type = u32 where ,`, `fn f(): i32 ,` each produce a diagnostic. | M | P0 | none |
| SF-04 | File mode: no REPL directives, declarations only at file scope | F5, F6 | In file mode `:exit` and a top-level expression or assignment are coded errors; `oak vet` fails on `j08.oak` and `j11.oak`; the REPL keeps both; "unknown REPL command" cannot appear in `oak vet` output. | S | P0 | none |
| SF-05 | Normative lexical grammar, EBNF and precedence table | F13 | `10-syntax.md` defines source text, comments, identifiers, keywords and contextual words, every literal form, the precedence table, statement termination and an EBNF. A test parses every `oak` block in `docs/spec` (fragments marked as such). `STABILITY.md` gains rows for these surfaces. | M | P0 | decisions in §8 |
| SF-06 | Numeric literal rules | F7, F14 | A digit-initial run of digits and letters is one token and is rejected when malformed (`1u32`, `0r1`, `1r0`, `1e`, `1.5f`). One separator rule in every form. ASCII digits only. `i64` minimum expressible. Table test `scanner/number_forms_test.go`. | S | P0 | Q3, Q4 |
| SF-07 | Source text policy | F10, F11 | Named diagnostics for a BOM, a lone CR, bidi controls, ZWJ/ZWNJ in identifiers, raw NUL and non-NFC or non-ASCII identifiers (per decision). Illegal-character messages name the code point. One test per case. | S | P0 | Q4 |
| SF-08 | Remove superseded spellings | §4.11, F17 | Each removed form is a parse error that names the replacement; the corpus is migrated; the six stale examples are rewritten; CI parses every `examples/**/*.oak`. | M | P0 | Q5 |
| SF-09 | Layout: exclude from 1.0, or finish it | F10 | Either `STABILITY.md` marks layout "direction" and `oak vet` notes each synthetic brace, or tabs and inconsistent dedent are rejected and every block kind has a layout form. | S or L | P0 | Q2 |
| SF-10 | Complete the line-break rule | F12 | A line that begins with `{`, `&` or `^` after a complete expression starts a new statement; `e01.oak` parses; §4a and its model are updated. | S | P0 | SF-01 |
| SF-11 | Bound the front end's work | F8, F9 | A tree-depth limit yields one diagnostic in under 1 s for `030_parens_3000000`, `035_unary_2000000` and `075_long_dot_chain`. Parsing stops after a fixed number of syntax errors. `parser/scaling_test.go`: time(2n)/time(n) below 2.5 for the eight generators in F8. | M | P0 | none |
| SF-12 | Reserve future keywords | §4.5 | The decided words are rejected as identifiers with a targeted message; a grep shows no use in the corpus. | S | P0 | Q10 |
| SF-13 | Unspellable generated names; `__` rejected by the lexer | F19 | `return__done: Bool` is rejected at the identifier in both modes with the reserved-identifier code. | S | P0 | none |
| SF-14 | Variant capitalization | F15 | A lowercase variant name is rejected at its declaration; one definition of "uppercase" serves declarations, `.x` and patterns. | S | P0 | Q9 |
| SF-15 | Trailing commas; separators between record fields | §4.8 | Every comma list accepts one trailing comma; `struct { x: u32 y: u32 }` is rejected. | S | P1 | none |
| SF-16 | Doc comments | §4.7 | The parser attaches the comment block above a declaration; `oak doc` and LSP hover print it. | M | P1 | SF-05 |
| SF-17 | A formatter | F16 | `oak fmt` re-indents and normalizes spacing, keeps comments, is idempotent and AST-preserving on every `.oak` file in the repository; `--check`, stdin, LSP formatting; `oak fmt -l stdlib lib examples` is empty in CI. | L | P1 | SF-01, SF-08, SF-16 |
| SF-18 | Error recovery | F18 | Statement-level synchronization. The twelve typo cases yield one diagnostic each (two for the two-error case) on the edited line. `peekError` reports the token it tested; messages say "identifier". | M | P1 | SF-02, SF-04 |
| SF-19 | One front-end entry point | §6 | A single `Parse(file, mode)` used by the compiler, modules, LSP, `mod tidy`, prove and asm; a lint test forbids `parser.New(scanner.New(` elsewhere. | S | P1 | none |
| SF-20 | Executable front-end specification in Oak | §10 | Token classes, the layout decision and the statement boundary are Oak functions with `oak prove` theorems; CI compares the Go front end with them on the fuzz corpus. | L | P1 | SF-05 |
| SF-21 | Byte literals, `\u{…}`, or-patterns, negative literal patterns | §5 | Specified and tested; each is additive. | M | P2 | SF-05 |

## 8. Open questions for the maintainer

1. **Must statements be separated by a newline or `;`?** Recommended: yes (SF-01).
2. **Is indentation-delimited layout part of the 1.0 promise?** Recommended: no; brace style is the
   1.0 surface and layout stays "direction".
3. **Keep the `16rFF` radix form?** Recommended: remove; `0x`, `0b`, `0o`.
4. **What may source text contain?** Recommended: ASCII digits only; reject bidi controls, lone CR
   and raw NUL everywhere; ASCII identifiers for 1.0 (nothing in the corpus needs more), or UAX #31
   with NFC and without ZWJ/ZWNJ; a leading BOM is skipped, any other is an error.
5. **Which duplicate spellings go?** Recommended: all of §4.11 except the receiver-method `fn` form.
6. **Top-level statements in files?** Recommended: declarations and imports only.
7. **May `"…"` contain a newline?** Recommended: no.
8. **Block comments and doc comments?** Recommended: `//` only (or nesting `/* */`); the comment
   block above a declaration is its documentation.
9. **Are variant names required to be capitalized?** Recommended: yes, checked at declaration.
10. **Which words are reserved now?** Recommended: the list in §4.5.
11. **Is formatter output covered by the 1.x promise?** Recommended: no, and say so in `STABILITY.md`.
12. **One import spelling?** Recommended: quoted paths; unquoted only for `std` and `testing`.
13. **`try` precedence?** Recommended: decide before `try` is allowed in operand position; I would bind it as a prefix operator.

## 9. Outside my scope

- **Phases after the parser hang on inputs the parser handles in milliseconds** (`oak vet`, more
  than 20 s each): `x: Option[Option[…]]` 10k deep (80 KB); `x := {a: {a: …}}` 10k deep;
  `T: type = { a: { a: … } }` 10k deep; `x: [][]…u8` 100k deep; `[1][1]…u8{}` 100k deep;
  `while c {` nested 100k (10k takes 13.5 s); `1 + 1 + …` with 262k terms; 150k `x = 1;` statements in one function.
- **`compiler.(*syntaxVisitor).walk` overflows the stack** on deep trees (F9).
- **`oak run j06.oak` shows a C compiler warning** from the generated C (`b  ;`, `-Wunused-value`); relevant to #826.
- **LSP helpers and `oak mod tidy` parse without layout** (§6).

## 10. Verification direction (coordinator update 1)

Three Lean files touch this area: `Oak.Layout`, `Oak.StatementBoundary`, `Oak.Utf8Validity`.
None is checked against the Go code, and one states the opposite of what the parser does (F1).
A native replacement needs:

1. **An executable specification in Oak.** The UTF-8 validator already exists as `stdlib/utf8.oak`.
   Token classification, the layout decision (previous line, column, pending header) and the
   statement boundary are small total functions over bytes and small enums.
2. **Proof forms the current tools lack.** `forall` enumerates at most 65,536 values per binder.
   Front-end properties are over sequences: every well-formed 1 to 4 byte sequence (2^32 cases)
   needs the bit-level decider rather than enumeration, and "balanced for every token stream" needs
   induction over a list or a stated small-scope bound. `oak prove` needs one of those to replace
   `render_balance` and `render_preserves_source_order`.
3. **A link to the implementation.** Until the front end is itself Oak, the link is a differential
   test: the Go scanner, layout and parser against the Oak specification on the fuzz corpus (SF-20).
   The first properties worth stating are the ones this review found false or unstated: a token on
   the same line never begins a statement; no input byte is outside every token; no token is
   outside every node or diagnostic; layout time is linear.
