# Language design freeze: the decision register

Reviewer `language-design-freeze`. Snapshot `specification` @ `6152059b` (`$OAK`); re-checked with `$OAK_HEAD`
(`40d236d3`). Written 2026-11-29.

**Principle applied:** 1.0 needs a decision only on what cannot be added or changed compatibly later. Each
register row therefore ends in one of three verdicts: **D** (decide before 1.0), **A** (additive later; need not
gate), **O** (out of scope for 1.0; say so in the release notes).

**Probes.** 176 probe programs are in
`probes/language-design-freeze/p/`
(named `a01_if.oak` … `x01_ctor_widen.oak`); the runner is `pr.sh` one directory up
(`pr.sh <name> [build flags]` builds with both compilers into separate caches and runs the binary). A probe id in
this report (for example `b13`) names the file `p/b13_*.oak`. **Every probe gave the same result at the snapshot
and at head** except the wording of one parse error (`f10`, `j07`: "expected `->`" became "expected `=>`").
So every finding below is "reproduces at head" unless marked.

## Bottom line

- The semantic core is small and mostly coherent. The **accepted grammar is much larger than the documented
  one**, the formatter does not canonicalize, and the corpus uses one dialect only (2,768 identifier-first
  declarations with `:` returns against 20 with `->`, 0 colon-less, 0 layout-style bodies; 146 `=>` arm lines
  against 4 `->`; 0 radix literals although the spec calls them canonical). Removing the rest now costs almost
  nothing. After 1.0 it is frozen.
- **No future keyword is reserved.** A program that names a function `if` and variables `for`, `else`,
  `continue`, `match`, `let`, `const`, `mut`, `loop`, `in` compiles and runs. The proof vocabulary (`requires`,
  `ensures`, `invariant`, `ghost`, `lemma`) is equally free. This is the cheapest and most urgent freeze item.
- **There is no experimental marker and no enforced language version.** `oak 99.0.0` in `oak.mod` builds; an
  `experimental` line is an unknown directive. Without both, "frozen" cannot be scoped and the first new keyword
  or new strict-profile warning after 1.0 is a breaking change.
- `STABILITY.md` marks seven surfaces frozen. Six are contradicted by their own chapters or by behavior (the
  integer row holds for the operators), and about thirty language surfaces (`try`, `return`, `while`, function literals, refinements, theorems, floats, literals, the
  entry point, traps) have no row at all.
- The verification direction needs three decisions before the syntax freezes: reserve the contract words, say
  whether a theorem is callable code (today it is, which rules out non-executable quantifiers forever), and make
  the prover and the program agree on integers (they do not: 64-bit against 32-bit `int`).

---

## 1. Scope covered

**Read in full:** `docs/spec/00-constitution.md`, `05-ergonomics-and-cost.md`, `10-syntax.md`, `20-types.md`,
`25-type-inference.md`, `30-adts-patterns.md`, `85-discipline.md`, `STABILITY.md`; `docs/SYNTAX_DIRECTION.md`,
`docs/LANGUAGE_MODEL.md`; notes `language-features-2026-09`, `os-language-requests-2026-09`,
`ml-language-requests-2026-09` (+ round 2), `hypervisor-port-feedback-2026-09`, `tigerbeetle-2026-09`,
`dbs-feedback-2026-09`, `codec-fusion-lessons-2026-09`, `authoring-surface-simplification-2026-09`.
**Read in part (headings plus the sections that bear on a decision):** `35-pattern-analysis.md`, `40-records.md`
(§6b, §8–§11), `50-borrowing.md` (§7, terminal obligations), `55-parallelism.md` (§1–§2), `83-modules.md` (§1–§4,
§6, §9, §11–§12), `125-verification.md` (§1–§2a, §4.1, §7), `112-protocols.md` (terminal text),
`92-ffi.md` (§2.3, §2.9.1), `110-testing.md` (discovery), `STATUS.md` (rows on interfaces, methods, composition),
`ml-feedback-2026-09` (tiers 0, 1, 5, 8, 9), `roadmap-authority-resources.md` (§6, §7, §11, open decisions).
**Code read:** `token/token.go` (keyword table), `parser/parser.go` (contextual words, the head diff),
`modules/manifest.go` (the `oak` directive), `compiler/declaration_contract_test.go`,
`compiler/syntax_contract_test.go`, `typechecker/spec_syntax_docs_test.go`.
**Ran:** 176 probes through `oak build` and the binaries, `oak prove`, `oak vet`, `oak fmt`, `oak test`, three
manifest probes, one two-package module, and corpus counts over the 185 `.oak` files of `stdlib`, `prove`,
`spec`, `examples`, `benchmarks` (47,860 lines). Read-only `gh issue view` for #48, #50, #80, #91, #107, #108,
#110, #113.
**Consolidated:** the "Freeze risks" and "Open questions" sections of twelve finished reviews (the eleven named
in my assignment plus `effects-discipline-memory.md`, which was present).
**Not done:** `60-effects-allocation.md` and the bulk of `50-borrowing.md` and `83-modules.md` were not read line
by line (their owners' reviews were used instead); no probe of generic packages, sealing, nested modules,
kernels, `order` blocks, measured constants, SIMD or assembler units; Lean models not opened; the standard
library's API naming is deliberately left to the library synthesis.

## 2. What is solid (each line is backed by a probe)

- Operators: Go precedence including bitwise (`d19`: `x & mask == 4` is `(x & mask) == 4`), total wrapping
  arithmetic in the operand width (`b05`), truncating signed division (`n09`), mixed signedness refused (`b06`),
  no integer-to-`Bool` conversion (`n07`).
- Matching: exhaustiveness with a named counterexample (`i07`), wildcard arms (`u03`), a misspelled variant is
  an error and not a binding (`g01`), statements inside braced arms (`k01`, `a06`).
- Scoping: no shadowing of locals, parameters, globals or function names (`a08`–`a11`); sibling blocks may
  reuse a name (`a12`).
- Control: `while`, `break`, early `return` from a loop (`a04`), `defer` in reverse order after the block's
  value (`w02`), `try` over a `Result` (`w01`).
- Functions: function values and typed literals (`c01`); the one justified capture shape, including a captured
  view (`c02`, `j09`); stored capturing closures refused with a precise diagnostic (`c03`, `OAK-T0401`).
- Generics: const parameters with inference from an array length (`c23`, `q02`), record-shape constraints
  (`c13`), operator definitions (`c10`), `derive.equal/compare/hash` over unsigned fields (`c21`).
- Proof surface: refinement construction traps (`e03`); `oak prove` reports decided, refuted with a
  counterexample, and open (`e01`); a protocol projects a state type a theorem can name (`e07`); a quantifier
  over `u32` is refused by rule (`e09`). A warm `oak prove` on one theorem takes 0.19 s.
- Modules: private members are unreachable (`OAK-M0106`), unknown manifest directives fail closed (`m2`).
- Layout builtins and `static_assert` (`d11`, `l04`).
- Several targeted diagnostics are good: a third `|` in a conditional (`i08`), a tuple type (`d05`),
  `OAK-T0501` for a non-constant global initializer (`q01`).
- `Name := A | B` is now an ordinary value binding (`g02`, `f01`): the ambiguity the September audit called
  "the most serious" is gone.
- A syntax contract already exists: `compiler/testdata/syntax` (84 cases) with each spelling classified
  canonical or compatibility in `compiler/syntax_contract_test.go`, and a test that parses selected spec
  fences (`typechecker/spec_syntax_docs_test.go`). The freeze work can build on both.

---

## 3. Findings

### F1. No future keyword is reserved; fifteen words are, and the usual control-flow words are ordinary identifiers
**high · CONFIRMED · reproduces at head**

`token/token.go:77-93` reserves `type interface struct true false package import while break defer unsafe fn pub
try return`. Everything else is an identifier or a contextual word.

```oak
if: (x: i32): i32 = x + 1
match: i32 = 2
main: (): i32 {
  for: i32 = 3
  else: i32 = 4
  continue: i32 = 5
  let: i32 = 6
  const: i32 = 7
  mut: i32 = 8
  loop: i32 = 9
  in: i32 = 10
  if(for) + match + else + continue + let + const + mut + loop + in
}
```

```
$ pr.sh q05_kw_ident        -> build ok; run exit=55      (both compilers)
$ pr.sh q06_kw_ident2       -> build ok; run exit=136     (locals named theorem where protocol effects forall
                                                           async await yield requires ensures invariant ghost
                                                           lemma enum self as)
```

The converse is what a newcomer meets (`a01`, `a02`, `a03`):

```
if x > 2 { return 1 }          -> error[OAK-T1001]: 3:3: undefined variable: if
for i in 0..<10 { ... }        -> parse failed: ..
i == 5 ? { continue }          -> error[OAK-T1001]: 6:16: undefined variable: continue
```

Why it matters: after 1.0, making any of these a keyword breaks valid programs, so `if`/`else`/`match`
(the September audit's own proposal, §6), `for`/`in` (§8), `continue`, `const`, and the contract vocabulary
could never be added. None of these words is used as a declared name anywhere in the 185-file corpus, so
reserving them today breaks nothing.

### F2. Interface constraints and receiver methods do not work end to end
**high · CONFIRMED · reproduces at head**

```oak
I: interface = fn (self) m(x: i32) -> i32
Thing: type = | One | Two
fn (s: Thing) m(x: i32) -> i32 { x + 7 }
use[T: I]: (s: T): i32 = s.m(1)
main: (): i32 { thing: Thing = .One
  use(thing) }
```

```
$ pr.sh c15_iface_adt
error[OAK-T1201]: 6:29: function expects 1 arguments, got 2        (three times: template and each instance)
```

- A generic body cannot call the interface's method through `T: I` (`c15`). The only test of the mechanism
  uses bodies that return a constant (`compiler/declaration_contract_test.go:46-70`: `fn [T: I] use(s: T) -> i32 { 7 }`).
- A struct with a matching method does not satisfy the interface (`c08`: `OAK-T0104 … Sq does not satisfy T: Shape`).
- A method on a struct can be declared and not called (`c09`: `v.sum()` gives "function expects 0 arguments,
  got 1"); only sum-type receivers work (`c09b`), which is what `STATUS.md` row "Methods on ADT receivers" says.
- A method argument does not take a literal's type (`c16`: `thing.m(1)` gives "expected i32, got int").
- Corpus: 0 interfaces and 0 methods in `stdlib`; all 22 interface declarations and 3 methods are in
  `examples/` in pre-v1 syntax.

Why it matters: `interface` is a reserved word and `10-syntax.md` §9 presents interfaces as one of two
constraint forms. Shipping them at 1.0 freezes a form nobody has used; taking them out later is breaking.

### F3. The ad-hoc polymorphism that does work is undeclared duck typing through operator bindings
**high · CONFIRMED · reproduces at head**

An unconstrained generic is checked per instantiation, and an `operator(<)` binding is found there:

```oak
import("sort")
Key: type = struct { k: u32, tag: u32 }
operator(<) key_less: (a: Key, b: Key): Bool = a.k < b.k
main: (): i32 {
  xs: [3]Key = [Key { k: 3, tag: 30 }, Key { k: 1, tag: 10 }, Key { k: 2, tag: 20 }]
  sort.sort_span(span(&xs))
  i32_bits_u32(xs[0].tag + xs[2].tag)
}
```

```
$ pr.sh r01_sort_op      -> run exit=40 (sorted by k)
$ pr.sh r02_sort_noop    (same program without the operator line)
error[OAK-T1103]: <stdlib>/sort.oak:29:34: operator < requires numeric types, got Key and Key     (7 such lines)
```

So a generic function "requires ordering" only by using `<`; the requirement is not in its signature, the
error is located in the callee, and it names the mangled instance (`c07`: `function biggest_Point`). Equality
is built in for records and sums (`c07`); hashing has no operator, so a generic table takes a function
parameter (`c22`) or a field-name convention. There is no overloading: a second declaration of a name silently
replaces the first (`c18`, `c19`). This corrects `stdlib-core.md` F7 ("there is no comparator or key form"):
the operator binding is that form; the diagnostic and the missing declared requirement are the defects.

Why it matters: this is the model the standard library's generics will be frozen with. It has to be chosen on
purpose and written down (Register A, row 2).

### F4. `try`, the checked builtins and `derive.compare` find `Result`, `Option`, `Overflow` and `Ordering` by spelling
**high · CONFIRMED · reproduces at head**

```
$ pr.sh w01_try_ok           -> a user-declared `Result[T, E]: type = | Ok: T | Err: E` works with try (exit 52)
$ pr.sh i03_try_alias        -> variants named Success/Failure: "variant Err not found in ADT Result"
$ pr.sh i02_try_optional     -> a user `Optional[T]`: error[OAK-M0401] … read as spelled, Result[…] or Option[…]
$ pr.sh i04_checked_noresult -> `r := u32_checked_add(u32(1), u32(2))` with no Result declared:
    program.c:486:1: error: type specifier missing …
    486 | OAK_CHECKED_ARITHMETIC_NEEDS_RESULT_AND_OVERFLOW(u32_checked_add);
$ pr.sh i05_std_names        -> with import(std): declaration "Option" conflicts with a standard library export
```

The language's own forms depend on library names that the library plans to change (`Option` to `Optional`,
`75-standard-library.md` §17). Whichever name `try` reads at 1.0 is frozen, and a program may today supply its
own `Result`. Why it matters: a language form resolved by spelling cannot later be moved to identity without
breaking programs that declare their own types.

### F5. The integer literal default has three meanings
**high · CONFIRMED · reproduces at head** (re-verifies `type-system.md` F3, F4 and `targets-rv64-cross.md` F1)

```
$ pr.sh b01_int       x := 5; y: i32 = x     -> error[OAK-T1101]: variable y: expected type i32, got int
$ pr.sh b02_int2      x: int = 5; u: uint = 7; p: uptr = 9
                                             -> program.c:484:5: error: use of undeclared identifier 'oak_int' …
$ pr.sh u01_byte_rune b: byte = 65; r: rune = 955
                                             -> program.c:476:23: error: unknown type name 'oak_byte' …
$ pr.sh b03_intwidth  x := 2147483647; y := x + 1; y < 0 ? 1 | 0      -> run exit=1   (32-bit wrap in the binary)
$ oak prove p/e01_theorem.oak
refuted   int_wrap: counterexample (no parameters)                    (the same body: 64-bit in the prover)
```

`int_wrap: theorem () { x := 2147483647; y := x + 1; y < 0 }` is refuted by the prover and true in the built
program. Corpus use of `int`, `uint`, `uptr`, `ptr` as annotations: 0. Use of `x := <integer literal>`: 0
(8 `:=` bindings in total against 8,323 typed ones). Why it matters: the default literal type is part of every
program's meaning and of every theorem's; today a proved statement about it is false in the binary.

### F6. `STABILITY.md` has no row for most of the language, and six of its seven frozen rows are contradicted by their own chapter or by behavior
**high · CONFIRMED** (document review plus the probes named in §4.6)

No row covers: `try`, `return`/`break`/`defer`/`while`, function literals and captures, function types,
variadics, list literals, string literals and escapes, evaluation order, quantifiers, pipeline and accessors,
uniform call syntax, operator definitions, `laws`, const parameters, refinement types, `theorem`, interfaces,
methods, literal typing, `unsafe` blocks, zero initialization, atomics and the memory model, `f32`/`f64`
arithmetic (the only float row is "beyond `f32`/`f64` arithmetic"), `u128`, the entry point, traps, comments,
layout-delimited blocks. Detail per frozen row is in §4.6.

### F7. No mechanism marks a surface experimental, and the `oak` language-version line is parsed and never read
**high · CONFIRMED · reproduces at head**

```
m1/oak.mod:  module example.com/m1 / oak 99.0.0            -> Built m1
m3/oak.mod:  module example.com/m3            (no oak line) -> Built m3
m2/oak.mod:  … / experimental closures
error[OAK-M0112]: …/m2: oak.mod:3: unknown directive "experimental"
```

`modules/manifest.go:142-152` validates and stores `Manifest.Oak`; `git grep` finds no reader outside tests
("informational in v1", `83-modules.md:231`). `oak mod init` writes the constant `oak 0.1.0`
(`internal/modcmd/manifest.go:44`). The compiler has no feature flag (`grep -i experimental` over the CLI,
`compiler`, `modules`, `parser`, `typechecker` finds two code comments). Proposal in §4.7 and §4.8.

### F8. The parser accepts many spellings the spec does not teach, and `oak fmt` rewrites none of them
**high · CONFIRMED · reproduces at head**

```
$ pr.sh f05_fn_forms   -> exit 7: seven spellings of one function all accepted
    a: (x: i32): i32 = x + 1        b: (x: i32) -> i32 = x + 1      c(x: i32): i32 = { x + 1 }
    fn d(x: i32): i32 = x + 1       fn e(x: i32) -> i32 { x + 1 }   f: (x: i32): i32 { x + 1 }
    g: (x: i32): i32 ⏎ (indented body)
$ pr.sh f02_arrow_arm      `| .Red -> 1`         accepted (10-syntax.md:26: "`->` is not a match-arm spelling")
$ pr.sh f03_bare_variant   `| Red => 1`          accepted (bare capitalized pattern, undocumented)
$ pr.sh g03_payload_default_pos  `| Less: i8 = 5` accepted; `.Less` then "requires a payload of type i8"
$ pr.sh f06_payload_default      `| Less: i8 = -1` (the spec's own example, 30-adts §3) -> parse error
$ pr.sh g14_variant_coloneq      `| Less := 5` and `| One: 1` accepted; `.Less`, `.One` then take no payload
$ pr.sh f07_newtype / g04  `UserId: type = u32`  accepted; no value of it can be made
$ pr.sh i01                `Fail: type = Bad`    accepted as an alias of an unknown type; `.Bad` not found
$ pr.sh b11 / o01 / n04    0xFF, 0b1010, 16rFF, 1_000_000 accepted; `017` is decimal 17;
                           `0o17` lexes as `0` then `o17` ("undefined variable: o17")
$ oak fmt o03_fmt_copy.oak -> output identical to input (fn form, `->` arm, bare variant, radix literal kept)
```

`compiler/syntax_contract_test.go` classifies ten further spellings as "compatibility" (legacy `->` arms,
`type Name: type =`, `interface Name: interface =`, brace ADT declarations, `[N]T{…}` typed literals, anonymous
`struct {…}` values, record composition, lowercase `bool`, REPL directives inside program files, and function
literals, which `10-syntax.md` §3c specifies) and four function forms as canonical. At head the parser comment reads "The canonical match arrow is =>. The parser
also accepts ->" and the lookahead limits (4,096, 512, 256, 64 and 16 tokens) were replaced by unbounded scans,
so telling a declaration from an expression now needs unbounded lookahead.

Corpus (185 files): identifier-first with `:` result 2,768; with `->` result 20; colon-less 0; `fn name(` 50
(all in `examples/`); brace bodies 1,799, expression bodies 912, layout-style bodies 0; brace `while` 1,376,
layout `while` 0; `=>` arm lines 146, `->` 4 (in `examples/`); `.Variant` patterns 137, bare 0; `0x` literal
lines 1,125, radix `NrDDD` 0. Why it matters: what the parser accepts at 1.0 is the frozen grammar.

### F9. Case is significant for variants and patterns and is not enforced at the declaration
**medium · CONFIRMED · reproduces at head**

```
$ pr.sh f08_case_sensitivity     color: type = red | green   (accepted)   c: color = .red
error[OAK-T0000]: field accessor .red requires a unary function context, got color      (no position)
```

`.Upper` is a constructor and `.lower` a field accessor (`10-syntax.md` §12); in a pattern a bare capitalized
name is always a variant (`g01`) and a lowercase one a binding. Type names may be lowercase (`point`, `color`
are accepted). The rule exists only in the parser's behavior, and enforcing it after 1.0 rejects programs.

### F10. A non-unit result can be dropped silently in both profiles
**high · CONFIRMED · reproduces at head** (re-verifies `stdlib-crypto.md` F2/R2 at the language level)

```oak
might_fail: (x: i32): Bool = x > 0
compute: (x: i32): i32 = x * 2
main: (): i32 {
  might_fail(0 - 1)
  compute(4)
  0
}
```

```
$ pr.sh h06_unused_result                    -> Built (the only signal is a C compiler warning that names __inl1_arg0)
$ pr.sh h06_unused_result --profile strict   -> Built
$ oak vet p/h06_unused_result.oak            -> no recorded assumptions
```

`OAK-D0104` is "planned" (`85-discipline.md:243-247`). The strict profile rejects every warning
(§7 of that chapter), so adding the rule after 1.0 rejects strict modules that compile today.

### F11. The default profile accepts a tail-recursive function whose stack use depends on the C optimizer, and rejects all other recursion
**high · CONFIRMED · reproduces at head** (re-verifies `optimizer.md` F5 and `effects-discipline-memory.md` F13)

```oak
count: (n: u32, acc: u32): u32 = n == 0 ? acc | count(n - 1, acc + 1)
main: (): i32 = count(3000000, 0) == u32(3000000) ? 0 | 1
```

```
$ pr.sh j03_tailrec            -> run exit=0
$ pr.sh j03_tailrec --opt 0    -> run exit=139 (SIGSEGV), build printed nothing
$ oak vet p/j03_tailrec.oak    -> warning[OAK-D0102]: tail recursion through [count] relies on tail-call elimination …
$ pr.sh j02_recursion          fact: (n: u32): u32 = n == 0 ? 1 | n * fact(n - 1)
error[OAK-D0101]: recursion through [fact] consumes stack frames without a static bound
  = note: the strict profile requires statically bounded stack depth        (this is the default profile)
```

`85-discipline.md:66-68` says tail calls "are required to cost no stack frame". Whether a program that records
`OAK-D0102` is a valid 1.0 program, and whether 1.0 has non-tail recursion at all, are language decisions.

### F12. Features marked frozen or landed have almost no use in the repository's Oak sources
**medium · CONFIRMED** (word counts over non-comment lines of every `.oak` file in the repository)

`while` 1,448 · `theorem` 298 · `try` 82 · `protocol` 29 · `where` refinements 6 · `forall`/`exists` 8 ·
`break` 3 (two in `stdlib/reduce.oak`, one syntax fixture) · `return` 1 (a syntax fixture) · `defer` 1 (a syntax
fixture) · `operator(` 2 (both syntax fixtures) · `|>` 2 · methods 0 and interfaces 0 outside `examples/`.
`STABILITY.md` promotes a surface to frozen when "a second project" has used it "for a release without a
change". `return` (landed 2026-09-21), `defer`, operators, the pipeline, methods and interfaces are not used by
the standard library, the prover or the specification's own Oak sources at all.

### F13. Forms the specification shows that the compiler rejects, or accepts and then fails in the C compiler
**medium · CONFIRMED · reproduces at head**

| Form | Spec | Probe and result |
| --- | --- | --- |
| Raw pointer `*T`, `p.* = v` | `10-syntax.md` §10, `LANGUAGE_MODEL.md` | `k08`: parse error "unexpected token in type expression: *" |
| A function that returns a function type | function types "appear anywhere a type does" (§3) | `c04`: C error "void function 'oak_pick' should not return a value" |
| Call through a function-typed field `s.run(ctx)` | `ml-language-requests…-round2` item 4 | `c06`, `c06c`: `OAK-T1202` "bind the field and call the value" (also with an effect row) |
| Widening "implicit and exact" for `f32` to `f64` and unsigned to wider signed | `20-types.md` §11.1, §11.3.4 | `b04`, `b15`: refused without the constructor (`x01`: `f64(x)`, `i64(b)` work), while same-signedness integers widen with none; the `b15` message names `__inl1_arg0` |
| Field default `retries: u8 = 3` | `40-records.md` §9 ("if supported") | `d14`: parse error |
| Unit value `()` | `()` is "the canonical surface spelling" (§2 of 20-types) | `n03`: `f: (): () = ()` parse error (`language-features` T8, open) |
| Anonymous record result type | `10-syntax.md` §8 "may be supported" | `d06`: parse error |
| `[N]T` with a named constant `N` | — | `d09`: "expected type u8[u32], got []int" |
| `static_assert` over a named constant | `40-records.md` §6b | `d13`: refused (only layout builtins and literals) |
| A failing `static_assert` | "a false claim fails the build" | `d12`: C error "declared as an array with a negative size" |
| Non-ASCII text before a hex digit | `10-syntax.md` §2a | `o04`: `s: string = "éa"` gives C error "hex escape sequence out of range" (`stdlib-text.md` finding 1) |
| `oak fmt --style=layout` or `explicit` | `10-syntax.md` §11 | `oak help fmt`: only `-l`, `-w` |

Each one is a small decision: implement, or reject in the checker and strike the text.

### F14. The entry point accepts any result type and is not validated
**medium · CONFIRMED · reproduces at head** (re-verifies `stdlib-hosted.md` F7 and `wasm.md` F5)

```
main: (): () { }             -> exit 0        main: (): u8 = 7              -> exit 7
main: (): i32 = 300          -> exit 44       main: (): Bool = true         -> exit 1
main: (): u64 = 4294967298   -> exit 2        main: (args: []string): i32   -> error[OAK-B0109] (unrelated borrow rule)
(no main at all)             -> ld: Undefined symbols … "_main"
```

`main: (): i32 = 256` exits 0 (`g13`): a failure status is reported as success. Probes `g05`–`g13`. Why it
matters: scripts will depend on whatever 1.0 does, and restricting the signature later is breaking.

### F15. `static_assert` and `theorem ()` overlap, and `static_assert` is decided by the C compiler
**medium · CONFIRMED · reproduces at head**

`static_assert(N * 2 == u32(8))` with `N: u32 = 4` is refused (`d13`); a failing layout assertion is a C
diagnostic (`d12`); the interpreter has no layout builtins (`40-records.md:348-349`). A parameterless theorem
can state the same constant relation and `oak prove` decides it (`125-verification.md` §4.1), but nothing ties
it to the build. Why it matters for the direction: a build-time assertion that only a C compiler can evaluate
does not exist on the `--link oak` path and is not part of the native proof story.

### F16. Four of the open issues cited against the frozen marks are stale
**low · CONFIRMED · reproduces at head**

`k03`: #48 is answered by `i32_bits_u32`. `k02`: #80's program passes (exit 0). `k04`: #110's checked,
saturating and trapping forms exist and work. `k01`: #50's own reproduction compiles; what remains is that an
unbraced arm cannot be an assignment (`a05`: "expected an expression, found '='"). #107 is half lifted: a view
in a local record works (`k06`), a view returned from a function works (`k05`); a `string` in a record, a
`string` payload and an array of views are refused (`d03`, `l05`, `l06`). The tracker is not a reliable list of
what blocks the freeze.

### F17. Diagnostics observed while probing
**low · CONFIRMED**

- "unknown REPL command: i32 (valid: exit, quit, help, …)" inside `oak build` parse errors (`c11`, `f04`,
  `f06`): REPL directives are parsed in program files.
- `%!s(<nil>)` in a type error (`i01`: "variant Err payload: expected Fail, got %!s(<nil>)"; also issue #91).
- `parse failed: ..` with no message for `for` (`a02`); `parse failed: @` for an attribute (`h04`);
  `parse failed: '; '` for a character literal (`b12`).
- A one-armed value conditional reports "expected next token to be '=>'" (`f10`); an assignment arm reports
  "expected an expression, found '='" (`a05`, `j07`).
- Generic errors surface per instantiation and at the template, three times for one mistake (`c15`).
- Runtime string `+` is reported as a borrow error (`d02`: `OAK-B0109`).

---

## 4. Freeze risks: the decision register

### 4.1 Reading the register

- **Today** is what the compiler does at the snapshot, with the probe id. Same at head unless noted.
- **Asked** is what the port feedback notes asked for.
- **Later?** says whether adding or changing it after 1.0 is purely additive.
- **Verdict** is D, A or O, with the reason and my recommendation.

### 4.2 Register A: the assignment's candidates

| # | Candidate | Today | Asked | Later? | Verdict |
| --- | --- | --- | --- | --- | --- |
| 1 | First-class functions, closures | Function values, typed literals, function types with effect rows work (`c01`). One capture shape is specialized away, views included (`c02`, `j09`); storing a capturing literal is `OAK-T0401` (`c03`, `c05`). A function-typed result fails in C (`c04`). | Resource fixtures (typed literals, landed); ml F4 (effect rows, landed); audit §13 (contracts on callable types) | General closures: additive. What a function *type* carries (effect row, regions, modes) is identity and is not. | **D** for function-type identity (C10, C11 below). **A** for stored closures. Reject function-typed results in the checker until they lower. |
| 2 | Ad-hoc polymorphism | F2, F3: templates checked per instantiation; operator bindings resolve there; record shapes are the only working constraint; `derive` generates named functions; no overloading. | `stdlib-core` F7 (record sort); audit §12 (one structural constraint mechanism); `05-ergonomics` shows `T: Ord[T]` | A constraint system is additive. Not additive: implicit structural satisfaction, instantiation-time checking as the meaning of an unconstrained generic, the home-package rule for operators. | **D.** Freeze "templates + operator bindings + `derive` + shape constraints" as the 1.0 model and say so in `20-types.md` §11.2 and `82-package-semver.md` (a generic body change can break callers). Take interfaces out of 1.0 (F2) unless they are made to work. |
| 3 | Methods, dot-call | Uniform call syntax works for free functions (`c09c`, chains). Receiver methods work only on sum types with typed arguments (F2). A field named `f` blocks `x.f()` by rule (§13.2). | ml O6 (`x.matmul(w).relu()`), answered by uniform call syntax | Removing methods later is breaking; adding is additive. | **D.** Ship uniform call syntax only; make `fn (r: T) m()` an experimental form. |
| 4 | Error handling | `Result`/`Option` are library ADTs; `try` binds or re-raises in tail-position blocks only (`w01`); name-keyed (F4); results droppable (F10). `?` is the conditional. | `language-features` T1–T15; the encoding rewrite | Widening where `try` is legal: additive. Moving from spelling to identity: breaking. | **D.** Core types become language items; settle `Option` or `Optional` before `try` is frozen; land the must-use rule. |
| 5 | Iteration | `while` only (`a02`). 1,345 hand-written `x = x + u32(1)` increments in the corpus (audit §2). | Audit §8 (allocation-free `for`); `85-discipline.md` §3 "structural iteration" planned | Additive only if `for` and `in` are reserved. `..` is not a token today. | **A**, after reserving the words (F1). |
| 6 | `break`, `continue`, labels, `return` | `break` (innermost) and `return` work (`a04`); no `continue` (`a03`); no labels. The lowering's names `return__value`, `return__done` collide with user names by the spec's own admission (`10-syntax.md:278-280`). | hypervisor 13 (early exit), landed | `continue` and labels: additive if reserved. | **A.** Reserve `continue`; reserve identifiers containing `__` for the compiler. |
| 7 | Match arms as statements (#50) | A braced arm takes statements (`k01`, `a06`); a bare arm is an expression (`a05`, `j07`). | os pilot #50 | Allowing a bare assignment arm later is additive. | **D, cheap.** Freeze "an arm is an expression or a block"; close #50; fix the parse error text. |
| 8 | Mutability | Every local, parameter (`a07`) and global (`d10`) is assignable; no `const`. A store into a by-value record parameter compiles and is lost (`u02`). Cross-package writes are impossible only because a qualified name is not an assignment target (`OAK-M0107` "geo is an imported package, not a value"). | os R2 (constants as C constants, inferred) | Immutable-by-default later: breaking. An optional `const` later: additive if the word is reserved. | **D.** Confirm mutable-by-default and by-value parameters in `20-types.md`; reserve `const`, `let`, `mut`, `var`; state the cross-package rule; add an `oak vet` report for a store into a by-value aggregate parameter. |
| 9 | Shadowing | None (`a08`–`a11`); sibling blocks may reuse (`a12`). | hypervisor 6; ml F5 | Allowing later is additive in the checker but the borrow checker is keyed by name (`borrowing-ownership.md` risk 9). Forbidding later is breaking. | **D.** Freeze "no shadowing" and settle the two exceptions `type-system.md` found (C26). |
| 10 | `int` = 32 bits everywhere | F5. | — | Not additive. | **D.** See C2, C3. |
| 11 | Implicit conversions | Integer widening within one signedness needs no constructor at assignment, argument, result and between operands (`b04`, `b14`, `x01`). Unsigned into wider signed and `f32` into `f64` need the constructor form `i64(b)`, `f64(x)` and are refused without it (`b04`, `b15`, `x01`). §11.1 and §11.3.4 call the constructor form "implicit" and do not state the difference. `u8 + u8` wraps before it widens (`b05`: 200 + 100 stored in a `u32` is 44). | hypervisor 1, 2 (done) | Removing a constructor-less widening later is breaking; adding one is additive. | **D.** Freeze what the checker does and write it into §11.1 and §11.3.4: which positions widen with no constructor, and which need one. Add an `oak vet` report for a narrow operation whose result is widened (the `OAK-T0701` pattern). |
| 12 | Checked arithmetic (#110) | Checked, saturating and trapping forms exist (`k04`); they need `Result` and `Overflow` by name (`i04`); operators wrap; a constant expression that overflows wraps silently (`b07`). | dbs #110; os R4 | An opt-in profile that rejects plain `+` is additive. Rejecting constant overflow later is breaking. | **D** for constant overflow (reject). Close #110. Decide whether the `{target}_{op}_{source}` family is the frozen spelling or audit §10's `trunc[u8](x)` replaces it; the names are user-redefinable today (C28). |
| 13 | Strings, characters | `string` is a validated view; `len` and `==` work; no indexing (`d01`), no `<` (`n10`), no runtime `+` (`d02`); no character literal (`b12`); `byte` and `rune` type-check and fail in C (`u01`); text cannot be stored in aggregates (`d03`, `l05`); a common literal fails in C (`o04`). | ml F1 (escapes, done); `stdlib-text` | Character literals, `\u{…}`, raw strings: additive (all parse errors today). Text in aggregates shapes every text API: not additive. | **D** for C15 and C37. **A** for character and Unicode escapes; `'` is free. |
| 14 | Tuples | None (`d05`, clear message); anonymous record results do not parse (`d06`). | hypervisor 8 ("covered, no tuple syntax") | Additive. | **O.** Say "named records are the multiple-result form". |
| 15 | Arrays, slices, multi-dimensional | `[N]T`, `[]T`, `[*]T`, `v[a:b]` (`d16`), `subslice(v, start, count)` (`d17`), nested arrays (`d18`); no view of a row (`d07`); no named constant as a length (`d09`). | os R11; ml 7.1 | More borrow forms and constant lengths: additive. The index rule and the `u32` length are not. | **D** for C1 and C24. **A** for the rest; fix the `d09` message. |
| 16 | Default and named arguments | Neither (`c11`, `c12`). A variadic tail exists. | — | Additive. | **O.** |
| 17 | Generic constraints, const generics | Const parameters on types and functions, inference, arithmetic lengths: work (`c23`, `q02`). A literal does not take a binder another argument solved (`j06`: "T bound to both u64 and int"). Explicit type arguments on shape-constrained functions are refused (`10-syntax.md:881-882`). | hypervisor 10; ml 7.1 (done) | Additive. | **A** for inference. Row 2 for constraints. |
| 18 | Compile-time evaluation, constants | Global initializers fold literals, arithmetic and conversions; a call is `OAK-T0501` (`q01`); no `const` declaration; a never-written scalar global is emitted `static const` (os R2, not probed). | os R2, R5; ml F19; tigerbeetle lesson 2 (constant relations asserted at compile time) | Additive. | **A.** One compile-time assertion form is a **D** (S8 below). |
| 19 | Macros, metaprogramming | None. `derive.*` and codec derivation are compiler-owned; generic packages are the functor. | — | Additive. | **O.** State that `derive` kinds are a closed, compiler-owned set. |
| 20 | Attribute syntax (#113) | No general form; `@` is an illegal token (`h04`). Per-feature clause words exist: `struct(packed)`, `(align: N)`, `export("s")`, `operator(+)`, `laws {}`, `effects {}`, `forbids {}`, `dispatch {}`, `section(…)`, `(measured: …)`, field tags. `30-adts-patterns.md` §11 and `LANGUAGE_MODEL.md` show `@wire.code(404)`, `@repr(u16)`. | dbs #113 | A general `@attr` is additive while `@` stays unused. | **D, small.** Reserve `@`; remove `@…` examples from normative chapters; list the clause words as the 1.0 forms; close #113 against the effects row. |
| 21 | Visibility | `pub`, `pub(opaque)`, private by default, sealed imports (`OAK-M0106` probed). The zero value of a foreign opaque type can be declared (`z: geo.Point`, exit 10). | — | Tightening is breaking. | **D** for C31. |
| 22 | Globals | Mutable statics, constant initializers only (`q01`), zero by default. | os R2 | Row 8. | Row 8. |
| 23 | Concurrency | No thread, task or async construct. `Atomic[T]` and ordered atomic builtins work (`h05`). `par.*` is conceptual ("Exact names and syntax are not frozen", `55-parallelism.md` §1). Nothing states data-race freedom. | hypervisor 11; dbs round 3 #8 | A thread construct is additive if its check is a whole-program effect and authority check on the spawned function; Oak compiles whole programs, so it can be. | **D, a statement only:** "1.0 defines single-threaded execution; threads created through the FFI are outside the safety promise except through `Atomic[T]`". Reserve `async`, `await`, `spawn`, `yield`. |
| 24 | Allocation, cleanup | No allocator in the language; owned arrays, caller spans, `Buffer[T]` inside `unsafe`; `defer` is block-scoped and static (`w02`; 1 use in the corpus); no destructors. | ml tiers 4, 9; tigerbeetle 10 | Implicit drop later changes the meaning of every resource type: not additive. | **D.** "No implicit drop in 1.0; `defer` is the cleanup form; a terminal obligation is declared by the resource's protocol" (C13). |
| 25 | `unsafe` | `unsafe { }` works (`g12`) and is required for `c.own`, `c.borrow*`, `c.fn_at`, `c.msg_send`, writable disjointness; not for extern calls, asm units or machine intrinsics (`effects-discipline-memory.md` F8, F19). No raw pointers (`k08`). | — | Requiring `unsafe` for more operations later is breaking. Raw pointers are additive. | **D** for the list of operations (C35). Fix §10's example. |
| 26 | FFI | `c.extern("sym")` works (`h03`); `export("sym")`; stabilizing. | ml tier 3; hypervisor 7 | — | Keep stabilizing; `Buffer[T, S]` custody stays out of the promise (`borrowing-ownership.md` risk 8). |
| 27 | Entry point | F14. | — | Accepting more types later is additive. | **D.** See C23. |
| 28 | Test syntax | Registration by name prefix in `*_test.oak` (`t1`: `TestAdd`, `TestFails`; `Benchmark_x` and helpers ignored). | ml 7.4 (tables, done) | A new prefix captures user functions (`testing-infra.md` R1). | **D, small.** Reserve `Bench` and `Example`. |
| 29 | Documentation comments | `//` and `/* */` are comments (`n06`); `///` is an ordinary comment; `oak doc` prints declarations only (`stdlib-core.md` F9). | — | Additive. | **D, a convention only:** the comment block directly above a declaration is its documentation. Decide whether block comments stay. |
| 30 | Reserved keywords | F1. | — | Not additive. | **D.** |
| 31 | Operator overloading | Eleven symbols on declared records and sums, in the type's package (`c10`); a user `==` need not be an equivalence and `derive.equal` stays structural; bindings resolve inside generic instances (`c20`). 2 uses in the corpus. | ml tier 5; audit §15 proposes deferring | Removing later is breaking. It is the only way to sort a record with the library today (`r01`). | **D.** Keep, as stabilizing. State which equality patterns and `derive` use. |
| 32 | Literal typing | Context-typed; default `int` (F5); `0x`, `0b`, `NrDDD`, `_` separators; `017` decimal; `0o17` mis-lexed (F8); floats default to `f64`. | hypervisor 5; ml F6 | The default is not additive. | **D.** See C2. Keep `0x`/`0b`; drop the radix form (0 uses) or `0x` is the alias, not both; reject a leading zero. |
| 33 | Bitwise against comparison precedence | Go's (`d19`). A bare pipe inside a `?` arm is the arm separator (`i08`). | ml F16 (fixed) | Frozen once shipped. | **D, confirm.** Put one precedence table in `10-syntax.md`; the rules are spread over §3a, §3b, §12 and §13. |
| 34 | `?` conditional, no `if`/`else` | Marked frozen. Friction recorded: hypervisor 3 (conditional mutation), os #50, ml F16 and F18, the audit's §6 (a 512-token scan to tell positional from pattern arms, a context-dependent pipe), and the messages in F1 and F17. | Audit §6 proposes `if`/`else` and `match` | Sugar is additive only if the words are reserved. | **Frozen; keep.** Reserve `if`, `else`, `match` and give each a diagnostic that names the Oak spelling. |
| 35 | Naming conventions | F9: case selects constructor against accessor and variant against binding; not enforced. `Bool` is capitalized, `string`, `u8`, `f32` are not; `bool` is accepted as an unknown type name (`n02`). | — | Enforcing later is breaking. | **D.** Variant names start with an uppercase letter and pattern bindings with a lowercase letter or `_`, enforced at the declaration. `Bool` stays. |

### 4.3 Register B: the specification surface

Given the direction (native types and derived proofs replace Lean, TLA+, Apalache, Stateright and Sail), this
is the surface that has to be able to grow without breaking programs.

| # | Surface | Exists? Syntax | What must be decided before a freeze |
| --- | --- | --- | --- |
| S1 | Theorems | Yes. `name: theorem (params) body`; `theorem` is contextual (`q06` uses it as a local). 298 in the corpus. A theorem "compiles as that function, so a program may call it" (`125-verification.md` §2); `e08` calls one from `main`. Monomorphic, no effects (`OAK-V0001`). | **D.** Whether a theorem is callable code. If it is, every theorem body must stay executable, and quantifiers over large domains, ghost state and uninterpreted functions can never appear in one. Recommend: "a theorem whose body is in the executable subset may be called; callability is not part of the promise for any other". Theorems share the function namespace and generated names (`law_<fn>_<law>`, `<name>__base`, `<name>__step`): reserve `__` and the `law_` prefix. |
| S2 | Refinement types | Yes. `Name: type = Base where pred` over integer bases, `value` bound; generic over const parameters. 6 in the corpus. A literal enters without the check (`e02`, critical, C4). | **D** for the literal rule. Refinements over records and floats, and discharge from a declared theorem, are additive ("not yet", `20-types.md:1011-1013`). |
| S3 | Function contracts | No syntax. "Leading `assert`s of a body are its preconditions … No `requires` keyword" is direction (`125-verification.md` §7). A refined result type is the postcondition form. `requires` and `ensures` are ordinary identifiers (`e05`, `q06`). | **D.** Either reserve `requires`, `ensures`, `result`, or record that contracts are leading assertions and refined results for good. Reserving costs nothing and keeps both open. |
| S4 | Loop invariants, variants | None (`e06` parse error). Bounded loops are recognized by shape (`OAK-D0103`); a `decreases` clause is planned (`effects-discipline-memory.md` W21). | **D, reservation only:** `invariant`, `decreases`. The clause itself is additive: a `while` header takes nothing between the condition and the block today. |
| S5 | Ghost or proof-only code | None. Every theorem body and quantifier is executable. | **D.** State now that a proof-only context exists as a concept, even while it is empty, so that S1's rule has something to refer to. Reserve `ghost`, `lemma`, `axiom`, `assume`. |
| S6 | Lemma reuse | A theorem may call another (`e08`), and the prover evaluates or inlines the call. A decided theorem is never used as an assumption. | **A.** |
| S7 | Protocols | Yes. `Name: protocol = { initial S; step: A -> B; resource T; … via f(mode x) }` with inner contextual words (`when`, `then`, `fair`, `strongly`, `eventually`, `data`, `init`, `fact`, `resource`, `initial`, `borrowed`, `consumed`, `fresh`, `alias`, `borrow mut`). 29 in the corpus. `e07` works. Terminal states cannot be written (`l03`). | **D** for C12 and C13. Keep stabilizing; the inner vocabulary is contextual to the block, so it can grow. |
| S8 | `static_assert` | Yes, over layout builtins and literals only (`d11`, `d13`); failure is a C diagnostic (`d12`). | **D.** Define `static_assert(c)` as a parameterless theorem that must be decided at build time by the Oak compiler; accept named constants; layout builtins evaluated from Oak's own layout model. Otherwise two compile-time assertion forms are frozen, one of them C-only. |
| S9 | Bounded quantifiers | Yes. `forall (x: T) { … }`, `exists`; contextual; binders limited to 65,536 values by a type rule (`e09`). 8 uses. At run time a body that would trap past the deciding assignment does not trap; "in the theorem decider … a trap under any assignment of a binder is the quantifier's trap" (`10-syntax.md` §3e). | **D.** The run-time and proof meanings differ by specification. Either restrict quantifiers to theorem bodies and tests for 1.0 (audit §15 suggests this) or require a trap-free body. Widening the binder rule later is additive. |
| S10 | Operator laws | Yes. `laws { associative, commutative, identity(e), idempotent }`: an author's claim, stated as theorems, consumed only by `order bounded` (direction). 5 uses. | **O** for 1.0 together with `order` blocks. |
| S11 | Assertions | `assert`, `assert_eq`, `assert_ne`: always on. Feeding them to the proposition axis is planned. `assert` can be redeclared by a program (`q04`, fails in C). | **D** only for C28 (builtin names). |
| S12 | Status vocabulary | `oak prove` prints `decided`, `proved` (by Lean), `refuted`, `open`; flags `--lean`, `--check`, `--lean-binary`; an open row says "stated for Lean" (`e01`: `mul`). | **D** with the CLI freeze: status words and exit codes must not name an external tool that is to be replaced. |
| S13 | Integers in proofs | The prover's `int` is 64-bit, the program's 32-bit (F5). | **D.** C2 and C3. No theorem result over an unannotated literal can be trusted until this is one meaning. |

**What the proof language needs from the syntax freeze, in order:** (1) the reserved words of S3–S5;
(2) S1's rule on callability; (3) one integer meaning (S13); (4) one build-time assertion form (S8);
(5) the quantifier rule (S9); (6) tool-neutral status words (S12). Everything else here is additive.

### 4.4 Register C: language-level freeze decisions raised by the area reviews

Short names: TS `type-system.md`, ADT `adt-patterns-records.md`, BO `borrowing-ownership.md`, SC
`stdlib-core.md`, ST `stdlib-text.md`, CR `stdlib-crypto.md`, SH `stdlib-hosted.md`, TG
`targets-rv64-cross.md`, WA `wasm.md`, OP `optimizer.md`, TI `testing-infra.md`, EF
`effects-discipline-memory.md`. "Re-verified" means I ran my own probe at both compilers.

| # | Decision | Raised by | Re-verified here | Recommendation |
| --- | --- | --- | --- | --- |
| C1 | Which types may index; signed indexes | TS F1 (critical), freeze table row 1, Q2. `50-borrowing.md:219` leaves "whether negative indices remain" open inside a frozen section. | Yes. `b08`: `i32`, `u8`, `u64` indexes accepted. `b13`: `i < 4 ? TABLE[i] \| 0` with `i: i32 = -1` reads outside the array, exit 1. | Unsigned fixed-width only; a literal index is `u32`; a signed index is a coded error. |
| C2 | Default integer literal type; `int`, `uint`, `ptr`, `uptr` (and `byte`, `rune`) | TS F4, Q1 (remove all four, default `i32`); TG F1, risk 1, Q5 (remove `int`/`uint`, **keep `uptr`**) | Yes: F5. | Reserve all six names; none compiles and none is used. Reject a context-free integer literal with a fix-it rather than default it: `x := 5` already cannot meet any fixed-width value (`b01`), has 0 uses, and rejection keeps both `i32` and a real `int` open. TS's `i32` default is the fallback. `uptr` returns when it is implemented on LP64 and ILP32. |
| C3 | `oak prove` 64-bit `int`, build 32-bit | TS F3 | Yes: `b03` against `e01`. | Follows from C2. Until then `oak prove` must refuse a theorem that contains an `int`. |
| C4 | Refined types enterable without the checked construction | TS F2 (critical), Q3 | Yes. `e02`: `s: Slot = 14` then `TABLE[s]` reads outside the array, exit 1. `e03`: `Slot(n)` traps. | Evaluate the predicate on a literal at compile time: accept when true, error when false. |
| C5 | Unknown type name treated as an ADT | TS F5; ADT F4 (#91); known decision (b) | Yes. `b10` (`u12`, `Strng` accepted in signatures), `n02` (`bool`), `i01` (`Fail: type = Bad`). | Fix before the freeze; every fix rejects programs that compile now. |
| C6 | Constant overflow wraps silently | TS F16, Q7 | Yes. `b07`: `x: u8 = 200 + 100` is 44; the only signal is a C warning. | Reject a literal-only expression that does not fit. |
| C7 | Named records nominal or structural; storable shapes; composition | TS F8, Q4; ADT F8, F13, risk 3, Q4, Q6 | Read only: `20-types.md:133` says nominal, `:164` says structural "named or not". | Shapes are structural and constraint-only in 1.0; storing one and `A & { … }` are checker errors. Both reviews agree. |
| C8 | ADT layout as ABI | ADT risk 2, Q3 (`92-ffi.md` §2.6 against `30-adts-patterns.md` §10 and `05-ergonomics`' "smaller representation") | Yes. `l04`: `size_of[Shape]() == 16`, `offset_of[Shape](payload) == 8`. | Freeze the single representation and declaration order as the tag for every sum type; delete §10's latitude; explicit discriminants and a `repr` opt-in are additive. |
| C9 | Undocumented grammar: `->` arms, bare variant patterns, the variant forms `Name: T = default`, `Name := literal`, `Name: literal`, and `Name: type = Primitive` | ADT F14, F15, F16, risks 4, 6, 8, Q7, Q8 | Yes: F8 (`f02`, `f03`, `g03`, `f06`, `g14`, `f07`, `g04`). The top-level `Name := A \| B` shorthand is already gone (`g02`). | Remove all of them. Add to the list everything else in F8. |
| C10 | Do function types carry region contracts | BO F3 (critical), risk 2, Q2 | No (their reproduction needs ASan). Spec read: regions are erased from function types. | As BO: a function whose declared region is not the elision of its erased type cannot become a value. Carrying regions later is then additive. |
| C11 | Effect rows outside type identity; reassignment of a rowed place | TS F10, Q9 (**forbid reassignment**); EF F4, FR4, Q4 (**allow, with the initializer's check**) | No. | The two answers conflict; both are sound. Forbid for 1.0 unless the check is a small reuse of the initializer check; forbidding can be relaxed compatibly, the reverse cannot. |
| C12 | Mode of an unmarked resource parameter | BO F7 (critical), risk 3, Q1 | Yes. `l01`: a helper closes the handle, the caller closes it again, accepted, exit 2. `l02`: a direct double close is `OAK-B0111`. | `borrowed`. |
| C13 | Terminal states and drop | BO F9, risk 4, Q4. The resources roadmap says "landed"; `112-protocols.md:910-911` says "source spelling pending". | Yes. `l03`: `terminal Closed` is a parse error; `grep -i terminal parser/*.go` finds only an unrelated comment. The roadmap's "landed" is the SemIR half only. | Add the spelling, declare it on every standard-library resource, and state that 1.0 has no implicit drop. |
| C14 | Read-only access through a span | BO F15, risk 5, Q5 (**explicit `view(s)`**); SC F4, risk 4 ("admit the reborrow", form unstated) | Yes. `k07`: "expected []u8, got [*]u8". | Explicit `view(s)` on a span binding, suspending the span while the view lives. It is enough for the library to need no duplicate readers; an implicit reborrow at call arguments can be added later because it only accepts more programs. |
| C15 | Text cannot be stored in aggregates (#107) | ST finding 2, risk A, Q1 | Yes. `d03`, `l05`, `l06` refused; `k05`, `k06` show views do return and do sit in a local record. | Decide before any text package is frozen. Minimum for 1.0: a `string` with static lifetime (a literal) is storable; otherwise the range types of ST risk A become permanent. |
| C16 | Failure values and droppable results | CR F2, R2, Q4; SC risk 3; SH F12 | Yes: F10. | Language rule: a non-unit expression statement needs `_ =` (`OAK-D0104`), warning in default and rejection in strict, landed before the freeze. No per-function attribute. |
| C17 | Public error ADTs are closed forever | SH R4, Q2 (a `pub(open)` marking that forces a wildcard arm outside the module) | No (design). `u03` shows wildcard arms work. | The marking is additive as a feature but not for types frozen without it. Decide before the first host-facing error type is frozen: add it, or record that adding a variant is a major change. |
| C18 | Generic functions without declared constraints | SC F7, risk 7 (**every public generic declares its constraint**); TS freeze table and Q6 (**keep templates**) | Yes: F3. | They conflict only on the surface: operator requirements cannot be written as constraints today. Keep templates; resolve names at the declaration; report "required by `sort.sort_span[T]`" at the call; state requirements in package documentation. |
| C19 | Mutable state passed as a one-element span | SC risk 5, Q6 | Yes. `u02`: a by-value record write is lost; the span form works. | Needs the maintainer. A single-value mutable borrow as an ordinary parameter mode is the durable answer (`borrowed-mut` exists for resources on `via` lines); if it cannot land before the library cut, the convention and its run-time `assert(len == 1)` are frozen. |
| C20 | Are programs that record `OAK-D0102` valid; what `--opt` means | OP F5, R1, R5; EF F13, F14; WA F1 | Yes: F11. | Lower the `cond ? base \| f(…)` shape; make any tail cycle that is still unlowered an error in the default profile. Then no accepted program's stack depth depends on a flag. `--opt`'s meaning is a CLI decision. |
| C21 | Non-tail recursion is an error in every profile | EF FR8, Q8; TS "outside scope" | Yes: `j02`. | Keep for 1.0 and say it plainly (declared depth bounds are additive). Fix the message, which blames the strict profile. |
| C22 | Trap ordering and the trap contract | OP R4, Q4 (order among traps unspecified); EF FR9, Q9, F18 (one located line for every trap class); `10-syntax.md` §3d and `05-ergonomics` treat traps as ordered | No. | Compatible if stated together: the reference semantics is first trap in evaluation order; a compiled lane may report a different trap only when no observable effect lies between the two; the located line describes the trap that fired. |
| C23 | `main`'s result | SH F7, R6, Q3 (**`()` or `u8` only**); WA F5, Q5 (**any integer, modulo 256 on every target**) | Yes: F14. | Accept `()`, `u8` and `i32` (the corpus uses `i32` throughout); an `i32` outside 0..255 traps on every target; any other type and a missing `main` are Oak diagnostics. This gives WA uniformity and SH no silent truncation; accepting more later is additive. |
| C24 | `u32` lengths and indexes | TG risk 1, Q5 (leans to freezing `u32`); SH (`pagesnative_map(bytes: u32)`, `stat` above 4 GiB) | Observed: `len` is `u32` in every probe. | Freeze `u32` as a documented language limit (a view, span or array holds at most 2^32 − 1 elements) and say that a larger extent would be a distinct type, never a silent widening. |
| C25 | Little-endian only | TG risk 2; CR F12 | No. | State "every 1.x target is little-endian"; emit a static assertion. |
| C26 | Shadowing by match binders and literal parameters | TS freeze table, Q8; BO risk 9 | Partly: the rule (`a08`–`a11`), not the exceptions. | As TS: binders count, a literal's parameters do not. |
| C27 | Duplicate declarations accepted | TS F14 | Yes for functions: `c18`, `c19` (the later one wins). | Reject. |
| C28 | Builtin names can be redeclared or captured | TS freeze table; BO F18, risk 7 | Yes. `q04`: `len`, `u32_bits_i32`, `assert` redeclared; `assert` then fails in C. | Reject a declaration that matches a builtin; reserve a prefix or the `{type}_{op}_{type}` pattern for future ones. |
| C29 | Instance names in the user's namespace | TS F13 | Partly: `c07` prints `biggest_Point`. | Reserve a separator; print `biggest[Point]`. |
| C30 | `any`, `never`, intersections, zero-field structs as value types | TS F9, Q5; ADT F12 | No. | Reject as storage types in 1.0. |
| C31 | A zero value for every type, opaque types included | ADT F11, risk 9, Q5 | Yes. `n01` (first variant, zero payload); `z: geo.Point` on a foreign `pub(opaque)` type builds, exit 10. | An uninitialized declaration of a foreign opaque type is an error. |
| C32 | Arms are expressions (#50) | ADT risk 5, Q2 | Yes: row 7. | Freeze as is. |
| C33 | Derive observables (hash values, format text, `Ordering` by name) | ADT F10, risk 10 | Partly: `c21`. | Hash values unstable across releases; `Ordering` is a language item (F4). |
| C34 | The strict loop shape accepts loops that wrap | EF F10, FR7, Q5 | No. | Fix before the freeze; it rejects programs strict accepts today. |
| C35 | Effect vocabulary open (a typo disables `forbids`); meaning of `Memory.Allocate`; `effects {}` unchecked on a body; which operations need `unsafe`; global mutability | EF F5, F9, F21, F8/F19, F23, FR1–FR6; SH R8 | Global mutability only (`d10`, the module probe). | As EF: a closed built-in table with per-package declarations; the rest per FR2–FR6. |
| C36 | A literal does not take a solved binder | TS F11 | Yes: `j06`. | Additive fix; not a gate. |
| C37 | A `rune` type | ST Q4; TG F1 | Yes: `u01`. | Reserve the name now; decide the type with C15. |
| C38 | A wrapping-intent spelling before any overflow profile | CR R9 | No. | Additive. |
| C39 | Test registration by prefix | TI R1 | Observed in `t1`. | Row 28. |
| C40 | Theorems in `*_test.oak` are checked by nobody | TI F3, Q3 | No. | Both tools see them (S1). |
| C41 | Diagnostic codes are part of the promise (`admit <code>` is in `oak.mod`) | TS F15; BO risk 6; ADT risk 11 | Observed: `OAK-T0000` on `b06`, `d01`, `d13`, `e09`, `j06`, `n02`, `f08`. | Assign codes before the freeze. |
| C42 | String literal escaping in the C lane | ST finding 1 (critical) | Yes: `o04`. | A bug, not a decision; it sits in a row marked frozen. |
| C43 | Is the interpreter the normative reference | OP Q6 | Bears on C3: the interpreter's `int` is the 64-bit one. | Yes, after C2. |

### 4.5 Contradictions between reviews, resolved

1. **`uptr`**: TG keeps it, TS removes it. Resolution: reserve it; nothing compiles with it today (C2).
2. **`main`**: SH restricts the type, WA reduces modulo 256. Resolution in C23.
3. **Span to view**: BO explicit, SC unspecified. Resolution in C14.
4. **Rowed places**: TS forbids reassignment, EF checks it. Resolution in C11.
5. **Generic constraints**: SC wants declared constraints, TS keeps templates. Resolution in C18.
6. **Record sort**: SC F7 says no comparator form exists; `r01` shows the operator binding is one (F3).
7. **Traps**: OP wants order unspecified, EF wants every trap located. Resolution in C22.
8. **Terminal states**: the resources roadmap says landed, BO says undeclarable. BO is right (`l03`).
9. **Issues**: TS recommends closing #48 and #110; `k02` adds #80, and #50 needs rewriting (F16).

### 4.6 `STABILITY.md`: are the marks realistic?

| Frozen row | Evidence against "frozen" today | What it needs |
| --- | --- | --- |
| Declaration shape, block bodies, `pub`, `pub(opaque)` | Seven function spellings (`f05`); `10-syntax.md:292` "Both return spellings are accepted", `:315` "remains an accepted input alias"; the September audit proposes a different canonical grammar (`fn`-first); `pub(opaque)` holes (ADT F11, `z: geo.Point`). | One grammar (LDF-3), C31. |
| `?` conditionals and match; no `if`/`else` | `->` arms and bare variants accepted (`f02`, `f03`); `n ? 0 => 10 \| other => other + 1` emits an undeclared C identifier (`f09`, known); ADT F1–F3 (wrong arm, two arms run, non-exhaustive match accepted); `if` unreserved (F1). | ADT's P0 items, LDF-1, LDF-3. The design itself can stay frozen. |
| Fixed-width integers | The most credible row: operators behave as specified (`b05`, `d19`, `n09`, `k04`). Against it: constant overflow (C6), the widening text (row 11), and the row's note that checked forms "join as stabilizing when merged" (they are merged). `int` is outside the row and broken. | C6, row 11, close #48 and #110. |
| Records and structs, layout introspection, `static_assert` | Shapes storable and interchangeable (ADT F13); composition type-checks and fails in C (TS F8); empty structs (ADT F12); "A field default, if supported" (`40-records.md:390`; `d14`); `static_assert` failure is a C error (`d12`). | C7, S8. |
| Sum types, generic ADTs, monomorphized generic functions | Payload defaults ("not yet normative", `30-adts-patterns.md:99`; `g03`, `f06`); `Name: type = Ident` (`i01`); layout latitude (C8); unknown names (C5); templates unchecked, polymorphic recursion unbounded (TS F6); ADT F3–F7. | C5, C8, C9, row 2. |
| Views and spans, lexical lifetimes, call-local exclusivity | BO F1–F5 (critical); #831 already rejected accepted programs once; `50-borrowing.md:219` leaves the index policy open; #107 half lifted (F16). | BO's P0 items, C1, C14, C15, and the soundness exception. |
| Strings and UTF-8 validity | `70-strings.md` describes types that do not exist (ST finding 17); `"éa"` does not build (`o04`); text cannot be stored (`d03`). | C15, C42. |

**Recommendation.** Demote the six other rows to stabilizing now (the integer row can stay once C6 and the
widening text are settled), and promote each when (a) its P0 defects are fixed, (b) its chapter has no "if supported", "may be", "not yet normative" or "later finalized" text, and
(c) it has an accept-and-reject conformance file that every lane runs. Add to the definition of frozen:
"a program accepted because of a soundness defect is not covered" (BO Q7). Replace the promotion rule's
"used by a second project" with something measurable inside the repository (F12).

**Must reach frozen for a credible 1.0** (a user cannot avoid them): the declaration grammar; `?` and match;
integers, conversions and literal typing; records and structs; sum types and patterns; generics as templates
with const parameters; views, spans and region-indexed borrowed results (every view-returning API uses them);
`while`, `break`, `return`, `defer`, `try`; evaluation order; `f32`/`f64` arithmetic semantics
(`20-types.md` §11.3.3 is strong and has no row); strings; modules, `pub` and the `oak.mod` format; effect
clauses and the effect vocabulary (every library signature carries them); what the default profile rejects;
the entry point; the trap contract; and, because verification is the point of v1, `theorem`, refinement types
and `static_assert`.

**Exclude from the promise and put behind a gate** (§4.7): interfaces and receiver methods; operator laws and
`order` blocks; the pipeline and field accessors (2 uses); quantifiers outside theorems; kernels, `tensor`,
`reduce`; measured constants; `Launch` targets; parameterized effects; typestate-indexed handles, `via` modes
and `Buffer[T, S]` custody (BO F6–F8); record composition; `dispatch`; assembler units and the AArch64
surfaces; SIMD beyond the 128-bit set; the IO port; storage float formats; layout-delimited blocks if they
stay (0 uses). Protocol declarations stay stabilizing, with the promise limited to the subset `oak prove`
decides.

### 4.7 Feature gates: the mechanism does not exist; proposal

Nothing in the compiler or in `oak.mod` marks a surface experimental (F7). The same gap was found for library
packages (SC Q4, which proposes an `x/` path prefix and an `experimental x/rings` line). One mechanism can
serve both:

1. **One table in the compiler**, `surface -> frozen | stabilizing | experimental`, keyed by the construct
   the parser or checker already recognizes (each contextual word, each builtin family, each `derive` kind,
   each standard-library path).
2. **Opt-in per module:** `experimental <name>` lines in `oak.mod`, where `<name>` is a language feature
   (`interfaces`, `methods`, `order-blocks`, `kernels`, `typestate`, …) or a package path (`x/rings`).
   A single-file build takes `--experimental <name>`.
3. **Diagnostic:** using an experimental surface without the line is an error with a stable code, naming the
   line to add. A stabilizing surface is listed by `oak vet`, not rejected.
4. **Visibility:** `oak build` prints one line naming the experimental features in the whole build graph;
   `oak vet` lists them per module; `--no-experimental` refuses them (for release builds and CI).
5. **API snapshots** (`oak mod api`, `oak mod compat`): a package whose exported API uses an experimental
   surface is itself experimental, and its changes are not breaking.
6. **Graduation:** when a surface is promoted the line becomes a no-op with a note for one minor version.
7. **One source of truth:** a Go test (next to `docs_tables_test.go`) fails when a gate name is missing from
   `STABILITY.md` or a `STABILITY.md` row has no gate or conformance file.

Acceptance: `m2`'s manifest builds with a note; `c15` without the line fails with the new code.

### 4.8 A language version in `oak.mod`: needed before 1.0

The line exists (`oak 0.1.0`), is optional, and is never read (F7). Three things cannot be added compatibly
after 1.0 without it: a new reserved word, a tightened check, and **any new warning**, because the strict
profile rejects every warning. Recommendation, on the Go model and not a separate editions concept:

1. `oak <major.minor>` is written by `oak mod init` from the toolchain and required in a module's manifest
   from 1.0. A manifest without it means 1.0, permanently.
2. A toolchain refuses a module whose line is newer than itself, with a message that says so. Today the
   failure would be an unknown directive or a parse error.
3. The line selects the language version for that module's packages: reserved words, new warnings and
   tightened checks apply only from the version that introduced them. Per-module selection fits what exists:
   each package is parsed on its own, and the pipeline already attributes every warning to its owning module
   to apply that module's profile (`85-discipline.md` §1), so the parser and the warning gate can take the
   module's version the same way. A generic package is parsed at its own module's version.
4. Raising the line may reject a program; lowering it never changes the meaning of an accepted one.
5. Soundness fixes apply at every version (the exception of §4.6). A change to a frozen surface that is not
   a soundness fix still needs 2.0.
6. A single file outside any module and the REPL use the toolchain's version. The standard library is checked
   at the toolchain's version.

The parts that gate 1.0 are items 1 and 2 and the written policy of 3–5. The plumbing of 3 can follow in 1.1,
when it is first needed.

---

## 5. Gaps against a 1.0 user's expectations

| Missing or half-finished | Probe | Compatible to add after 1.0? |
| --- | --- | --- |
| `for` over a range or a view; `continue` | `a02`, `a03` | Yes, if the words are reserved (F1) |
| `if`/`else` as sugar | `a01` | Yes, if reserved |
| Compound assignment `+=`, `++` | `n08` | Yes (parse errors today) |
| Closures that can be stored or returned | `c03`, `c04` | Yes |
| Tuples, multiple results, anonymous record results | `d05`, `d06` | Yes |
| Character literals, `\u{…}` escapes, a rune type | `b12`, `u01` | Yes, if `rune` is reserved |
| String indexing, ordering, concatenation | `d01`, `n10`, `d02` | Yes (library and additive) |
| Text or views stored in records, arrays, payloads | `d03`, `l05`, `l06` | **No** for API shape (C15) |
| Non-tail recursion | `j02` | Yes (declared bounds) |
| A mutable borrow of one value | `u02` | Yes as a feature, **no** for library shape (C19) |
| Declared operation requirements on generics (traits) | F2, F3 | Yes, if interfaces are removed now |
| A named constant as an array length; compile-time function evaluation | `d09`, `q01` | Yes |
| Named and default arguments; field defaults | `c11`, `c12`, `d14` | Yes |
| A unit value `()` | `n03` | Yes |
| Documentation comments in `oak doc` | — | Yes |
| Raw pointers | `k08` | Yes |
| Threads, tasks, async | — | Yes, with the statement of row 23 |
| Destructors or implicit cleanup | — | **No** for resource types (row 24) |
| Non-exhaustive public sum types | — | Yes as a feature, **no** for types frozen without it (C17) |
| Lengths above 2^32 − 1 | — | **No** (C24) |
| Explicit discriminants, `repr` | — | Yes after C8 |
| Function contracts, loop invariants, ghost code, quantifiers over large domains | `e05`, `e06`, `e09` | Yes, after the reservations and S1's rule |

## 6. Debt and maintainability

- **The grammar is not locally decidable.** The audit recorded 512- and 4,096-token scans to classify a
  construct; #831 at head made them unbounded. `|` changes meaning with an arm-depth counter. A written
  grammar (EBNF) and a precedence table do not exist; `compiler/syntax_productions_test.go` reflects over the
  parser instead.
- **REPL directives are parsed in program files** (`repl/exit.parse.oak` is a compatibility case), which
  produces the "unknown REPL command" errors of F17.
- **Name-keyed couplings:** `Result`/`Option`/`Overflow`/`Ordering` (F4), `return__value`/`return__done`,
  `oak_try_err_N`, builtin names (C28), instance names (C29). Each is a place where a user's name changes a
  language form.
- **`oak fmt` is whitespace-only** and the spec says it need not canonicalize (`10-syntax.md:3-6`); the
  specified `--style` flags do not exist.
- **Spec structure:** `20-types.md` has two §5.1 and two §12; `10-syntax.md` orders its sections 2, 2a, 2b,
  2d, 2c, 2e; normative chapters carry direction text ("if supported", "may be supported", "is later
  finalized", "not yet normative", "source spelling pending"); there is no keyword list.
- **Two documents disagree about the surface:** `STABILITY.md` (frozen `?`, frozen declaration shape) and
  `docs/notes/authoring-surface-simplification-2026-09.md` (proposes `if`/`match`, `fn`-first, `for`, pruning
  of pipeline, operators and runtime quantifiers). Only one of its "adopt now" items has landed (`g02`).
- **A roadmap says "landed" for a rule that cannot be reached from source** (terminal obligations, C13).
- **`examples/` teaches another dialect** (methods on `*T`, `fn name`, `->` arms): the only uses of several
  spellings are there.
- **Tests that never exercise the feature:** the interface contract test checks satisfaction with bodies that
  do not call the method (F2).
- **The issue tracker is stale** (F16).

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| LDF-1 | Reserve future words | F1 | `q05`, `q06` fail with a coded "reserved word" error for `if else match for in continue loop let const mut var async await yield spawn requires ensures invariant decreases ghost lemma axiom assume`; `@` and identifiers containing `__` are reserved; the list is in `10-syntax.md`; the repository's `.oak` files build unchanged | S | P0 | — |
| LDF-2 | Diagnostics for foreign control flow | F1, F17 | `a01`, `a02`, `a03`, `n08`, `b12`, `f10`, `a05` each produce one diagnostic that names the Oak spelling; no "unknown REPL command" from `oak build` | S | P0 | LDF-1 |
| LDF-3 | One grammar | F8 | The parser rejects, with a fix-it, `fn name(` for plain functions, colon-less definitions, `-> T` results on declarations, `->` arms, bare variant patterns, payload defaults, `Name: type = Ident`, radix literals, leading-zero integers, and the nine compatibility cases other than function literals (which become canonical); `oak fmt --fix` rewrites each; `compiler/syntax_contract_test.go` has no compatibility row; `examples/` builds | M | P0 | maintainer decision Q1 |
| LDF-4 | Core types as language items | F4 | `try`, `*_checked_*` and `derive.compare` resolve `Result`, `Option` (or `Optional`), `Overflow`, `Ordering` by declaration identity; they are in scope without an import; `i04` is an Oak diagnostic or builds; a user declaration of those names is an error | M | P0 | the `Optional` decision |
| LDF-5 | One integer default | F5, C2, C3 | `x := 5` with no context is an error with a fix-it; `int uint ptr uptr byte rune` are reserved; `b02`, `u01` are Oak diagnostics; `int_wrap` cannot be stated | M | P0 | TS F3/F4 owner |
| LDF-6 | Must-use results | F10, C16 | `h06` prints two `OAK-D0104` warnings and fails under `--profile strict`; `_ =` silences; the standard library builds clean under it | M | P0 | — |
| LDF-7 | Tail calls decided at compile time | F11, C20, C21 | `j03` runs at `--opt 0`; no accepted program records `OAK-D0102`; `OAK-D0101`'s note does not mention the strict profile in a default build | M | P0 | OP/EF owners |
| LDF-8 | Interfaces and receiver methods: gate or finish | F2 | Either `c08`, `c09`, `c15`, `c16` build and run, with a test whose generic body calls the method, or all four fail with the experimental-surface code | M | P0 | LDF-9 |
| LDF-9 | Feature gates | F7, §4.7 | `experimental <name>` in `oak.mod` and `--experimental`; a coded error without it; `oak vet` lists; a test ties gate names to `STABILITY.md` | M | P0 | — |
| LDF-10 | Enforce the `oak` line | F7, §4.8 | `m1` (`oak 99.0.0`) is refused with a message naming the toolchain version; `oak mod init` writes the toolchain's version; the policy of §4.8 is in `83-modules.md` | S | P0 | — |
| LDF-11 | Rewrite `STABILITY.md` | F6, §4.6 | Rows for every surface in F6; the seven frozen rows carry their promotion conditions; the soundness exception is stated; the rule for promotion is measurable | S | P0 | LDF-9 |
| LDF-12 | Remove undecided text from chapters that will be frozen | F13, §6 | No "if supported", "may be supported", "later finalized", "not yet normative" in `10`, `20`, `30`, `40`, `50` §1–§7; `20-types.md` section numbers unique; §10 of `10-syntax.md` has an example that compiles | S | P0 | — |
| LDF-13 | Entry point contract | F14, C23 | `main` accepts `()`, `u8`, `i32`; `g09`, `g10`, `g08` are Oak diagnostics naming the rule; `g11` is an Oak diagnostic; `g07` traps or is rejected | S | P0 | maintainer decision Q10 |
| LDF-14 | Enforce the case rule | F9 | `color: type = red \| green` is an error at the declaration; a capitalized binding in a pattern is an error; stated in `10-syntax.md` | S | P0 | — |
| LDF-15 | No checker-accepted form may fail in C | F13 | `c04`, `g03`, `f07`, `q04`, `i04`, `d12` each produce an Oak diagnostic with a code; none reaches the C compiler | M | P0 | PR #826 for reporting |
| LDF-16 | Proof-surface rules | §4.3 | `125-verification.md` states S1's callability rule, S5's proof-only context, S9's quantifier rule; `oak prove` status words name no external tool | S | P0 | LDF-1 |
| LDF-17 | `static_assert` decided by Oak | F15, S8 | `d13` builds; `d12` fails with an Oak diagnostic on every lane, `--link oak` included | M | P1 | — |
| LDF-18 | Grammar and precedence in the spec | §6 | `10-syntax.md` has an EBNF and one precedence table; a test checks each production against `compiler/testdata/syntax` | M | P1 | LDF-3 |
| LDF-19 | Conformance files per frozen row | §4.6 | For each normative rule of a frozen row, one accepted and one rejected fixture, run on the C, native and WASI lanes | L | P1 | TI §9 |
| LDF-20 | Small spec and checker reconciliations | row 11, F13 | Unit value `()` parses; `b04`/`b15` and §11.1/§11.3.4 agree; `d09` and `d02` have accurate messages | S | P1 | — |
| LDF-21 | Close #48, #80, #110; rewrite #50 | F16 | Tracker matches `k01`–`k04` | S | P1 | — |
| LDF-22 | Documentation comments | row 29 | The comment block above a `pub` declaration appears in `oak doc`; stated in `115-tooling.md` | S | P1 | — |
| LDF-23 | Non-exhaustive public sum types | C17 | A marked type requires a wildcard arm outside its module; used by host-facing error types | M | P1 (before the library cut) | — |
| LDF-24 | `for`, `continue`, compound assignment | §5 | Each lowers to the counted `while` the strict profile certifies | M | P2 | LDF-1 |
| LDF-25 | Stored closures with justified storage | row 1 | `c03` builds with an explicit environment owner | L | P2 | BO items |
| LDF-26 | Contracts, loop invariants, ghost code, large-domain quantifiers | §4.3 | A binary search with a `decreases` clause and a `requires` precondition is decided by `oak prove` | XL | P2 | LDF-16 |

Items owned by other reviewers that are also freeze decisions and are not repeated here: C1, C4, C5, C6
(type-system); C7–C9, C31 (ADT); C10, C12–C14 (borrowing); C34, C35 (effects).

## 8. Open questions for the maintainer

1. **Is the 1.0 grammar the dialect the corpus already uses** (identifier-first, `:` result, `=>`, `.Variant`,
   braces, `0x`), with every other accepted spelling removed? *Recommended: yes (LDF-3).* Included in this:
   **are layout-delimited blocks in the promise?** They have 0 uses in 48k lines and double the grammar.
   *Recommended: experimental at 1.0, although the constitution names them.*
2. **Does `?` stay the only conditional?** `STABILITY.md` says frozen; the September audit proposes
   `if`/`else` and `match`. *Recommended: keep `?` for 1.0, reserve the three words, decide with usage data in 1.x.*
3. **A context-free integer literal: error, `i32`, or `int`?** *Recommended: error.*
4. **Are parameters assignable?** A store into a by-value record parameter is silently lost (`u02`).
   *Recommended: keep them assignable, add the vet report.*
5. **Are globals mutable by default?** *Recommended: yes, stated, with `const` reserved.*
6. **What is the 1.0 polymorphism model?** *Recommended: templates, operator bindings, `derive` and shape
   constraints; interfaces and receiver methods experimental.*
7. **Which names does the language own?** `Result`, `Option` or `Optional`, `Overflow`, `Ordering`.
   *Recommended: all four, by identity, always in scope; pick the option name now.*
8. **Is "a non-unit result must be used or discarded with `_ =`" a language rule?** *Recommended: yes, for
   every non-unit result.*
9. **Is non-tail recursion absent from 1.0?** *Recommended: yes, stated; and no accepted tail call may depend
   on the C optimizer.*
10. **What may `main` return?** *Recommended: `()`, `u8`, `i32` with a trap outside 0..255.*
11. **Are lengths `u32` for all of 1.x?** *Recommended: yes, as a documented limit.*
12. **Is a theorem callable code?** *Recommended: only when its body is executable, and say that this is not
   promised for theorems in general.*
13. **Do quantifiers exist outside theorems and tests?** *Recommended: no for 1.0.*
14. **What does frozen promise when a soundness fix rejects a program?** *Recommended: nothing; write the
   exception into `STABILITY.md` before the first tag.*
15. **Does the `oak` line select the language version per module?** *Recommended: yes, as in §4.8.*
16. **Which surfaces are experimental at 1.0?** *Recommended: the list at the end of §4.6.*
17. **Do operator definitions ship?** The audit suggested deferring them; the library's `sort` depends on
   them. *Recommended: ship as stabilizing.*
18. **May code outside a package create the zero value of its opaque type?** *Recommended: no.*
19. **Which widenings need no constructor?** Today only same-signedness integers; unsigned into wider signed
   and `f32` into `f64` need `i64(b)`, `f64(x)`. *Recommended: freeze that and say it in §11.1 and §11.3.4.*
20. **Is there a single-value mutable borrow before the library cut** (C19)? *Recommended: yes if it fits the
   schedule; otherwise freeze the one-element-span convention knowingly.*

## Outside my scope

- **C warnings reach the user for accepted programs** and name generated identifiers (`b07`:
  "implicit conversion from 'int' to 'u8' changes value from 300 to 44"; `h06`: `__inl1_arg0`). A cold
  `oak prove` also prints four C warnings from compiling its own solver (`e01`).
- **A cold `oak prove` took about 40 s** for seven small theorems (load average above 150; warm runs take
  0.19 s). Not reproduced as a scaling problem; noted for the performance reviewer.
- **Assertion locations inside inlined helpers are synthetic** (`e04`: "assertion failed at inline:div:1:2");
  EF F17 owns it.
- **The repository root holds `repro`, `repro2`, `repro3`, `k` and `main` directories** beside the packages.
- **`oak doc` on a directory without `oak.mod` fails with a raw `open … no such file` error.**

## Appendix: probe index

All under `p/` in my work directory; exit codes are the built program's.

| Group | Probes | Subject |
| --- | --- | --- |
| a | `a01`–`a12` | `if`, `for`, `continue`, `return`, statement arms, mutability, shadowing, sibling scopes |
| b | `b01`–`b15` | `int` family, implicit widening, mixed signs, constant overflow, index types, signed index (`b13`), unknown type names, literal forms |
| c | `c01`–`c23` | function values, captures, function-typed results and fields, generics and equality, interfaces, methods, operators, named and default arguments, overloading, const generics |
| d | `d01`–`d20` | strings, tuples, anonymous records, multi-dimensional arrays, slices, constants, globals, `static_assert`, field defaults, precedence, comments |
| e | `e01`–`e09` | theorems under `oak prove`, refinements, assertions as contracts, `requires`, loop invariants, protocols, lemma calls, quantifiers |
| f, g | `f01`–`f10`, `g01`–`g14` | ADT shorthand, arrows, bare variants, function forms, payload defaults, newtypes, case, entry-point signatures, `unsafe` |
| h, i | `h03`–`h06`, `i01`–`i08` | FFI, attributes, atomics, unused results, `try` and name-keyed lookups, exhaustiveness, the arm rule |
| j, k | `j01`–`j10`, `k01`–`k08` | single-variant sums, recursion and tail calls, generic literals, the open issues' reproductions, views in aggregates, raw pointers |
| l, n, o | `l01`–`l06`, `n01`–`n10`, `o01`–`o05` | resource modes, terminal states, ADT layout, zero values, `bool`, unit, radix forms, operators, string escapes, `oak fmt` |
| q, r | `q01`–`q06`, `r01`–`r02` | compile-time evaluation, builtin redeclaration, unreserved words, library `sort` with and without an operator binding |
| t, u, w, x | `t01`–`t02`, `u01`–`u03`, `w01`–`w02`, `x01` | pipeline, `byte`/`rune`, by-value against span mutation, wildcard arms, positive `try` and `defer`, constructor-form widening |
| modules | `m1`, `m2`, `m3`, `t1`, `v1` (directories beside `p/`) | `oak` line, unknown directive, test discovery, visibility and opaque zero value |
