# The twins

Every other suite here compares two things that compute: a recorded result
with a build, one lane with another. A defect that every lane shares passes
all of them, and the front end is shared by every lane. One was found by
hand on 2026-12-01: a generic function declared in a body, which nothing
called, replaced the function of the same name that the package declares,
and `main` returned 2 for 1 in the built program, in the interpreter and in
both provers.

What shows such a defect is a **twin**: the same program, rewritten in a
way the specification says keeps its meaning. This suite takes each program
the result differential records as built (`../differential/expected.tsv`),
makes its twins, builds each with `oak build` at its defaults, runs it, and
holds it to the line recorded for the original. A twin that gives another
result, or that the compiler refuses, is a difference, and every difference
is a finding: either of the compiler, or of the specification, which gave
two programs one meaning that the compiler does not.

The suite does not repair what it finds. `ledger.tsv` lists the differences
that are known and `findings.txt` says what the specification gives for
each. `TestTwins` (`../twins_run_test.go`) fails for a difference the
ledger does not hold, and for a line of the ledger that no longer differs.

## Running

```sh
OAK_REGRESSIONS_TWINS=1 go test ./regressions -run TestTwins -count=1 -timeout 120m
```

A pass builds and runs about 2,300 twins. It is about ten minutes of
processor time, and at the default four jobs it took 23 minutes and 22 on
a 16-core darwin/arm64 host that was busy with other work. So it does not
run with `go test ./regressions`; the variable turns it on. Without it the
test is skipped, and `TestTwinsFiles` (`../twins_test.go`) alone runs: it
makes every twin, with no compiler, in about five seconds, and holds the
ledger, the findings and this page to each other.

| Variable | Effect |
| --- | --- |
| `OAK_REGRESSIONS_TWINS=1` | Build and run every twin and compare with `../differential/expected.tsv` and `ledger.tsv`. |
| `OAK_REGRESSIONS_TWINS=update` | The same, and write `ledger.tsv` again instead of failing on a difference. |
| `OAK_REGRESSIONS_TWINS_SEED=N` | Draw the shuffles from another seed. Such a run compares and does not record. |
| `OAK_REGRESSIONS_JOBS=N` | Twins built and run at a time (default 4; `-parallel` bounds it too). |
| `OAK_REGRESSIONS_OAK=path` | Test this `oak` executable instead of building one, as for the corpus. |
| `OAK_REGRESSIONS_KEEP=dir` | Keep each twin there: its source (`twins/<transformation>/<n>-<program>/source/`), the executable, the compiler's output (`oak-build.txt`), the program's standard error (`stderr.txt`). |

A subtest is a twin, named by its transformation and then by the path of
its program without `.oak`:

```sh
OAK_REGRESSIONS_TWINS=1 go test ./regressions -run 'TestTwins/unused-local-generic' -count=1
OAK_REGRESSIONS_TWINS=1 go test ./regressions -run 'TestTwins/rename-locals/cases/c-backend' -count=1
OAK_REGRESSIONS_TWINS=1 go test ./regressions -run 'TestTwins//verify-language/ts' -count=1
```

With `-v`, the first line of the test's log names the seed and the last
counts the twins of each transformation and says how many differ, how many
gave no result, and how long the longest build and the longest run took.
`go test ./regressions -run TestTwinsFiles -v` counts the twins without
building one, and says for each transformation why programs have no twin
of it.

The twins are deterministic. A twin is made from the text of its program
and nothing else; the one draw in the suite, the order of a shuffle, comes
from the seed and the path of the program. Two runs with one seed make the
same twins, and the seed is in the log, in the ledger and in the message of
a shuffle that fails.

## The transformations

Each is here because a section of the specification says the program means
the same afterwards. A transformation for which no section says so is not
in the list.

| Transformation | What it rewrites | Why the meaning is kept |
| --- | --- | --- |
| `rename-locals` | Every name that only bodies declare (a binding, a parameter, the binder of a pattern, a function declared in a body) is spelled another way, wherever the program spells it. | `docs/spec/83-modules.md` sections 3.4 and 7; `docs/spec/10-syntax.md` section 3 |
| `rename-package` | Every function and binding of the package is spelled another way, wherever the program spells it: but `main`, an export, a foreign function, a method, an operator, a kernel and a theorem. | `docs/spec/83-modules.md` sections 3.4 and 7 |
| `reverse-declarations` | The declarations of the package stand in the reverse order. The package clause and the imports stay first, and the declarations that are not functions, types or interfaces keep their order among themselves. | `docs/spec/83-modules.md` section 2; `docs/spec/60-effects-allocation.md` section 10a |
| `shuffle-declarations` | The same, in an order drawn from the seed that is neither the source's nor its reverse. | `docs/spec/83-modules.md` section 2; `docs/spec/60-effects-allocation.md` section 10a |
| `unused-local-function` | A function that nothing calls is added for each function of the package that is not generic. Its body declares a function under that name, with the same signature and another body. | `docs/spec/10-syntax.md` section 3; `docs/spec/83-modules.md` section 2 |
| `unused-local-generic` | The same for each generic function of the package. | `docs/spec/10-syntax.md` section 3; `docs/spec/20-types.md` section 11.2; `docs/spec/83-modules.md` section 2 |
| `unused-package-function` | A function of the package that nothing calls is added under each name that only bodies declare functions under, with the signature of the first of them and another body. | `docs/spec/10-syntax.md` section 3; `docs/spec/83-modules.md` section 2 |
| `hoist-operand` | In each statement of a body, the call that is evaluated first below the statement's own expression is bound to a local on the line before, and the local stands in its place: a call whose result is a number or a `Bool`. | `docs/spec/10-syntax.md` section 3d |
| `inline-local` | The other way: a local that holds the result of such a call and is read once, as the first thing the next statement evaluates, is taken away, and the call stands where it was read. | `docs/spec/10-syntax.md` section 3d |
| `conditional-as-match` | Every conditional written with positional branches (`c ? a | b`, `c ? { ... }`) is written as the match on `true` and `false` it is sugar for. | `docs/spec/10-syntax.md` section 3a |
| `match-as-conditional` | The other way: every match whose two arms are `true` and then `false` is written with positional branches. | `docs/spec/10-syntax.md` section 3a |
| `block-around-tail` | In each brace block of a body, the statements after the first are put in a block of their own: up to the block's last expression, from the last statement that declares a name it reads, and from the last `defer`. | `docs/spec/10-syntax.md` section 4c |
| `while-by-indentation` | Every `while` body in braces is written by indentation. | `docs/spec/00-constitution.md`, "Syntax equivalence"; `docs/spec/10-syntax.md` section 4 |
| `while-in-braces` | The other way: every `while` body written by indentation is put in braces. | `docs/spec/00-constitution.md`, "Syntax equivalence"; `docs/spec/10-syntax.md` section 4 |
| `remove-unused` | A declaration of a body whose name the program spells nowhere else is taken away: a function, or a binding whose initializer is a literal, a conversion of one, or absent. | `docs/spec/10-syntax.md` sections 2, 3 and 3d |

What the sections say:

- **A name means what is declared under it, not how it is spelled.**
  `83-modules.md` section 3.4: an unqualified identifier means, in an order
  of existence and never of precedence, a local binding or parameter, a
  declaration of the package, a name an import binds, a name of the
  prelude, a builtin. Section 7: the elaborator renames every declaration
  of an imported package, "binders and uses alike", and the program means
  what it meant. So a twin that spells a declared name another way at its
  declaration and at every use, with a spelling the program has nowhere,
  means the same. The new spelling keeps the old one in front (`total`
  becomes `total_tw1`): the parser reads the first letter of a bare name
  in a pattern, a capital for a variant and any other for a binder, and no
  name may hold `__` (section 7).
- **A function declared in a body hides the package's and reaches no
  further.** `10-syntax.md` section 3: its name is in scope from the
  declaration to the end of the block that holds it, and it hides a
  function of the package with the same name for as long. A generic one is
  a template like one of the package (`20-types.md` section 11.2). So a
  function that nothing calls may declare, in its body, a function under
  the name of any function of the package, and a package may declare a
  function under a name that until then only bodies declared: no call
  changes its meaning.
- **The order of a file's declarations is not read, but for its
  bindings.** `83-modules.md` section 2: all package-level declarations
  share one package scope, and nothing at the top level of a file runs.
  `60-effects-allocation.md` section 10a makes the one exception the suite
  knows: the initializer of a top-level binding may read a constant global
  declared **earlier** in the file, and a read of a later one is not
  constant (`OAK-T0501`, a warning of `oak vet` and an error where C is
  emitted). So the order of the bindings is part of what a program says,
  and a twin keeps it. It also keeps, among themselves, the declarations
  that are neither functions nor types nor interfaces (a tag schema, a
  protocol, a `static_assert`, a nested module): section 2 puts them in the
  same scope, and the suite has not read what each of their chapters says
  of order.

## How a twin is made

The tree has no printer that writes Oak. The `String` methods of its nodes
are a rendering that the parser does not read, `oak fmt` settles white
space, and the tree keeps no closing bracket, no comment and no modifier
(`pub` is a flag of the declaration it stands on). So a twin is not printed
from a tree. It is the original's own bytes, rewritten where the tree says:

- a renaming replaces the bytes of each token that spells a renamed name;
- a reordering cuts the file at the lines its declarations begin on, each
  with the `//` lines that stand directly on it, and joins the pieces in
  another order;
- an added declaration is written on lines of its own: after the
  declaration it is named after, or after the last line.

Comments, white space and the layout of every line that is not rewritten
are the original's. Each twin is then read again by the parser and held to
the tree it was meant to have: the original's declarations with the new
spellings, the original's declarations in the other order, the original's
declarations with the new ones among them. A rewrite that does not read
back that way makes no twin.

### The names that are not rewritten

A renaming goes by spelling: a name is rewritten at every token that spells
it, or nowhere. That is sound when every such token means a declaration the
renaming rewrites, so a spelling is left alone when the suite sees one that
may not:

| Left alone | Because |
| --- | --- |
| `main` | A program starts there (`docs/spec/90-backend.md` section 3a). |
| The name of a builtin (`len`, `min`, `u8_trunc_u32`, `size_of`), of a primitive type | A binding that holds no function does not take a call of the name: after `len: u32 = len(v)`, `len(w)` is still the builtin (`docs/spec/83-modules.md` section 3.4). |
| A name that stands after a dot anywhere, or is the label of a field | Fields, methods, variants and members are named apart from bindings. |
| The name of a type, a variant, a type parameter, a nested module, and what an import binds | Not among the first transformations. |
| An export (`pub`), a foreign function, a method, an operator, a kernel, a theorem, a function with a `dispatch` or `laws` clause, a binding that is placed or measured | The name is known outside the program, or is a label a tool reads (`oak prove` reports a theorem by name; a measured constant is loaded by name, `docs/spec/60-effects-allocation.md` section 10b). |
| A name of a body that is also used where no declaration of a body is in scope | There it means something the suite does not see: a namespace of the compiler (`c.extern`), a contextual name. |
| A name the tree holds where the source has no identifier, or the source where the tree has none | A marker, a clause, a label. |

A name that both a body and the package declare is renamed with the
package's names, at every declaration alike.

### The declaration that is added

The added function has a name the program has nowhere (`twin_unused_1`),
no parameter, and the result `u32`. For `unused-local-function` and
`unused-local-generic` its body holds one declaration, the signature of a
function of the package copied as it is written, and `u32(0)`. It stands
directly after the function it is named after:

```oak
pick[T]: (x: T, y: T): T = x

twin_unused_1: (): u32 {
  pick[T]: (x: T, y: T): T = y
  u32(0)
}

main: (): i32 = i32_bits_u32(pick(u32(1), u32(2)))
```

Where it stands says nothing (`docs/spec/83-modules.md` section 2), and
that is the point of the place: a compiler that reads the declarations in
order meets the copy after the original and before the calls further down.
With the compiler of 2026-12-01 this twin gives 2, and gives 1, as the
source says, when the added function stands at the end of the file or
before `pick`.

The copy has **another body**, so that a compiler which takes the copy for
the original gives another result: a constant for a result that is a
number, a `Bool` or the unit, and otherwise the last parameter of the
result's type that is not the original's whole body. A function for which
the suite can write no other body (its result is a record, an array, a
view, and no parameter has that type), whose signature stands on more than
one line, or that has an effect clause, is not copied. A program whose
functions are all so has no such twin.

`unused-package-function` goes the other way: for a name under which only
bodies declare functions, a function of the package with the first one's
signature and another body. It is made for a program that imports nothing,
whose signature names types of the package or of the language alone.

## The programs

The suite twins a program of the result differential when its line says
`built` and the program ends. 593 programs are, of the 621 that are built:

- a program recorded as `timeout` (19 are) has no result to hold a twin
  to;
- a program that stands in a module (9 do: an `oak.mod` beside it or above
  it) is built in its module with the packages beside it, and a twin of it
  would be a twin of the module.

A twin is written to a file of its program's name in a directory of its
own and built there, by itself, as `oak build` builds a single file. What
was built runs in an empty directory beside it, with nothing on its
standard input. The commands, the time limits and the reading of how each
ended are the result differential's (`../differential/README.md`, "How a
result is observed"). One thing is read another way: a compiler that ends
with neither an executable nor a refusal gives the differential no result,
and gives this suite one (`no-verdict exit:70`), since the original was
built.

The verdict of `oak vet` is held with the build. `oak vet` is every
semantic gate without generating code, and `oak build` passes the same
gates before it emits: a twin that the front end refuses is a line
`refused-oak` with the code of the refusal, and one that `oak vet` accepts
and the C compiler refuses is a line `refused-c`.

## The ledger

`ledger.tsv` has one line for each twin that is known not to give what its
original is recorded to give, seven fields separated by tabs:

```
differential/verify-backends/cp/addcol.oak	unused-local-generic	built 0 e3b0c44298	built 255 e3b0c44298	docs/spec/10-syntax.md section 3; docs/spec/20-types.md section 11.2	the type checker (functions declared in a body, #1228)	local-generic-replaces-package
```

| Field | Value |
| --- | --- |
| program | The original, as `expected.tsv` names it. |
| transformation | The name of the rewrite. |
| recorded | The original's line of `expected.tsv`: status, exit, digest. |
| gave | What the twin did, written the same way; for a refusal the first code (`refused-oak OAK-T1003`); `no-verdict` and how the compiler ended when it gave none. |
| where, owner, finding | From the block of `findings.txt` that claims the line: the section that says the twin means what the original means, who the line goes to, and the name of the block. |

The file is written by `OAK_REGRESSIONS_TWINS=update` and never by hand.
With a `-run` pattern the lines of the twins that ran are replaced and the
others are kept. `findings.txt` is written by hand: a block for each
finding, with the transformations it is about, optionally the programs and
what the twins gave, the section, the owner, and an account.
`TestTwinsFiles` fails for a line no block claims and for a block that
claims no line, so a difference is never recorded without what the
specification says about it.

## When a twin differs

`TestTwins` first builds and runs the original the way it built the twin.
When the original does not give its own line, the failure says so and
nothing is said of the twin: that is the result differential's to report.
Otherwise there are two cases, and the failure prints what was rewritten
and what the compiler or the program said.

- **The transformation does not keep the meaning of this program.** The
  suite is repaired: the transformation leaves that kind of program, or
  that kind of name, alone, with the sentence of the specification that
  makes it different. The names of "The names that are not rewritten" and
  the order the bindings keep are of that kind.
- **It does.** Then the difference is a finding. It is not repaired in the
  change that finds it. Say in `findings.txt` what the specification
  gives, record the line, and report it:

  ```sh
  OAK_REGRESSIONS_TWINS=update go test ./regressions -run 'TestTwins/unused-local-generic' -count=1 -timeout 120m
  ```

A line that no longer differs fails too. The change that repairs a finding
takes its lines out of the ledger, and its block out of `findings.txt` when
those were its last, in the same pull request.

To look at a twin, keep it:

```sh
OAK_REGRESSIONS_KEEP=/tmp/oak-twins OAK_REGRESSIONS_TWINS=1 go test ./regressions -run 'TestTwins/unused-local-generic/cases/type-system' -count=1
```

## Another host

A twin is held to what its original is recorded to do, and that was
recorded on darwin/arm64 (`../differential/README.md`, "Another host"). On
another host, record that host's results for the tip first and compare
against them, without committing either.

A program whose result is undefined behavior in the emitted C can differ
from its twin with no defect of the front end: a reordering moves its
functions in the executable, and an added function moves everything after
it. Such a program is among the findings of the review already, and a
line of it here would say so. No line of the ledger is of that kind today.

## What it does not do

- It runs one lane, `oak build` at its defaults, because that is what the
  expected file records. The interpreter and the provers read the same
  tree, and a twin is not put to them. A cheap way to the interpreter is
  the session, given the program and then `main()` on its standard input:
  by hand it gave, for each twin of the ledger that builds, the result the
  built twin ends with. It reads its input in order, so it is no lane for
  a reordering.
- It makes each twin by one transformation. Two are not composed.
- It does not twin a program in a module or one that does not end.
- It leaves alone the names in the table above. A renaming that follows
  scopes, not spellings, would reach the names of builtins that a program
  binds, and types, variants and fields.

The transformations that are not made yet, each with the section that
would make it one:

| Transformation | Section | What it needs |
| --- | --- | --- |
| A body's declaration that nothing uses is removed | `docs/spec/10-syntax.md` section 3 for a function; for a binding, the initializer must have no effect and reach no trap (`docs/spec/60-effects-allocation.md` section 2) | The effect analysis's verdict on the initializer. |
| An operand is bound to a local first and the local used in its place | `docs/spec/10-syntax.md` section 3d: evaluation is left to right and an operand is evaluated completely before the one to its right | The type of the operand, which a literal takes from where it stands; the operand must be the first evaluated of its statement; a name not in scope (`OAK-T1003`). |
| A conditional is written as a match on `true` and `false`, and back | `docs/spec/10-syntax.md` section 3a: "all of these are the same match" | The arm rule of section 3b where an arm holds a bare `\|`. |
| A brace block is written by indentation, and back | `docs/spec/00-constitution.md`, "Syntax equivalence"; `docs/spec/10-syntax.md` section 4 | Section 4a: where a line break ends a statement. |
| A block around the tail of a statement list | `docs/spec/10-syntax.md` section 4c: a bare block is a scope of its own | No `defer` in the tail (it would run at the block's end) and no binding the rest reads. |
| A file is split in two, and two are joined | `docs/spec/83-modules.md` section 2: files are a storage spelling of a package | Building a directory, where the differential builds a file. |
| Parentheses around an operand | None found that says a parenthesized operand means the operand; sections 3b and 4a say where parentheses change how the text is read | A sentence of the specification. |
