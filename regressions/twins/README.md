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
makes its twins, and has two lanes to put them to:

- **the build**: the twin is built with `oak build` at its defaults and
  run, and held to the line recorded for the original;
- **the session**, when it is asked for: the twin is read by `oak repl`,
  the interpreter, which then evaluates `main()`, and is held to what the
  session says of the original in the same run.

A twin that gives another result, or that the compiler refuses, is a
difference, and every difference is a finding: either of the compiler, or
of the specification, which gave two programs one meaning that the compiler
does not.

The suite does not repair what it finds. `ledger.tsv` lists the differences
that are known and `findings.txt` says what the specification gives for
each. `TestTwins` (`../twins_run_test.go`) fails for a difference the
ledger does not hold, and for a line of the ledger that no longer differs.

## Running

```sh
OAK_REGRESSIONS_TWINS=1 go test ./regressions -run TestTwins -count=1 -timeout 120m
```

A pass makes 3,823 twins of 610 programs and builds and runs each: 13
minutes of processor time, and 21 minutes at four jobs on a host with
other work on it (2026-12-01). With the session lane it also gives 1,762
of them to the session, and takes nearly half as much again: 19 minutes
of processor time, which was 18 minutes at four jobs once and 39 an hour
later, on the same host with more work on it. So neither runs with
`go test ./regressions`; the variable turns the suite on. Without it the
test is skipped, and `TestTwinsFiles` (`../twins_test.go`) alone runs: it
makes every twin, with no compiler, in about ten seconds, and holds the
ledger, the findings and this page to each other.

| Variable | Effect |
| --- | --- |
| `OAK_REGRESSIONS_TWINS=1` | Build and run every twin and compare with `../differential/expected.tsv` and `ledger.tsv`. |
| `OAK_REGRESSIONS_TWINS=update` | The same, and write `ledger.tsv` again instead of failing on a difference. |
| `OAK_REGRESSIONS_TWINS_SESSION=1` | Put the twins to the session lane too ("The session" below). Without it the lines of that lane are neither compared nor written again. |
| `OAK_REGRESSIONS_TWINS_SEED=N` | Draw the shuffles and the samples from another seed. Such a run compares and does not record. |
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
counts the twins of each transformation and says how many differ on each
lane, how many twins the session lane compared and left out, how many
observations gave no result, the processor time of the pass and of its
sessions, and how long the longest build and the longest run took. The log
of a program's first twin says why the program is not put to the session
lane, when it is not. `go test ./regressions -run TestTwinsFiles -v`
counts the twins without building one, and says for each transformation why
programs have no twin of it.

The twins are deterministic. A twin is made from the text of its program
and nothing else; the draws of the suite, the order of a shuffle and the
programs of a sample, come from the seed and the path of the program. Two
runs with one seed make the same twins, and the seed is in the log, in the
ledger and in the message of a twin that fails.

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
| `conditional-as-match` | Every conditional written with positional branches (`c ? a | b`, `c ? { ... }`) is written as the match on `true` and `false` it is sugar for. One tree: built for one program in four. | `docs/spec/10-syntax.md` section 3a |
| `match-as-conditional` | The other way: every match whose two arms are `true` and then `false` is written with positional branches. One tree, and few programs have one: each is built. | `docs/spec/10-syntax.md` section 3a |
| `block-around-tail` | In each brace block of a body, the statements after the first are put in a block of their own: up to the block's last expression, from the last statement that declares a name it reads, and from the last `defer`, the last `try` and the last `barrier()` or shuffle of a kernel. | `docs/spec/10-syntax.md` section 4c |
| `while-by-indentation` | Every `while` body in braces is written by indentation. One tree: built for one program in four. | `docs/spec/00-constitution.md`, "Syntax equivalence"; `docs/spec/10-syntax.md` section 4 |
| `while-in-braces` | The other way: every `while` body written by indentation is put in braces. One tree, and few programs have one: each is built. | `docs/spec/00-constitution.md`, "Syntax equivalence"; `docs/spec/10-syntax.md` section 4 |
| `remove-unused` | A declaration of a body whose name the program spells nowhere else is taken away: a function, or a binding whose initializer is a literal, a conversion of one, or absent. | `docs/spec/10-syntax.md` sections 2, 3 and 3d |
| `parenthesize-operands` | Every operand of an operator, every argument of a call and every index is put in parentheses, but one that begins its line. One tree: built for one program in four. | `docs/spec/20-types.md` section 11.3, "Grouping and evaluation order are semantics"; `docs/spec/10-syntax.md` sections 3b, 4a and 15 |
| `rename-then-reorder` | Two together, for one program in four drawn from the seed: the names of the package and of the bodies are spelled another way, and then the declarations stand in the reverse order. | The sections of `rename-package`, `rename-locals` and `reverse-declarations` |
| `split-file` | The file is cut in two files of one package, built as a directory: the second holds the declarations after the middle, which are functions, types and interfaces, in the order they had. Both begin with the package clause. | `docs/spec/83-modules.md` section 2 |
| `add-then-reorder` | Two together, for one program in four drawn from the seed: the unused functions of `unused-local-function` and `unused-local-generic` are added, and then the declarations stand in the reverse order. | The sections of `unused-local-function`, `unused-local-generic` and `reverse-declarations` |
| `directory-of-one` | Nothing is rewritten. The file stands alone in a directory, under its own name, and the directory is built where the file was. | `docs/spec/83-modules.md` section 2; `docs/spec/115-tooling.md` section 1 |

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
  constant (`OAK-T0501`, an error of `oak vet` and of a build, and a
  warning of a check that generates no code). So the order of the bindings
  is part of what a program says,
  and a twin keeps it. It also keeps, among themselves, the declarations
  that are neither functions nor types nor interfaces (a tag schema, a
  protocol, a `static_assert`, a nested module): section 2 puts them in the
  same scope, and the suite has not read what each of their chapters says
  of order.
- **Files are a storage spelling of a package.** `83-modules.md` section
  2 again, and section 3.3: an import serves every file of the package. So
  a program is the same program as two files in a directory. The second
  file holds functions, types and interfaces only: what section 10a says
  of a binding's order it says of one file.
- **A file given alone is the root package of one file.** `83-modules.md`
  section 2 once more, and `115-tooling.md` section 1: a single file
  stands for a package where a command takes one, and it is loaded as the
  directory that holds it is. So a program is the same program as the
  directory that holds only its file, and the twin is the file itself,
  given as that directory. Until 2026-12-03 a file took a way of its own
  to the compiler, which had no package loader on it when the file
  imported no package by path: a nested module was refused in the file
  and built in the directory.
- **Evaluation is left to right, and an operand is evaluated completely
  before the operand to its right begins.** `10-syntax.md` section 3d,
  which calls it "a rule about observable behavior": the effects that
  occur, the values other operands observe, and which trap is reached
  first. So the operand a statement evaluates first may be evaluated a
  line earlier and its value kept in a local, and a local that is read
  once, first, by the statement after it may give way to the expression
  it holds. The same sentence lets a binding go whose initializer is a
  literal and whose value nothing reads; section 3 lets a function of a
  body go that nothing names, since a declaration runs nothing.
- **A conditional is a match.** `10-syntax.md` section 3a: `c ? a | b`,
  the same with a leading `|` on each branch, and the match on `true` and
  `false` "are the same match", and a conditional with one branch has an
  implicit empty second one.
- **A brace block in statement position is a scope of its own, and
  nothing else.** `10-syntax.md` section 4c: its bindings end with it, and
  assignments inside reach the declaring scope. So statements that declare
  nothing the rest reads may stand in a block of their own. A `defer` runs
  at the end of the block that holds it (section 4b), so one is left where
  it is.
- **A block in braces and by indentation is one syntax tree and one
  semantics.** `00-constitution.md`, "Syntax equivalence", and
  `10-syntax.md` section 4.
- **Parentheses group.** `20-types.md` section 11.3 ("Grouping and
  evaluation order are semantics"): the grouping of an expression is
  exactly its parse tree, the arithmetic operators are left-associative,
  parentheses group, and no phase may regroup. It is said of floating
  point, where grouping changes a value, and is the one sentence of the
  specification on what a parenthesis means; the syntax chapter says where
  one changes how the text is read (sections 3b, 4a and 15) and not what
  it is. An operand is a group already, so one in parentheses is the tree
  it was, and the suite holds the twin to that.

## How a twin is made

The tree has no printer that writes Oak. The `String` methods of its nodes
are a rendering that the parser does not read, `oak fmt` settles white
space, and the tree keeps no closing bracket, no comment and no modifier
(`pub` is a flag of the declaration it stands on). So a twin is not printed
from a tree. It is the original's own bytes, rewritten where the tree says:

- a renaming replaces the bytes of each token that spells a renamed name;
- a reordering cuts the file at the lines its declarations begin on, each
  with the `//` lines that stand directly on it, and joins the pieces in
  another order; a split writes the pieces to two files, each under the
  package clause;
- an added declaration is written on lines of its own: after the
  declaration it is named after, or after the last line;
- a rewrite of a body replaces a token or a call, adds a line, or takes
  one away: the call bound to a local on a new line before its statement,
  `| true =>` before a branch, a brace on a line of its own, a parenthesis
  before and after an operand.

Comments, white space and the layout of every line that is not rewritten
are the original's. Each twin is then read again by the parser and held to
the tree it was meant to have: the original's declarations with the new
spellings, in the other order, with the new ones among them; for a body,
the same declarations by name.

Five transformations write a program another way that the specification
calls **the same tree**: a conditional and its match, a loop body in braces
and by indentation, an operand in parentheses. Their twins are held to the
original's tree, node by node, and by nothing of where a node stands or
how its tokens were spelled. A twin that reads as another tree is not
built: `TestTwinsFiles` fails for it, with no compiler, because either the
parser reads two spellings of one tree as two, or the rewrite is wrong.
That check is of every program. What reads one tree twice has one thing
to say, so `TestTwins` builds these twins for one program in four, drawn
from the seed. The two that go from the longer spelling to the shorter
(`match-as-conditional`, `while-in-braces`) apply to few programs, and each
of those is built.

A rewrite that does not read back the way it was meant makes no twin.

The body of a theorem is left as it is written by every transformation of
bodies: `oak prove` reads it, and the lanes of this suite do not.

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
| The name of a type, a variant, a type parameter, a nested module, and what an import binds | Not among the transformations. |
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
Until #1269 this twin gave 2, and gave 1, as the source says, when the
added function stood at the end of the file or before `pick`.

The copy has **another body**, so that a compiler which takes the copy for
the original gives another result: a constant for a result that is a
number, a `Bool` or the unit, and otherwise the last parameter of the
result's type that is not the original's whole body. A function for which
the suite can write no other body (its result is a record, an array, a
view, and no parameter has that type), whose signature stands on more than
one line, or that has an effect clause, is not copied. A program whose
functions are all so has no such twin.

A program may declare a name of its own under the spelling of a builtin
type: a refinement (`u32: type = u64 where value < 4`), a function, a
binding. Where a type is written the spelling is then still the builtin's,
and a call of it is the program's declaration: the construction of the
refinement, the call of the function (`docs/spec/90-backend.md` section
16a; whether a declaration may take such a name is not settled). The
function the suite adds names a builtin type twice, as its result and as
the constructor of its value, and the constant it writes for a copied body
is a constructor as well. In such a program that text is a function whose
value is not of its result's type, and the checker refuses it
(`OAK-T1101`), so the twin would not mean what the program means. The
suite therefore writes the added function with the first of `u32`, `u16`,
`u8`, `u64`, `i32`, `i16`, `i8`, `i64` that the program declares no name
for, and does not copy a function whose constant it would write by a name
the program declares. Twelve of the suite's programs declare such a name.

`unused-package-function` goes the other way: for a name under which only
bodies declare functions, a function of the package with the first one's
signature and another body. It is made for a program that imports nothing,
whose signature names types of the package or of the language alone.

### The operand that is bound first

`hoist-operand` walks down from a statement's expression along what is
evaluated first: the left operand of an operator, the first argument of a
call, what is indexed, the condition of a conditional. The first call it
meets below the statement's own expression is bound on the line before:

```oak
x: u32 = sum(sum(u32(1), u32(2)), u32(3))
```

```oak
twin_hoisted_1: u32 = sum(u32(1), u32(2))
x: u32 = sum(twin_hoisted_1, u32(3))
```

The statements are those whose expression is evaluated once where the
statement stands: a declaration, an assignment to a name, an expression, a
`return`. A loop's condition is not, and neither is what is deferred. The
walk stops where the order is not the order of writing: at the second
operand of anything, at `value |> f(a)`, at a builtin that may evaluate
nothing (`len` of an array) or that takes something other than a value
(`size_of[T]()`, `static_assert`).

The local is declared with its type, so the call must have one wherever it
stands, and the suite reads it without a checker: the declared result of a
function of the package, the type a constructor names (`u32(x)`), the type
a conversion begins with (`i32_bits_u32(x)`). Only a number or a `Bool` is
bound: a copy of one is the value, with nothing to borrow or to move.

`inline-local` is the other way, for a local that holds such a call and is
read once, as the first thing the next statement evaluates.

### The block that is added

`block-around-tail` puts the statements after the first of a brace block
in a block of their own. Five things keep statements out of it:

- the block's last expression, which may be its value;
- what that expression reads: the new block begins after the last
  statement that declares a name spelled outside it, and after the last
  `defer`;
- a propagation. `x: T = try e` is legal only where the block's value is
  the function's result, and "a bare nested `{ … }` is a statement whose
  value is `()`, not a tail expression" (section 2d): in a block of its own
  the `try` is refused (`OAK-M0401`). The new block begins after the last
  statement that holds one;
- a barrier or a shuffle of a kernel. `barrier()` and a statement that
  holds `simd_shuffle_xor` stand at the top level of the kernel's body,
  where its phases are told apart (`docs/spec/56-kernels.md` section 2a):
  in a block of its own either is refused (`OAK-K0101`). The new block
  begins after the last statement that holds one;
- how a brace is read. A brace on the line after a name is read with the
  name, as the record literal of a type, so the new block begins after a
  statement that ends in something else. And braces whose content begins
  with a name and a colon and holds no `=` before its end are a record
  (section 4c), so the new block begins at a statement that reads as one.

## The programs

The suite twins a program of the result differential when its line says
`built` and the program ends: 610 of the 629 that are built. The other 19
are recorded as `timeout` and have no result to hold a twin to.

A program that stands in a module (an `oak.mod` beside it or above it) is
built in a copy of the module: its directory, and the directories its
manifest replaces dependencies with when they stand beside it. A module
whose manifest replaces a dependency by a directory further away, or whose
dependency replaces another, is not copied, and its programs have no twin.

A twin is written to a directory of its own and built there: a file by
itself, as `oak build` builds a single file, or the directory of a twin of
two files and of the twin that is its file's directory. What was built runs in an empty directory beside it, with
nothing on its standard input. The commands, the time limits and the
reading of how each ended are the result differential's
(`../differential/README.md`, "How a result is observed"). One thing is
read another way: a compiler that ends with neither an executable nor a
refusal gives the differential no result, and gives this suite one
(`no-verdict exit:70`), since the original was built.

The verdict of `oak vet` is held with the build. `oak vet` is every
semantic gate without generating code, and `oak build` passes the same
gates before it emits: a twin that the front end refuses is a line
`refused-oak` with the code of the refusal, and one that `oak vet` accepts
and the C compiler refuses is a line `refused-c`.

## The session

The session is the cheap way to the interpreter, which is also what
decides theorems for `oak prove`. It is given the program on its standard
input, one declaration after the other as the file has them, and then
`main()`, and what it answers to that is the program's value: `says 42`,
or `says ERROR: assertion failed` for a trap. A twin one of whose
declarations the session does not take is `refused-session` with the first
code the session reported: what it then says of `main()` follows from
that.

- The original is asked once, in the same run. Nothing records what the
  session says of a program, so a twin is held to its original and not to
  a file.
- A program the session answers with a diagnostic gives nothing to hold a
  twin to: the session did not run it. Neither does one the session takes
  more than five seconds of processor time for: the interpreter takes
  minutes for a loop of some hundred million turns that the built program
  runs in a second, and it checks its whole program again for each
  declaration it is given. The bound is on processor time and not on the
  clock, so that the lane has the same programs on a busy machine. The
  twins of both are put to the build alone.
- The session reads its input in order, so a twin whose declarations stand
  in another order, or in two files, is not put to it; nor is a program in
  a module, nor the twin that is a directory, whose text is the
  original's.

The lane is asked for because of what it costs. In a pass of 2026-12-01
it compared 1,762 twins in 5 minutes 49 seconds of processor time, where
the builds and the runs of all 3,823 took 13 minutes. It left out 375
twins: those of 89 programs the session does not run and of 10 it takes
more than five seconds of processor time for.

A session reads lines, and a file is not always the lines a session takes
(`docs/spec/115-tooling.md` section 1: an input is one line, or several
when a line stops inside a construct). A sum type whose variants each
begin a line ends, as an input, after its first variant, and the session
has a type of one variant and then a line it cannot read. Such a program
is among those the session does not run, by the chapter's own rule, and it
is no line of the ledger. What is a line is a twin the session does not
take inside braces that are still open, where the chapter says the input
goes on.

## The ledger

`ledger.tsv` has one line for each twin that is known not to give what its
original gives, eight fields separated by tabs:

```
cases/post-review/d20-generic-return-in-record-field.oak	block-around-tail	build	built 42 e3b0c44298	refused-oak OAK-T1101	docs/spec/10-syntax.md sections 2e and 4c	the parser's lowering of returns (parser/return.go)	return-in-bare-block
cases/post-review/d20-generic-return-in-record-field.oak	block-around-tail	session	says 42	refused-session OAK-T1101	docs/spec/10-syntax.md sections 2e and 4c	the parser's lowering of returns (parser/return.go)	return-in-bare-block
```

| Field | Value |
| --- | --- |
| program | The original, as `expected.tsv` names it. |
| transformation | The name of the rewrite. |
| lane | `build` or `session`. |
| original | On the build lane, the original's line of `expected.tsv`: status, exit, digest. On the session lane, what the session says of the original. |
| twin | What the twin did, written the same way; for a refusal the first code (`refused-oak OAK-T1003`, `refused-session OAK-P1001`); `no-verdict` and how the compiler ended when it gave none. |
| where, owner, finding | From the block of `findings.txt` that claims the line: the section that says the twin means what the original means, who the line goes to, and the name of the block. |

The file is written by `OAK_REGRESSIONS_TWINS=update` and never by hand.
With a `-run` pattern the lines of the twins that ran are replaced and the
others are kept, as are the lines of the session lane in a run without it.
A line of seven fields is one written before the suite had lanes: it is
read as a line of the build lane, so that a branch which took such a
ledger in can write it again. `findings.txt` is written by hand: a block
for each finding, with the transformations it is about, optionally the
programs, the lanes and what the twins gave, the section, the owner, and
an account with one program and what each lane gives for it. A finding
about a transformation is also about the twins that apply it with others.
`TestTwinsFiles` fails for a line no block claims and for a block that
claims no line, so a difference is never recorded without what the
specification says about it.

One kind of block claims no line. Writing a transformation means reading
what the specification says of a form, and trying it; what turns up there
is sometimes a form the suite must keep its twins off, because the
specification gives it another meaning. A defect of the compiler in such a
form is recorded all the same, in a block with `by hand:` and the reason
no twin shows it. It names no transformation.

## When a twin differs

On the build lane `TestTwins` first builds and runs the original the way
it built the twin. When the original does not give its own line, the
failure says so and nothing is said of the twin: that is the result
differential's to report. Otherwise there are two cases, and the failure
prints what was rewritten and what the compiler or the program said.

- **The transformation does not keep the meaning of this program.** The
  suite is repaired: the transformation leaves that kind of program, or
  that kind of name, alone, with the sentence of the specification that
  makes it different. The names of "The names that are not rewritten", the
  order the bindings keep and the braces that read as a record are of that
  kind.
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

- It puts a twin to the build and, when asked, to the session. `oak prove`
  decides theorems, and a twin is not put to it: that needs a theorem
  about each program's result.
- The session lane leaves out the twins it cannot read in order and the
  programs the session does not run, or not in five seconds of processor
  time.
- Two transformations are composed for one program in four, in two
  combinations. The others are applied alone.
- It does not twin a program that does not end, or one in a module that
  reaches further than the directories beside it.
- It leaves alone the names in the table above. A renaming that follows
  scopes, not spellings, would reach the names of builtins that a program
  binds, and types, variants and fields.
- It hoists a call whose type it can read without a checker, and only
  what a statement evaluates first.
- No program of the differential is a package of two files, so none is
  joined into one: the split is the only twin across files.
