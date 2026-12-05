# The instruction forms the native lane emits

Two lists, one for each tier-1 target of the AArch64 lane, and beside
each a list of the forms that only the catalogs of `simd` and `arm64`
reach ("The catalogs") and a list of the forms that only the builtin
operations on scalars reach ("The builtin operations"):

| File | Target |
| --- | --- |
| `darwin-arm64.txt` | darwin/arm64 |
| `linux-arm64.txt` | linux/arm64 |

Each holds every instruction form the native backend (`nativegen`) puts
into a body when it lowers the standard library and the regression corpus
for that target, and says of each form whether the validator (`asm.Verify`)
has a model for it. A test holds the lists to the compiler.

They are row N1 of `docs/notes/v1-roadmap-2026-12/instruction-models.md`,
and they are **the scope of row E3**: the description of the instruction
set in Oak owes an entry for every form listed here, and gate G17 (the
finish line's condition 1) is checked against these files. A form that is
`emitted-only` is the trusted surface of the lane: the compiler emits it
and nothing models it.

## Running

```sh
go test ./asm/census
OAK_CENSUS=1 go test ./asm/census -run '^TestCensus$' -count=1 -timeout 30m
OAK_CENSUS=update go test ./asm/census -run '^TestCensus$' -count=1 -timeout 30m
```

The first is part of `go test ./...` and does not take the census.
`TestCensusFiles` holds that the lists are as the census writes them (well
formed, sorted, each form once) and that their validator column says what
the validator's sources say today; `TestValidatorStages` holds the reading
of those sources; `TestForms` and `TestLists` hold the definition of a
form and the format of a list; `TestLeftOut` holds the cases this file
says the census leaves out. `TestObserverChangesNoBuild` builds the
programs of the corpus that state a result for `oak build --native`, with
the verifier, and holds two things: each build is the same bytes with the
census's observer installed, and every form of those builds is a form of
the lists. Together they take a few seconds.

The second takes the census and fails when the forms of a target are not
its list: it names the forms added, the forms removed, and the forms the
validator takes or models otherwise. With `-v` it logs, for each target,
what was lowered, the forms that are `emitted-only` with the bodies they
were seen in, and the forms only one target has. The third writes the
lists. The lists are never edited by hand.

The census does not run the verifier and builds no solver. For the two
targets it takes seven to eleven minutes, by how busy the host is, 35 to
40 minutes of processor time, and up to 1.9 GB at its peak, which is why
it runs on request.

## What is lowered, and where the forms are read

For each target, in one process:

1. **The standard library.** One program that imports the bootstrap
   module (`import(std)`), the testing module (`import(testing)`) and
   every package of `stdlib.Packages`. A program that imports a package
   holds all of the package's functions and all of what it imports, and
   the lane lowers every function of a program that has no entry point.
   The program is lowered in four shards (`OAK_NATIVE_ONLY=shard:i/4`), so
   that no lowering holds every body of the library at once; the shards
   partition the functions, so each is lowered once. A function the lane
   leaves to the C backend has no forms here.
2. **The regression corpus.** Every case of `regressions/cases/` whose
   header says the front end accepts it, lowered as an executable is: the
   bodies its entry point reaches. A case that names an array of more
   than 2^20 elements is left out ("What the census does not see").
3. **The start stub.** Linux has one (`bl`, `movz`, `svc`); it is taken
   from the function the encoder is given (`asm.StartFunction`). On darwin
   the loader calls the entry and there is no stub.

The forms are read where a lowered body enters package `asm`: at the seam
checker (`asm.CheckWithFacts`, through `asm.ObserveChecked`), as the
instruction values the lane built (`nativegen`, and the passes of package
`machine` it runs), before anything is encoded. A hand-written unit comes
through `asm.Check` and is not read: the census is of the lane.

**Every candidate is read, not only the body a build would ship.** For one
function the lane lowers the plain form and the forms its transforms
propose, the seam checker admits or refuses each, and the verifier's
verdicts decide which admitted form ships (`docs/spec/90-backend.md`
section 16). The census reads every form the checker admits, and for the
instruction realizations (`docs/spec/74-bits.md` section 3.3) every
instruction expression the lane proposes and the checker admits. So a form
is listed when some verdict of the verifier could put it into a body. A
body the checker refuses is not read.

**The lane is the default one.** The switches a build reads from the
environment are held to their defaults, so the lists do not depend on the
shell that runs the census. The two transforms a build leaves off unless
it is asked, `OAK_NATIVE_LOOP_RESULT_HOMES` and `OAK_NATIVE_UNROLL_SMALL`,
are off here too: what they would add is not listed.

**The verifier is not run.** `OAK_VERIFY_ONLY` names no function, so every
body is trusted without a look, the search keeps the plain lowering, and
no realization is kept. Two kinds of body are therefore never lowered
here: a function lowered from its proven realization through the search,
and a caller with the realization's instruction where its call was. The
instruction is the realization's, which is read where it was proposed;
what the census cannot see is a form that only the code around such an
instruction would have. `TestObserverChangesNoBuild` holds the other side
for the programs it builds: they are lowered with the verifier, and every
form of theirs is to be listed.

## A form

A form is a mnemonic and an operand shape: for each operand, what kind it
is. It does not say which register an operand names, nor which value an
immediate, an offset, a shift amount, a lane index or a condition holds.

| Token | Operand |
| --- | --- |
| `x`, `w` | A general register, 64 or 32 bits. |
| `xzr`, `wzr` | The zero register. |
| `sp` | The stack pointer. |
| `b`, `h`, `s`, `d`, `q` | A vector register through a scalar view of that width. |
| `v.16b`, `v.4s`, … | A vector register as lanes: its arrangement. |
| `v.s[i]`, `v.b[i]`, … | One lane of a vector register. |
| `v` | A whole vector register. |
| `#imm` | An immediate. |
| `#imm lsl #s` | An immediate with a shift (`movz w, #1, lsl #16`; `add x, x, #1, lsl #12`). |
| `#fimm` | A floating-point immediate. |
| `x lsl #s`, `w lsr #s`, … | A register shifted by a constant: the kind of shift. |
| `w uxtw`, `w uxtw #s`, … | A register extended, and whether it is also scaled. |
| `[x]`, `[sp]` | Memory at a base register. |
| `[x, #imm]`, `[sp, #imm]` | A base and an offset that is not zero. |
| `[sp, #imm]!` | Pre-index: the base is written back before the access. |
| `[sp], #imm` | Post-index: the base is written back after it. |
| `[x, w, uxtw #s]`, `[x, x, lsl #s]`, `[x, w, uxtw]`, … | A base and an index register: how the index is extended, and whether it is scaled. |
| `label` | A label of the body: a branch to it stays in the body. |
| `sym` | A symbol of the program: a call, a tail transfer, a page address. |
| `:lo12:sym` | The low twelve bits of a symbol's address. |
| `cond` | A condition code as an operand (`csel`, `cset`, `ccmp`). |
| `ish`, `sy`, … | A barrier's option, by name: it is which barrier. |
| `{v.16b}` | A register list. |
| `-` | No operand. |

A conditional branch is the mnemonic `b.cond`. A logical immediate
(`and`, `orr`, `eor`, `tst`) and a pc-relative operand (`label`, `sym`) are
told by the mnemonic and the token together.

### What the shape tells apart in the validator, and what it does not

The shape is meant to be as fine as what the validator's step functions
branch on, so that a shape they do not handle cannot enter a body without
changing a list. Read against `step`, `stepISA`, `stepFloat`, `stepVector`
and the dispatch of `pathExecutor.run` (`asm/verify.go`,
`asm/isa_semantics.go`, `asm/verify_float.go`, `asm/verify_vector.go`):

| The validator branches on | The shape |
| --- | --- |
| The mnemonic, and the number of operands. | Tells. |
| The kind of each operand: register, immediate, shifted or extended register, symbol, condition (`operandTerm`; `add` with `:lo12:`; `movk` without an immediate). | Tells. |
| The width of a general register, and `sp` as a destination or a source (`add x, sp, #imm` is a frame address; `sub sp, sp, #imm` moves the frame). | Tells. |
| A vector register among the operands, which sends the instruction to `stepVector`. | Tells. |
| The scalar view of each float operand and whether they agree ("mixed views"); an integer register as the source or the destination of a conversion. | Tells. |
| The arrangement of each vector operand and whether they agree; the arrangements a case takes (`tbl` and `ext` at `16b`, `cnt` at `8b` and `16b`, `addp d, v.2d`); a lane against a scalar or a general register (`dup`, `umov`, `mov`). | Tells. |
| The length of a register list (`tbl` with one table). | Tells. |
| A memory operand last, its base (`sp` or a general register), an index register, pre- and post-index, and an offset of zero (an atomic takes a bare `[x]`). | Tells. |
| A register or an immediate as the count of a shift (a variable shift is guarded). | Tells. |
| An immediate with a shift (`cmp w, #imm` bounds an index only without one). | Tells. |
| A branch to a label of the body or to another function (a tail transfer). | Tells. |
| Which barrier a `dmb` is. | Tells. |
| **The condition code**: `csel`, `cset`, `ccmp`, `b.cond` and their kin are refused for a code outside `verifiableConditions`. | Does not tell. The test holds it another way: an instruction with a condition the validator does not read fails the census. |
| **The value of an immediate**: a bit field inside its register, `extr` with zero, a shift count below the lane width, `cmeq` against `#0`, `fcmp` against `#0.0`, the bit a `tbz` tests, a wide move's sixteen bits. | Does not tell. The encoder refuses the values the instruction set does not have. |
| **Which register**: `orr v, v, v` of a register with itself is a move; a base register that holds a frame address, a span's base or a global's page (the state of the path). | Does not tell. |
| **The lane index** of a lane operand. | Does not tell. |

A form is not an encoding. The encoder chooses between encodings by the
value of an operand, and the form does not say which: `mov w, #imm` is
`movz`, `movn` or `orr` with a bitmask; a load or a store whose offset is
not a multiple of its size is the unscaled instruction (`ldr` as `ldur`);
`adrl` is `adrp` and `add` (`asm/encode.go`). The description of row E3 is
by encoding, so it owes every encoding a listed form can take.

## Modeled or emitted-only

The fourth column of a list says whether the validator has a model for
the form, and the third where it would take it. Both are read from the
validator's sources, not from a list kept here (`model.go`).

`pathExecutor.run` takes an instruction in one of five places, tried in
this order:

| Stage | Takes | Its mnemonics are read from |
| --- | --- | --- |
| `system` | A mnemonic of the system-effect model, as an ordered event. | The keys of `systemEffectMnemonics`. |
| `control` | A return, a trap, a call, a branch, a table's address. | The cases of the executor's own switch in `pathExecutor.run`. |
| `memory` | An instruction whose last operand is a memory operand. | `isLoad`, `isStoreMnemonic`, `isExclusiveStore`, `registerFrameMemory`, and the executor's `atomicInstruction`, `frameAccess`, `registerFrameAccess`, `loadPair`, `load`, `loadVector`, `globalStore`, `spanStore`. |
| `vector` | An instruction with a vector register among its operands. | `stepVector`, which tries `stepFloat` first. |
| `integer` | Everything else. | `step`, which ends in `stepISA`, and `bindGlobalAddress`. |

A stage's mnemonics are the string literals its functions compare an
instruction's mnemonic with: the cases of a switch on it, `==`, and a map
indexed by it. A function that one of them calls with the instruction, or
with its mnemonic, is read too when it answers as a step function or a
predicate does. A case that only refuses is left out: the validator names
`svc` to say that control leaves the verified body, and that is not a
model.

A form is **`modeled`** when the stage that takes it names its mnemonic,
and **`emitted-only`** when it does not.

Three limits, all of them toward calling a form modeled:

- **It is by mnemonic at a stage, not by shape.** A case can still refuse
  an operand it reads (the table above), and the validator then says so
  for the body that holds it ("not verified"). The census does not run
  the step functions on a form.
- **A case is read whole.** A case that names several mnemonics and
  refuses some of them by a test inside it is read as taking them all:
  `stepISA` names `dc`, `ic` and `at` beside the hints it takes as having
  no value, and refuses them on its next lines. The lane emits none of
  the three.
- **A model is not a proof.** `modeled` says that the executor has a case.
  Whether a body is proven is the verifier's verdict about that body.

The routing between the stages is written in `model.go` after
`pathExecutor.run`, by hand; the sets are the code's. `ReadValidator`
fails when a function it reads is no longer declared, and
`TestValidatorStages` when a stage stops naming what it is known to take.

## The lists

A line is five fields separated by tabs: the mnemonic, the operands (`-`
for none), the stage that takes the form, `modeled` or `emitted-only`,
and the number of instructions of the form the census saw. The lines are
sorted by mnemonic and then by operands, and a form is listed once.

**The count is not compared.** It moves with every change to the library,
and it counts every candidate of every function, so it is not the number
of instructions in a program. It is not the same from one run to the next
on one tree either: the search does not always check the same number of
candidates. It says which forms are common.

## When the lists change

`TestCensus` fails when the forms a target's lowering gives are not its
list.

- **A form is added.** The lane emits something it did not: a new
  transform, a new instruction function, a new operand kind. Record it,
  say in the pull request which forms the change adds and why, and look
  at the fourth column: an `emitted-only` form is one more instruction
  nothing checks. The description of row E3 owes the form an entry.
- **A form is removed.** Nothing in the library or the corpus reaches it
  any more. Record it, and say whether the lane can still emit it: if it
  can, a program that does belongs in the corpus.
- **A form is taken or modeled otherwise.** The validator gained or lost a
  case. `TestCensusFiles` says so without lowering anything.

## The catalogs

The two lists are a census of two bodies of code, so they are as wide as
what the library and the corpus happen to call. A member of the `simd`
catalog or of the `arm64` catalog (`docs/spec/93-simd.md`,
`92-ffi.md` section 3, `95-aarch64-barriers.md` and the chapters after
it) that neither calls is in no list, however plainly the lane lowers it:
on 2026-12-02 a few cases of the corpus called `simd.add_u32x4`,
`simd.eq_u32x4`, `simd.all_u32x4` and `arm64.isb`, and the lane emitted
four forms that no list held.

The census has a third part for them. The catalog sweep
(`regressions/catalog/README.md`) holds one generated program for every
member of both catalogs, and a second for a few. The member stands alone
in a function of the program, its **kernel**, whose name starts with
`op`; the rest of the program drives the kernel. Each program is lowered
as a case of the corpus is, with the same switches, and its forms are
read at the same seam. The forms the programs emit that a target's list
does not hold are that target's **catalog list**:

| File | Target |
| --- | --- |
| `catalog-darwin-arm64.txt` | darwin/arm64 |
| `catalog-linux-arm64.txt` | linux/arm64 |

A line is a line of a census list and two fields more, separated by tabs:
what the instruction model (`isa/arm64`) has for the form, `entry` or
`no-entry`, and one instruction of the form as the lane spells it. The
count and the instruction are not compared.

```sh
go test ./asm/census
OAK_CENSUS=update go test ./asm/census -run '^TestCatalog$' -count=1
```

`TestCatalog` lowers the programs for both targets and holds the forms
outside the census lists to the catalog lists; it takes about twenty
seconds and needs no switch, so it runs with the package's other tests,
and with `OAK_CENSUS=update` it writes the catalog lists. It never writes
the two lists of the census. `TestCatalogFiles` holds the catalog lists as
they are committed, without lowering: each is as the census writes it,
holds no form of the target's census list, and says of every form what
the validator's sources and the instruction model say today.
`TestCatalogLists` holds the format.

**The instruction model's column.** The model exports the mnemonics it
models, each with the Oak function that is its meaning
(`ModeledMnemonics`, `Model`), a decoder of a machine word and the
encoder of what it decoded (`DecodeWord`, `EncodeInsn`). It has no
question "is this form yours", so the census asks those of the
instructions of a form: a form has an `entry` when the model names its
mnemonic with a function it declares, and decodes every instruction of
the form that the census saw to a class that encodes to the same word.
The instruction a line shows is one the model does not take, when there
is one, and of those the one that sorts first: an instruction the lane
emits, with the operands it emits it with, where a made-up one would have
an immediate the instruction set does not have.

**What the lists say of a member.** With `-v`, `TestCatalog` logs for
each form outside the census lists the programs in whose kernel it was
seen, or that only the code that drives a kernel holds it, and the
programs none of whose kernels the lane lowers: a member the lane leaves
to the C backend has no forms. A member of the scalable API, a register
made, read or written through an `unsafe` block, and an operation at a
count that is not a literal are left to the C backend today.

**A program the lane refuses.** The sweep's ledger
(`regressions/catalog/ledger.tsv`) lists the programs the native build is
known to refuse. The lowering of such a program fails here too, after
the bodies the seam checker admitted were read: where the checker admits
the kernel and refuses its caller, the forms of the kernel are listed,
and where it refuses the kernel, the member has no forms from that
program. A program that is not lowered and is not in the ledger fails
`TestCatalog`, and so does a program of the ledger that lowers.

### When a catalog list changes

- **A form is added.** A program emits a form that neither list of the
  target has: a member that is new, a lowering the lane learned, a kernel
  the lane lowers now, or the code that drives a kernel, which has forms
  of its own where the lane lowers it. Record it and say in the pull
  request which member emits it, or that only the code that drives one
  does. The description of row E3 owes the form an entry, as it owes one
  to every form of the two lists; `no-entry` says that it has none.
- **A form left.** The target's census list holds it now, because the
  library or the corpus call the member (`TestCatalogFiles` says so
  without lowering, once the census lists are written again), or no
  program emits it any more. Record it, and in the second case say
  whether the lane can still emit it.
- **The validator or the instruction model takes a form otherwise.** The
  validator gained or lost a case, or the model an entry.
  `TestCatalogFiles` says so without lowering. The change that adds the
  entry to the model writes the catalog lists again.

A catalog that gains a member gains a program first
(`regressions/catalog/README.md`, "When a catalog changes"), and the
catalog lists follow.

## The builtin operations

The catalogs are libraries. The operations the language itself has on
scalars (`docs/spec/20-types.md` section 11: the operators, the
constructors and conversions, the checked arithmetic, the floating-point
intrinsics of section 11.3.5) were in a list as far as the library, the
corpus and the catalog programs use them, and no further. On 2026-12-03
no list held a scalar `fmin`, `fmax`, `fminnm`, `fmaxnm` or `fmadd`, nor
any of the five rounding instructions `frintm`, `frintp`, `frintz`,
`frinta` and `frintn`, which are what the lane lowers `min`, `max`,
`min_num`, `max_num`, `fma`, `floor`, `ceil`, `trunc`, `round` and
`round_even` to; a case of the corpus that called `min` on an `f64` had
moved the census, and its author changed the case.

The census has a fourth part for them. The value differential
(`regressions/values/README.md`) holds every builtin operation on scalars
that the type checker accepts, at each combination of operand types it
takes, and gives its native lane one generated program for each part of
a family of operations. In such a program each operation stands alone in
a function, its **kernel** (`op0`, `op1` and so on), which declares that
it has no effect and so stays a function; a driver calls the kernel on
the rows of a table and prints each result.
`regressions.ValuePrograms` makes those programs outside a test, from
the differential's recorded files, with every operation of the part.
Each is lowered as a case of the corpus is, with the same switches, and
its forms are read at the same seam. The forms the programs emit that
neither a target's census list nor its catalog list holds are that
target's **list of the value programs**:

| File | Target |
| --- | --- |
| `values-darwin-arm64.txt` | darwin/arm64 |
| `values-linux-arm64.txt` | linux/arm64 |

A line is a line of a catalog list: the five fields of a census list,
what the instruction model has for the form, and one instruction of the
form.

```sh
go test ./asm/census
OAK_CENSUS=1 go test ./asm/census -run '^TestValues$' -count=1
OAK_CENSUS=update go test ./asm/census -run '^TestValues$' -count=1
```

`TestValues` lowers the programs for both targets and holds the forms
outside the other two lists to these lists. The lane lowers some twenty
thousand bodies of them for a target, candidates included, which took
about two and a half minutes for the two targets on a busy host, so the
test runs on request, behind the census's switch; with
`OAK_CENSUS=update` it writes the lists of the value programs and no
other list.
`TestValuesFiles` runs with the package's other tests and holds the lists
as they are committed, without lowering: each is as the census writes
it, holds no form of the target's census list or of its catalog list,
and says of every form what the validator's sources and the instruction
model say today. `TestValuesLists` holds the format.

**What the validator's column shows, and what it does not.** A form that
is `emitted-only` here is an instruction the lane emits for a builtin
operation and that nothing models: the verifier says of a body that holds
one that it is not verified, and a build keeps the body as trusted
(`docs/spec/94-assembler.md` section 5). When the part was added those
were the ten forms of the five rounding instructions, at `s` and at `d`.
The column is of a form and not of a body: a body can be trusted with
every form of it modeled, for something the verifier does not model in
the Oak body. When the part was added sixteen conversions from a float
to an integer of 8 or 16 bits were (`not verified (the Oak body contains
conversion of a float to u8 (the narrow saturation is not modeled))`),
and no column of a list shows them. The verdict of a body is the
verifier's, and the census does not ask for it.

**What the lists say of an operation.** With `-v`, `TestValues` logs for
each family how many programs and operations it has, of how many
operations the lane lowers a body and how many it leaves to the C
backend, with the lane's reasons; and for each form outside the other
lists the operations in whose kernel it was seen, or that only the code
that drives the operations holds it. An operation the lane leaves to the
C backend has no forms. `TestValuesFiles` logs how many forms and
mnemonics the three lists of a target hold together.

**Held to the differential's native lane.** The native lane of the
differential builds the same programs, with the verifier, and
`regressions/values/coverage.tsv` records the operations whose body the
native backend leaves to the C backend. `TestValues` holds what it
lowers to that record, for both targets: a program that does not lower,
an operation the lane is recorded to run and whose kernel is not read
here, and an operation the lane is recorded to leave to the C backend
and whose kernel is read here each fail the test. The first two are
findings, and so is the third unless the lane has learned the operation
(`regressions/values/README.md`, "When the lanes disagree" and "When a
line changes"). Two things the differential takes out of its native
lane's program stay in the program here: an operation whose emitted C
the C compiler refuses, which the census has no C compiler to notice,
and an operation whose lowered body the validator refuses, which is
lowered here without the verifier, so its forms are listed.

### When a list of the value programs changes

- **A form is added.** A program emits a form that no list of the target
  has: an operation that is new, a lowering the lane learned or changed,
  a kernel the lane lowers now, or the code that drives the operations,
  which has forms of its own. Record it and say in the pull request
  which operation emits it, or that only the code that drives one does.
  Look at both columns: an `emitted-only` form is one more instruction of
  a builtin operation that nothing checks, and the description of row E3
  owes the form an entry; `no-entry` says that it has none.
- **A form left.** The target's census list or its catalog list holds it
  now, because the library, the corpus or a catalog program reaches it
  (`TestValuesFiles` says so without lowering, once those lists are
  written again), or no program emits it any more. Record it, and in the
  second case say whether the lane can still emit it.
- **The validator or the instruction model takes a form otherwise.** The
  validator gained or lost a case, or the model an entry.
  `TestValuesFiles` says so without lowering. The change that adds the
  case or the entry writes the lists again.
- **The lane lowers an operation otherwise than the differential
  records.** Run the differential (`OAK_REGRESSIONS_VALUES=1`,
  `regressions/values/README.md`): when the lane has learned an
  operation, or left one, the differential records it and the lists
  follow; when the differential's native lane and the census lower one
  program otherwise, report it.

Each list is what the lists before it do not hold: the catalog lists are
written against the census lists, and these against both. After a census
list or a catalog list is written again, `TestValuesFiles` names the
forms of these lists that the other holds now.

A builtin operation that is added reaches the differential first
(`regressions/values/README.md`, "The operations"): its table of
operations gains the operation, the programs gain it with the table, and
the lists follow.

## What the census does not see

- **What the library and the corpus do not reach.** The lists are a
  census of two bodies of code, not of the emitter. The pull request that
  added the census lists the mnemonics the lane can build (`nativegen`
  and `machine`) that it did not see. The members of the `simd` and
  `arm64` catalogs are reached by the third part ("The catalogs"), at the
  operands its programs give them, and are listed apart; so are the
  builtin operations on scalars, by the fourth ("The builtin
  operations"), at the operand types the type checker accepts. A function
  of the library that the lane leaves to the C backend is not reached
  either: the census's log counts them and groups the lane's reasons.
- **Programs of the corpus that name an array of more than 2^20
  elements.** The lane's lowering is linear in the length of an array: it
  zeroes a local with one instruction for every sixteen bytes, and lays
  out a global that nothing writes as a table, byte for byte. A program
  with an array of 2^32 elements is not lowered in the time or the memory
  a test has, so the census does not try one. Ten cases are left out
  today, and the census's log names them with the length each names.
  Four name an array:
  `compiler-pipeline/f05-type-at-the-size-limit`,
  `post-review/d25-long-array-is-zeroed`,
  `post-review/d25-slice-of-a-long-array-that-fits` and
  `post-review/d26-prove-a-would-be-table-over-the-bound`. The second and
  the third are the reason for the rule; the other two lower in
  milliseconds and are left out by the same rule. Six name no array: each
  gives a value parameter an argument of 2^63 and above in a type
  application or in a call, `Tag[18446744073709551615]`
  (`docs/spec/20-types.md` section 11.0), and the rule reads a number in
  brackets as a length:
  `post-review/d95-call-at-the-top-of-u64`,
  `post-review/d95-function-value-at-the-top-of-u64`,
  `post-review/d95-one-number-in-two-bases-is-one-instance`,
  `post-review/d95-refinement-at-the-top-of-u64`,
  `post-review/d95-two-numbers-are-two-instances` and
  `post-review/d95-type-argument-at-the-top-of-u64`. `TestLeftOut` holds
  these names to the corpus.
- **The other lanes.** RV64 (`nativegen/rv64.go`), and the freestanding
  targets: their start stubs hold system instructions, and the AArch64
  one lowers without SIMD.
- **Hand-written units** (`.oakasm`): the library's hash unit is not the
  lane's output.
- **Bodies that exist only after a proof** (above).
