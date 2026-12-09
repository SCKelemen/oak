# The catalog sweep

One question, asked of every member of the two libraries the compiler
knows by a catalog: **does every lane give the member the value the
specification gives it, and does the census of instruction forms see what
the native lane emits for it?**

`simd` is the portable vector library (`docs/spec/93-simd.md`) and
`arm64` the architecture library: the instruction functions
(`92-ffi.md` section 3, `93-simd.md` section 2) and the machine
operations (`95-aarch64-barriers.md` to
`100-aarch64-control-transfer.md`). Both are tables of the type checker,
256 members between them, and two suites stop short of them:

- The value differential (`../values/README.md`) compares ten lanes on
  every builtin operation on scalars. It takes the fifteen members whose
  operands and result are scalars (its family `machine-intrinsics`) and
  leaves the vectors out: a vector is not a scalar.
- The census of instruction forms (`asm/census/README.md`) lowers the
  standard library and the regression corpus and lists the forms the
  native lane emits for them. A member neither calls is in no list.

The sweep holds one generated program for every member, and a second for
the six loads of the fixed vectors, runs each on every lane, and gives it
to the census. It is row D49 of
`docs/notes/library-language-requests-2026-11.md`.

## Running

```sh
go test ./regressions -run TestCatalog
go test ./typechecker -run TestLibraryCatalogs
go test ./asm/census -run TestCatalog
OAK_REGRESSIONS_CATALOG=1 go test ./regressions -run '^TestCatalog$' -count=1 -timeout 60m
```

The first three are part of `go test ./...` and need no compiler
executable. The first holds the files of the suite to each other and to
the suite (`TestCatalogFiles`: a program for every member, each as the
suite writes it, each accepted by the type checker), the models to the
host's arithmetic (`TestCatalogModels`), the ledger to its findings
(`TestCatalogLedger`), and the laws to their recorded file
(`TestCatalogLaws`). The second holds the table of members to the
checker's catalogs. The third lowers the programs and holds the census's
catalog lists (`asm/census/README.md`, "The catalogs").

The fourth runs the lanes: seven to seventeen minutes at four jobs on a
16-core darwin/arm64 host, by how busy the host was with other work. So it
runs on request: without the variable `TestCatalog` is skipped.

| Variable | Effect |
| --- | --- |
| `OAK_REGRESSIONS_CATALOG=1` | Run every program on every lane and hold the lanes to the program's value, to `ledger.tsv` and to `lanes.tsv`. |
| `OAK_REGRESSIONS_CATALOG=update` | The same, and write `lanes.tsv` and `laws.tsv` again. `TestLibraryCatalogs` writes `members.tsv` and `TestCatalogFiles` the programs and `sweep.tsv`. |
| `OAK_REGRESSIONS_JOBS=N` | Programs run at a time (default 4; `-parallel` bounds it too). |
| `OAK_REGRESSIONS_OAK=path` | Test this `oak` executable instead of building one, as for the corpus. |
| `OAK_REGRESSIONS_KEEP=dir` | Keep each program's directory there: the source, the emitted C, the binaries. |
| `OAK_REQUIRE_REGRESSION_LANES=1` | A lane that cannot run because a tool is missing fails the test instead of being skipped. |

A subtest is a program and then a lane, or the laws:

```sh
OAK_REGRESSIONS_CATALOG=1 go test ./regressions -run '^TestCatalog$/^programs$/^simd$/^fma_f32x4$' -count=1
OAK_REGRESSIONS_CATALOG=1 go test ./regressions -run '^TestCatalog$/^programs$/^arm64$/^isb$/^native$' -count=1 -v
OAK_REGRESSIONS_CATALOG=1 go test ./regressions -run '^TestCatalog$/^laws$' -count=1
```

## The members

The members are the type checker's, not a list kept here.
`TestLibraryCatalogs`, a test of the checker's own package, writes its two
tables (`simdOps`, `arm64Intrinsics`) to `members.tsv`, each member with
its signature, and fails when the file is not the tables. It also holds
that every member is one the checker's exported predicate knows
(`KnownLibraryMember`) and that the names of `arm64` are the ones
`Arm64IntrinsicNames` gives.

| Kind | Members | What |
| --- | ---: | --- |
| `simd-fixed-integer` | 66 | The operations of `U8x16`, `U16x8`, `U32x4` and `U64x2`: `splat`, `load`, `store`, `add`, `sub`, `subs`, `and`, `or`, `xor`, `min`, `max`, `eq`, `any`, `all`, `shr`, `movemask`, and `tbl` and `prev` of `U8x16` (`93-simd.md` section 1.2). |
| `simd-fixed-float` | 32 | The operations of `F32x4` and `F64x2`: `splat`, `load`, `store`, `add`, `sub`, `mul`, `div`, `min`, `max`, `sqrt`, `neg`, `abs`, `fma`, `extract`, `insert`, `reduce_add` (section 1.2a). |
| `simd-scalable` | 48 | The scalable API at `u8` and `u32` lanes: the extent, `count`, and the operations under an extent, the masked ones among them (sections 4 and 4.1). |
| `simd-mask-scalar` | 4 | `ctz` and `popcount` at `u32` and `u64` (section 1.2). |
| `arm64-instruction-function` | 11 | `rev`, `rbit`, `clz`, `cnt`, `rorv` at both widths, and `umulh` (`92-ffi.md` section 3.2). |
| `arm64-vector-instruction-function` | 4 | `uaddlv`, `umaxv`, `uminv` and `cnt` of `U8x16` (`93-simd.md` section 2). |
| `arm64-barrier` | 6 | `dmb_ishld`, `dmb_ish`, `dmb_sy`, `dsb_ish`, `dsb_sy`, `isb` (`95-aarch64-barriers.md`). |
| `arm64-event-control` | 5 | `daifset_irq`, `daifclr_irq`, `wfi`, `wfe`, `sev` (`98-aarch64-event-control.md`). |
| `arm64-control-transfer` | 2 | `eret`, `eret_x0` (`100-aarch64-control-transfer.md`). |
| `arm64-system-register-read` | 28 | `read_<register>` (`97-aarch64-system-registers.md`). |
| `arm64-system-register-write` | 21 | `write_<register>`. |
| `arm64-translation-maintenance` | 1 | `tlbi_vmalls12e1is` (`95-aarch64-barriers.md` section 3.4). |
| `arm64-mmio-construct` | 12 | `mmio_unsafe_<access>_<carrier>` (`96-aarch64-mmio.md` section 2). |
| `arm64-mmio-read` | 8 | `mmio_read_<access>_<carrier>` (section 3). |
| `arm64-mmio-write` | 8 | `mmio_write_<access>_<carrier>`. |

The first six kinds, 165 members, have a value on every lane. The other
nine, 91 members, are **machine operations**: an instruction of an
AArch64 processor with no meaning anywhere else. The interpreter refuses
each of them and says so, and the C a build emits for one compiles for
AArch64 alone (`95-aarch64-barriers.md` sections 5 and 6, and each
chapter after it for its own operations).

The library's types (`simd.U8x16` and the eight others) are members of
the library and not of a catalog: every program names the types it needs.

## A program

A program is one member. `programs/simd/add_u32x4.oak`:

```oak
op: (a: simd.U32x4, b: simd.U32x4): simd.U32x4 effects { } = simd.add_u32x4(a, b)

rows_a: [164]u32 = [...]
rows_b: [164]u32 = [...]

fold: (h: u64, word: u64): u64 = (h ^ word) * u64(0x100000001b3)

value: (): u64 {
  ...
  while row < u32(41) {
    simd.store_u32x4(span(&out_u32x4), u32(0), op(simd.load_u32x4(view(&rows_a), row * u32(4)), simd.load_u32x4(view(&rows_b), row * u32(4))))
    ... h = fold(h, u64(out_u32x4[i])) ...
  }
  h
}

agrees: theorem () { value() == u64(0x34cb375bb688f061) }

differs: theorem () { value() != u64(0x34cb375bb688f061) }

main: (): i32 = value() == u64(0x34cb375bb688f061) ? 42 | 1
```

- **The kernel** is a function that calls the member and does nothing
  else. Its name starts with `op`. Its effect clause keeps it a function
  of its own (the compiler puts the body of a small helper where it is
  called, and never that of a function that declares its effects,
  `docs/spec/90-backend.md` section 12), so the native backend lowers the
  member by itself, and the census reads the member's forms from the
  kernel's body. (Where the native backend lowers the caller too, it puts
  the body of a function whose signature carries a vector where it is
  called, `docs/spec/94-assembler.md` section 9.y; the kernel is lowered
  either way.) A member that takes a count or an index
  has a kernel for each literal count and one that takes the count as a
  value: the native backend lowers the first and leaves the second to the
  C backend.
- **`value`** calls the kernel on rows of operands that the program holds
  as tables, and folds every result into one 64-bit number: each lane of
  a vector, each element of a span the kernel wrote into, the ones it left
  alone too. The fold is FNV-1a over words.
- **`agrees`** states the number and **`differs`** denies it.
- **`main`** gives the exit status 42 when `value` yields the number, and 1
  when it does not.

So one file is what every lane is given. A scalable vector is a local of
one block (`93-simd.md` section 4, item 7) and crosses no call, so the
kernel of a scalable operation takes views and a span, loads its operands
under the extent, calls the member and stores the result under the extent.
A register has no type a program can write (`96-aarch64-mmio.md`
section 1), so a read and a write are given the register where it is
made, inside the `unsafe` block.

The program of a machine operation performs the operation between two
halves of a sum, or reads a register and yields a number that does not
depend on what it read: its value is 42 whatever the machine holds.

**A second program.** A member can have a second program, which gives it
an operand in a way the first does not. It is named after the member
and, after a dash, what it does otherwise, and it has a line of its own
in every table of the suite. The six loads of the fixed vectors have
one, `programs/simd/load_u32x4-part.oak` and its like: the kernel takes
a part of the view it is given into a local, with `subslice`, and loads
through the local, where the first program's kernel loads through the
view itself. The native lane lowers a vector load by where its view comes
from, so the two kernels are two lowerings of one member.

The first comment of a program says what it calls the member on, the
number, and whether the built program is run.

## The operands

For a lane, the values at the edges of its type; for a vector, rows of
lanes (`../catalog_rows.go`).

| Operand | Rows |
| --- | --- |
| An integer lane | Zero, one, two, the largest value and the one below it, the top bit and the values on both sides of it, the two alternating patterns. |
| One integer vector | The four uniform rows (all zero, all one, all the largest value, all the top bit); mixes of the edge values; and for each lane, the rows in which only that lane is set, only its top bit, only its low bit, and every lane but it. |
| Two integer vectors | Every pair of the four uniform rows, then every pair of the edge values, lane by lane. |
| A count of a shift, of `prev`, a lane index | Every count at an edge that does not trap, as a literal and as a value. |
| An offset of a load or a store | Each offset within a view three elements longer than a vector: the last is the largest that does not trap. |
| A floating-point lane | Both zeros, one and its negation, both infinities, the largest finite value, the smallest subnormal value of both signs, the smallest normal value, a quiet NaN, a signaling NaN with a payload, and values whose sums, products and quotients round. A lane is given by its bit pattern. |
| Two floating-point vectors | Every pair of those, lane by lane. |
| The operands of `fma` | Every triple of six of them, then triples whose result differs when the product is rounded first, and a NaN in each place. |
| The lanes of `reduce_add` | Every edge value beside every other, and rows whose sum another grouping changes. |
| An active extent | No lane, one, half of the lanes every realization has, one less than all, and all of them. An extent asked for within the capacity of the portable realization, which is the least of any, is the extent every realization gives (`93-simd.md` section 4), so a program's value does not depend on the realization. |
| A mask | No lane, every lane, alternate lanes both ways, the first lane and the last alone, and lanes that hold by one bit only. |
| A scalar of an instruction function | The edge values, every value with one bit set, and patterns whose bytes and bits all differ; a rotation at the counts zero, one, the width less one, the width, the width plus one, twice the width, and the largest count. |
| An address of a register | Addresses aligned to every access width: zero, eight, a device's, and the last of the address space. |

No operand traps ("What it does not do").

## The value

The number a program states is computed by the suite, from the
specification and from nothing of the compiler (`../catalog_models.go`):
the lane-wise operations of the integer vectors, the reductions, the
table lookup, the floating-point operations in one rounding of an exact
rational, the pairwise sum, the instruction functions. So a lane that
computes a member otherwise does not give the number, and a defect that
every lane shares is seen where the specification says what is right,
which a comparison of the lanes with each other does not see.

**A NaN.** Which NaN an operation yields is the implementation's
(`docs/spec/20-types.md` section 11.3.3), so a program reads every NaN
that an operation computed as one quiet NaN. `splat`, `load`, `store`,
`extract`, `insert`, `neg` and `abs` copy a pattern, and their lanes are
read bit for bit, a signaling NaN with its payload too
(`93-simd.md` section 1.2a).

`TestCatalogModels` holds the floating-point models to the host's
arithmetic on every pair of the edge values, and holds that the triples of
`fma` that are meant to tell one rounding from two do.

## The lanes

| Lane | What runs | What it is held to |
| --- | --- | --- |
| `frontend` | `oak vet` | It accepts the program. |
| `build`, `build-opt0`, `build-opt2` | `oak build` at its defaults, with `--opt 0` and with `--opt 2`, then the program. | The build succeeds, the C compiler prints nothing, and the program exits with 42. |
| `sanitize` | `oak build --emit-c`, then clang at `-O0` with AddressSanitizer and UndefinedBehaviorSanitizer, then the program, as in the corpus. | No sanitizer reports, and the program exits with 42. |
| `native` | `oak build --native`, then the program, on an AArch64 host. | The same as `build`. What the build says of each kernel is recorded: lowered, or left to the C backend. |
| `run` | `oak run`, which builds the program and runs it. | It ends with the status 42. |
| `repl` | `oak repl` with the program and then `value()` on its standard input: the interpreter. | It answers the number. For a machine operation, it refuses the member and says that it requires the native AArch64 backend. |
| `prove`, `prove-go` | `oak prove` at its defaults and with `--solver go`. | It does not refute `agrees`, which is true, and does not settle `differs`, which is false. |

A program that exits with 1 computed another number. The test then builds
it again, the same way, with a `main` that prints what `value` yields, and
shows the lane's number.

**A prover that leaves the theorems open has nothing to say**, and that is
not a difference. Both modes decide 155 of the 262 programs and leave 107
open: the program of every machine operation, whose evaluation the
interpreter refuses, and the sixteen programs of a floating-point
operation that computes a NaN in a lane (`add`, `sub`, `mul`, `div`,
`min`, `max`, `sqrt` and `fma` of both vectors). The interpreter counts
every lane of a vector as an observation of which NaN it is
(`evaluator/nan_observation.go`), and a claim that may depend on it is
left open (`docs/spec/125-verification.md`). The programs read such a NaN
as one NaN, so the claim does not depend on it; the prover does not see
that.

**The native lane has nothing to say about a kernel it leaves to the C
backend.** `lanes.tsv` records, for each member, how many of its kernels
the lane lowers: every kernel of 162 members, some of 9 (the kernels that
take a count or an index as a value), and none of 85: the scalable API,
the registers, which stand in an `unsafe` block, the four vector
instruction functions of `arm64`, `movemask` over lanes wider than a
byte, and `min` and `max` of `U64x2`. The native build refuses no
program.

**A machine operation** is built by the C lanes and by the native lane on
an AArch64 host, refused by the interpreter, and left open by the
provers. Its built program is run when a user process can execute the
instruction whatever its kernel is: the barriers, `sev`, and the register
constructors, which read and write nothing. The others are built and not
run, each for the reason `sweep.tsv` and the program's first comment
give:

| Members | Why the built program is not run |
| --- | --- |
| `read_<register>` and `write_<register>` of a register of EL1 or EL2, `read_currentel`, `read_sp_el0`, `write_sp_el0` | The instruction is undefined at EL0. |
| `read_cntvct_el0`, `read_cntpct_el0`, `read_cntfrq_el0` | Readable at EL0 only where the kernel grants it (CNTKCTL_EL1), and what the register holds is the machine's and not the program's. |
| `read_cntv_ctl_el0`, `read_cntv_cval_el0` and their writes | The virtual timer, which a user process reaches only where its kernel grants it, and a write would arm a timer the process does not own. |
| `daifset_irq`, `daifclr_irq` | A change of the interrupt mask, undefined at EL0 unless the kernel grants it (SCTLR_EL1.UMA). |
| `wfi`, `wfe` | The instruction suspends the processor until an interrupt or an event, and whether a user process may execute it is its kernel's choice. |
| `eret`, `eret_x0` | An exception return: undefined at EL0, and it does not return. |
| `tlbi_vmalls12e1is` | An instruction of EL2. |
| `mmio_read_*`, `mmio_write_*` | A read or a write of memory at an address the program makes up, where a user process has no device register. |

## The laws

A program is closed: its theorems have no parameter, and a prover settles
them by evaluating, which is the interpreter again. What a prover makes of
a member by itself is its lowering to terms, which a theorem with a
parameter asks for. So `laws/` holds laws of the members, by hand, each
with a parameter: `arm64.rev32(arm64.rev32(x)) == x`, a lane of
`simd.subs_u32x4` of two vectors of copies against the scalar saturating
subtraction, `simd.ctz_u32` against `arm64.clz32` of `arm64.rbit32`. Each
true law has false neighbors, whose names start with `f_`: the signed
order for the unsigned one, the wrapping subtraction for the saturating
one, a bound that is off by one.

`TestCatalog` gives each file to both modes of `oak prove`. A true law is
to be decided or left open, and a false one refuted or left open: a
prover that refutes a true law or settles a false one is a finding.
`laws.tsv` records what each mode says of each law. Of the 116 laws, 59
true ones are decided and 49 false ones refuted in both modes, and 8 are
left open: the four of `arm64.umulh`, whose decision exceeds the prover's
budget, and the four of `simd.count`, which no prover lowers.
`TestCatalogLaws` holds the files without a compiler executable.

The laws are of the members with a scalar meaning that a short theorem
states: the instruction functions, the lane-wise operations and the
reductions of the integer vectors, `tbl`, `prev`, the sign-bit operations
of `F32x4`, and the extent. The other floating-point operations and the
operations under an extent have none here.

## The recorded files

| File | Holds | Written by |
| --- | --- | --- |
| `members.tsv` | The members of the two catalogs, each with its signature. | `OAK_REGRESSIONS_CATALOG=update go test ./typechecker -run '^TestLibraryCatalogs$'` |
| `programs/<library>/<member>.oak` | The program of each member, and `<member>-<other>.oak` for a member's second program. | `OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalogFiles$'` |
| `sweep.tsv` | For each member: its kind, where the specification gives it, how many kernels its program has and how many calls of them it makes, whether the built program is run, and the program's value or why it is not run. | The same. |
| `lanes.tsv` | For each member, what the lanes that may have nothing to say said: how many kernels the native backend lowers, whether the interpreter evaluates the program, and the status of the two theorems in each mode of `oak prove`. | `OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalog$' -timeout 60m` |
| `laws/<name>.oak` | Laws of the members with a parameter, true ones and false neighbors of them. | **By hand.** |
| `laws.tsv` | For each law, its status in each mode of `oak prove`. | `OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalog$/^laws$'` |
| `ledger.tsv` | The lanes that are known to differ on a member, with how what the lane does begins. | **By hand.** |
| `findings.txt` | What the specification says about the lines of the ledger. | **By hand.** |

The census's two catalog lists are beside the census's own
(`asm/census/catalog-darwin-arm64.txt`, `catalog-linux-arm64.txt`).

## The ledger

A line of `ledger.tsv` is a program (its member, and for a second
program the dash and what follows), a lane, how what the lane does
begins, and the name of a block of `findings.txt`. A lane that is listed
is held to differing in that way: one that agrees, or that differs
otherwise, fails `TestCatalog`. A block of `findings.txt` names its
programs and its lane, the lane whose outcome is the right one, the
section of the specification that says so and who the finding goes to,
and then gives the account; `TestCatalogLedger` holds the two files to
each other.

The ledger has no finding today. Its last one was a refusal of the
native build and not a wrong value: a vector load through a part of a
view, which the six second programs of the loads showed in the kernel
itself until the seam checker took the lowering.

The census reads the ledger for one thing: a program the native build
refuses is a program it cannot lower whole (`asm/census/README.md`, "The
catalogs").

## When a lane differs

`TestCatalog` fails for a lane that does not do what "The lanes" holds it
to and that the ledger does not list.

1. **It is a finding.** A member on which a lane computes another value, a
   prover that refutes the true theorem or settles the false one, a
   program one lane builds and another refuses. Keep the program, and
   report it: the interpreter and the provers to the owner of the prover,
   emitted code to the owner of the backend. Do not change a lane in the
   change that finds it, and never change the suite to make a lane agree.
2. **Say what is right.** The number the program states is the suite's
   reading of the specification. Work out from the specification whether
   the lane or the suite's model is wrong, and add a block to
   `findings.txt` with the section. A model that is wrong is repaired, and
   the programs are written again.
3. **Record the lane** in `ledger.tsv`.

The ledger only shrinks, except for new findings. A line is never added
to quiet a lane that used to agree: that program found a regression.

## When a line changes

`TestCatalog` also fails for a lane of the ledger that agrees now, and
for a member about which a lane says another thing than `lanes.tsv`
records.

- **A repair.** The change that makes the lane agree takes its lines out
  of the ledger, and the finding's block out of `findings.txt` when no
  line cites it. A repair of the native lane has more to record, in the
  steps below. From then on the program guards the repair.
- **Another change of what a lane has to say.** A kernel the native
  backend lowers now or no longer lowers, a theorem a prover decides now
  or leaves open now. Record it with `update` and say in the pull request,
  member by member, why it changed. If the change is not about that
  member, it has a defect. The same holds for a law about which a prover
  says another thing than `laws.tsv` records.

### A program of the ledger that the native build takes now

`go test ./asm/census` says that the program lowers now, and the lanes
say that the native lane agrees now. In the change that repairs the lane,
or in the one that lands second when the repair and the program land
apart:

1. Take the program's line out of `ledger.tsv` and its `member:` line out
   of its block of `findings.txt`. A block with no member left goes, and
   a block that speaks of it is reworded. `TestCatalogLedger` holds the
   two files to each other; both may be left with their comments alone.
2. Record the program's line of `lanes.tsv`, with the start of the
   program's name in place of `load_`:
   `OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalog$/^programs$/^simd$/^load_' -count=1 -timeout 20m`.
   The suite builds the compiler from the tree. It writes nothing while a
   lane fails, so the ledger comes first, and it replaces a few lines
   only on the host the file names in its first lines. `refused` becomes
   the number of kernels the lane lowers.
3. Write the census's catalog lists:
   `OAK_CENSUS=update go test ./asm/census -run '^TestCatalog$' -count=1`.
   The census reads what the seam checker admits, so the lists gain the
   forms of the bodies it admits now that no census list holds: a
   kernel's, or those of the code that drives it. With `-v` the test says
   for each form which programs hold it and whether a kernel does. Say in
   the pull request which forms came and from which body.
4. Correct the two passages of this page that count: the members with
   every kernel lowered and the programs the build refuses ("The lanes"),
   and the findings of the ledger ("The ledger").
5. Run `go test ./regressions ./asm/census`, and the lanes whole once
   with `OAK_REGRESSIONS_CATALOG=1`: a repair of the lane can move the
   line of a program it is not about, and that is to be said or repaired.

The first repair (#1334) went this way: a vector load through a view of
an owned array, which the six `simd.load_<shape>` programs showed. Their
lines left the ledger, `refused` became `1/1`, and the catalog lists
gained `str d, [x, w, uxtw #s]`, a form of `value` in the programs of
`load_f64x2`, which fills an array of doubles at an index: no kernel
holds it.

The second repair went the same way: a vector load through a part of a
view, which the six `simd.load_<shape>-part` programs showed. Their lines
and their finding left the ledger, `refused` became `1/1`, and the
catalog lists did not move: the kernels' forms were in them.

## When a catalog changes

A member that is added, taken away or given another signature fails
`TestLibraryCatalogs`. In the change that changes the catalog:

1. Write the table: `OAK_REGRESSIONS_CATALOG=update go test ./typechecker -run '^TestLibraryCatalogs$' -count=1`.
2. Give a new member its program. `TestCatalogFiles` fails for a member
   the suite has no program for: say what the member computes in
   `../catalog_models.go`, from the specification, and how it is called in
   `../catalog_simd.go` or `../catalog_arm64_programs.go`. A member that is
   one more operation of a kind the suite has needs a line or two.
3. Write the programs: `OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalogFiles$' -count=1`.
4. Run the lanes and record what they say: `OAK_REGRESSIONS_CATALOG=update go test ./regressions -run '^TestCatalog$' -count=1 -timeout 60m`.
5. Write the census's catalog lists and say in the pull request which
   forms the member adds: `OAK_CENSUS=update go test ./asm/census -run '^TestCatalog$' -count=1`.

## Another host

`lanes.tsv` was recorded on darwin/arm64, the only host the suite has run
on. Its first lines name the host.

- The `native` lane runs on an AArch64 host, and so do the compiled lanes
  of a machine operation, whose C is an instruction of AArch64. On another
  host they are skipped with a message, and what `lanes.tsv` says of the
  native lane is not compared.
- A member with a value has a portable realization on another target, and
  the scalable API a wider one where the processor has scalable vectors;
  this host runs neither. The extents the programs ask for are within the
  capacity every realization has.

## What the value differential would take

The value differential states an operation as a template over scalar
operand types with a scalar result, makes its rows from the classes of
its operand types, and asks every lane for the result as one or two
64-bit words. To take the catalogs it would need:

- **A vector as an operand and as a result**: a type of several lanes
  whose rows are rows of lanes, built in every lane the same way, and
  read back lane by lane. A program can only do both through `load` and
  `store`, which are members themselves, so the suite's rule of one
  operation at a time and no composition gives way for every vector
  operation.
- **A view and a span as operands**, with the array behind them, and a
  result that is what a store left in memory.
- **A result that is no value**: a unit, for `store`, and for a machine
  operation nothing that another lane can compute.
- **An operand that is a literal in the program**: the native backend
  lowers a shift, `prev`, `extract` and `insert` only at a literal count,
  and the suite's operands are values of a table.
- **A value that is not a function of its operands' types**: an active
  extent, whose rows depend on the capacity of the realization.

The sweep is that suite for these members, with its table in its own
files. What it shares with the value differential is the harness
(`../regressions_test.go`) and the method: the operation alone in a
function, the lanes given the same rows, the provers given the claim and
its negation. The fifteen scalar members are in both.

## What it does not do

- **Inputs that trap.** A load or a store past the end of its view, a
  shift at the lane width, `prev` past sixteen, a lane index past the last
  lane, a register made from an address that is not aligned: each traps,
  and a program has one value, so none of them is a row. They were run by
  hand, 112 programs: every compiled lane traps, the interpreter stops
  with its error, and both provers leave the theorems open. The native
  build takes every one of them since the repair of a vector load through
  a view of an owned array (#1334): it lowers the kernel of the 36 that
  load or store a fixed vector, which trap as the C lane's do, and leaves
  the kernel of the others to the C backend.
- **An extent past the capacity.** How many lanes an extent asked for
  beyond the portable capacity has is the realization's. On this host it
  is sixteen and four on every lane, in four programs run by hand.
- **A law for every member.** A program's theorems are closed, and a
  prover settles them by evaluating. The laws with a parameter ("The
  laws") are written by hand, for the members a short theorem states.
- **One operand of a kind at a time.** A program holds a few dozen to a
  few hundred rows; it is not the value differential's hundred thousand.
- **The other lanes and targets**: `--verified` and `--link oak`, the
  Wasm lanes, RV64 and its vector extension, SVE, the `self`, `sat` and
  `wasm` modes of `oak prove`.
- **What a machine operation does.** A program whose instruction a user
  process cannot execute is built and not run, and a barrier that runs is
  held to changing no value. Nothing here says that an instruction has its
  architectural effect.
