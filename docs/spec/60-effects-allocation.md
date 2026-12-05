# Effects and Allocation

Oak makes material runtime behavior explicit in the semantic model.

## 1. Effects

An effect names an operation class that is observable for correctness, authority, scheduling, or cost analysis.

Conceptually:

```text
Memory.Allocate[allocator]
Thread.Block
Os.Syscall
Mmio[device]
Io[channel]
```

Effects may be parameterized by a semantic identity such as an allocator, device, channel, or authority.

An unparameterized effect denotes the whole class:

```text
Memory.Allocate
```

therefore overlaps every `Memory.Allocate[x]`.

## 2. Effects and forbids (implemented subset)

A function may declare the effects it performs and may forbid classes of
effect. The v1 surface is two clauses after the signature, in either order,
each at most once:

```oak
grow: (n: u32): u32 effects { Memory.Allocate } = ...
process: (frame: []u8): u32 forbids { Memory.Allocate, Thread.Block, Os.Syscall } = ...
c_abs: (n: c.Int32): c.Int32 effects { } = c.extern("abs")
```

An effect is a `Namespace.Name` class (`semir.Effect`); parameterized
instances (`Memory.Allocate[arena]`) are direction and, per the semantic IR,
an unparameterized name overlaps all of its instances. A clause therefore
writes a class and never an instance, and the names a build may use are
closed: a `forbids` clause and an effect row name declared effects only
(§2c).

Rules, checked after specialization over the concrete call graph
(compiler/effects.go):

- The effects reachable from a function are its own `effects` clause and,
  transitively, those of every named function or receiver method it calls.
  A method has its own clauses, and calls use the receiver type selected by
  type checking. Callback arguments to methods obey the same row checks as
  arguments to free functions. Each specialization inherits the generic
  declaration’s `effects` and `forbids` clauses.
- A template performs nothing. A generic function, and a function with an
  extensible-record parameter (`40-records.md` §15), is never checked or
  emitted as it is declared (`20-types.md` §11.2): what its declaration
  calls is performed by a specialization, where one is made, and by
  nothing where none is. A template of the package is gone from the
  checked program. One declared inside a body stays there beside its
  specializations, and the analysis does not read it: a specialization
  that reads nothing of the body is a function of the program and a node
  of the call graph, and one that reads the body is a function declared in
  the body, read with it as any such function is. The declaration was read
  with the body around it, by the spelling of what it calls, so a barrier
  in a generic function that nothing instantiates made `effects { }` on
  the function around it fail (`OAK-E0107`) for an effect no lane
  performs. A function value in the declaration enters no position
  either: the row checks of §2a are of its specializations, and a value
  bound in a template that nothing instantiates was held to the row of its
  binding (`OAK-E0105`).
- A call of an operation of the language that the semantic IR gives an
  effect performs the class of that effect: a machine member of `arm64`
  (`arm64.mmio_write_rw_u64`, `arm64.write_hcr_el2`, `arm64.isb`) and an
  atomic builtin (`atomic_load_relaxed`). §2c lists the classes and what
  performs each. The name of such a builtin is the builtin, whatever else is
  declared with its spelling. Other builtins, width conversions, the pure
  instruction functions of `arm64` (`arm64.rev32`), `simd` operations and
  the members of `c` carry none; a foreign function performs what its
  declaration's clause states.
- A callee that names a function value is a call through the value,
  whatever binds it: a parameter, a local with or without a type annotation
  (`f := g`), a package-level binding, a pattern binder (`.Has(f) => f(x)`),
  the parameter of a function literal, or a function declared inside the
  body. Whether a binding without a written type holds a function is the
  type checker's recorded type, a foreign function pointer included. Such a
  call is known by the effect row of the value's declared type (§2a) and is
  unknown without one; nothing is inferred from the initializer, which an
  assignment may replace. A pattern binder and a function declared inside a
  body have no row, and a pattern binder hides a function or an enclosing
  binding of its name. A name that nothing binds is a builtin or a
  conversion.
- `forbids { E }` rejects the program when `E` is reachable (`OAK-E0101`,
  naming the call path that carries it), and when the function itself
  declares `E` (`OAK-E0102`, the static contradiction).
- Facts are never guessed. An extern (`c.extern`) or asm-backed declaration
  without an `effects` clause has unknown effects, and so does a call
  through a function value whose type has no row; a `forbids` that reaches
  either is rejected (`OAK-E0103`). `effects { }` on an extern asserts it
  performs none, on the author's authority.
- Clauses have no runtime representation and no effect on layout or ABI.

Ordinary Oak allocates nothing (section 3), so today `Memory.Allocate`,
`Thread.Block` and `Os.Syscall` enter a program only through declared
externs and declared Oak functions; the clauses make those entry points
explicit and let a hot path prove, transitively, that it reaches none of
them. The machine and atomic classes also enter where an operation performs
them. Effect inference for undeclared Oak functions is exactly this closure;
a function need not declare what its callees declare or what the operations
it calls perform.

### 2a. Effect rows on function types

The subsumption order of §2 and the row check of this section are stated in Oak and decided by `oak prove` (`spec/oak/effects.oak`; `125-verification.md` §6.2): `Oak.Effects`' laws over a `{family, scoped, scope}` record, and `Oak.EffectRows`' soundness — under the row check, a run performs only effects in the static bound, so `forbids` sees through rows — as the induction step over a three-function program whose effect sets are bitsets, with the bound's monotonicity and fixed point.

A function type may carry an effect row:

```oak
launch: (step: ([]u8) -> () effects { }, buf: []u8): () forbids { Host.Read } = step(buf)
```

`(T) -> R effects { A.B, ... }` is a type; a value of that type performs at
most the effects in the row. The row is written after the return type,
binds to the innermost function type, and appears at most once; a function
statement that returns a function type and declares its own clause
parenthesizes the return type. Rows do not take part in type identity —
`(u32) -> u32` and `(u32) -> u32 effects { }` are the same type to the
checker — and have no runtime representation; they are facts for the effect
analysis:

- **A call through a rowed value is known.** It contributes exactly the
  row's effects to the caller's closure, so a `forbids` that reaches it
  passes when the row excludes the effect and is rejected with the value's
  name when the row carries it (`OAK-E0101`: "which it may perform through
  the function value step"). A call through a value without a row stays
  unknown (`OAK-E0103`) as before.
- **A value entering a rowed type is checked against the row**
  (`OAK-E0105`) when a caller supplies a callback argument, a declaration
  initializes a callback, a record literal initializes a callback field, or
  an assignment replaces a callback in a local, parameter, or record field.
  The destination row belongs to the binding or field being written. A
  package-level binding is a binding like a local one: its initializer, a
  record literal in it, and an assignment to it are checked. The callback
  argument is that of a function or method called by name, or of a function
  literal called where it is written. Called by name means bound to the
  function by the type checker (`83-modules.md` §3.4): the binder of an
  arm may carry the name of a function of the package, and a call through
  the binder enters no parameter of that function. The check read the
  callee's spelling, and held the argument of such a call to the row of
  the package function's parameter, an `OAK-E0105` for a call that runs
  another function. A builtin's call is read the same way: beside a value
  that is named like a primitive type and holds a function, `u8(n)` is
  the conversion, and was charged as a call through the value, whose
  effects nothing knows (`OAK-E0103`).
  The call of an instance of a generic function is a call of the
  instance by name where the checker's record says a value: for a
  constrained function declared inside a body the record is the one of
  the name the body declares (`83-modules.md` §3.4), and the instance is
  a function of the program, called under a name no program can write.
  The value's reachable effects — declared clauses, the operations it
  calls (§2), rows of the values it calls, transitively through its callees
  after specialization — must all lie in the row, and must be known: a
  value that reaches an undeclared extern, a call through an unrowed value,
  or an expression the analysis cannot follow is rejected. A function named in the program, a rowed
  parameter or local (its row must be inside the target row — a narrower row
  fits a wider one), a **read of a rowed record field** (`s.run`, whose row
  is checked at initialization and on field writes; uniform call syntax never
  calls a field, so the read is bound to a rowed local and called through
  it), and a function literal (analyzed like a body) are the admitted
  forms. Calls returning callbacks remain outside the admitted value forms.
- **A function with a rowed parameter is not followed as a value.** Its
  effects are known on a condition: each argument for the parameter fits the
  row. The condition is checked where the function is called by name. A row
  is not part of type identity, so a call through a value of the function's
  type passes arguments that nothing checks:

  ```oak
  apply: (f: (c.Int) -> c.Int effects { }, x: c.Int): c.Int = f(x)
  hot: (x: c.Int): c.Int forbids { Os.Syscall } = {
    k: ((c.Int) -> c.Int, c.Int) -> c.Int effects { } = apply   // OAK-E0105
    k(sys, x)                                                   // would perform what the row excludes
  }
  ```

  Such a function, or a function literal with a rowed parameter, therefore
  does not enter a rowed type. It is still called by name, and it may be
  bound to a value without a row, through which every call is unknown.
- Rows are checked whenever the program contains one, with or without a
  `forbids`; the diagnostic names the function, the slot, the row, the
  offending effect, and the call path that reaches it.

This is the pilot's "effect-typed step": a step declared as `([]u8) -> ()
effects { }` may be launched from a function that forbids host reads, and a
step body that reads the host — by calling `Host.Read`-declared externs —
is a compile error at the launch, naming the reader. `Oak.EffectRows`
(`spec/lean/Oak/EffectRows.lean`) models the check: `bound` is the compiler's
static closure over own effects, slot rows, and callees; `perform` is what a
run with concrete functions installed in the slots may do;
`perform_subset_bound` proves that under the row check every performed
effect is in the bound, and `forbids_sound` that a `forbids` on a function
whose bound excludes the effect holds for every admitted run.

### 2b. Steps as values

The ml pilot's F4 / 5.19, "a step is a value that replays without the
host": the two effects a device runtime has are **`Device.Launch`** (a
kernel is enqueued) and **`Device.Readback`** (the host reads a result and
so waits for the device), declared on the runtime's externs like any
other class (§2), and a **step** is a record whose function field carries
the row `{ Device.Launch }`:

```oak
launch: (kernel: c.UInt32): () effects { Device.Launch } = c.extern("ml_launch")
readback: (slot: c.UInt32): c.UInt32 effects { Device.Readback } = c.extern("ml_readback")

Step: type = struct { run: (u32) -> () effects { Device.Launch } }

decode_token: (t: u32): () = { launch(c.UInt32(t)) ... }   // launches only
replay: (s: Step, n: u32): () forbids { Device.Readback } = {
  run: (u32) -> () effects { Device.Launch } = s.run
  i: u32 = 0
  while i < n { run(i)  i = i + 1 }
}
s: Step = Step { run: decode_token }                          // checked here
```

Nothing new is needed for this: `Step { run: decode_token }` is a value
entering a rowed field, so the body's reachable effects are checked
against the row where the step is built (§2a, `OAK-E0105`) — a body that
calls `readback`, directly or through any callee, is refused there by the
reader's name, and the row is what a later `replay` sees, so its `forbids
{ Device.Readback }` holds through the value without knowing the body.
"No host in the loop" is therefore a property the checker gives the
program, not a discipline a capture API asks of its callers: a step can be
stored in an array, handed to a scheduler, and replayed, and every run is
launches only. `Oak.EffectRows.forbids_sound` is the theorem: under the
row check every effect a run performs is in the static bound. The
persistent form the pilot may build — a step whose body is one launch of a
device-side program — is a `Step` whose `run` calls one `launch`; the
chapter adds no form for it. `compiler/e2e_steps_test.go` pins the idiom:
a launching step is admitted, a reading step is refused by name, a stored
step replays under the forbid.

### 2c. Declared effects

An effect name is **declared** when

- the language defines it: it is one of the classes of the first table
  below, which the semantic IR gives to an operation;
- it is one of the standard library's classes of the second table; or
- the `effects` clause of a declaration in the build names it. The
  declaration is a function, a method, an extern or an asm-backed
  declaration, generic or not, in the root package, in a package the build
  imports, or in the spliced prelude. This is how a program introduces a
  class of its own (`Device.Launch` in §2b).

The classes of the two tables are declared in every build.

A `forbids` clause and an effect row on a function type name declared
effects only. A name that is not declared is rejected at the name
(`OAK-E0106`). When a declared effect differs from it in letter case alone,
or by at most two single-character edits (one for a name of four characters
or fewer; an exchange of two adjacent characters is one edit), the
diagnostic names that effect:

```text
error[OAK-E0106]: main.oak:9:31: step forbids Host.Wirte, which is not a declared effect; did you mean Host.Write?
```

Without the rule a misspelled clause checks nothing: `forbids { Host.Wirte }`
holds for a function that writes to the host. For the same reason an effect
of a package the build does not import is undeclared, not vacuously absent:
the clause is accepted once the build contains a declaration it can be
checked against. The names are read from the program as written, before
specialization, so a generic function declares and uses names whether or not
anything instantiates it.

**A clause writes a class, never an instance.** The chapters that define
the language's effects write an instance with its parameters,
`Memory.MMIOWrite[carrier]`. That notation belongs to the semantic model
(§1) and is not source syntax. A clause writes the name without parameters,
`Memory.MMIOWrite`, which denotes the whole class and overlaps each of its
instances (§1): `forbids { Memory.MMIOWrite }` forbids a write of every
carrier, and a row `effects { Memory.AtomicLoad }` admits a load at every
order. A parameter list after a name is rejected where it is written, for a
class that has instances and for one that has none:

```text
error[OAK-P1001]: main.oak:1:48: an effect clause names a class and never an instance: write Memory.MMIOWrite, which covers every instance of the class (docs/spec/60-effects-allocation.md section 2c)
```

Naming one instance in a clause stays direction (§2). Several parameters
have no source spelling (`read-write`, `acq-rel`, an instruction), and a row
that names an instance needs the overlap rule of §1 in the row check.

The effects of the language are declared once, in the semantic IR
(`semir/effect_classes.go`, `semir.EffectClasses`). Every effect constructor
of the semantic IR builds its effect from that table and the compiler reads
the same table for this rule, so an effect the compiler can give to an
operation is a name a clause can write.
`TestEveryEffectConstructorUsesAClass` holds the constructors to the table
and `TestDeclaredEffectsTableMatchesTheSpecification` holds this one to it.

| Class | Instances | Defined in | Performed by |
| --- | --- | --- | --- |
| `Memory.Allocate` | `[allocator]` | §1; the steady-state phase (`85-discipline.md` §4) | the `effects` clause of a declaration |
| `Thread.Block` | none | §1 and §12 | the `effects` clause of a declaration |
| `Os.Syscall` | none | §1 and §12 | the `effects` clause of a declaration |
| `Memory.AtomicLoad` | `[order]` | `65-machine-memory.md` §5 | `atomic_load_<order>` |
| `Memory.AtomicStore` | `[order]` | `65-machine-memory.md` §5 | `atomic_store_<order>` |
| `Memory.AtomicRMW` | `[order]` | `65-machine-memory.md` §5 | `atomic_exchange_<order>`, `atomic_fetch_<operation>_<order>` |
| `Memory.AtomicCompareExchange` | `[success_order, failure_order]` | `65-machine-memory.md` §5 | `atomic_compare_exchange_<success>_<failure>` |
| `Memory.AtomicFence` | `[order]` | `65-machine-memory.md` §5 | `atomic_fence_<order>` |
| `Memory.VolatileRead` | none | `65-machine-memory.md` §9 | no operation yet |
| `Memory.VolatileWrite` | none | `65-machine-memory.md` §9 | no operation yet |
| `Machine.Barrier` | `[operation, scope?]` | `95-aarch64-barriers.md` §2 | `arm64.dmb_<scope>`, `arm64.dsb_<scope>`, `arm64.isb` |
| `Machine.TranslationMaintenance` | `[family, operation, shareability]` | `95-aarch64-barriers.md` §3.4 | `arm64.tlbi_<operation>` |
| `Machine.AssumeMmioRegister` | `[carrier, access]` | `96-aarch64-mmio.md` §4 | `arm64.mmio_unsafe_<access>_<carrier>` |
| `Memory.MMIORead` | `[carrier]` | `96-aarch64-mmio.md` §4 | `arm64.mmio_read_<access>_<carrier>` |
| `Memory.MMIOWrite` | `[carrier]` | `96-aarch64-mmio.md` §4 | `arm64.mmio_write_<access>_<carrier>` |
| `Machine.SysRegRead` | `[register]` | `97-aarch64-system-registers.md` §2 | `arm64.read_<register>` |
| `Machine.SysRegWrite` | `[register]` | `97-aarch64-system-registers.md` §2 | `arm64.write_<register>` |
| `Machine.EventControl` | `[operation, instruction]` | `98-aarch64-event-control.md` §2 | `arm64.daifset_irq`, `arm64.daifclr_irq`, `arm64.wfi`, `arm64.wfe`, `arm64.sev` |
| `Machine.ControlTransfer` | `[member]` | `100-aarch64-control-transfer.md`, Effects | `arm64.eret`, `arm64.eret_x0` |

The last column is what the check of §2 charges. An operation's effect is
read from the catalog row the semantic IR builds it from, through one lookup
(`semir.LookupOperationEffect`), so `forbids { Memory.MMIOWrite }` rejects a
function that reaches `arm64.mmio_write_rw_u64`:

```text
error[OAK-E0101]: main.oak:1:74: poke forbids Memory.MMIOWrite, which poke performs: poke -> arm64.mmio_write_rw_u64
```

An effect is charged as its class, so the check does not tell one carrier,
order or register from another. Five classes have no operation and reach a
clause only through the `effects` clause of a declaration: the three of
bounded code, and volatile access, which no source operation performs yet
(`volatile_zero` is given no effect). `TestEveryCatalogOperationHasItsEffect`
holds the lookup to the catalogs, and
`TestEveryMachineOperationIsChargedInTheSourceCheck` holds the check to the
lookup, with a function for every operation.

| Library class | Where it enters |
| --- | --- |
| `Host.Read` | `processnative`, `streamnative` |
| `Host.Write` | `host`, `streamnative` |
| `Host.Entropy` | `entropynative` |
| `Memory.Free` | `regex` |

These are the classes the standard library's foreign bindings declare
beside three of the language's: `Memory.Allocate` (`pagesnative`, `regex`,
`net`), `Thread.Block` (`ionative`, `net`) and `Os.Syscall` (`timenative`,
`timehost`, `ionative`, `net`). They are declared in every build because
code between the library's edges forbids them without importing an edge: a
core, a simulation root and a unit test state `forbids { Host.Read }` in
builds where no package declares it (`75-standard-library.md` §12). The
compiler's list is held to the library's clauses by
`TestWellKnownEffectsCoverTheStandardLibrary`.

An `effects` clause is itself the declaration, so a misspelling inside one
introduces a new class and is not caught by this rule. A vocabulary that is
separate from the clauses that use it, with its implication order
(`Host.Write` implies `Os.Syscall`), is not specified yet.

## 3. No hidden allocation

Ordinary language constructs do not allocate unless their semantics explicitly carry an allocation effect.

This includes:

- generic dispatch;
- pattern matching;
- conversions;
- interface constraints;
- iterator/combinator use;
- closure capture;
- string conversion;
- collection construction beyond fixed/caller-provided storage;
- explicit parallel combinators whose selected implementation does not declare allocation.

If an implementation strategy would require allocation, either another allocation-free lowering must be used or the operation must expose/require an allocator effect.

## 4. Effect ordering and transformations

The presence or absence of effects is a semantic input to optimization legality.

A compiler transformation may reorder, duplicate, fuse, eliminate, or execute operations concurrently only when doing so preserves every observable effect contract involved.

Effects such as the following are normally order-sensitive unless their specific contract states otherwise:

```text
Io[channel]
Mmio[device]
Thread.Block
Os.Syscall
volatile/atomic/synchronization operations when modeled as effects or equivalent machine obligations
```

Two operations having the same broad effect class does not by itself make them interchangeable or reorderable. Parameter identities and operation semantics matter.

Pure/empty-effect computation provides the widest rewrite freedom, subject still to machine numeric semantics, borrowing/resource flow, traps, and representation obligations.

Explicit parallel constructs do not weaken this rule. A parallel callback must satisfy the operation's required/forbidden effect contract, and an implementation must not introduce scheduler allocation, blocking, or syscalls that the source/profile forbids. See `55-parallelism`.

## 5. Allocation strategies are ordinary types

Oak should not need special grammar for common allocation policies.

Examples:

```oak
Arena[R]
Slab[T, N]
Pool[T, N]
Handle[T]
```

These are ordinary semantic/library types whose parameters carry facts that the checker/proof system can use.

## 6. Arenas / regions

An arena groups many allocations under one lifetime identity `R`.

```text
Arena[R]
```

Properties:

- allocation is cheap and monotonic or otherwise region-governed;
- individual objects normally do not have independent deallocation;
- all region-bound values must die before or with `R`;
- resetting/freeing the arena invalidates values tied to the region.

An arena operation has an allocation effect scoped to that arena identity.

The type/proof system should be able to express that `T[R]` cannot safely escape `R`.

Implemented subset: `Buffer[T]` (`92-ffi.md` §2.8) is the runtime-sized
owner — memory a runtime allocated, held by one binding from `c.own` to
`c.disown` — and the `arena` package reserves aligned element ranges over
it, handing out offsets the program carves with `subslice` over the
buffer's views and spans. The region identity `R` is the buffer's owner
identity in the borrow checker: nothing derived from the buffer outlives
its block, and the buffer cannot be borrowed after `c.disown`.

## 7. Slabs / pools

A bounded typed slab:

```oak
Slab[T, N]
```

owns storage for at most `N` live `T` slots.

Static capacity is a semantic fact and can support proofs of:

- occupancy never exceeds `N`;
- allocation failure is explicit when full;
- no allocation outside pre-owned backing storage;
- slot reuse obeys generation rules when handles are used.

No general heap behavior is implied.

Implemented subset: the `slab` package (`stdlib/slab.oak`, `import("slab")`) is
the bounded slab over caller-owned storage — a `[N]T` payload array the
program owns beside a `[N]SlabSlot` metadata array — handing out slot
indices with generation handles (§8): `slab_alloc` fails explicitly when
full and changes nothing, `slab_free` returns the slot keeping its
generation, `slab_resolves` refuses a handle whose slot was reused, and a
slot at the largest generation is retired rather than wrapped. Occupancy
never exceeds `len(slots)` (`Oak.Slab`); a stale handle never resolves
after reuse (`Oak.Handles`); `compiler/e2e_slab_test.go` runs both laws in
both realizations. This is the allocation half of the runtime-in-Oak item
(`90-backend.md` §2a): no heap, no hook, storage the program already owns.

## 8. Handles

`Handle[T]` is object identity, not a pointer synonym and not an allocator.

A common representation is:

```text
slot + generation
```

with the safety law:

```text
generation mismatch -> lookup fails
```

After a slot is freed/reused, stale handles must not resolve to the new object.

Pointer values may locate bytes; handles identify logical objects.

## 9. Caller-provided storage

For many systems APIs, caller-owned storage should be the ergonomic default:

```oak
fn encode(dst: [*]u8, value: T): Result[[]u8, Error]
```

rather than a result type that implies hidden allocation.

This makes ownership, capacity, and failure behavior visible.

## 10. Stack/static storage

Stack and static storage are also explicit lifetime/storage strategies even when they require no allocator object.

The compiler may choose stack placement for non-escaping values as an optimization/refinement of explicit value semantics. It must not silently move an escaping value to the heap.

### 10a. Static storage initializers

A top-level binding is static storage, initialized before any code runs.
Its initializer is a compile-time constant or absent (zero initialization,
when the type admits it). Function-containing storage requires an explicit
initializer; a zero or null code pointer is not a function value
(`20-types.md`, `OAK-T0801`). The constant initializers include:

- literals, arithmetic over constants, and primitive constructors of
  constants (`u64(x)`);
- the named conversions of `20-types.md` §11.1 and §11.3.4 other than
  `checked`, and the float constructors `f32(x)`/`f64(x)`, applied to
  constants — a rounded threshold `HALF: f16 = f16_round_f32(0.5)`, a
  quantization table `[4]bf16{ bf16_round_f32(1.0), ... }`, a reinterpreted
  bit pattern;
- a read of a constant global declared **earlier** in the file
  (`CELLS: u32 = ROWS * COLS`);
- record and array literals of the above.

**The binding holds the value the language gives its initializer.** A
scalar the program wrote as one literal, or as a constructor of a
fixed-width integer type over one literal (`u8(200)`, `i64(-5)`, the form a
table's elements are written in), is written into the generated C as the
program wrote it: the checker holds the literal to the range of the type,
and the conversion is exact. That constructor is the builtin conversion as
the checker resolved the call, never a call that is only spelled like one:
a refinement may be named like a builtin type (`u8: type = u16 where value
< 300`), and its construction is evaluated, which asks its predicate. Every
other scalar, an operator, any other constructor, a conversion, a read of
an earlier constant, in a binding of a scalar, in a field of a record or in
an element of an array, is **evaluated by the compiler**: by the
interpreter, the first witness of every operator's and every conversion's
bit-exact semantics, at the types the checker recorded, and emitted as the
literal of its value (hex float, storage bits, or integer; `90-backend.md`
§8a). The differential tests hold the interpreter to the C helpers, so the
constant is the value the same expression has in a function. No operation
of an initializer is left for the C compiler to evaluate, since C's
arithmetic is not the language's: an operator wraps in the width of its own
operands (`20-types.md` §11.1), and C promotes a narrow operand to `int`
first. The backend evaluated an initializer only when it held a conversion
or a read of a constant, or an operator of one of eight integer types or
`Bool`, and wrote the rest as C constant expressions, an operator or a
constructor of a `u128` binding among them: `x: u128 = u128(u8(200) +
u8(100))` was 300 in every built program, where the sum is 44, which is
what the initializers after `x`, the native lane and `oak prove` read.

An operator the program binds to a function is a call of the function
(`10-syntax.md` §14) and no arithmetic over constants: `c: Vec = p + q`
with `operator(+) add` is not constant, and `c` is none for the
initializers after it. The judgment reads the initializer as it is
written, where the operator stands between two constants, and took it for
arithmetic: `oak vet` accepted the binding with no warning, and every
build refused it.

Anything else — a call to an ordinary function, a read of a later or
non-constant global, an intrinsic, a variant of a sum type — is not
constant, and is `OAK-T0501`, which is one of two things by what reads the
program:

- **For the compiled lanes it is an error**, at the binding, in the file
  that declares it, naming the binding as the program wrote it and saying
  which part of the initializer is no constant (`a` reads `b`, which is
  declared after it). The compiled lanes run no initializer before `main`:
  the generated C never runs a hidden global constructor. The refusal is
  made with the checker's judgment, by every compilation held to what the
  code generator lowers (`90-backend.md` §5b), so `oak vet`, `oak build`,
  its `--emit-c` and `--native` forms and `oak run` print the same lines,
  in the `values` phase. It is the last thing such a compilation asks,
  as it was the last thing a build said: a program with a type error, a
  borrow error or a failed effect clause is told that first. It was a
  warning of the checker and an error of C emission: `oak vet` accepted,
  with a warning, a program that every build refused.
- **For a check that generates no code it is a warning**, a recorded
  assumption: a session and `oak prove` interpret such a binding,
  initializing it when they load the program, and the strict profile
  rejects it. They load the bindings in the order of the file, so an
  initializer that reads a later binding is not one they can run either:
  the load stops there, and what such a program is to them is not settled.

**A constant initializer may have no value**, and the compiled lanes then
refuse its binding (`OAK-T0501`), at the binding, in the words of the
evaluation:

- An operation that traps where a program evaluates it: a division or a
  remainder by a constant zero (`20-types.md` §11.1), a shift by a
  constant count of the operand's width or more (`10-syntax.md` §3b; a
  count the program writes as a literal is the checker's `OAK-T1503`),
  a float outside the range of the integer type it is truncated to, or a
  NaN (`20-types.md` §11.3.4), and the checked construction of a
  refinement whose predicate the value fails (`20-types.md` §12). `zero:
  u32 = 0`, `q: u32 = u32(7) / zero` says `global initializer (u32(7) /
  zero) does not fold: division by zero`; with `u8: type = u16 where value
  < 300`, `stored := u8(300)` says `global initializer u8(300) does not
  fold: assertion failed`.
- A read of an earlier constant whose value is no scalar: a string, a
  record, an array, a view of a list or a function (`second: string =
  first`, `folds to STRING, which static storage cannot hold`). The
  compiled lanes write such a value where its literal stands, and have no
  copy of an earlier one. Whether such a read should build is not
  settled.
- A value of `uint`, `uptr` or `ptr` that is read from an earlier binding,
  alone or under `&`, `|` or `^` (`second: uint = first`). The compiled
  lanes have no constant of those types (`90-backend.md` §5b), and the
  build stopped in the C compiler. It is refused until what the names
  lower to is settled.

The refusal is made by the code generator's own evaluation, which every
compilation held to what the code generator lowers asks at its last gate
(`90-backend.md` §5b), so `oak vet`, `oak build`, its `--emit-c` and
`--native` forms and `oak run` print the same lines: one for each binding,
and none for a binding that only reads a refused one. It was the code
generator's alone, made when it came to the declaration, after `oak vet`
had accepted the program. The failure is Oak's diagnostic, never the C
compiler's (ml finding F19). A check that generates no code does not ask.
A session and `oak prove` evaluate an initializer when they load the
program: the load stops at one that traps, and a binding whose value is no
scalar, or is read from a `uint`, is a binding like any other to them, so
`oak prove` decides theorems about a program no lane builds. What such a
program is to them is not settled. Runtime initialization is written at
the top of `main`.

Whether a variant whose payload is a constant should be a constant
initializer, as a record literal of constants is, is not settled; the C
backend has a designated initializer for one, and no lane emits it. Until
it is, a top-level binding whose type has no zero value, an instance of an
indexed sum type that excludes its first variant (`OAK-T0303`,
`30-adts-patterns.md` §9.2), has no declaration the compiled lanes accept.
Its `OAK-T0501` says so, and what is left to write, in place of the advice
to initialize it at the top of `main`.

### 10b. Measured constants

```oak
TILE_GROUPS: u32 (measured: 16, 1024) = 128
```

A **measured constant** is a top-level integer binding whose value is the
machine's, not the program's: the declaration states the inclusive range
the program is written for and a **pinned** value inside it, and the value
the program runs with is supplied **at load**, within the range, or is the
pinned value when nothing is supplied. The clause takes the place of a
placement clause after the type (`65-machine-memory.md`); the type is a
fixed-width integer, the range lies inside the type's, and the pinned
value is an integer literal inside the range (`OAK-T0502` otherwise). The
constant is never assigned (`OAK-T0502`), and it is **not a compile-time
constant**: a later initializer may not fold it (`OAK-T0501`), the C
backend emits it as a mutable static rather than a folded `static const`
(`90-backend.md` §8a), and the extent facts learn nothing from its pinned
value.

**The load.** The compiled program declares one weak hook,
`int64_t oak_measured_value(const char *name, int64_t pinned)`, and an
initializer that asks it for each constant by its Oak name without the
package prefix or internal escaping (`TILE_GROUPS`, including when imported;
an underscore in the source remains an underscore in the hook name),
checks the answer against the declared range, and stops
the program — the constant's name and the range on stderr where there is
one, a trap otherwise — when it lies outside: a knob outside its range
never reaches code proved for the range. Hosted builds define the hook
over the environment — `OAK_MEASURED_<NAME>`, a decimal integer, absent or
empty meaning pinned — and run the initializer as a constructor, so an
executable sees the values before `main` and a dynamically loaded library
at load; a host that wants its own source (a tuning file, a measurement)
defines the hook itself, and the check still stands. Freestanding code
calls `oak_measured_init` from its startup. The interpreter reads the same
environment variables under the same check. `oak vet` lists every
measured constant with its type, range, and pinned value beside the
recorded assumptions.

**The proof.** The extraction renders a measured constant as an opaque
value of its type with the range as a hypothesis, `NAME_range`
(`95-extraction.md` §3): a theorem about code that reads it is a theorem
for every value the load may admit, which is exactly the set of values a
run can have — `Oak.Measured.load_in_range` proves that whatever the host
supplies, the constant a run computes with lies in the declared range,
`load_none` that nothing supplied means pinned, and `load_dichotomy` that
a run either computes with a value in the range or does not run. A rule
proved once over the range is therefore proved for every machine it is
tuned on, and the proof never names the number (the ml pilot's ask 5.21,
design log 0080: the split targets of a matmul, measured per machine, with
the cases theorem quantified over them).

## 11. Closures

A capturing closure has an environment whose storage must be justified by ownership analysis.

Non-escaping captures can use stack/static/caller-owned storage.

If capture escape requires arena/slab/heap allocation, the effect is explicit and subject to `forbids` checks.

Enforcement today: captureless function literals are accepted as bare code pointers; capturing closures are rejected (`OAK-T0401`) until a storage justification surface exists, per `Oak.ClosureCapture`.

A function declared inside a body (`10-syntax.md` §3) is a code pointer
for the compiled lanes, like a captureless literal: they have no place for
an environment. One that reads a binding of the function around it, a
parameter, a local or the binder of a pattern, is refused where code is
generated, under the literal's code (`OAK-T0401`, `90-backend.md` §5b), at
the declaration, with the bindings it reads. It passed `oak vet` and
stopped in the C compiler. It is no rule of the language: a command that
generates no code, a session or `oak prove`, runs the function in the
environment it was declared in, as it did. There the binding is read when
the function runs, is written through, and outlives the call that made it.
**Not settled:** whether a declared function may capture, and what a
capture means. On every lane the function may read what needs no
environment: its own name, a function of the package, a function or an
extern binding declared before it in the same body (each a code pointer),
and a package-level binding, which is static storage. An extern binding
of the body was read as a value the body holds, and a function that
called it was refused for a capture.

A generic function declared inside a body is held to the same rule where
it is declared, whether or not anything calls it: its instances are
functions of the body then (`20-types.md` §11.2), and each has the
capture. A session and `oak prove` run the instance in the environment
the function was declared in. Every command used to refuse the function
for a name that is not defined (`OAK-T1001`), since an instance was read
at package level.

The name after a dot is the label of a member and reads no binding: a
function, declared or a literal, that reads `p.x` beside a local `x` of
the function around it captures nothing. The label was read as a name,
and the function was refused for a capture of `x`.

A literal is refused its captures by every command, as this section says,
with one case that is **not settled** either: a binding of the function
around it that holds a function value. The literal took it for a code
pointer by its type, so `g := fn(): (u32) -> u32 = f`, with `f` a
parameter, passed the check, and the function lifted from the literal named
a local of another function. It is refused where code is generated
(`OAK-T0401`), and a command that generates no code evaluates the literal
in its environment, as it did.

The two forms differ in two more places, and neither is settled here. The
call-site specialization below takes a literal that is passed, and a
declared function is not one, so the compiled lanes refuse it with a
capture in that shape too. A literal may not read a package-level binding,
which this section lists as justified storage, and a declared function may.

Implemented (`compiler/closures.go`): **static specialization at the call
site.** A typed literal that captures enclosing locals is accepted when it
is passed to a top-level, non-generic Oak function whose corresponding
parameter only ever *flows into calls* — it is the head of a call, or a
direct argument to another such function whose parameter does the same
(a forwarding chain, self-recursion included), never stored, returned or
compared — and every capture is a parameter or annotated local of scalar
type (fixed-width and platform integers, `Bool`, `f32`, `f64`), of type
`string`, a view or span of a scalar or named non-generic plain type, or a plain-data record or sum type
(fields and payloads recursively of these types; no `Buffer` field, no
packed layout), including a generic instantiation whose arguments are
themselves capturable (`Option[u32]`, `Result[u32, Overflow]`,
`Ring[u8, 4]`), that the literal does not rebind (a store
through a captured span is a write through the borrow and stays allowed).
A literal bound to a local (`g := fn(...)`) and passed exactly once as a
call argument, with neither it nor any captured name assigned anywhere in
the function, is inlined into that call first. Several capturing literals
in one call are specialized together: each is lifted, the captures are
the union, and the callee's clone drops every literal-bearing parameter
(a forward passing several of them on is cloned for that combination). The
compiler lifts the literal to a top-level function with the captures as
trailing parameters, clones the callee for that call site with the
function parameter removed and the captures appended — and every function
the parameter is forwarded to, once per call site, a recursive forward
resolving to the clone itself — replaces each call through the parameter
by a direct call to the lifted literal carrying the captures, and rewrites
the call to pass the captured values. The
environment is the argument list: caller-owned storage alive exactly for
the call (the non-escaping stack capture `Oak.ClosureCapture` proves
safe), no closure object, no allocation, no pointer into the frame, and the
effect analysis sees a direct call. Anything outside the shape — a bound
literal used more than once, a callee that stores or returns its
parameter anywhere along the chain, a capture of a `Buffer`-carrying,
generic or packed type or of an unannotated local — still reaches
`OAK-T0401`, whose notes name the shape. A captured view or span
travels as the borrowed parameter it already is, so the borrow checker's
call-local exclusivity judges the specialized call exactly as a
hand-written one: a second span of the same owner at that call is its
ordinary rejection.
`compiler/e2e_closures_test.go` runs the accepted shape in both
realizations and the rejections.

What the specialization moves keeps its meaning (`90-backend.md` §17). A
capture is read from the parameter or local that gives it its type: a
literal that reads the binder of an arm, of a quantifier or of another
literal under the name of a parameter is outside the shape, like a capture
of any binder (`OAK-T0401`). Every other name the literal reads from the
function around it must be one the lifted function can read in the
package. A function declared in the body that itself reads nothing of the
body but such functions, and names no type declared there, moves to the
package with the literal, under a spelling of the compiler's; a literal
that reads anything else of the body (a binder beside its captures, an
unannotated local) reaches `OAK-T0401`.
A literal bound to a local moves to its use only if every name it reads
finds there what it found at the binding, and the one mention is of that
local; a binder in between that is spelled like one of those names (an
arm's, a quantifier's, another literal's, a function declared there) is
given a spelling of the compiler's first. The callee, the functions it
forwards its parameter to and the calls through that parameter are found
by scope as well: a literal passed, or forwarded, to a function declared
in a body is outside the shape whatever the package declares under that
function's name, and in the callee a name spelled like the parameter
under a declaration of the callee's own is not a call through it. Two
limits remain, both refusals under `OAK-T0401`: a literal that stands in a lifted literal is
not specialized again, and which names a literal captures is read from
their spelling, so a literal that reads a parameter `j` and binds a `j` of
its own in an arm is not taken to capture it.

The specialization is made from the declarations as they are written,
before any generic function is instantiated. In a generic function it
reads a capture of a parameter or local whose type names no type parameter
as it does anywhere else, and the function is then specialized without the
literal. A parameter or local declared with a type parameter (`x: T`) has
no type yet that a clone could take a value at, so a literal that captures
one reaches each specialization with its capture and is refused there
(`OAK-T1007`, `20-types.md` §11.2), where the function written at the type
would have had it passed. Running this specialization on a specialization
of a generic function is open.

Static higher-order specialization may eliminate a callable wrapper or closure representation only when the specialized lowering preserves the same ownership and effect semantics. It must not use specialization as a way to hide an otherwise-required allocation.

## 12. Realtime/bounded code

A realtime/bounded function should be able to establish structural properties such as:

```text
no allocation
no blocking
no syscall
bounded loops / bounded recursion policy
bounded queue operations
```

These are stronger than merely “lock-free.”

The effect system is one source of evidence; boundedness/resource proofs are additional propositions.

Explicit parallelism is realtime-safe only when its execution resources, scheduling, synchronization, and boundedness satisfy the same profile. A general-purpose task runtime is not implicitly permitted merely because the source uses a parallel combinator.

## 13. Formal verification targets

Initial Lean proof targets:

- effect overlap is symmetric;
- unparameterized effect class overlaps all parameterized instances of the same class;
- distinct parameterized instances do not overlap unless parameters are equal;
- required/forbidden overlap is rejected;
- effect-aware transformations preserve modeled observable order;
- explicitly parallel lowering does not introduce effects forbidden by the source/profile contract;
- slab occupancy cannot exceed static capacity under valid transitions;
- stale generation cannot resolve after slot reuse;
- region-bound values cannot outlive their region in the abstract lifetime model.

`spec/lean/Oak/Effects.lean` proves the effect-overlap laws, `spec/lean/Oak/Slab.lean` the capacity law, and `spec/lean/Oak/Handles.lean` the stale-generation and cleared-slot laws. The semantic IR's `semir.HandleTable` implements the handle operations as transliterations of `Oak.Handles` (`Resolve` = `Resolves`, `Free` = `clear`, reuse advances the generation before re-occupancy); the concrete 32-bit generation space fails closed by retiring an exhausted slot rather than wrapping it.
