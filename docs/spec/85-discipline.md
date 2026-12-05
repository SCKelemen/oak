# Program Discipline Profiles

Oak's target programs are written in the tradition of MISRA C, NASA's Power
of Ten, and TigerBeetle's TigerStyle: statically bounded execution, static
allocation, dense assertions, and zero tolerated warnings. This chapter
defines discipline **profiles** — named sets of statically checked rules —
so that discipline is a compiler-enforced property of a program, not a
convention in a style guide.

Discipline rules follow the constitution: they are semantic facts checked by
the compiler with stable diagnostic codes (`OAK-D01xx`), not new syntax.

## 1. Profiles

- **default** — the discipline analyses run and report, but only rules that
  protect soundness are errors.
- **strict** — every rule in this chapter is enforced; warnings are treated
  as rejections (zero-warning policy).

Profile selection is a build-level concern, carried by
`compiler.Options.Profile` (`WithProfile("strict")`) and on the command line
by `--profile`:

```text
oak build --profile strict [-o out.c] [dir]
oak run   --profile strict [dir]
oak test  --profile strict [flags] [dir]
```

The flag accepts `default` and `strict`; anything else is a usage error. The
REPL's `:strict` toggles the same option for a session. The compile pipeline
gates on type checking, borrow checking, and discipline analysis: error
diagnostics always reject, and the strict profile also rejects every warning
(section 7).

**Profiles are per module.** A profile is a property of the code being
judged, and a dependency's discipline is its own business: a strict root is
not blocked by a warning inside a library it imports, and a library can
promise strictness to its importers. The manifest directive
`profile <default|strict>` (`83-modules.md` §4.1) sets the profile every
package of that module is judged under. The rule the pipeline gate applies
to a warning is: **find the package that owns the warning's primary cause,
then that package's module, then that module's profile**; the warning
rejects exactly when the profile is strict. Concretely:

| Owner of the warning | Effective profile |
| --- | --- |
| the root package (a directory, or a file given alone, which is the root package of one file and a package of the module its directory stands in, `115-tooling.md` §1), a package of the root module, or any package outside every module (a file or a directory that no `oak.mod` stands above, a REPL session without one) | `--profile` when given, else the root manifest's `profile`, else `default` |
| a package of a dependency module | that module's `profile`, else `default` |
| the spliced bootstrap library (`import(std)`, `import(testing)`) or a standard library package | `default` — the standard library has no manifest and is judged by its own tests |
| a monomorphized clone of a generic function (stamped with its instantiation, not a package) | the root profile, so a strict root never loses a warning to a missing stamp |

Errors reject regardless of profile. `--profile strict` on a program that
imports the prelude therefore judges the program's own packages strictly
while the prelude's remaining non-canonical loops (section 3) are reported,
not fatal; making the prelude itself strict-clean is the standard library's
own obligation and is tracked in `docs/notes/ml-feedback-2026-09.md`.

## 2. Bounded call depth: safe recursion

Oak does not ban recursion; it requires recursion to be **safe**: stack
depth must be statically bounded.

A call is a **tail call** when it is the last action of a function body —
the body's result expression, the trailing expression of a block body, or
the body of a match arm in result position. Tail calls are required to cost
no stack frame: the compiler lowers them to loops (or, for mutual recursion,
trampolines) rather than trusting a downstream C compiler to do so. A cycle
of tail calls it does not lower is never left as calls in silence: it is
recorded (`OAK-D0102`), and every command that builds the program prints
the record. What is lowered, what is recorded, and what each lane does with
either, is listed under "Current enforcement".

Acceptance is certificate-based. The compiler ranks the call graph by
strongly connected components: ranks must strictly decrease across every
stack-consuming call and never increase across a tail call. `Oak.Discipline`
proves that under this certificate the stack depth of any call chain — of
any length, including unbounded tail loops — is at most the start's rank,
and that every call cycle in an accepted graph is tail-only, hence
eliminable.

The callee of a call is the declaration its name means where the call is
written. In a function declared inside a body that is a declaration of
the body that stands before the function, and else the package's
(`10-syntax.md` §3). The analysis put every function of a block in scope
in each of them: `use` declared above the body's `pick` was read as
calling it, where every lane calls the package's `pick`, and a recursion
through the package's function was accepted.

A generic function is a template and no function of the program: its
instances are (`20-types.md` §11.2). The analysis is of the checked
program, where a template of the package is gone and one declared inside
a body stays in the body beside its instances. It reads the instances as
the functions they are, a function of the program for an instance that
reads nothing of the body and a function declared in the body for one
that does, and it reads nothing of the declaration: a call in it is no
call, a function it names as a value is named by no lane, a loop in it is
no loop (§3), and a binding of the package it assigns is assigned by an
instance or by nothing. The declaration used to be a function of its
body for the analysis. A recursion in a generic function that nothing
instantiates was refused (`OAK-D0101`); one whose own call is a tail call
was refused in every state, since a function declared in a body is not
lowered to a loop, where its instance is a function of the program and
is; and a call of the function around it, in a declaration that nothing
instantiates, was counted among that function's calls of itself, so a
function whose only self call is a tail call was recorded (`OAK-D0102`)
and left as calls, and a deep recursion ended a build at `--opt 0` on a
signal where the same generic function at package level gives its value.

Which call is the function's own, and which a call of a member of its
cycle, is the checker's record of the call (`83-modules.md` §3.4), and
the record of a call of an instance is the instance's. The checker
recorded the call of an instance of a constrained function declared in a
body as a call through a value, the instance's call of itself among them.
Such a function whose own call is a tail call was recorded (`OAK-D0102`)
and left as calls, and so was a tail cycle of equal signatures through
it, where the same function without the constraint, or at the package,
is a loop: at `--opt 0` and natively a deep recursion ended the program
on a signal.

Current enforcement:

- Direct self tail recursion whose self calls all sit at lowerable tail
  sites **compiles to a loop** in the C backend (parameter rebinding plus
  `continue` in a `while (1)` frame): accepted silently, genuinely
  constant-stack. Lowerable tail sites are the body result, block trailing
  expressions, both arms of a result-position Boolean conditional, and the
  arms of result-position matches with literal, wildcard, catch-all binding
  (`| m => f(m - 1)`, the binding declared in its arm) and variant
  patterns — so terminating recursion (base case + tail call) lowers, with
  base-case arms becoming guarded returns. The scrutinee is evaluated
  once, into a temporary when it is not a name. A variant pattern's payload
  may be absent, a binding, a literal, a wildcard, or a nested variant
  pattern that binds no name (`90-backend.md` §5a).
- Mutual tail recursion between package functions that take the same
  parameter types in the same order and return the same type, and whose
  calls to each other all sit at lowerable tail sites, **compiles to a
  trampoline**: one engine function with a state tag per member, tail calls
  between members becoming state switches inside a single frame, and thin
  wrappers preserving each member's identity. This is the cooperative
  state-machine / superloop shape of embedded firmware. The functions are
  compared by position and by type as written. What each calls its
  parameters is its own and takes no part: `is_even(n: u32)` and
  `is_odd(m: u32)` share an engine as `is_even(n: u32)` and
  `is_odd(n: u32)` do, and so do two functions that exchange the names of
  two parameters. Where the members agree on the names, the engine's
  parameters carry them. Where they differ, the engine keeps one slot for
  each position, each member's state begins by declaring that member's
  parameters from the slots, and a tail call between members rebinds the
  slots. A cycle may have any number of members, a member may also call
  itself, and the instances of generic functions are members like any
  other function.
- Both lowerings evaluate every argument of the tail call into a temporary
  declared as its parameter is, and rebind the parameters only then, so an
  argument may read any parameter. A cycle through a function with a
  variadic parameter is **not lowered**: the trailing arguments of a call
  are a stack array of the calling frame (`10-syntax.md` §3, "Variadic
  trailing parameters"), and a loop that reuses that frame has nowhere to
  keep one step's array while the next reads it. Those tail calls stay
  calls, and the cycle records `OAK-D0102` as below.
- A lowered tail call runs in its caller's frame, so it is never handed a
  borrow of that frame. A tail call **stays a call** when an argument
  carries a view or span of storage the calling function owns: a local, a
  parameter it received by value, or the unnamed array behind a literal.
  The borrow may be the argument itself, a slice, a read-only reborrow of
  a span (`view(s)`, `50-borrowing.md` §2), a field of a record, a
  pattern's binder, a local bound to any of these, or the result of a call
  that was given one. An ordinary call keeps the caller's frame under the
  callee for as long as the borrow is used (`50-borrowing.md` §5); a loop
  or an engine would let the next step's locals take the place of the
  storage. What an argument borrows is the borrow checker's answer, by the
  owner each loan traces to, not the argument's spelling. Storage that
  belongs to the function's own caller, reached through a parameter that
  is itself a view, a span, a string or a record with a region, outlives
  the frame and is passed on freely; so are a top-level owner and literal
  text. An argument that can carry a borrow and whose owner the checker
  cannot trace keeps the call, and a tree the borrow checker has not seen
  is decided from the syntax, on the side of keeping the call. The cycle
  records `OAK-D0102` as below.
- A call belongs to the declaration the checker resolved it to, never to a
  name. A package function's own call is the call bound to that function.
  A call through a parameter, a local or a pattern's binder that holds a
  function reaches no declaration, whatever the binding is called: the
  parameter of a function literal may carry the name of the function
  around it, and a call through it is neither that function's own call nor
  a call outside tail position that keeps it from a loop. A method is
  reached only through a receiver, and an unqualified call inside it uses
  the package function, also when the two share a name (`83-modules.md`
  §2). A method is not lowered: its own call is the dotted form, which
  would rebind the receiver too.
- Tail-only cycles the backend does not lower are accepted with the
  recorded obligation `OAK-D0102` (warning): eliminable in principle,
  elimination not guaranteed. Their tail calls stay calls. They are: a
  cycle whose functions differ in the number of their parameters, in the
  type of the parameter at some position, or in the result type; a cycle
  through a method; a cycle through a function with a variadic parameter;
  and a cycle with a tail call that borrows its caller's frame. The record
  carries the reason in a note: the method, the first difference between
  two functions of the cycle, the variadic parameter, or the borrow.
  Strict profile treats the record as a rejection. (A tail call in the arm
  of a match that binds a name under a nested variant pattern is not
  lowered either. A build and `oak vet` refuse that match before any
  backend runs, `OAK-C0301`, `90-backend.md` §5a, so only a check that
  generates no code records such a cycle.)
- Cycles containing any stack-consuming call are rejected: `OAK-D0101`,
  whatever the functions' parameters are and in every profile.

**The record is the build's statement.** A cycle the backend lowers is
recorded nowhere, and a cycle that is recorded is not lowered. The analysis
that makes the record decides once, on the checked program; the backend
merges the groups of functions it is handed and applies the same procedure
to a function's own tail calls, so the two do not disagree about a cycle.
`oak vet` lists `OAK-D0102` among the recorded assumptions, and
`oak build`, `oak run` and `oak install` print the same lines on standard
error, once for each record, when the build has succeeded (a strict
profile's rejection of the record is one of the build's errors instead).

A build decides on the program with its small helpers expanded into their
callers (`90-backend.md` §12), and `oak vet` on the program as written.
The two programs hold the same cycles: a helper calls no function of the
program and declares none, so no cycle goes through a helper, and an
expansion moves no function into a cycle or out of one. Until 2026-12-05 a
helper was copied with the functions its body declared, and a generic
function among them that reached the helper's caller was a member of a
cycle the copy changed. A build refused a cycle of tail calls that
`oak vet` accepts (`OAK-D0101`), since the copy of the generic function
stood in a function it names and its instance was a function of that body;
it named other functions than `oak vet` in a cycle both refuse; and, while
the call of a constrained instance of a body was recorded as a call
through a value (requests note, D76), it printed no record of a cycle that
`oak vet` listed and left the calls as calls (requests note, D81).

What each lane does with a tail-only cycle:

| Lane | A lowered cycle | A recorded cycle (`OAK-D0102`) |
| --- | --- | --- |
| C backend, at every `--opt` level | A loop or an engine in the emitted C: constant stack at `--opt 0` as at `--opt 3`, and under the sanitizers. | Calls in the emitted C. Whether they cost a frame is the C compiler's choice; at `--opt 0` it eliminates none, and a deep cycle exhausts the stack. |
| Native backend (`--native`) | A body whose tail call can be a jump (arguments in integer registers and an integer or Boolean result, `94-assembler.md`) transfers to its peer without a frame. A body that would need a call is left to the C engine. | A jump where it can be one, a call otherwise. |
| Interpreter (`oak prove`, the REPL, concurrent tests) | No call is made: the callee runs in place of the body whose last action the call was. | The same. The interpreter does not distinguish the two: a tail call to a package function, a method or a function value costs no frame, and an interpreted view keeps its array alive without the caller's frame. |

Planned extensions: declared recursion depth bounds (a semantic fact that
converts a stack cycle into a bounded obligation with a runtime check when
not statically discharged), trampoline lowering for
mismatched-signature groups, and lowering for nested-pattern arms.

## 3. Bounded loops

Every loop must have a statically evident bound (Power of Ten rule 2).
Enforced: the canonical bounded counter shape is recognized as carrying its
own bound (`Oak.BoundedLoop` proves such a loop runs at most `bound - i`
iterations). Every other `while` records the obligation `OAK-D0103`
(warning), which the strict profile rejects. A loop is one of a function
the program has: a loop in a generic function is recorded for each
instance and never for the declaration, in a body as at package level
(§2, `20-types.md` §11.2). The shape is all of:

- **The condition** is `i < bound` or `i <= bound`, with the counter `i` a
  variable on the left.
- **The bound** is an integer constant, an identifier that neither the
  condition nor the body assigns, or either divided by a positive literal
  (such as `while s < cols / 32`).
- **The advance** is one assignment `i = i + k` in the body, with `k` a
  positive integer constant, reached unconditionally on every iteration.
  The condition does not assign the counter.
- **The counter cannot wrap.** A counter that wraps past the maximum of its
  type is below the bound again, and the loop does not end. With `<` and a
  step of 1 the condition itself keeps `i + 1` in range, for every counter
  type. With `<=`, or with a step greater than 1, the loop is recognized
  only when the counter's integer type is known and the bound has a known
  upper value that leaves room for the last step: at most `MAX - k` for
  `i <= bound`, and at most `MAX - (k - 1)` for `i < bound`, where `MAX` is
  the maximum of the counter's type. The upper value is known for an
  integer constant, for an identifier bound once to a constant and never
  assigned, and for a quotient by a literal `d` of at least 2 (it is at
  most `MAX / d`). A constant bound above `MAX` is refused for `<` as well.
  `while i <= n` for a parameter `n` is therefore an obligation, since `n`
  may be `MAX`, and so is `while i < n` with a step of 2; `while i < n / 2`
  with that step is recognized.
- **Nothing else can change the counter or the bound.** Neither has its
  address taken. A counter that is a global, or a bound that is a global
  some function assigns, is not recognized in a loop that calls a function
  (an intrinsic and a built-in conversion are not such calls).

A loop the recognizer rejects is an `OAK-D0103` obligation. The REPL's
`:lean <file>` states it as a named termination proposition over `Oak.Loops` — the
loop's guard and body translated into a semantics with explicit wrap-around —
without asserting that the proposition is true. `Oak.Loops.ranking_terminates`
can discharge a valid claim: exhibit a
`Nat`-valued rank that strictly decreases across every guarded step
(`docs/spec/83-modules.md` section 10).

An **integer constant** in the step or the bound is an integer literal or an
integer-type constructor applied to one integer literal: `k = k + 1` and
`k = k + u32(1)` are the same step, and `while k < 10` and
`while k < u32(10)` the same bound, exactly as `25-type-inference.md` §3a
makes them the same expression. The discipline analysis runs before
literal typing would fold the constructor, so it recognizes the constructor
itself; a constructor over anything but a literal is not a constant. The
constructor is the builtin's where the type checker bound the call to it
(`83-modules.md` §3.4): the construction of a refinement declared under
the name of an integer type, `u32: type = u16 where value > 5`, is a
checked construction and no constant here, as it is none under a name of
its own (`20-types.md` §12). The analysis read the callee's spelling
there, as it did for the builtins that run no code of the program and for
the members of a compiler-known library; it asks the binding
(`discipline/callee.go`), and the spelling only for a tree no checker has
typed.

The `OAK-D0103` record names the enclosing function in its title, points its
primary label at the `while` statement, and says which part of the canonical
shape the loop misses — the condition, the bound, a missing or doubled
advance, or a non-constant step:

```text
warning[OAK-D0103]: bytes.oak:80:7: loop in move_within has no statically evident bound
  = primary: the step is not `i = i + k` with k a positive constant
```

A loop that has the shape and whose counter may wrap says so, with the
counter, its type and the step: ``inclusive bound `<=` on i can wrap past
the maximum of u8 with step 1``.

Planned extensions: declared bounds with checked runtime guards, and
structural iteration over finite sequences.

### 3a. `break`

`break` leaves the innermost enclosing `while`; it is legal only inside a
loop body (a function literal starts a fresh scope, so a break inside one
cannot leave a loop outside it — `break outside a while loop` otherwise,
`OAK-T1601`).
A bounded loop that breaks early is still bounded: the canonical shape
certifies an upper bound on iterations, and leaving sooner cannot exceed
it, so the strict profile accepts a break in a certified loop unchanged.
The backends agree by construction — statement-position conditionals lower
to `if`/`else` and loops to `while`, so C's `break` leaves exactly the Oak
loop, and the interpreter consumes the break at the loop it belongs to.

### 3b. `return`

An early `return` (`10-syntax.md` §2e) is lowered by the parser to a
nested conditional or to a flag and a `break`, so the strict profile sees
only those: a certified loop that returns early is a certified loop that
breaks early, bounded as before.

## 4. Allocation phase

No dynamic allocation after initialization (Power of Ten rule 3,
TigerStyle static allocation). Oak's allocation story is already explicit —
arenas, slabs, pools, and handles with declared capacities
(`60-effects-allocation`) — and allocation is an effect
(`Memory.Allocate`). The phase split is expressed and enforced through
effect clauses (`60-effects-allocation` §2): every steady-state entry point
— the event loop, request handlers, interrupt paths — declares
`forbids { Memory.Allocate }`, and the compiler rejects any allocation
reachable from it through the call graph, naming the path. Initialization
code is whatever those entry points do not reach; the compiler infers no
phase. Externs that allocate must declare `effects { Memory.Allocate }`; an
undeclared extern under a forbidding entry point is itself a rejection, so
an allocation cannot hide behind a foreign call.

The rule is stated once in the module manifest (`83-modules.md` section
4.1): each `steady <package-path> <function>` line names a steady-state
entry point of a package of this module, and the compiler checks it exactly
as if it declared `forbids { Memory.Allocate }`, keeping any clause it
declares itself. Findings carry `OAK-E0104` with the entry point, the
directive spelling, and the call path to the allocation or to the site
whose effects cannot be known. An entry that names a package outside the
module or a function that does not exist fails the build (`OAK-M0112`)
rather than forbidding nothing. The per-function clause remains the manual
form for a hot path that is not an entry point.

## 5. Assertions

A failed assertion is attributable: the C lowering passes the Oak source
file and line, and a hosted build prints `oak: assertion failed at file:line`
to stderr before the trap. Freestanding builds (`-ffreestanding`, or
`-DOAK_FREESTANDING`) keep the bare trap and take no libc dependency.

**Assertions that name both values.** `assert_eq(got, want)` and
`assert_ne(got, want)` take two values of one type — a fixed-width integer
(aliases and the platform-sized names resolve to their width), `f32`, `f64`,
or `Bool` — and trap exactly when the comparison fails. A hosted build prints
`oak: assertion failed at file:line: got 5, want 4` (or `want anything but 7`
for `assert_ne`) before the trap; integers print in decimal in their own
signedness, `Bool` as `true`/`false`, floats with enough digits to round-trip
(`%.9g` for `f32`, `%.17g` for `f64`) so the message identifies the exact
value rather than a rounded reading of it. Freestanding builds keep the bare
trap. The operands must share one of those types: `OAK-T0605` rejects a
width or integer/float mismatch (there is no implicit promotion) and any
operand the message could not print (records, views, strings — assert on a
field or element, or use `assert` with a `Bool`). The interpreter evaluates
both forms with the same message: it names an operand as the type the
checker recorded for the call reads it, so a `u64` of 2^63 or more is the
unsigned number in a session as in the built program (until 2026-12-04 the
interpreter named the 64 bits it holds, signed: `got -6` for
18446744073709551610), and a `u128` is in decimal in the built program as
in a session (until the same day a hosted build printed its two halves in
hexadecimal, `got 0x0000000000000000fffffffffffffffa`;
`docs/notes/library-language-requests-2026-11.md`, D64). The Lean
extraction models them as the
trap alone (`none` when the comparison fails), not the printed values. The
`testing` prelude's `test_check_eq_*`/`test_check_ne_*` are the counterpart
for property tests (`110-testing.md`): the failure keeps its invariant id as
the signature and carries the values to the runner.

TigerStyle assertion density: functions assert their arguments, results, and
invariants; assertions are compiled in, not compiled out. The `assert`
builtin exists: it takes one `Bool`, returns unit, evaluates in the
interpreter, and lowers to an always-on C helper (`__builtin_trap` on
failure) that no build mode elides. Planned: feeding assert conditions into
the proposition axis (statically discharged assertions become proofs) and a
strict-profile density lint.

## 6. Checked results

A non-unit result must be consumed or explicitly discarded (Power of Ten
rule 7).

**The discard form** is implemented: `_ = expr` evaluates `expr` for its
effects and drops its result on purpose. `_` binds nothing and is never a
variable; the statement is an expression statement marked as a discard.
Discarding a unit-typed expression is rejected (the form would say nothing),
so every `_ =` in a program marks a real value the author chose to ignore —
typically the status result of an extern binding:

```oak
_ = putchar(c.Int(10))       // putchar returns c.Int; we do not care
```

**The unused-result rule** is planned: `OAK-D0104` (warning) for an
expression statement whose non-unit result is neither consumed nor
discarded, rejected by the strict profile. The discard form exists first so
that the rule, when it lands, has an answer to point at. Until then a bare
`putchar(c.Int(10))` is accepted silently.

### 6a. Wrapping guards (`OAK-T0701`, reported)

An unsigned `+` or `*` computed inside an ordering comparison is the shape
of a bounds guard that wraps before it guards: `off + len <= cap` passes for
an attacker-sized `len` because the sum wrapped mod `2^N` (CWE-190). The
operators' wrapping contract is frozen (20-types.md §11.1), and rejecting
every plain `+` would fire on every loop counter, so this rule is a
**report**, not a warning: the typechecker emits `OAK-T0701` at information
severity for each such operand, `oak vet` lists it beside the recorded
assumptions, and neither profile rejects it. The report names the carrier
and the spelling that states the intent — `u32_checked_add`,
`u32_saturating_add` (20-types.md §11.1a) — or a rearranged guard
(`off <= cap - len` once `len <= cap` holds). Subtraction is deliberately
not reported, since that rearrangement is the recommended fix. Both
operands literal is folded arithmetic and is not reported. A profile that
promotes the report to a rejection is direction; it needs an opt-in
narrower than `strict`.

```oak
fits(off: u32, len: u32, cap: u32): Bool = off + len <= cap    // reported
room(off: u32, len: u32, cap: u32): Bool = len <= cap && off <= cap - len
```

## 7. Zero warnings

The strict profile promotes every warning — including recorded unsafe
assumptions (`OAK-B0110`) and tail-recursion obligations (`OAK-D0102`) — to
a rejection. Auditable assumptions remain expressible; silently accumulated
ones do not. The posture reaches the C build: a strict build's lock-free
admission block (`65-machine-memory.md` §6) is emitted without the
`OAK_ATOMIC_ACCEPT_LOCKED` opt-out, so a locked atomic fallback is refused
outright rather than admitted from the build line.

**Which warnings a build promotes.** Of the type checker and the borrow
checker, the warnings of the program as written, which `oak vet` lists. A
build that expands a small helper checks the program a second time with
the helper's body where its call stood, and what that check finds beside
an error is said of the expansion and is not the program's
(`90-backend.md` §12): a strict build refused a program for an arm of a
helper's match that is unreachable only where the copy stands
(`OAK-T0203`).

**Admitted assumptions.** A module may state, once and in the open, which
recorded assumptions it accepts: `admit <code>` in its `oak.mod`
(`83-modules.md` section 4.1). Under the strict profile an admitted
assumption is not promoted to a rejection; everything else about it is
unchanged — it is still recorded, `oak vet` and the REPL's `:obligations`
still list it (marked "admitted by oak.mod"), and `:lean` still states it,
so the audit trail is exactly as long as before and the acceptance is a
reviewable line in the manifest rather than a weaker profile. Only the
recorded assumptions are admissible — `OAK-B0110` (an unsafe block's
writable-disjointness or foreign-buffer contract, `92-ffi.md` section 2.7),
`OAK-B0122` (an unsafe block's foreign-function-pointer contract, `c.fn_at`,
`92-ffi.md` section 2.10), `OAK-B0123` (an unsafe block's machine-register
contract, `arm64.mmio_unsafe_*`, `96-aarch64-mmio.md` section 2),
`OAK-D0102` (a tail-recursion obligation),
`OAK-D0103` (a loop without a static bound); an error code, or a warning
that is not an assumption, fails the manifest (`OAK-M0112`). Admissions are per module, like profiles: a
dependency's manifest speaks for its own packages and the root's for the
root's; the command-line `--profile` flag grants none, and a single-source
build has no manifest and admits nothing. The motivating case (ml finding
F22): a strict module that borrows runtime memory through `c.borrow` records
the foreign-buffer contract as `OAK-B0110` on every borrow, so without an
admission no strict module could use tier 4 of the FFI at all.

## 8. Formal verification targets

- rank certificate bounds stack depth (`Oak.Discipline.stack_depth_bounded`) — proved;
- accepted cycles are tail-only (`Oak.Discipline.cycle_is_all_tail`) — proved;
- bounded counter loops admit at most `bound - start` iterations
  (`Oak.BoundedLoop.trace_bounded`) — proved;
- allocation-phase laws — to be formalized with their enforcement.
