# Kernels

**Status: implemented (first increment), 2026-09-12.** The ml pilot's
request F1 (`docs/notes/ml-language-requests-2026-09.md`): kernels as Oak
functions in a strict subset, compiled by Oak to Metal and to C, so that
the emitted kernel is code a proof can name rather than a string the
runtime assembles.

A kernel is a function. It is declared with the post-signature `(kernel)`
clause, its first parameter is its position in the launch grid, its body
lies in the **kernel subset** (section 2), and it has three realizations
that agree:

- the **C backend** compiles it as an ordinary function, so a host loop
  over grid positions computes the launch on the CPU (the `oak run` and
  `oak test` realization);
- the **Metal emitter** (`codegen/metal`, `oak build --metal out.metal`)
  compiles it to a compute kernel with a launch descriptor the host binds
  by (section 3);
- the **Lean extraction** (`95-extraction.md`) states it as a definition,
  the same one for both.

The compiler holds every kernel to the subset in every build, Metal
requested or not (`OAK-K01xx`), so a kernel that compiles is one all three
realizations accept.

## 1. Declaration

```oak
clamp_relu: (x: f32): f32 = x < 0.0 ? 0.0 | x

relu: (gid: u32, x: []f32, y: [*]f32): () (kernel) = {
  gid < len(y) ? { y[gid] = clamp_relu(x[gid]) }
}

axpy: (gid: u32, a: f32, x: []f32, y: [*]f32, tile: u32): () (kernel) = {
  base: u32 = gid * tile
  k: u32 = 0
  while k < tile {
    i: u32 = base + k
    i < len(y) ? { y[i] = a * x[i] + y[i] }
    k = k + 1
  }
}
```

`(kernel)` follows the function signature, before its body or effect
clauses. The declaration is identifier-first and may be `pub`; the old
`kernel name: ...` prefix is rejected. `kernel := 1` and `kernel: u32 = 1`
stay ordinary bindings. Rules:

- The **first parameter is the grid position**, a `u32`, by definition:
  the launch runs the body once per position in `0 .. grid`. The C
  realization is exactly `relu(g, view(&xs), span(&ys))` for each `g`.
- Other parameters are **buffers** — views `[]T` (read) and spans `[*]T`
  (read and write) of a scalar `T` — **scalars**, or **records** of those
  (a `Tensor2[R]`: its view and its shape scalars; `relu[R, S]:
  (gid: u32, x: Tensor2[R], out: MutTensor2[S]): () (kernel)` with the region
  parameters a record over borrows needs). Scalars are `u8` through `u64`,
  `i8` through `i64`, `f32`, and `Bool`. `f64` is outside the subset
  (Apple GPUs have no double precision); records inside records, fixed
  arrays as parameters, strings, and ADTs are outside.
- The result is `()`: results leave through spans.
- A kernel has **no type or const parameter** (`OAK-T1008`, `20-types.md`
  §11.2): a specialization of a generic function is not a kernel, so the
  marker would be dropped. It is declared at concrete types. Region
  parameters stay, as in `relu[R, S]` above.
- The body is in the kernel subset (section 2). A kernel calls **helpers**
  — ordinary functions in the subset — and may call another ordinary
  kernel **at its own position**, which fuses the two (section 2b).

A kernel is otherwise a function: the interpreter runs it, `oak test` tests
it, the extraction states it, effects and forbids apply to it.

## 2. The kernel subset

The Metal emitter is the definition of the subset: a construct it cannot
translate fails closed with a message naming it, reported as `OAK-K0101` on
the kernel. Two rules the emitter cannot judge alone are checked beside it:

- **Loops are canonical** (`85-discipline.md` section 3) in every function
  a kernel reaches, in every profile — `OAK-K0102` names the kernel and the
  loop. A GPU thread with an unbounded loop hangs the device.
- **A kernel has no effects** — `OAK-K0103`. Its closure over declared
  clauses, effect rows (`60-effects-allocation.md` section 2a), and callees
  is empty and fully known: an undeclared extern or an unrowed function
  value in reach rejects.

**Statement order is emitted order.** Every statement of a kernel or
helper body is emitted in place, in source order; an expression's
operands are emitted left to right; the lines a cooperative reduction
needs go immediately before the statement that holds its value. A body
that loads after it multiplies is emitted loading after it multiplies
(`TestKernelsPreserveStatementOrder`). What the C compiler or the Metal
compiler reorders afterward is behind the language's memory model and
changes no result; the author's order is the program's order.

The declaration of a generic function inside the body of a helper is no
statement of that body: nothing is emitted for it, and what it holds is
no part of the helper (`20-types.md` §11.2). A helper that a kernel
reaches used to be refused for the statement, and once more for a
`lane()` in a declaration that nothing instantiates (`OAK-K0101`).

The construction of a refinement, `Slot(v)` (`20-types.md` §12), is
outside the subset in a kernel and in a helper, whatever the refinement
is named. The emitter asks the checker what a call is before it reads the
callee's name (`ast.CallBinding`). A program may declare a refinement
under the name of a builtin type, `u8: type = u16 where value > 5`, and
the emitter took `u8(x[gid])` there for the conversion of the table
below: it wrote the cast `(uchar)`, without the predicate, and on the
device the kernel stored 44 for 300 and raised no fault, where its host
realization stored 300. Under a name of its own the same construction
was refused, as no function of the program.

**A call is what the checker bound it to.** A call written `name(...)`
is a call of a declaration of the program before it is a call of a
builtin (`83-modules.md` §3.4), and the float intrinsics of the table
below are no reserved words: each steps aside for a binding of the
program under its name (`20-types.md` §11.3.5). The emitter reads no
callee by its spelling. It reads what the checker wrote on the call, in
one place (`codegen/metal/callee.go`, whose sources
`callee_sites_test.go` holds to that), as the C backend does
(`90-backend.md` §5b):

- a call the checker bound to a builtin is written in the builtin's form
  of the table, and refused where the table has none (`total_order`);
- a call it bound to a function of the program is a call of that
  function, as a helper or, for a kernel, as the fusion of section 2b,
  whatever the function is named;
- a call through a function parameter of a helper is a call of the
  function bound to the parameter where the helper is called, and a call
  through any other value is refused;
- a call that carries no binding is refused by name. Every call a kernel
  can reach is bound by the checker, and so is the call that the rewrite
  of an operator the program binds to a function writes
  (`10-syntax.md` §14): it is a call of that function like one the
  program wrote. A call without a binding is one that a pass wrote
  behind the checker without saying what it calls, and nothing else says
  it.

Until 2026-12-04 the callee's spelling decided
(`docs/notes/library-language-requests-2026-11.md`, D68). With
`min: (a: f32, b: f32): f32 = a + b + 100.0` in the program, a kernel's
`min(x[gid], 3.0)` was `oak_fmin(x[gid], 3.0f)`: for an element of 2.25
the device stored 2.25 where the C realization, which calls the function,
stores 105.25, and a Launch target said `device divergence`. So for each
of the seventeen intrinsics of the table as a function of the program,
and for a helper's function parameter under such a name, which was the
intrinsic and not the function bound to it. Where an imported library
calls an intrinsic that the root package also declares, the root's
function takes an internal name (`83-modules.md` §7), and that name is
no intrinsic's spelling: with `is_nan`, which the testing library calls,
the same kernel had the host's value under `oak test` and another
without the import. A kernel named `min` could not be fused into another,
its call being refused as the intrinsic over buffers; an operator bound
to a function named `max` was `oak_fmax` over two records, which the
device rejects; and a function named `total_order` was refused as the
intrinsic is. The functions under the names that the compiler renames
before it checks (`len`, `lane`, `assert`, a conversion's name;
`83-modules.md` §3.4) were right.

Inside the subset are the forms of the table below. Its right column
writes a name of the program bare, so that the forms can be read: `x`
for a parameter or a local `x`, `x_len` for the length of a buffer `x`,
`t__data` for the field `data` of a record parameter `t`,
`tensor__Tensor2` for a record. In the emitted text each stands under a
prefix of the emitter's own, and a `Bool` that crosses to the device
crosses in the host's size (section 5).

| Oak | Metal Shading Language |
| --- | --- |
| `u8 u16 u32 u64` / `i8 i16 i32 i64` / `f32` / `Bool` | `uchar ushort uint ulong` / `char short int long` / `float` / `bool` |
| `[]T` parameter | `device const T* x [[buffer(n)]], constant uint& x_len [[buffer(n+1)]]` |
| `[*]T` parameter | `device T* y [[buffer(n)]], constant uint& y_len [[buffer(n+1)]]` |
| scalar parameter | `constant T& s [[buffer(n)]]`; a `Bool` arrives in its carrier and the first line of the body reads it, `bool s = (s__in != (uint)0);` with the layout model as it is (section 5) |
| record parameter `t: Tensor2[R]` | its fields **flattened** into consecutive buffers in declaration order (`t.data view f32 buffer 0,1; t.rows scalar u32 buffer 2; …` in the descriptor) and rebuilt as a struct local, `tensor__Tensor2 t = { t__data, t__data_len, t__rows, … };`, for the body |
| a record in a helper: parameter, result, local, literal | the MSL `struct` of the record (a buffer field is a pointer and its length), passed and returned by value; `Tensor2 { data: v, rows: r, … }` is `tensor__Tensor2{ v, v_len, r, … }` |
| `t.rows`, `t.data[i]`, `len(t.data)`, `t.data[i] = v` | the struct field; a buffer field is indexed, measured, windowed, or passed on like a buffer parameter |
| `assert(cond)` | `if (!cond) { oak_raise(oak_fault, 5u); return zero; }` — a failed assertion is a trap (section 3), and the thread leaves the function with a zero result |
| `r.group_tree(G, xs, lo, m, zero, f)` in a kernel body | the **cooperative reduction** of section 7: the kernel becomes a group kernel with `G` threads per position; `G` is an integer literal, a power of two up to 1024, one per kernel |
| the grid position | `uint gid [[thread_position_in_grid]]` |
| `lane(G)` | `oak_lid`, the thread's place in its group of `G` (section 2a); the kernel becomes a group kernel with `G` threads per position |
| `tile: [N]T (threadgroup)` | `threadgroup T tile[N];` at kernel scope, zeroed by the lanes, one array per group (section 2a) |
| `barrier()` | `threadgroup_barrier(mem_flags::mem_threadgroup);` at the body's top level (section 2a) |
| `other(gid, buffers...)`, a call of another ordinary kernel at this position | the callee inlined as a `static inline` helper taking the position, its buffers, and the fault word — **fusion** (section 2b) |
| `simd_shuffle_xor(v, off)` | `simd_shuffle_xor(v, off)`: lane `lane ^ off`'s value of the scalar local `v`, `off` a literal power of two below 32, in a top-level statement (section 2a) |
| locals `x: T = e`, `x := e`, assignment | the same, scalars only |
| `x[i]`, `y[i] = v` | `x[oak_check(i, x_len, oak_fault)]` — the index is checked against the length and a miss raises the fault word (section 3); an index of a 64-bit type is fitted to the 32 bits of a length first, `x[oak_check(oak_fit((ulong)i, 1u, oak_fault), x_len, oak_fault)]`, and one that does not fit is a miss |
| `len(x)` | `x_len` |
| `+ - *` on integers | wrapping in the width of the operator's type: plain for `u32`/`u64`, where Metal computes in the wider of its two operands' types and each operand stands at the type the checker recorded for it (below); narrow and signed types compute in the unsigned carrier and cast back, so no signed overflow is ever evaluated |
| `/ %` on integers | `oak_div_T` / `oak_rem_T`: a zero divisor raises the fault; `MIN / -1` gives `MIN` and remainder `0` (`20-types.md` section 11.1) |
| `<< >>` | `oak_shl_T` / `oak_shr_T`: a count reaching the width raises the fault |
| `& \| ^`, prefix `^`, prefix `-` | the operators, cast to the operand's width; negation is two's complement |
| `+ - * /` on `f32`, comparisons, `&& \|\| !` | the operators |
| `T(x)` widening and float constructors; `T_trunc_S`, same-width `T_bits_S` between integers, `f32_bits_u32`/`u32_bits_f32`, `f32_round_S` from an integer | casts, `as_type<T>` for float bits |
| the float intrinsics `fma sqrt abs copysign floor ceil trunc round round_even min max min_num max_num is_nan is_finite is_infinite is_normal`, where the checker bound the call to the intrinsic (above) | `fma`, `precise::sqrt`, `fabs`, `copysign`, `floor`, `ceil`, `trunc`, `round`, `rint`, `oak_fmin`/`oak_fmax` (NaN-propagating, IEEE 754-2019 `minimum`/`maximum`), `fmin`/`fmax`, `isnan`, `isfinite`, `isinf`, `isnormal` |
| `cond ? a \| b` | `if`/`else` in statement position (an empty else is dropped), `cond ? a : b` in value position with expression arms, converted to the conditional's type where an arm's own type is narrower: `((ulong)(c ? n : m))` under a `u64` with `n, m: u32` (below) |
| `while cond { }`, `break` | the same |
| a call to a helper | a call to the emitted `static inline` function under the emitter's prefix for helpers (section 5), buffers passed as pointer and length, the fault word last; `plus` cannot collide with `metal::plus` (F30) |
| a helper with function-valued parameters, called with named functions (`r.tree(part, zero, add)`) | the helper is emitted once **per binding**, under a distinct private name, with calls through the parameter replaced by calls to the bound function; the argument must name a function of the program (no function pointers reach the GPU) |
| `w: []T = subslice(buf, start, n)`, `v: []T = buf` | a **window**: `uint w_len = n; device const T* w = buf + oak_subslice(start, w_len, buf_len, fault);` — `start + n <= len` is checked in 64-bit, and a miss raises fault 4 and leaves the window empty at the buffer's start (section 3); a start or a count of a 64-bit type is fitted to 32 bits first, `oak_fit((ulong)n, 4u, oak_fault)`, and one that does not fit is a miss; a bare name aliases the buffer whole; a span window needs a span source |
| `a: [N]T = [ ... ]`, `a: [N]T` | a thread-private fixed array, `T a[N] = { ... };` (zeroed when uninitialized), indexed with the check against `N` unless proven |
| `cond ? a \| { stmts; v }` in result position | `if`/`else` whose arms return, the block's statements emitted in place |

**Every expression is written at the type the checker recorded for it.**
An operator of the table reads its operands as Metal types them, and ends
in a conversion to its own type or computes in it. That is the operator
at the checker's type as long as each operand has, in Metal, the type the
checker gave it: a name is declared with it, a literal carries its
suffix, a call returns it. A conditional and a block are the two
expressions for which the emitter writes no type. `c ? a : b` has in
Metal the common type of its arms, and the checker's type for a
conditional is the type its position expects, with each arm checked
against that type (`20-types.md` §3.1): under a `u64`, `(c ? n | m)` with
`n, m: u32` is a `u64` to the checker and a `uint` to Metal. So the
emitter converts a conditional or a block of an integer type to its
recorded type wherever a part's own recorded type is another, and writes
it as it was where every part has that type already; floats and `Bool` do
not widen. Where the checker recorded no type for one, the kernel is
refused (`OAK-K0101`, "has no recorded type"): the emitter takes neither
Metal's type nor the type the position asks for.

Until 2026-12-04 the conditional was written as its arms type it
(`docs/notes/library-language-requests-2026-11.md`, D65). With
`n, m: u32` and `y: [*]u64`, `y[gid] = (c ? n | m) + (c ? n | m)` was
`((c ? n : m) + (c ? n : m))`, a `uint` sum that wraps at 32 bits: for
`n = 4294967290` the device stored 4294967284 where the C realization,
which calls the helper of the recorded type, stores 8589934580, and a
Launch target said `device divergence`. The difference and the product
were wrong the same way, and the complement, `(ulong)(~(c ? n : m))`, was
the complement of 32 bits. Two `u8` or `u16` arms were wrong where what
reads the result does not convert it to an unsigned type: Metal promotes
them to `int`, and `f32_round_u32((c ? n | m) - m)` with 3 and 5 was the
float of the `int` -2, where the host has 4294967294. Of 2,078 generated
kernels that the checker accepts (the operators of this table over each
operand a context can widen, at twelve pairs of types and in every
position a kernel expects a type from), the host had the value the
checker's types give in all, and the device another in 81: `+`, `-` and
`*` and the complement over `u32` arms under a `u64`, the minus over one
of those, and the two narrow rows. With the conversion the device has the
host's value in all 2,078.

Outside the subset, each failing closed by name: `f64`, `f16`/`bf16`,
records inside records, fixed arrays as parameters, ADTs and variant
matches, strings, `subslice` outside a window declaration, `view`/`span`
of a local, `total_order`, the saturating, checked, and trapping
conversion rows, integer-constant matches, block arms in value position
other than a result, calls through function values that are not bound to
a named function, globals and constants, generics (call an
instantiation), methods, recursion.

### 2a. Lanes, threadgroup memory, and barriers

**Status: implemented, 2026-09-14.** The ml pilot's F1, increments (a) and
(b): the two things its string emitters still express that the subset
did not — the thread's place in its group, and the staging tile the exact
matmul keeps in threadgroup memory.

```oak
reverse_blocks: (gid: u32, x: []f32, out: [*]f32): () (kernel) = {
  tile: [4]f32 (threadgroup)                 // one array per group of four lanes
  i: u32 = gid * 4 + lane(4)                 // this lane's element: the tile shape at T = 4
  v: f32 = 0.0
  i < len(x) ? { tile[lane(4)] = x[i]  v = x[i] * 10.0 }
  barrier()                                  // every lane's stores are visible past here
  i < len(out) ? { out[i] = tile[3 - lane(4)] + v }
}
```

- **`lane(G)`** is the thread's index in its group, `0 .. G-1`; `G` is an
  integer literal, a power of two up to 1024, one per kernel (a
  cooperative reduction's group must agree with it). A kernel that calls
  it is a **group kernel**: its position is a threadgroup of `G` threads,
  and every lane runs the body. A span store whose index depends on
  `lane()` — directly or through a local — is **each lane's own slot** and
  is emitted for every lane, subject to the independence rule below.
  A store whose index does not depend on the lane stays with lane 0 only
  when its enclosing control flow and its value are proven uniform across
  the group, or an enclosing condition explicitly selects lane 0. Otherwise
  it is rejected with **`OAK-K0101`**, including in a build that requests
  only C output (F32). In particular, `lane(G) == 1 ? { out[gid] = value }`
  is rejected; `lane(G) == 0 && gid < len(out) ? { out[gid] = value }`
  remains valid even when `value` differs between lanes.
  The uniformity check follows local initializers, reassignments, aggregate
  state, branch conditions, loop back edges, and lane-dependent breaks.
  It is conservative: mutable span and local-array reads do not establish
  uniformity, and assigning a local under a varying guard makes it varying.
  Explicit lane-0 tests include reversed equality, negation, and Boolean
  combinations that imply the selection; a disjunction with an unrelated
  condition does not imply it. A rejected group-wide output can be written
  under an explicit lane-0 guard; outputs that need one slot per lane use
  the checked lane-indexed footprint instead.
- **Independence** (section 6): `gid * G + lane(G)` is the tile shape with
  `T = G` — `lane(G)` is a counter bounded by `G` — so positions stay
  disjoint (`Oak.Kernel.lane_disjoint`); the descriptor records `tile G`.
- **Threadgroup memory**: `name: [N]T (threadgroup)` at the body's top
  level, with no initializer, is one array per group shared by its lanes;
  the lanes zero it before the body runs. It is indexed like a fixed array
  (checked against `N`) and stored by any lane.
- **`barrier()`** is a statement at the body's top level — not inside a
  loop, a conditional, or an expression — and every lane reaches it: the
  lanes' stores before it are visible to every lane after it.
- **The host form.** The C backend and the interpreter run a kernel with
  lanes through one rewrite (`hostform.Rewrite`): the body's top-level
  statements split at each `barrier()` into **phases**; each phase runs
  for lanes `0 .. G-1` in order as a canonical loop over a counter of the
  rewrite's own, with
  `lane(G)` the counter; a threadgroup array is one array per position
  declared before the phases; a local declared in one phase and read in a
  later one is **private to its lane** — it becomes a `[G]T` array indexed
  by the lane, so it needs a type annotation and cannot itself be a fixed
  array. The names the rewrite adds to the body (the counter, the per-lane
  copies, the per-lane temporary of a shuffle) are binders the compiler
  declares, under spellings no kernel can write (`83-modules.md` §7), so a
  local of the kernel is the kernel's whatever it is called: under the
  spellings they had, a kernel with a local `v` across a barrier and an
  array `oak_priv_v` of its own stored `v` into that array and gave another
  value on the host than on the device, and one that declared `oak_lane`
  did not end. `Oak.Kernel.phases_perm` is the theorem that this order computes
  what the device computes: when each phase's lanes are pairwise
  independent — they store their own slots and read what the previous
  phase left — running a phase's lanes in any order gives one memory, and
  the phases compose in sequence.
- **Rules** (`OAK-K0101`): `lane()`, `barrier()`, and threadgroup memory
  belong to a kernel body, never a helper; a kernel with a barrier or a
  threadgroup array declares its group through `lane(G)`; a threadgroup
  array's initializer may not mention `lane()`; a local living across a
  barrier is annotated and scalar. A call of `lane`, `barrier` or
  `simd_shuffle_xor` in a program that declares no kernel is in no kernel
  body either, and is refused the same way for every command, at the
  call: the rule was asked only of a program with a kernel, so `oak vet`
  accepted `lane(64)` without one, no backend had a lowering for the
  call, every build stopped in the C compiler on a function nothing
  declares, and a theorem that reached the call stayed open. The rule is
  of the calls the checker bound to the builtin: a function or a value
  of the program under one of the three names is called by its name
  (`83-modules.md` §3.4). Threadgroup memory in a program without a
  kernel is not asked yet: `tile: [4]f32 (threadgroup)` in an ordinary
  function of such a program is declared as an ordinary local.

- **`simd_shuffle_xor(v, off)`** (increment (c)) is the value of the
  top-level scalar local `v` in lane `lane ^ off`, `off` an integer
  literal, a power of two below 32 and below the group, used in a
  statement at the body's top level (every lane has reached it). Metal
  emits the simdgroup shuffle; since `off < 32` the partner is always in
  the thread's own simdgroup. The host form ends a phase before the
  statement, reads each shuffle's partner slot into a per-lane temp in a
  phase of its own — so a statement that also writes its source
  (`v = v + simd_shuffle_xor(v, 4)`) never reads a partner early — and
  runs the statement in the next phase. Spelled at descending offsets,
  `v = v + simd_shuffle_xor(v, off)` for `off = G/2 … 1` is the lane-rule
  butterfly: `Oak.Reduce.shuffle_butterfly_lane0` proves lane 0 ends with
  `bfly`, the value `reduce.lanes` and `group_lanes` compute, so a
  hand-spelled reduction and the library's agree bit for bit. `simd_sum`
  is deliberately not an intrinsic: the hardware's order is unspecified,
  and this spelling is the specified one.

### 2b. Fusion

**Status: implemented, 2026-09-14.** The ml pilot's F1, increment (d): the
fused epilogues its emitters build by string are one kernel calling
another.

```oak
scale: (gid: u32, x: []f32, y: [*]f32): () (kernel) = { gid < len(x) && gid < len(y) ? { y[gid] = x[gid] * 2.0 } }
shift: (gid: u32, y: [*]f32, out: [*]f32): () (kernel) = { gid < len(y) && gid < len(out) ? { out[gid] = y[gid] + 1.0 } }
scale_shift: (gid: u32, x: []f32, y: [*]f32, out: [*]f32): () (kernel) = {
  scale(gid, x, y)          // both stages at this position: one launch
  shift(gid, y, out)
}
```

- An **ordinary kernel** (no `lane()`, no threadgroup memory, no
  cooperative reduction) may call another ordinary kernel with **its own
  grid position as the first argument** and its buffers passed through.
  The Metal emitter inlines the callee as a helper — `static inline void
  oak_helper__scale(uint gid, device const float* x, uint x_len, …, device
  atomic_uint* oak_fault)`, beside the kernel entry `scale` — and
  the fused kernel is one launch; the callee stays a
  kernel of its own, launchable alone. On the host and in the interpreter
  a kernel is a function, so the fused body is the two calls.
- **Independence**: the callee's span accesses are judged as the caller's
  (section 6) — recursively, its own element or tile shape at this
  position — and the fused kernel has **one shape**: two stages that touch
  spans in different tile shapes are refused, as is a group kernel on
  either side, a position argument other than the caller's, and a kernel
  fused into itself. `Oak.Kernel.fuse` is the fused thread (both stages
  in order, reading and writing what either does — a thread in the
  model's sense), `independent_fuse` proves fused positions stay
  independent when each stage of one is independent of each stage of the
  other, and `run_fuse` that the fused launch computes what the two
  launches compute.
- What fusion does **not** do: eliminate the intermediate buffer. `y`
  above is still stored and reloaded; an epilogue that should stay in
  registers is spelled as a helper applied to the value (`out[gid] =
  relu(dot(...))`), which the subset always allowed. The pass fuses
  launches, and the register-level fusion is the author's spelling.

This completes the four increments of the pilot's F1; the string emitters
have nothing left to express that a kernel body cannot.

## 3. Traps and the fault word

Oak traps on an index past the end, a zero divisor, and a shift count
reaching the width. A GPU thread cannot trap. Every emitted kernel takes one
more buffer, the **fault word** (`device atomic_uint* oak_fault`, the last
buffer index in the descriptor): a trapping condition stores a nonzero code
into it (1 index, 2 divisor, 3 shift, 4 window past the end, 5 assertion) and yields zero to the expression, and
the thread continues with unspecified results. **The host checks the fault
word after the command buffer completes; a nonzero value is the trap.** The
outputs of a faulted launch are unspecified, exactly as the state after an
Oak trap is unreachable; a host that reads them anyway has left the
language. The C realization traps at the same conditions, on the thread
that meets them.

**What a failed check leaves.** A check that fails raises the fault word
and yields zero, and the thread goes on: a failed index reads or stores
element 0 of its buffer, a window that does not fit is empty (below), a
value that does not fit 32 bits is 0. An access the checker discharged
stands under a bound it derived from a length, and every length on the
device is the buffer's own, or a window's, which is no greater. So no
access of a faulted thread is past the end of a buffer that has an
element. A buffer of no elements has no element 0, and the access is
made all the same, into the buffer the host bound: the host binds, for
every view and span, an empty one too, a buffer that holds at least one
element (section 5).
The device's runner binds sixteen bytes for an empty buffer and hands a
span back at the length it was given (section 9); until 2026-12-04 it
handed all sixteen back, and a Launch target with an empty span failed
with a divergence of the runner's own, `span z has 16 bytes on the
device, 0 on the host`, for a kernel that is right
(`docs/notes/library-language-requests-2026-11.md`, D68). The C
realization makes no such access: it traps at the index.

**A window that does not fit is empty from then on.** Its check raises
fault 4, and the window it yields begins at the buffer's start and has no
element: `len(w)` is 0, an index into it fails its own check, as an index
past any buffer does, and a guard against its length holds for no index.
The check is handed the window's count by reference and leaves it zero.
Until 2026-12-04 the window kept the count the check had refused
(`docs/notes/library-language-requests-2026-11.md`, D68). After
`w: []u32 = subslice(x, 0, 100)` over eight elements `len(w)` was 100 on
the device, and `w[i]` passed its check for every `i` below 100. Under a
guard `i < len(w)`, which discharges the access (below), `w[i]` was the
raw load of `x[i]`: for an `i` of 8 and more the device read past the end
of the buffer, with no second fault and no check. The fault word was
raised in both, and the launch is a trap in both; what changed is what
the thread reads after it. A kernel does not window a span (`OAK-K0104`,
section 6: the window would hide the span's indices), so nothing was
stored through such a window.

A buffer access the checker has **discharged** (`50-borrowing.md` §8,
`typechecker/extents.go`, laws in `Oak.Extents`) is emitted as the raw
load or store; every other access goes through the check. The forms a
kernel meets: a guard `gid < len(y) ? { y[gid] = ... }` proves the store
for the arm; `len(x) == len(y)` in the same guard transfers the bound to
`x[gid]`; the canonical strict loop `n: u32 = len(x)` … `while i < n {
x[i] }` proves every access in the body (the binding of `len(x)` is an
upper bound for indices into `x`, `bound_through_upper`). The emitted form
keeps the cost visible — a compare per access the author has not
discharged — which is the fight for performance this design asks the
author to win with a proof rather than a flag.

**What the check compares.** A buffer's length is a `uint` on the device,
and the checked index (`oak_check`) and the window (`oak_subslice`) take
`uint`s. An index, a start or a count whose type is 64 bits wide is not
handed to them as it stands, since Metal converts a `ulong` argument to a
`uint` parameter by dropping its high half. It goes through
`oak_fit(value, code, fault)` first, which raises the fault of its place
(1 for an index, 4 for a window) for a value that 32 bits do not hold and
yields zero, as the check itself does on a miss. Such a value is past the
end of every buffer, so the device faults where the C realization, which
compares in 64 bits, traps; a negative `i64` is such a value on both. A
file carries `oak_fit` only where one of its kernels needs it, every
other index, start and count is written as it was, and an index the
checker discharged is the raw access at any width. The width is the
checker's for the expression. An integer literal that nothing types has no
record and is an `int` (`25-type-inference.md` §3a), which 32 bits hold;
any other index, start or count without a recorded type is refused
(`OAK-K0101`, "has no recorded type"), as a conditional without one is
(§2).

Until 2026-12-04 a 64-bit index, start or count was converted by the call
(`docs/notes/library-language-requests-2026-11.md`, D65). With
`x = [10, 20, 30, 40]`, `x[i]` for `i: u64 = 4294967297` read `x[1]` on
the device with the fault word at zero; an `i64` of -4294967295 did the
same, and so did an index into a fixed array of the body, read or stored
through; and `subslice(x, s, n)` made a window of one element for
`n = 4294967297` and a window at 0 for `s = 4294967296`. The host traps on
each. A Launch target did not say so: it replays on the device the
launches the host finished (`110-testing.md`, "Launch targets"), and the
host does not finish these. `compiler/kernel_operator_width_test.go`
launches them through the runner and reads the fault word.

## 4. Floating point

Oak floating point is one rounding per operation, no contraction, no
reassociation (`20-types.md` section 11.3). Metal compiles with fast math
by default, which breaks all three. The emitted file pins
`#pragma METAL fp math_mode(safe)` and `#pragma METAL fp contract(off)`,
and its header tells the host to compile with
`MTLCompileOptions.mathMode = MTLMathModeSafe` (`fastMathEnabled = NO` on
older SDKs). A host that compiles the file with fast math has changed the
kernel's meaning; the descriptor states the requirement, the compiler cannot
enforce it. `sqrt` is emitted as `precise::sqrt` so it is correctly rounded;
`fma` is one rounding as in Oak.

## 5. Launch descriptors

The emitted file begins with one line per kernel, machine-readable:

```text
// oak-kernel relu: gid grid; x view f32 buffer 0,1; y span f32 buffer 2,3; fault buffer 4
// oak-kernel axpy: gid grid; a scalar f32 buffer 0; x view f32 buffer 1,2; y span f32 buffer 3,4; tile scalar u32 buffer 5; fault buffer 6
```

Fields are `;`-separated: the kernel name, then each parameter as
`name kind element buffer indices` (kind `grid` or `group` for the
position, `view`, `span`, or `scalar`; a view or span occupies two indices,
data then length; a scalar one; a record parameter is its fields as
`name.field`), then the fault buffer, the independence shape, and for a
group kernel `threadgroup G`: the host dispatches `positions * G` threads
in threadgroups of `G`, and each position is one threadgroup. The
descriptor names the kernel, its parameters and a record's fields as the
program does. The same information is `compiler.
Compilation.EmitMetal()`'s `Result.Kernels` for tools in Go. The host binds
each view or span as a buffer of `element` values plus a `uint` length —
`c.span_of`/`c.mut_span_of` (`92-ffi.md` section 2.5) are the Oak side of
that boundary — scalars as single-value buffers, and a zeroed `uint` for
the fault word; dispatches `grid` threads; checks the fault word. A view
or a span of no elements is bound as a buffer that holds at least one
element and a length of zero: a trapping access is made at element 0
(section 3).

**The host asks for a kernel by its name.** A kernel's function carries
`[[host_name("relu")]]` (Metal Shading Language Specification, §5.1.10),
and that string is the name the compiled library knows the function by
(`newFunctionWithName:`): the kernel's own. A kernel named `float`,
`main` or `class` is asked for by that name. The attribute takes no
string that is not an identifier of the device's language, and an
identifier of Oak may hold a character it refuses (a zero width joiner),
so a name outside ASCII is given as the C backend spells it, `_U` and six
hexadecimal digits for each such character (`90-backend.md`, "C
identifier mangling"), and the descriptor's line ends with `entry F`, the
name to ask for: `größe` is asked for as `gr_U0000f6_U0000dfe`. A line
without `entry` is asked for by the kernel's name, and `Kernel.Entry()`
answers for both. A kernel of an imported package has the name its
package gives it (`83-modules.md` §7), which no kernel of another package
has, so the kernels of one file have distinct host names; a helper, and a
kernel as it is fused into another (section 2b), is a `static inline`
function and has no host name.

Until 2026-12-04 the function itself had the kernel's name, and
`entry F` was also written for a kernel named like a word of a list the
emitter kept, whose function took an underscore (`class_`). A reader that
follows `entry` where a line has it reads both forms.

**Names in the emitted text.** No name of the program is written as the
program spells it. Each stands under a prefix of the emitter's own, in a
family of its own (`codegen/metal/names.go`):

| A name of the program | In the Metal |
| --- | --- |
| a local, a parameter, a record's field as the member of its struct | `oak_id_` and the name as the C backend spells it: `oak_id_x` |
| the length of a buffer | the buffer's spelling and `__len`: `oak_id_x__len` |
| a scalar that crosses in another type than it has in the kernel (below) | the scalar's spelling and `__in`: `oak_id_on__in` |
| the field `data` of a record parameter `t` | the two spellings with `__` between them: `oak_id_t__oak_id_data`, and its length `oak_id_t__oak_id_data__len` |
| a record | `oak_ty__` and the escaped name: `oak_ty__tensor_u_uTensor2` |
| a kernel's function | `oak_kernel__` and the escaped name: `oak_kernel__relu` |
| a helper | `oak_helper__` and the escaped name: `oak_helper__clamp_urelu`; an instance for the functions bound to its function parameters adds `__`, the parameter, `__` and the function, each escaped |

The C spelling and the escape (`83-modules.md` §7) are injective. An
identifier of Oak holds no `__` (`OAK-M0108`), the escape writes none,
and the C spelling writes two underscores together only before the `U`
of a character it escapes (`a_é` is `a__U0000e9`), which none of `len`,
`in` and `oak_id_` begins with. So two names of one kernel are two names
in its Metal, whatever they are.
And no name of the program can be a word of the device's language, a
keyword, a type or a function of its library, a macro of its headers, in
the language a system has or in a later one. The runtime of an emitted
file is the emitter's own text, the same in every file, and what the
emitter writes of the device's language after it is a closed list of
words. It refuses a file in which, after the runtime, an identifier
stands that is neither under its prefix nor on that list, so a name
that reached the text bare would stop the build and not the device
(`BareNames`).

Until 2026-12-04 a name was written as the program spelled it, with an
underscore after a word of a list of some hundred and after a name
ending in `_len` (`docs/notes/library-language-requests-2026-11.md`,
D68). Two names met: with locals `class` and `class_` in nested blocks
of one kernel both were `class_`, the inner declaration hid the outer
one, and for an element of 100 and an inner 7 the device stored 14 where
the C realization stores 107; `n_len` and `n_len_` the same. And the
list was not the device's: a local named `signed` or `INT_MAX`, a field
named `class`, a kernel named `uint2` and a record named `sampler` passed
`oak vet` and were rejected by the device. Of the 4,843 identifier-shaped
words of the Metal Shading Language Specification (Version 4.1) and of
the keywords of C++17, which it takes by reference, a device's compiler
knows or rejects 610 that a program can spell, as a name in some place,
and 147 more that the specification does not hold: the constants of C's
limits and float headers, a library of type traits, the vector types of
its framework. `codegen/metal/testdata/msl_words.tsv` keeps the 757 with
the device's answers, for the two tests that no word of them begins as
the emitter's spellings do and that each is a name in every place.

**The language version.** The emitted text needs Metal language version
2.2 or later, and its header says so: the 64-bit integers `long` and
`ulong` and the host name of a function are of that version
(Specification §2.1, §5.1.10). The runner of section 9, `--metal-check`
and the Launch targets compile with the framework's default options,
which is the newest language the system has, and nothing in the tree
sets an older one. The runner says at its probe which language its
framework compiles. A system whose framework reports a language older
than 2.2 is refused with that message before anything is compiled, and
so is a runner that says no language at all (`gpu.Available`): the
runner's directory is named by the runner's source, so a program there
that says none is not the runner of this compiler, and nothing says what
it compiles. A host that compiles the file itself at an older version is
stopped by the device's compiler, which names the attribute.

**What crosses.** The host hands the device its own memory: a view or a
span as a buffer of its elements, a scalar as a buffer of one value, a
record as its fields, each a buffer of its own, so no padding of a record
crosses in either direction. An element has on the device the layout the
host's realization gives it, which is the layout model's (`40-records.md`
§6): the emitter, the runner and the launch harness ask one table for an
element's size (`codegen/metal`, `ElementSize`), and a C compiler that
sizes an element otherwise stops the build where a program asks for a
size and where a launch is recorded (`codegen/layout_agreement.go`,
`codegen/launch.go`). Each scalar of the subset but `Bool` has in Metal a
type of the model's size and crosses in it. A `Bool` whose size on the
host is not that of Metal's `bool` crosses in the unsigned integer of the
host's size and is read against zero: a scalar by the first line of the
body, an element at each read, with a conversion to the carrier at each
store. Inside the kernel it is a `bool`. What a `Bool` is in memory is
the layout model's to say, and the boundary follows the model.

Until 2026-12-04 a `Bool` crossed as Metal's `bool`, where the host has
the C backend's enumeration (D68). A view of `[true, true, false, true]`
was `[true, false, false, false]` on the device and longer than the
host's, a store into a span of `Bool` wrote a part of an element, and a
Launch target with a `Bool` scalar or a record with a `Bool` field could
not be launched: the harness recorded the host's value and the runner
sized a `Bool` as Metal's.

## 6. Order independence (Lean)

A launch runs the body once per grid position; the C realization runs the
positions in order and a GPU in any order. They agree when the threads are
**independent**: each position's writes are disjoint from every other
position's reads and writes — the condition `55-parallelism.md` section 2
requires of a parallel iteration space. `Oak.Kernel`
(`spec/lean/Oak/Kernel.lean`) models a thread as a framed step on memory
(it changes only its write footprint and depends only on its read
footprint) and proves `commute` (independent threads commute) and
`run_perm`: running independent threads in any order gives the same
memory, so the sequential C loop and the GPU launch compute one result.

**The checker discharges independence** for the two shapes a kernel
author writes, and rejects every other span access (`OAK-K0104`, naming the
access), as section 2 of the parallelism chapter requires of unknown
independence:

- **one element per thread**: every span access is at the grid position,
  `y[gid]`;
- **a tile per thread**: every span access is at `gid * T + k` — spelled
  directly, through a local `base: u32 = gid * T`, or through a local
  `i: u32 = base + k` — where `k` is the counter of an enclosing
  `while k < T` whose body changes `k` only as its last statement,
  `lane(T)` in a group kernel of `T` lanes (section 2a), or the strided
  offset `s * G + lane(G)` under `while s < T / G`, whose body changes
  `s` only as its last statement. Here `G` is the kernel's literal group
  size and `T` is a scalar parameter or a literal; none of `gid`, `base`,
  `i`, or `T` is reassigned.

The strided form accepts either operand order, parentheses, and immutable
locals holding the lane or bounded offset. For example:

```oak
store_row: (gid: u32, out: [*]u32, cols: u32): () (kernel) = {
  s: u32 = 0
  while s < cols / 32 {
    out[gid * cols + s * 32 + lane(32)] = lane(32)
    s = s + 1
  }
}
```

Every lane writes its own strided slots. The quotient loop covers only
complete groups: if `cols` is not a multiple of 32, the row's final
`cols % 32` elements are untouched. An arbitrary guard on the offset does
not yet discharge independence. The rule proves disjointness, not that
the output buffer is long enough; ordinary bounds checks still apply.

Views are read-only and impose nothing; a span — or a record holding one
— handed to a helper, windowed, or rebuilt in a literal takes its accesses
out of the kernel's sight and is rejected (index the span, or the span
field, in the kernel body). A span field `out.data` is judged as the span
`out.data`. `Oak.Kernel.element_disjoint` and `tile_disjoint` prove
the two footprints pairwise disjoint for distinct positions, which is
`Independent` for the spans, so `run_perm` applies. The tile fact is over
the natural numbers: the descriptor records the shape (`independence:
tile T`) and the host's obligation is that `grid * T` fits the `u32`
index, which any buffer the tiles cover already guarantees.
`lane_strided_offset_lt` proves the strided offset below `T`,
`lane_strided_disjoint` applies the tile proof to distinct positions, and
`lane_strided_lanes_disjoint` proves different lanes own different slots.

## 7. What this increment does not do

- Execute on a GPU from `oak run` or `oak test`: the host side of a
  *program's* launch (device, pipeline state, command buffer) is the
  runtime's, reached through `c.extern` and `framework Metal` in `oak.mod`.
  The *tools* do run kernels on the device (§9): the emitted text is
  checked against its stated form, the C realization is executed, and the
  same kernels run on this machine's GPU in the tests and compile on it
  under `--metal-check` — through the framework's run-time compiler, so
  the Xcode toolchain is not needed.
- SIMD-group operations and atomics beyond the fault word. Threadgroup
  memory, lanes, and barriers are in (section 2a). Reductions are
  in, two ways. **Within a thread**: `reduce.tree` over a window of the
  input, its combine bound to a named function, runs per thread with the
  binary-counter grouping the host computes. **Across a threadgroup**:
  `r.group_tree(G, x, lo, m, zero, add)` in a kernel body makes the kernel
  a **group kernel** — its position is a threadgroup of `G` threads
  (`[[threadgroup_position_in_grid]]`; `G` a literal power of two up to
  1024, one per kernel, `threadgroup G` in the descriptor). The threads
  load the `m` elements at `lo` into threadgroup scratch (`m <= G` and
  the window fitting are checked, faults 5 and 4) and combine
  **pairwise-adjacent with doubling stride**, partner present, behind
  barriers; every thread reads the result, and one thread performs the
  kernel's span stores. On the host `group_tree` is `tree` over the
  window; `Oak.Reduce.coop_eq_tree` proves the cooperative scheme
  computes the same binary-counter tree for every `m`, so `partials[gid]`
  is the same bits on the GPU and the CPU, and a launch's total —
  `reduce.tree` over the partials on the host — is "tree of group trees",
  a language fact. Every Oak value in a group kernel depends only on the
  position and the parameters, so the barriers are reached uniformly by
  construction. **The lane rule** is the other cooperative form:
  `r.group_lanes(G, x, lo, m, zero, add, run)` makes the group's `G`
  threads the lanes — thread `l` folds the window's elements `i` with
  `(i / run) % G == l` in index order from `zero` (`m` may exceed `G`) —
  and then runs the xor butterfly over threadgroup scratch, every thread
  reading its partner `lid ^ off` before any writes, so each round sees
  the values before it; every thread reads lane 0's value. On the host
  `group_lanes` is `reduce.lanes` over the window (`55-parallelism.md` §4,
  "The lane rule as an order"), the order a GPU library's canonical sum
  is written in, and `Oak.Reduce.lanes` is the model for both. A zero
  `run` raises fault 6 and folds nothing.
- Fixed arrays as kernel parameters (a fixed array is thread-private; a
  buffer is a view or span).

## 8. Tensors over views (`import("tensor")`)

**Status: implemented (library), 2026-09-12.** The ml pilot's request F6:
tensors as typed records over shapes and views. The library is
`stdlib/tensor.oak`; what it needed from the language already existed —
region records over views and spans (`50-borrowing.md` §8b, §8c), generic
region parameters, `assert` — so no compiler change was made for it, and
the record is host-side structure over the buffers a kernel takes.

```oak
t := import("tensor")

a: t.Tensor2 = t.tensor_of(view(&xs), 2, 3)        // shape over a view, row-major
at: t.Tensor2 = t.tensor_transpose(a)               // strides swapped, same storage
{
  o: t.MutTensor2 = t.tensor_mut_of(span(&ys), 2, 2) // results into a caller-owned span
  t.tensor_matmul(a, at, o)
}
```

- `Tensor2[R]` is `{ data: View[f32, R], rows, cols, row_stride, col_stride,
  offset }`; `MutTensor2[R]` the same over `Span[f32, R]`. Element `(i, j)`
  is `data[offset + i * row_stride + j * col_stride]` after the shape check
  (`tensor_index` traps on an out-of-shape pair; the view's bounds check
  guards the storage). `tensor_transpose` swaps the strides and
  `tensor_row` moves the offset: new records, no copies.
- **Nothing allocates.** `tensor_matmul`, `tensor_relu`, `tensor_add`,
  `tensor_scale`, and `tensor_fill` write into a `MutTensor2` the caller
  built over storage it owns — a fixed array, a `Buffer` in host custody
  (§2.8.5 of `92-ffi.md`), an arena reservation. The borrow rules apply
  unchanged: while the mutable tensor is live its owner is suspended, so
  the result is read after the tensor's block ends.
- **Reductions name their grouping**: `tensor_sum` and the inner product
  of `tensor_matmul` are the sequential left fold in row-major order, the
  grouping every backend computes; a tree-grouped variant is `reduce.tree`
  (`55-parallelism.md` §4) over the same elements.
- **A field across positions is a tensor.** The `[q | k | v]` cache row is
  a record; `k` across positions is `tensor_strided(view_as[f32](rows),
  positions, D, 3 * D, 1, D)` — the scalar view of the record view
  (`50-borrowing.md` §8d) under an explicit layout, no copy and no stride
  arithmetic in an emitter (ml F6).
- **Kernels take tensors.** `relu[R, S]: (gid: u32, x: Tensor2[R],
  out: MutTensor2[S]): () (kernel)` takes the records themselves (§1): the Metal
  entry flattens each into its buffers and rebuilds the struct, `tensor_at(x, i,
  j)` runs as a helper taking the record by value, and `out.data[gid]` is
  the store the independence rule judges. A helper that writes through a
  record's span (`tensor_set(out, …)`) is rejected inside a kernel because
  its indices leave the kernel's sight. **The idiom for a tensor-shaped
  output** is one element per position, stored flat under a contiguity
  guard:

  ```oak
  matmul[A, B, C]: (gid: u32, a: Tensor2[A], b: Tensor2[B], out: MutTensor2[C]): () (kernel) = {
    contiguous: Bool = out.row_stride == out.cols && out.col_stride == 1 && out.offset == 0
    contiguous && gid < out.rows * out.cols && gid < len(out.data) && a.cols == b.rows ? {
      i: u32 = gid / out.cols
      j: u32 = gid % out.cols
      acc: f32 = 0.0
      k: u32 = 0
      n: u32 = a.cols
      while k < n {
        acc = acc + tensor_at(a, i, k) * tensor_at(b, k, j)
        k = k + 1
      }
      out.data[gid] = acc
    }
  }
  ```

  `Oak.Stdlib.Tensor.flat_index` proves, over the extraction, that in a
  contiguous tensor `tensor_index` places `(gid / cols, gid % cols)` at
  `gid` for every `gid` below `rows * cols`, so the flat store writes the
  element `tensor_set` would; the guard makes the kernel's store the
  element shape and its loads go through the shape-checked helper. The
  inner product is the sequential left fold of `tensor_matmul`, so the
  kernel and the library compute the same bits.

`Oak.Stdlib.TensorLaws` (`spec/lean/Oak/Stdlib/TensorLaws.lean`) proves
over the extraction (`TensorExtracted.lean`, regenerated from the Oak
source) that reading the transpose at `(i, j)` is reading the original at
`(j, i)`, shape check included (`at_transpose`), that transposing twice is
the identity (`transpose_transpose`), that a row reads as the original
(`at_row`), that the flat store of the kernel idiom writes the element
`tensor_set` would (`flat_index`), and that **`tensor_sum` is the
row-major left fold from zero** (`tensor_sum_spec`: the extracted loops
compute `tensorFold`, given fuel for the rows and the columns — with
floating-point addition the order is the whole content of the statement,
and it is the order every backend computes), and that a store through a
record's span field reads back (`set_get`): the extractor threads a
span-holding record parameter like a span, so `tensor_set` and
`tensor_matmul` return the written record and their effect is visible to
Lean — and that **`tensor_matmul` is the inner product**
(`tensor_matmul_spec`): over a contiguous output of the right shape, the
extracted function returns a record whose entry `(i, j)`, at storage
index `i * cols + j`, is `inner a b i j` — `a.cols` terms `a[i, k] *
b[k, j]` added left to right from zero — for every `(i, j)` in shape. The
proof equates the extracted loops with a store model (`writeRows`)
structurally, then shows the model keeps every entry it wrote, because a
row writes indices below the next row's (`writeRow_inside`,
`writeRows_outside`); the fuel is the three loop bounds.

### 8a. Layout in the type

**Status: implemented (library), 2026-09-13.** The ml pilot's F6 / 5.20:
the last reference row it loses is a matvec over a weight stored `[K, N]`,
and every weight it would choose is stored `[N, K]`, so the layout it
cannot make fast should not type. `RowMajor2[R]` and `ColMajor2[R]` are
matrices whose strides are their **type's**: element `(i, j)` of a
`RowMajor2` is at `i * cols + j` — `j` contiguous — and of a `ColMajor2`
at `i + j * rows` — `i` contiguous. Neither carries stride fields.

```oak
m: t.RowMajor2 = t.row_major_of(view(&w), n, k)    // [n, k], k contiguous
mt: t.ColMajor2 = t.row_major_transpose(m)         // [k, n], the same storage, retyped
t.matvec_rows(m, view(&x), span(&out))             // takes RowMajor2 only
s: t.Tensor2 = t.row_major_tensor(m)               // the strided form, for the general accessors
```

- `row_major_of`/`col_major_of` view the first `rows * cols` elements
  (the shape must fit); `row_major_at`/`col_major_at` read an element
  after the shape check (`row_major_index`, `col_major_index`).
- **Transposition is a change of type.** `row_major_transpose` returns
  the `ColMajor2` over the same storage and `col_major_transpose` the
  `RowMajor2`; no element moves.
- **A function states its layout in its signature.** `matvec_rows(w:
  RowMajor2, x, out)` computes `out[i] = Σₖ w[i, k] · x[k]` reading each
  row from consecutive storage — the k-contiguous form a bandwidth-bound
  matvec wants — and a `ColMajor2` argument is a type error at the call,
  not a slow path at run time. A library's `linear` is written the same
  way, and the lane rule it uses is stated over the type.
- `row_major_tensor`/`col_major_tensor` give the strided `Tensor2` (row
  stride `cols`, column stride 1, offset 0; and row stride 1, column
  stride `rows`), so the general accessors and kernels over `Tensor2`
  see either.
- **Kernels take them** as records like `Tensor2` (§1): `matvec[R]:
  (gid: u32, w: t.RowMajor2[R], x: []f32, out: [*]f32): () (kernel)` flattens
  `w` into its buffer and two scalars.
- **Lean** (`Oak.Stdlib.Tensor`, over the extraction):
  `row_major_contiguous` and `col_major_contiguous` — the index of the
  next element along the contiguous axis is the index plus one;
  `transpose_retypes` — reading the transpose at `(j, i)` is reading the
  original at `(i, j)`; `row_major_tensor_at`/`col_major_tensor_at` — the
  strided form reads the same element; `row_major_transpose_transpose`.

### 8b. Shape in the type (`import("shape")`)

**Status: implemented (library), 2026-09-14.** The increment §8a named
next: `Mat[R, N, K]` is a row-major `N × K` matrix over a view whose
dimensions are **const parameters** (`20-types.md` §11.0), so shape
agreement is a type equation.

```oak
s := import("shape")

m: s.Mat[2, 3] = s.mat_of[2, 3](view(&w))     // 2 x 3; N * K must fit the view
n: s.Mat[3, 2] = s.mat_of[3, 2](view(&v))
s.mat_matvec(m, x, span(&out))               // x: [3]f32 — K = 3 from both, or a type error
s.mat_matmul(m, n, span(&prod))              // 2 x 3 by 3 x 2: the shared K is the equation
```

- `mat_matvec(w: Mat[R, N, K], x: [K]f32, out)` and `mat_matmul(a: Mat[A,
  N, K], b: Mat[B, K, M], out)` share their dimensions in the signature:
  a vector of the wrong length or a matrix of the wrong inner dimension
  is refused at the call ("const parameter K cannot be bound to two
  lengths"), not asserted at run time. `mat_at` checks against the
  constants; `mat_rows`/`mat_cols` are them; `mat_row_major` and
  `mat_tensor` give §8a's layout-typed and the strided forms over the
  same storage.
- **What the language needed**: const parameters are now recovered from a
  region record's instantiation — `Mat[R, N, K]` against `Mat_2_3`, the
  region erased before the instantiation was named — so the calls above
  infer `N` and `K`; and a float literal in a generic body (`acc: f32 =
  0.0`) no longer fails instantiation. Both were checker gaps this
  library exposed.
- **Lean** (`Oak.Shape`): `index_lt` (every `(i, j)` lies below `N * K`),
  `index_injective`, `row_contiguous`. The shape equation itself is a
  typing fact, checked by the compiler, with nothing left to prove.
- The package is separate from `tensor` so the tensor package stays
  template-free for its extraction; `Mat` instantiations are the
  monomorphized records the extraction already handles per instantiation.

## 9. Execution on the device (implemented)

The Metal framework ships with macOS and compiles shader source at run
time, so the emitted kernels run on this machine's GPU **without the Xcode
toolchain**. `codegen/metal/gpu` builds a small Objective-C runner once
(with the system C compiler and the Metal and Foundation frameworks, cached
under the user cache directory), and the runner compiles the emitted source
on the device, binds buffers by the launch descriptor (§5), dispatches, and
writes the spans and the fault word back:

- `gpu.Available()` says why kernels cannot run here (not macOS, no C
  compiler, the runner does not build, no device, a runner that does not
  say which language its framework compiles, a Metal framework whose
  language is older than the emitted text needs, section 5), or `""`;
  tests skip on a reason, tools report it. The runner's own test does
  not skip on a runner that says no language: it fails, because the
  runner of the tree says one at every probe.
- `gpu.Check(ctx, source)` compiles the source on the device and returns
  the driver's errors. `oak build --metal out.metal --metal-check` runs it
  after writing the file: exit 0 and the device's name on success, exit 1
  with the driver's message when the device rejects the source, exit 2
  when there is no device.
- `gpu.Run(ctx, source, kernel, grid, args)` launches one kernel over
  `grid` positions — `grid * threadgroup` threads in threadgroups of
  `threadgroup` for a group kernel (§7) — with one argument per view, span,
  and scalar parameter by name (a record parameter's fields as
  `name.field`, as the descriptor spells them), and returns every span's
  bytes, at the length the span was handed, and the fault word. A nonzero
  fault word is the trap (§3); the spans of a faulted launch are not a
  result.

`compiler/e2e_kernels_gpu_test.go` runs the chapter's kernels on the
device and checks them against what the C realization computed in the
host tests: elementwise `relu`, tiled `axpy`, the per-thread `reduce.tree`
over a window, the threadgroup `reduce.group_tree`, and the
record-parameter `matmul_t` — the same bits — and an out-of-range read
raises fault 1. Under `oak test`, a **`Launch` target** does the same for
a program's own kernels (`110-testing.md`, "Launch targets"):
`test_launch(kernel, grid, args...)` runs the kernel on the host and
records the launch, and the runner replays every record on the device and
compares the spans and the fault word, reporting the first differing
element.
