# Foreign Interfaces: the `c` Library and Abstract Assembly

Oak's verified core ends where the machine begins. This chapter specifies the
two doors through that boundary — the C interface and the assembly interface —
and the rule that governs both: **crossing the boundary looks like an ordinary
typed function call, and every assumption the call imports is written down.**

## 1. Design position

- Foreign code is reached through **clean function abstractions**, never
  through inline foreign syntax embedded in Oak bodies. There is no inline C
  and no inline assembly in expression position.
- The C ABI surface lives in one special library named `c`. Its members
  (`c.Int32`, `c.String`, `c.Ptr`, …) are the only types an extern signature
  may mention, so a foreign signature is honest about being foreign.
- Assembly is exposed the way Go exposes it: an **abstract machine interface**
  with per-architecture instruction functions (`arm64.*` today), lowered by
  each backend to the real instruction where the target has it and to a
  proven-equivalent portable sequence where it does not. Programs written
  against the interface are total and portable; the instruction is a
  performance guarantee, not a semantics change.

## 2. The `c` library

`c` is a compiler-known library, not a user package. It cannot be reassigned
or extended from Oak source. In **type position** the name always resolves to
the library (`x: c.Int32` is never a local). In **expression position** an
ordinary local binding named `c` shadows the library — `c` stays a usable
variable name — and the library interpretation applies only where no such
binding is in scope. The same rules govern the architecture libraries
(`arm64`).

Which of the two a call is, is decided once, by the type checker, which
has the scope: `arm64.rev32(x)` under a local `arm64` is a method of the
local's type or a function `rev32` with the local as its first argument
(`10-syntax.md` §13), and its spelling is that of the library's member.
The checker records a call it types as a member of a compiler-known
library on the call (`ast.CallLibrary`): a call of `c`, of `arm64` or of
`simd` (`93-simd.md`), the forms it reads only as the argument of a
foreign call (§2.5), the definition of an extern binding (§2.3), the
initializer of a target constant (§2.11), and the forms that carry a
bracket (§2.7, §2.8, §2.12). A call through a binding carries no such
record. A rewrite that copies a call copies the record, and one that
writes a call of a library after the checker has run sets it where it
writes the call. A stage after the checker asks the record and not the
spelling of the receiver: the effect analysis, the C backend, the borrow
checker, the discipline analysis, the lowering and the interpreter do,
and the native lane and its verifier ask the record and never the
spelling (`94-assembler.md` §9, "A library call is the checker's fact").
The interpreter, which `oak prove` and a session evaluate with, asked the
scope the call runs in until it read the record
(`docs/notes/library-language-requests-2026-11.md`, D76). That scope
holds what a body declares below a function of the body, which the scope
the call is written in does not (`10-syntax.md` §3):

```oak
f: (x: u32): u32 {
  g: (y: u32): u32 = arm64.rev32(y)
  arm64: Kind = .Near
  g(x)
}
```

In `g` the name is the library's, and every build reverses the bytes of
`x`. The interpreter found the local in the frame `g` closes over and
called the method `rev32` of `Kind`: `oak prove` decided a theorem about
`f` that the built program contradicts, in both modes, and a session
printed the method's value. The same for a function literal bound above
the local, for a function of an inner body, for a function of the body
that a function of the package is handed and calls, and for `simd` and
`c`. With a record for the local, whose member is a function that takes
it first, the evaluation stopped and the theorem stayed open. The other
way round, a call the checker bound to a method of a binding of the
package ran as the library's while the binding's initializer had not
run: a program no lane builds (`60-effects-allocation.md` §10a), of which
the provers decided a theorem by the library's value. The interpreter
reads the spelling, with the scope the call runs in, only for a call that
carries no record: one of a program no checker typed. The decision
procedures of `oak prove` that read the tree themselves still read the
spelling (D46). The
declaration of a generic function declared in a body stays in the body
beside its instances and is never typed, so its calls carry no record.
No stage after the checker reads it, for what it calls or for anything
else: a template performs nothing, and every stage reads its instances,
which the checker types (`20-types.md` §11.2, `60-effects-allocation.md`
§2).

A declaration that takes a library's name takes it for every member. So
`arm64.rev32(x)` under a record type `arm64`, or under a binding whose
type has no method `rev32`, is a uniform call that finds no function
(`OAK-T1001`, `10-syntax.md` §13), and the diagnostic says that the
declaration takes the name of the compiler-known library, so that the
refusal does not read as if the library lacked the member. Two things
that bind a name in a package may not take a library's: an import's
alias (`OAK-M0107`, `83-modules.md` §3.3) and a nested module
(`OAK-M0116`, `83-modules.md` §3.5).

### 2.1 Types

| Oak spelling | C spelling | Notes |
| --- | --- | --- |
| `c.Char` | `char` | signedness is implementation-defined in C |
| `c.Int8` / `c.UInt8` | `int8_t` / `uint8_t` | |
| `c.Int16` / `c.UInt16` | `int16_t` / `uint16_t` | |
| `c.Int32` / `c.UInt32` | `int32_t` / `uint32_t` | |
| `c.Int64` / `c.UInt64` | `int64_t` / `uint64_t` | |
| `c.Int` / `c.UInt` | `int` / `unsigned int` | width per §2.4 target model |
| `c.Long` / `c.ULong` | `long` / `unsigned long` | width per §2.4 target model |
| `c.Size` | `size_t` | |
| `c.Float` / `c.Double` | `float` / `double` | |
| `c.Bool` | `_Bool` | |
| `c.Ptr` | `void *` | opaque; not dereferenceable in Oak |
| `c.String` | `const char *` | NUL-terminated; length is **not** carried |

Every `c.*` type is **nominal** and distinct from every Oak type. There is no
implicit conversion in either direction, no arithmetic, and no ordering on
`c.*` values in v1: they exist to be constructed, passed across the boundary,
and converted back. `c.Ptr` and `c.String` cannot be dereferenced, indexed, or
stored through from Oak — the borrow checker never sees a foreign pointer as
an owner. The one `c.Ptr` Oak constructs itself is **`c.null()`**, the null
pointer, for the optional pointer parameters of foreign calls
(`posix_spawn`'s file actions and attributes, `gettimeofday`'s time zone);
it is as opaque as any other `c.Ptr` and the interpreter rejects it like every
foreign pointer.

### 2.2 Conversions

Conversions are explicit constructor calls, exactly like Oak's numeric casts,
and are defined only for the pairs below (both directions):

| Oak type | c type | Law |
| --- | --- | --- |
| `i8`…`i64`, `u8`…`u64` | same-width, same-signedness `c.IntN`/`c.UIntN` | value-preserving bijection |
| `u8` | `c.Char` | byte reinterpretation |
| `i32` / `u32` | `c.Int` / `c.UInt` | valid under the §2.4 target model |
| `u32` | `c.Size` | widening injection (`size_t` ≥ 32 bits under §2.4) |
| `f32` / `f64` | `c.Float` / `c.Double` | bit-preserving |

```oak
n: c.Int = c.Int(code)      // code: i32
back: i32 = i32(n)
```

The fixed-width rows are total bijections in both directions;
`Oak.CInterop` (Lean) proves the mapping is injective and round-trips. The
`f32`/`f64` rows are implemented as bit-preserving casts between the same
IEEE formats (`20-types.md` §11.3.4); `f16`/`bf16` have no `c` counterpart
and cross as `u16` bit patterns.
`c.Size(x: u32)` is injective but its inverse is a checked narrowing, which is
not provided in v1 — keep lengths in `u32` on the Oak side.

The operand of a conversion is any expression of the Oak type: a call, a
conditional, a match. It is evaluated once, and the conversion is a cast
and nothing else, so it stands where its operand stands in the order of
evaluation (`10-syntax.md` §3d): in `write(fd(), c.Int(flags()), n())` the
calls run in the order written (`90-backend.md` §15).

### 2.3 Extern bindings

An extern binding is an ordinary declaration-form function whose definition is
`c.extern("symbol")`:

```oak
putchar: (ch: c.Int): c.Int = c.extern("putchar")
abort: (): () = c.extern("abort")
```

A symbol the C library does not provide comes from a native input the
module's manifest names — `link runtime/libmlrt.a`, `framework Metal`
(`83-modules.md` section 4.6) — which every `oak build`, `oak run`, and
`oak test` of the module passes to the C compiler.

Rules (diagnostics `OAK-F01xx`):

- **F0101** — every parameter type and any non-unit return type of an extern
  binding must be a `c.*` type, **or a declared `struct` (or boundary tagged
  union, §2.6) whose fields are boundary types (§2.5.1), passed by value**.
  Oak scalars never cross the boundary raw; a struct crosses with the layout
  the backend asserts at C compile time, in both directions — `div` from
  libc returning its `div_t` by value, or a Metal launch descriptor handed
  to a runtime shim, both without a pointer.
- **F0102** — the symbol must be a single string literal that is a valid C
  identifier (`[A-Za-z_][A-Za-z0-9_]*`). This is load-bearing for the C
  backend: the symbol is emitted into generated source, in the assembler
  label of the binding's declaration, and the identifier grammar is what
  makes that emission injection-free. A symbol names something foreign, so
  it also may not be a name the generated C already uses (`90-backend.md`,
  "C identifier mangling"): a C keyword
  (`register` has the identifier's grammar and is not one), a name the unit
  defines without a prefix (`u8`, `string`, `core_slice`), a spelling it
  keeps for itself under `oak_` (a helper such as `oak_add_u8`, an escaped
  name `oak_id_…` or `oak_0_…`), a name in its macro namespace (`OAK_…`),
  or the C name of a top-level binding of the program. The host boundary's
  shims (`oak_host_…`, `oak_test_host_…`, `oak_time_native_…`) are the
  exception: they exist to be bound. The C stage reports these; a function
  of the program may be bound under its own C name, where the label names
  the definition's symbol, which the function then keeps (`90-backend.md`
  §9a).
- **F0103** — `c.extern` is only a definition; it cannot appear as an
  expression anywhere else.
- Extern bindings take no variadic parameter, no generic parameters, and no
  receiver in v1.
- **F0117** — a function C declares with a variable argument list is bound
  by exactly its fixed parameters, or not at all:

  ```oak
  open: (path: c.String, flags: c.Int): c.Int = c.extern("open")                 // admitted
  open: (path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("open")    // OAK-F0117
  ```

  C passes a variable argument by another convention than a fixed one: on
  darwin/arm64 on the stack where a fixed parameter goes in a register, on
  x86-64 with a count of the vector registers used, on wasm32 behind one
  extra pointer. A binding that spells one as a parameter puts it where the
  function does not read it: `open(path, flags, 0644)` created its file
  with the mode the stack happened to hold. No binding can pass a variable
  argument, since a binding takes no variadic parameter, so such a binding
  cannot be called correctly and is refused; so is one that leaves a fixed
  parameter out. The diagnostic gives the function's C declaration and the
  two ways on: bind the fixed parameters alone where the call needs no
  variable argument (`open` without `O_CREAT`, `fcntl(fd, F_GETFD)`,
  `printf` of a plain string), or bind a C function of fixed arity that
  makes the variadic call (`creat` takes the mode as a parameter; a shim in
  a C file the manifest links takes any other).

  A binding of the fixed parameters is declared with its `...` in the
  generated C, and called through a wrapper of the binding's own type, so
  the call it makes, with no variable argument, is the call C makes.
  Whether a call needs one is the caller's to know, as it is in C: `open`
  with `O_CREAT` reads a mode nobody passed.

  `execl`, `execle` and `execlp` take a variable argument on every call,
  the null pointer that ends the argument list, so no binding of them
  stands; `execv`, `execve` and `execvp` take the list as an array.

  Oak sees no C declaration, so it knows a function is variadic from a
  table (`typechecker/ffi_variadic.go`): the variadic functions of the C
  standard library (the `printf` and `scanf` families of `<stdio.h>` and
  `<wchar.h>`) and of POSIX (`open`, `openat`, `fcntl`, `ioctl`, `execl`,
  `execle`, `execlp`, `dprintf`, `syslog`, `sem_open`, `mq_open`, `semctl`,
  `ulimit`, `strfmon`, `strfmon_l`), glibc's large-file spellings of three
  of them, and `asprintf` and `syscall`. The checker does not know the
  target, so the rule holds on every target and lane: a freestanding
  program whose own `open` takes a third parameter is refused as well, and
  renames it. A variadic function outside the table is not known to be
  one: a third-party library's, one that only some platforms declare so
  (`shm_open` on Darwin, `ptrace` on Linux), or one that only Linux has
  (`prctl`, `mremap`, `clone`). Its binding is the author's assertion, like
  the rest of the signature, and a fixed-arity binding of it is still
  mis-called where the conventions differ: `shm_open(name, flags, mode)`
  on darwin/arm64.

Calling an extern binding is ordinary safe Oak. **The declaration is the
trust boundary**: by writing the binding, the author asserts the foreign
symbol exists with exactly the declared ABI signature and honors it. This
assumption is *not* checked by Oak and is recorded here as the FFI trust rule
(the analogue of an `unsafe` block's obligation, hoisted to the one
declaration site instead of every call site). Discipline profiles may later
require an audit manifest of extern bindings; the strict profile does not yet.

The C backend emits its own declaration, derived from the binding, and
includes no header for it. The declaration is not spelled under the symbol:
it is an identifier of Oak's, `oak_extern_` and the binding's name, bound to
the symbol by an assembler label, and every call names that identifier:

```c
extern uint64_t oak_extern_c_strlen( const char * s ) __asm__(OAK_EXTERN_LABEL(strlen));
```

`OAK_EXTERN_LABEL` spells the symbol as a string, after the target's
`__USER_LABEL_PREFIX__` (`_` on Darwin, nothing on Linux and Wasm). The
reason is what else is in the unit. The generated C includes the C
library's headers for its own runtime (`<stdio.h>` in every hosted unit;
`<stdlib.h>`, `<string.h>`, `<unistd.h>`, `<math.h>` and others where the
program reaches the host boundary or uses floats, `90-backend.md` §2a) and
a target constant's header where the program names one (§2.11), and the C
compiler knows the standard library's functions by name. Declared under
the symbol's own name, a binding was held against all of that: `printf`
and `puts` were "conflicting types" beside `<stdio.h>`, `strlen` returning
`c.UInt64` an "incompatible redeclaration of library function" where
`size_t` is another type than `uint64_t` (Darwin) and nothing where it is
the same (Linux), and a name a header defines as a function-like macro
was expanded inside the declaration. Under Oak's identifier the binding
meets no declaration, on any target, and the label still binds the call
to the one symbol. What follows from that:

- **Nothing checks the binding.** No header's declaration is compared with
  it. A mismatch between the binding and the true symbol is a
  foreign-contract violation, exactly like a wrong prototype in C, and no
  C compiler reports it.
- **The call reaches the symbol.** An inline function or a function-like
  macro a header provides under the same name is never used, so `putchar`
  is the library's function and not a header's macro for it. A function
  that exists only as such a macro (`isnan`, `major`) has no symbol and
  cannot be bound. A header's renaming of a function to another symbol by
  a label of its own is not applied either: on darwin/amd64 `<sys/stat.h>`
  declares `stat` as the symbol `stat$INODE64`, and a binding of `stat` is
  the older function of that name. And the C compiler may not recognize a
  library function it knows by name: on Darwin a call of `strlen` or
  `sqrt` is made where C's own would have been folded or expanded in
  place.
- **An object-like macro of the symbol's name still applies**, as it does
  to any identifier of the unit: the label is the symbol after macro
  replacement. None of the C libraries Oak targets renames a function
  with one in the headers the generated C includes. A build can:
  `-Dread=oak_solver_read` on the C compiler's command line binds every
  `read` of the program to the host's own function, which is how the WASI
  solver is given its `read` (`tools/solver-wasi/build.sh`).
- **Two bindings of one symbol are two declarations**, each under its own
  binding's name, so `puts` taking `c.String` and `puts` taking `c.Ptr`
  stand in one program.
- **The linker sees what it saw.** The object references `strlen`
  (`_strlen` on Mach-O) and no `oak_extern_` name, so the C library and
  every native input resolve it as before. The native lane leaves a body
  that calls an extern binding to the C backend, so every such call is the
  C backend's on every lane, and `--link oak`, which has no C to make it,
  refuses a program with an extern binding (`94-assembler.md` §9).
  An `export`ed function is a definition bound to its symbol by a label
  of its own, which holds the symbol as a string (§2.9.1), and a binding
  of a symbol the program exports takes that label.
- **A debugger shows Oak's name at the call** (`oak_extern_c_strlen`, with
  `strlen` as its linkage name) and the library's own name in the callee's
  frames. A variadic function bound by its fixed parameters is called
  through its wrapper, one more frame where the C compiler does not inline
  it.
- **It needs assembler labels**, which GCC and Clang share: the recorded C
  targets (`90-backend.md` §2a). The unit stops at an `#error` under a
  compiler that does not define `__USER_LABEL_PREFIX__`.

A shim the generated C defines itself (`oak_host_write_call` and the other
`hostBoundaryShims` of `codegen/ffi.go`) is called under its own name: it
is a definition of the unit, not a foreign symbol.

### 2.4 Target model (recorded assumption)

v1 code generation assumes an ILP32 or LP64 C target: `int` is exactly 32
bits, `size_t` is at least 32 bits. Both are realized (`90-backend.md`
§2a): the 64-bit targets are LP64, `freestanding/arm` and
`freestanding/riscv32` are ILP32, and the target's data model sets Oak's
machine-sized types. Targets outside this model (16-bit `int`)
are not supported by the v1 `c.Int`/`c.Size` conversion rows; the fixed-width
rows are unconditional. `u128` (`20-types.md` §11) is `unsigned __int128`
and so requires a C compiler defining `__SIZEOF_INT128__` — gcc and clang
on every LP64 target; it has no `c.*` spelling and crosses the boundary
only inside a record whose layout the emitted assertions ratify.

### 2.5 Spans at the boundary

**Status: implemented and tested** for fixed-width integer and `Bool`
elements (`STATUS.md`; the implemented subset is stated in §2.5.4).
Motivated by the ml project's pilot, where every byte of kernel source left
the process through one `putchar` call because no buffer could cross the
boundary (`docs/notes/ml-feedback-2026-09.md`, tier 3).

§2.1 makes `c.Ptr` and `c.String` opaque and constructor-less, which is the
right rule for pointers that come *from* C. It leaves no way to hand C a
buffer that Oak owns. This section adds exactly that, in the only shape the
borrow checker can vouch for: **a borrowed view or span becomes a pointer
and a length for the duration of one extern call, and for nothing else.**
An alignment fact on the span's type (`50-borrowing.md` §2a) does not
cross: C sees the pointer and the length, and an exported function that
requires `[* align 4096]u8` states a precondition its C caller meets
unverified.

#### 2.5.1 Argument forms

Two compiler-known functions exist only in argument position of a call to an
extern binding:

| Form | Oak operand | Yields (two consecutive parameters) | Access |
| --- | --- | --- | --- |
| `c.span_of(v)` | `v: []T` | `c.Ptr, c.Size` | C may read `len(v)` elements |
| `c.span_mut_of(s)` | `s: [*]T` | `c.Ptr, c.Size` | C may read and write `len(s)` elements |

`T` must be a fixed-width integer, a floating-point type (`20-types.md`
§11.3; the `f16`/`bf16` storage formats cross as their `uint16_t`
carriers and `f8e4m3`/`f8e5m2` as `uint8_t`), `Bool`, a boundary tagged union (§2.6), or a `struct` whose
layout is proven (`40-records.md`) and whose fields are recursively of
these types — the types with one meaning on both sides of the boundary. Views of records without a selected
representation, of ADTs, of views, or of anything carrying a borrow are
rejected (`OAK-F0104`).

The extern binding's signature declares the pair explicitly, so the trust
boundary (§2.3) stays honest about what C receives:

```oak
write: (fd: c.Int, data: c.Ptr, count: c.Size): c.Long = c.extern("write")
fread: (into: c.Ptr, size: c.Size, count: c.Size, stream: c.Ptr): c.Size = c.extern("fread")

emit: (fd: i32, bytes: []u8): i64 {
  i64(write(c.Int(fd), c.span_of(bytes)))
}

fill: (buffer: [*]u8, stream: c.Ptr): u32 {
  n: c.Size = fread(c.span_mut_of(buffer), c.Size(u32(1)), stream)
  ...
}
```

`c.span_of(bytes)` occupies **two** parameter positions — `data` and
`count` — and the checker matches them as a unit: the parameter at the
span's position must be `c.Ptr` and the next must be `c.Size`
(`OAK-F0105` otherwise). The length passed is the element count, not the
byte count; `T`'s size is known to both sides.

#### 2.5.2 Borrowing rule

For the borrow checker (`50-borrowing.md`), an extern call whose arguments
include `c.span_of(v)` is a **read use** of `v` and one including
`c.span_mut_of(s)` is a **write use** of `s`, for the extent of the call
expression: exactly the rule an ordinary Oak call taking `[]T` or `[*]T`
already gets. Consequently:

- a `span_mut_of` argument excludes every other borrow of the same owner in
  the same call (`OAK-B0104`, the existing exclusivity rule), so C never
  receives two writable aliases of one buffer, and never a writable alias
  together with a readable one;
- the pointer **cannot escape**: `c.span_of` is not an expression, has no
  type, and cannot be bound, stored, returned, or passed anywhere but an
  extern parameter position (`OAK-F0103` extended). The foreign function
  may, of course, retain the pointer — that is a foreign-contract violation
  under the trust rule of §2.3, exactly like a wrong prototype, and the
  binding's author asserts it does not happen;
- the owner outlives the call trivially, because the call is inside the
  region that proves the owner alive.

Nothing changes in the reverse direction: a `c.Ptr` returned by C is still
opaque. Oak never dereferences a foreign pointer. A program that wants C to
fill Oak memory passes Oak memory with `span_mut_of`; a program that wants
to keep a C-allocated buffer keeps the handle and asks C to operate on it.
The stronger design — a `Buffer[CpuOwned] -> Buffer[DeviceOwned]` typestate
that lets a foreign runtime *own* Oak storage for a while
(`50-borrowing.md` §11) — is the later increment, and this section is the
shape it will generalize.

#### 2.5.3 `c.String` from Oak text

A `c.String` may be constructed from a `string` **literal**: the backend
emits the literal with a trailing NUL, so `c.String("kernel_main")` is
well-formed by construction. A non-literal `string` is rejected
(`OAK-F0106`): Oak strings are not NUL-terminated and carry a length, so a
runtime `string` would need a copy the language does not perform silently
(`00-constitution.md`, no hidden work).

Text built at runtime reaches C through **`c.cstr(v)`**, a third argument
form in the shape of §2.5.1 (ml roadmap D1). Its operand is a named
read-only view `v: []u8` **whose last byte is NUL** — the program
terminated it — or a string literal that ends in `\0`. It stands for one
`c.String` parameter of the extern binding and yields the view's base
pointer for the duration of that call:

```oak
c_strlen: (s: c.String): c.UInt64 = c.extern("strlen")
getenv: (name: c.String): c.Ptr = c.extern("getenv")

length_of: (buffer: [8]u8): u64 {
  // buffer's last written byte is 0
  text: []u8 = view(&buffer)
  u64(c_strlen(c.cstr(text)))
}
home: (): c.Ptr = getenv(c.cstr("HOME\0"))
```

The rules are those of a boundary span, plus the terminator:

- the parameter at the argument's position must be `c.String`
  (`OAK-F0110` otherwise), and the operand a named `[]u8` view or a
  string literal (`OAK-F0110`);
- a literal operand must end in NUL, checked at compile time
  (`OAK-F0110`; `c.String("...")` terminates a literal itself and is the
  usual spelling for one);
- a view operand's terminator is checked **at the call**: the backend
  passes the pointer through a helper that traps, naming the Oak source
  position like a failed assertion, when `len(v) == 0` or
  `v[len(v) - 1] != 0`, so C never receives an unterminated buffer as a
  string. No copy is made;
- for the borrow checker the call is a read use of the view's owner for
  the call's extent, exactly as `c.span_of` (§2.5.2); the pointer cannot
  escape because `c.cstr` is not an expression (`OAK-F0103` anywhere but
  an extern parameter position), and the interpreter rejects it with the
  extern-call diagnostic (§4).

C sees `len(v) - 1` characters; the length Oak knows is not passed, which
is the point of the form — the terminator is the contract.

#### 2.5.4 Lowering

`c.span_of(v)` lowers to the two C arguments `(void *)v.base, (size_t)v.len`
and `c.span_mut_of(s)` to `(void *)s.base, (size_t)s.len` — the base pointer
and element count of the view/span struct the backend already uses. No copy,
no allocation, no thunk. `c.argv_of(bytes, slots)` (§2.5.6) lowers to a call
of the helper `oak_argv_u8`, emitted only for programs that use the form, and
`c.out(x)` (§2.5.7) to `(void *)&x`. The interpreter cannot call externs
(§4) and rejects these forms with the same diagnostic it gives an extern
call.

**Implemented.** Every element type of §2.5.1 is admitted: fixed-width
integers, `f32`/`f64` and the `f16`/`bf16`/`f8e4m3`/`f8e5m2` storage
formats, `Bool`, tagged
unions whose payloads are boundary types (§2.6), and declared `struct`
types whose fields are recursively boundary types (the backend emits these
with C compile-time size and offset assertions, so the pointer C receives
addresses exactly the layout it expects). Semantic records without the
`struct` keyword, strings, views, and spans are rejected (`OAK-F0104`).

#### 2.5.5 Diagnostics

| Code | Meaning |
| --- | --- |
| `OAK-F0104` | element type of a boundary span is not representable across the C ABI |
| `OAK-F0105` | `c.span_of`/`c.span_mut_of` argument does not line up with a `c.Ptr, c.Size` parameter pair |
| `OAK-F0106` | `c.String` constructed from a non-literal string |
| `OAK-F0110` | `c.cstr` argument does not stand for a `c.String` parameter, its operand is not a named `[]u8` view or a string literal, or a literal operand is not NUL-terminated |
| `OAK-F0111` | `c.argv_of` argument does not stand for a `c.Ptr` parameter, or its operands are not a named `[]u8` view and a named `[*]c.Ptr` span |
| `OAK-F0112` | `c.out` argument does not stand for a `c.Ptr` parameter, or its operand is not a local binding of a `c.*` scalar type or of a declared struct with boundary fields |

#### 2.5.6 Argument vectors: `c.argv_of`

**Status: implemented and tested** (ml roadmap D4, process spawning).
`posix_spawn` and `execve` take `char *const argv[]`: a NUL-terminated array
of pointers to NUL-terminated strings. Oak has no `[]c.String` value — a
`c.String` is formed at a call and lives no longer (§2.5.3) — so the vector
is formed the same way, at the call, from storage the program owns:

```oak
posix_spawn: (pid: c.Ptr, path: c.String, actions: c.Ptr, attr: c.Ptr, argv: c.Ptr, envp: c.Ptr): c.Int = c.extern("posix_spawn")

spawn_echo: (): c.Int {
  // "echo\0" "d4\0": the strings back to back, each NUL-terminated
  words: [8]u8 = [8]u8{ 101, 99, 104, 111, 0, 100, 52, 0 }
  args: []u8 = view(&words)
  slot_storage: [4]c.Ptr
  slots: [*]c.Ptr = span(&slot_storage)
  no_env: [0]u8
  empty: []u8 = view(&no_env)
  env_storage: [1]c.Ptr
  env_slots: [*]c.Ptr = span(&env_storage)
  pid: c.Int = c.Int(i32(0))
  posix_spawn(c.out(pid), c.cstr("/bin/echo\0"), c.null(), c.null(), c.argv_of(args, slots), c.argv_of(empty, env_slots))
}
```

`c.argv_of(bytes, slots)` is an argument form in the shape of §2.5.1:

- it stands for one `c.Ptr` parameter of the extern binding (`OAK-F0111`
  otherwise);
- `bytes` is a named read-only view `[]u8` holding the strings back to back,
  **each NUL-terminated, the last byte of the view included**; an empty
  view is the empty vector (`{ NULL }`, the shape of an empty environment);
- `slots` is a named writable span `[*]c.Ptr` with at least one slot per
  string plus one for the trailing NULL;
- at the call the backend walks the view, stores each string's start in
  the slots, appends the NULL, and passes the slots' base; when the view
  does not end in NUL or the slots are too few it traps naming the Oak
  source position, like a failed assertion, so C never receives an
  unterminated string or an unterminated vector. The strings are not
  copied;
- for the borrow checker the call is a read use of the view's owner and a
  write use of the slots' owner for the call's extent (§2.5.2); the
  pointers cannot escape because the form is not an expression
  (`OAK-F0103` anywhere but an extern parameter position), and the
  interpreter rejects it with the extern-call diagnostic (§4).

The slots are ordinary Oak storage; after the call they hold pointers into
`bytes` that the program cannot dereference, exactly like any other `c.Ptr`.
Under §2.4's target model a `c.Ptr` slot is what `char *const argv[]`
addresses.

#### 2.5.7 Out-parameters: `c.out`

**Status: implemented and tested.** `waitpid(pid, &status, 0)`,
`posix_spawn(&pid, ...)`, `gettimeofday(&tv, NULL)`, and `clock_gettime(id,
&ts)` fill caller storage through a pointer. `c.out(x)` is the argument
form for that pointer:

```oak
waitpid: (pid: c.Int, status: c.Ptr, options: c.Int): c.Int = c.extern("waitpid")
gettimeofday: (tv: c.Ptr, tz: c.Ptr): c.Int = c.extern("gettimeofday")
Timeval: type = struct { sec: i64, usec: i64 }

exit_code: (pid: c.Int): u32 {
  status: c.Int = c.Int(i32(0))
  waited: c.Int = waitpid(pid, c.out(status), c.Int(i32(0)))
  (u32_bits_i32(i32(status)) >> u32(8)) & u32(255)
}

now: (): Timeval {
  tv: Timeval = Timeval { sec: i64(0), usec: i64(0) }
  r: c.Int = gettimeofday(c.out(tv), c.null())
  tv
}
```

- it stands for one `c.Ptr` parameter of the extern binding (`OAK-F0112`
  otherwise);
- the operand is a **local binding** of a `c.*` scalar type (never `c.Ptr`
  or `c.String`, which are not storage C fills) or of a declared `struct`
  whose fields are boundary types (§2.5.1) — the same layout guarantee a
  boundary span of structs relies on; a global is rejected (static storage
  is written only by Oak code) and so is an Oak scalar (§2.3: Oak scalars
  never cross raw; declare the binding with the `c.*` type the callee
  writes and convert after the call);
- it lowers to the binding's address for the duration of the call; for the
  borrow checker the call is a write use of the binding (§2.5.2), so a
  view or span of it cannot be live across the call;
- it is not an expression (`OAK-F0103` elsewhere) and the interpreter
  rejects it (§4).

This closed the out-pointer half of the clock gap recorded in oak #179: a
`struct timespec` declared as a boundary struct is filled through
`c.out(ts)`. The other half — `CLOCK_MONOTONIC`'s value differs between
hosts (1 on Linux, 6 on Darwin) — is a target constant (§2.11), and
`stdlib/timenative.oak` read both clocks through `clock_gettime` in Oak
with nothing linked but the C library until 2026-11-28. wasi-libc's
`clockid_t` is a pointer and its `struct timespec` has a 32-bit `tv_nsec`,
which a `c.Int` constant and an LP64 boundary struct cannot express, so the
package now reads two nanosecond shims the code generator defines
(`90-backend.md` §2a); the two FFI forms are unchanged.

The test runner's native adapter rules (`110-testing.md`) continue to exclude
pointer interfaces from the adapters themselves; a test may nonetheless call
an extern with a boundary span, since the span never outlives the call.

### 2.6 Tagged unions at the boundary

**Status: implemented and tested.** Motivated by the hypervisor ports, whose
effect-returning modules (`ipc`, `virtio_mmio`) flattened a union with data
into a status code plus out-parameter globals because the union had no shape
C could be told about.

A declared tagged union (`30-adts-patterns.md`) has exactly one C
representation, and the backend asserts it at C compile time:

```c
typedef struct oak_Effect {
  u32 tag;                       /* the variant's declaration index */
  union { u32 Send; u8 Yield; } payload;
} oak_Effect;
typedef char oak_union_layout_Effect[ (sizeof(oak_Effect) == 8u && _Alignof(oak_Effect) == 4u
  && offsetof(oak_Effect, tag) == 0u && offsetof(oak_Effect, payload) == 4u) ? 1 : -1 ];
```

- The **tag** is a fixed-width `u32` holding the variant's declaration index
  (`None | Send: u32 | Yield: u8` numbers them 0, 1, 2). A C `enum` is still
  emitted to name the values, but the member is not of enum type: an enum's
  width is implementation-defined, and the tag's is not.
- The **payload** is a C union of the payloads, named by variant, at the
  first offset aligned for its strictest member. A union without payloads is
  the tag alone.
- The **layout** is `semir.TaggedUnionLayout`: the union is the largest
  payload rounded up to the strictest alignment, and tag plus union are
  placed by the natural record layout (`40-records.md` §6, the Lean-refined
  algorithm). The typedef assertion makes cc ratify the numbers, exactly as
  for records. A union with a payload the layout model cannot place (a
  `string`, a view, a record without a proven layout) is emitted without an
  assertion: it is fine inside Oak and has no proven shape at the boundary.

What the proven shape buys:

- **Exported functions.** A `pub` function returning or taking a tagged union
  is C-callable as is. `oak build --header out.h` (`Compilation.EmitHeader()`)
  emits the C header of the exported surface: the generated C's typedefs,
  every declared type in dependency order with its layout assertions —
  records, tagged unions, array wrappers, views and spans, and the pointer
  type of a function-typed element (`90-backend.md` §9) — emitted by the
  same emitters as the C file so the two cannot disagree, and one prototype
  per `pub` function (private functions, helpers, globals, and bodies are not
  part of the surface). A consumer includes the header and links the
  generated C, reading `e.tag` (the enum constants `oak_Effect_tag_Send`
  name the values) and `e.payload.Send`. A hand-written mirror struct with
  the same member types remains ABI-identical on the recorded targets.

  **Two headers in one C file.** The include guard is
  `OAK_<PACKAGE>_<digest>_H`, the digest taken over everything the header
  declares; the package name alone is `MAIN` for most libraries and would
  let the first header hide the second. Each definition in the header (the
  scalar typedefs, `string`, `Bool`, a record, a sum type with its
  constructors, a view, span or array wrapper with its helpers) sits in a
  guard of its own, named after its text. What two libraries define in the
  same words, the prelude's types and the containers they share, is
  compiled once; two libraries that give one C name two definitions are
  both compiled, and the C compiler reports the name. The header defines no
  external symbol: of the host boundary (`90-backend.md` §2a) it keeps only
  the report a freestanding build makes before a trap, which its helpers
  call. What the object exports, and what it keeps to itself, is
  `90-backend.md` §9a.

  **The macros of the file that includes it.** A header is read under
  the macros of the file that includes it, which are not the emitter's to
  know. It writes three kinds of name that the program chose, and holds
  each to those macros in its own way.

  The fields and payload members of its types are written as the program
  spelled them, as in the C file (`90-backend.md`, "C identifier
  mangling"). A macro of such a name, defined before the header is
  included, would rename the member in the header's record and not in the
  object the header describes. So the header carries the stop line of
  each of those names, after its own includes and before its first
  definition, and a C or C++ compiler that folds the line's comparison
  (GCC, Clang) stops at an array of negative size named after the name.
  The line declares an array, `extern char oak_name_is_free_<name>[…]`,
  where the C file's defines a type: two headers that share a field name
  repeat the line in one file, a declaration may be repeated, and Clang
  under `-std=c99` warns of a type that is defined twice. The including
  file may leave the lines out by defining `OAK_HEADER_NAMES_UNCHECKED`
  before the header, which the header says in its own comment. It then
  reads each field under the macro's replacement everywhere, and the
  record is laid out as the object lays it out, since no name is part of
  a layout; what it gives up is being told, at the name, of a macro that
  makes two fields one.

  The parameters of a prototype stand under the emitter's form,
  `oak_id_<name>`, whatever they are named: nothing refers to the
  parameter of a prototype, and no macro of a C library is spelled so.
  The function a prototype declares stands in parentheses,
  `u32 (oak_total)( oak_Point oak_id_p )`, the form C gives for naming a
  function and not a function-like macro of its name (C99 7.1.4). The
  prototype of an explicit export (§2.9) is also bound to its symbol by an
  assembler label, `OAK_HEADER_SYMBOL("symbol")`, under a compiler that
  has labels: an object-like macro of the symbol in the including file
  then renames the function in the prototype and in that file's calls
  alike, and the declaration still names the symbol the object defines
  (§2.9.1).

  Held with Apple Clang as C99, C11 and C++17, with the Clang of `zig cc`
  for linux/musl and with GCC 16.2 as C99
  (`compiler/e2e_c_header_names_test.go`). GCC's C++ does not take the
  header, with or without a macro: it reads no `_Alignof`.
- **Layout builtins.** `size_of[Effect]()`, `align_of[Effect]()`, and
  `offset_of[Effect](tag)` / `offset_of[Effect](payload)` are admitted
  (`40-records.md` §6b) so a C mirror can be pinned with `static_assert`.
- **Records.** A record field of tagged-union type is placeable once the
  union's layout is proven, and the union is emitted ahead of the record
  (`codegen/mono.go`); this is the same mechanism nullable fields
  (`Option[T]`) already used, generalized to every declared union.
- **Boundary spans.** `c.span_of` / `c.span_mut_of` admit views and spans of
  tagged unions whose payloads are fixed-width integers, `Bool`, or such
  unions (§2.5.1); other payloads are rejected with `OAK-F0104`.

Generic unions cross only as concrete instantiations named by a declared
alias or field; a template has no representation. The interpreter has no
struct layout and treats the builtins as compiled-backend facts (§6b).

### 2.7 Inbound buffers: borrowing runtime-owned memory

**Status: implemented and tested** (`compiler/e2e_ffi_inbound_test.go`).
Motivated by the ml project's third list: every upload, readback, host-side
conversion, and test comparison stayed in Zig because Oak had no way to see
memory a runtime owns (`docs/notes/ml-feedback-2026-09.md`, tier 9).

§2.5 hands Oak memory to C for one call. This section is its inverse, in
the same shape the borrow checker can vouch for: **a foreign pointer and a
count become a borrowed view or span for the extent of one unsafe block,
under a contract the program states, and for nothing else.**

#### 2.7.1 Forms

Two compiler-known forms exist only as the initializer of a named binding
inside an `unsafe` block:

| Form | Operands | Yields | Access |
| --- | --- | --- | --- |
| `c.borrow[T](p, n)` | `p: c.Ptr`, `n: u32` | `[]T` | Oak may read `n` elements |
| `c.borrow_mut[T](p, n)` | `p: c.Ptr`, `n: u32` | `[*]T` | Oak may read and write `n` elements |
| `c.borrow_string(p)` | `p: c.Ptr` to a NUL-terminated C string | `[]u8` | Oak may read the bytes before the terminator |

`T` is a boundary element type exactly as in §2.5.1 — a fixed-width
integer, a floating-point or storage format, `Bool`, a boundary tagged
union, or a proven-layout `struct` of those — so the elements have one
meaning on both sides (`OAK-F0104` otherwise). `n` is a `u32` element
count, never a byte count, and lengths stay in `u32` on the Oak side
(§2.2). The result is an ordinary view or span: indexing is bounds-checked
against `n`, `len` reads `n`, `subslice` derives within it, and it may be
passed to any Oak function taking `[]T`/`[*]T`.

Constructing a foreign view or span contributes no declared effect of its
own, so a function using these forms can sit under `forbids`. Calls used
to obtain the pointer or count, and other calls inside the `unsafe` block,
retain their effects: a forbidden effect is rejected with `OAK-E0101`,
and an extern without an effect row remains unknown (`OAK-E0103`). The
foreign memory contract is still recorded as `OAK-B0110`; `forbids` does
not establish pointer validity or replace the borrow rules below.

```oak
device_buffer: (id: c.UInt32): c.Ptr = c.extern("rt_buffer_host_ptr")
device_len: (id: c.UInt32): c.UInt32 = c.extern("rt_buffer_len")

readback_sum: (id: u32): f32 {
  cid: c.UInt32 = c.UInt32(id)
  p: c.Ptr = device_buffer(cid)
  total: f32 = 0.0
  unsafe {
    values: []f32 = c.borrow[f32](p, u32(device_len(cid)))
    i: u32 = 0
    while i < len(values) {
      total = total + values[i]
      i = i + u32(1)
    }
  }
  total
}
```

**Inbound C strings** (ml roadmap D2). `c.borrow_string(p)` is the
`c.borrow` of a string whose length C did not tell us: the view covers the
bytes before the first NUL, **excluding the terminator**, and its length is
that offset, read at runtime by scanning for the terminator (the `strlen`
contract, implemented without libc so freestanding builds stay free of
it). A NULL pointer yields the empty view — the total behaviour, chosen over
a trap because the common producers (`getenv`, optional fields) spell
"absent" as NULL, and an empty view is exactly what a program reading such
a string can do nothing wrong with; a program that must distinguish absent
from empty checks the pointer on the C side. A string longer than `u32`
holds traps. Everything else is `c.borrow[u8]`: placement (`OAK-F0107`),
scope, the recorded assumption (`OAK-B0110`, worded for the terminator: the
pointer addresses a NUL-terminated string that stays valid and unwritten
for the block's extent), lowering to the view struct over the pointer and
the scanned length, and the interpreter's rejection.

```oak
getenv: (name: c.String): c.Ptr = c.extern("getenv")

data_dir_length: (): u32 {
  p: c.Ptr = getenv(c.String("ML_DATA_DIR"))
  n: u32 = 0
  unsafe {
    dir: []u8 = c.borrow_string(p)   // empty when the variable is unset
    n = len(dir)
  }
  n
}
```

#### 2.7.2 The trust contract

`unsafe` marks where an assumption is admitted (`00-constitution.md`,
`Oak.Unsafe`). An inbound borrow admits exactly one, the **foreign buffer
contract**, which the program asserts for the block's extent:

1. `p` addresses at least `n` elements of `T`, laid out as Oak lays out
   `T` (the natural layout the backend asserts for proven structs);
2. the memory stays mapped and is not freed, moved, or resized while the
   block runs;
3. for `c.borrow_mut`, nothing else writes the memory while the block runs
   and no other live borrow in the block aliases it; for `c.borrow`,
   nothing writes it.

The contract is the binding author's, exactly as an extern prototype is
(§2.3): a runtime that breaks it breaks the program, and Oak's guarantees
end there. What Oak does guarantee is everything else: the borrow cannot
outlive the block, every access is bounds-checked against `n`, the
element type is one both sides agree on, and the assumption is recorded.

#### 2.7.3 Rules and checking

- **Placement.** Outside an `unsafe` block, or anywhere but the initializer
  of a named binding (a call argument, a return, a field), the form is
  rejected (`OAK-F0107`). The binding gives the borrow a scope.
- **Scope.** The borrow checker treats the binding as a borrow of a foreign
  owner that lives exactly as long as the enclosing block. The view or span
  is dropped at the block's end; an `unsafe` block is a statement, so the
  only ways out are assigning the borrow (or a reborrow of it, including
  one returned by a region-indexed call) to an outer binding or storing it
  in an aggregate, and the existing rules reject both (`OAK-B0105`,
  `OAK-B0109`).
- **Recorded assumption.** An accepted borrow records the foreign buffer
  contract as an `OAK-B0110` warning naming the binding, next to every
  other admitted unsafe assumption, so an audit of a program's assumptions
  lists its foreign borrows. `Oak.Unsafe` (Lean) carries the contract as
  the second entry of the assumption vocabulary and proves it discharges
  only its own obligation. A strict module that accepts the contract says
  so once in its manifest, `admit OAK-B0110` (`85-discipline.md` section
  7); the warning is then recorded and listed but no longer rejects that
  module's packages. Without the admission the strict profile's
  zero-warning rule rejects every borrow (ml finding F22).
- **Exclusivity.** Two `c.borrow_mut` bindings in one block over the same
  memory are the program's contract violation (item 3), not something Oak
  can see: distinct foreign owners are distinct to the checker. Two views
  are fine. A span and a view of the same pointer in one block are the
  same violation.

#### 2.7.4 Lowering and interpretation

`c.borrow[T](p, n)` lowers to the view struct `{ (const T *)p, (u32)n }`
and `c.borrow_mut[T](p, n)` to the span struct `{ (T *)p, (u32)n }` — the
representation every view and span already has, so every existing helper
(bounds-checked indexing, `subslice`, `len`) applies unchanged. No copy, no
allocation. The interpreter has no foreign memory and rejects the forms
with the diagnostic it gives an extern call (§4).

`p` and `n` are operands like a call's arguments: any expression of the
type, evaluated once each, `p` before `n` (`10-syntax.md` §3d). The name
`c.borrow[T]` is not an operand; it is the spelling the backend lowers
(`90-backend.md` §15). `c.borrow_string(p)` lowers to a helper call,
`oak_borrow_string( p )`, which builds the view from its parameter and the
scanned length: the lowering names the pointer twice and the program's
operand is evaluated once, so a view's base and its length are always of
the same string.

#### 2.7.5 Beyond one block

A borrow ends with its block. An owner that holds a foreign allocation
until the program hands it back is `Buffer[T]`, §2.8. The custody
typestate that lets a device own the memory for a while is `Buffer[T, S]`
(§2.8.5), and a record that holds a buffer carries its custody (§2.8.6);
`50-borrowing.md` §11 is the design those sections realized.

#### 2.7.6 Diagnostics

| Code | Meaning |
| --- | --- |
| `OAK-F0104` | element type of an inbound buffer is not representable across the C ABI |
| `OAK-F0107` | `c.borrow`/`c.borrow_mut`/`c.borrow_string` outside an `unsafe` block, or not the initializer of a named binding |
| `OAK-B0110` | (warning) the foreign buffer contract assumed for a binding |

### 2.8 Owned foreign buffers: `Buffer[T]`

**Status: implemented and tested** (`compiler/e2e_buffers_test.go`).
Motivated by the ml project's third list, item 2: weight arenas are
hundreds of megabytes, not a static array, and a `Tensor` record holding a
view over them is the frontend shape every user expects.

A borrow of §2.7 ends with its block. `Buffer[T]` is an **owner** of
runtime length: memory a runtime allocated, held by an Oak binding until
the program hands it back, and borrowed in between exactly like an owned
fixed array. It is the runtime-sized owner the arena story of
`60-effects-allocation.md` §6 needs, and the `arena` package (§2.8.4) is
the allocator over it.

#### 2.8.1 Forms

| Form | Operands | Meaning |
| --- | --- | --- |
| `b: Buffer[T] = c.own[T](p, n)` | `p: c.Ptr`, `n: u32`, inside `unsafe` | `b` owns `n` elements of `T` at `p` |
| `view(&b)`, `span(&b)` | | a read-only view / writable span of all `n` elements, tracked as borrows of `b` |
| `len(b)` | | `n` |
| `c.disown(b)` | | the `c.Ptr` back, for the runtime to free or reuse; `b` is consumed |

`T` is a boundary element type (§2.5.1), checked when the type is spelled.
`Buffer[T]` is the type of a local binding initialized by `c.own` and of
nothing else: it cannot be copied into another binding, assigned, passed as
an argument (a generic parameter included), returned, placed in an array,
or indexed directly. A record may hold one as a field, and the record then
carries the custody (§2.8.6). Every one of those is an error naming the
alternative, so a buffer has exactly one name and the borrow checker's
owner story holds for it: views and spans of `b` follow the rules of
`50-borrowing.md` (one writable span at a time, no writes while a view
lives, block-scoped), region-indexed functions and region records accept
`view(&b)` and `span(&b)` as they accept any owner's borrows, and nothing
derived from `b` outlives `b`'s block.

```oak
malloc: (n: c.Size): c.Ptr = c.extern("malloc")
free: (p: c.Ptr): () = c.extern("free")

Tensor[R]: type = struct { data: View[f32, R], rows: u32, cols: u32 }
tensor_of[R]: (data: View[f32, R], rows: u32, cols: u32): Tensor[R] = Tensor { data: data, rows: rows, cols: cols }

load: (count: u32): f32 {
  p: c.Ptr = malloc(c.Size(count * u32(4)))
  total: f32 = 0.0
  unsafe {
    weights: Buffer[f32] = c.own[f32](p, count)
    fill(span(&weights))
    t: Tensor = tensor_of(view(&weights), count / u32(64), u32(64))
    total = sum(t)
    free(c.disown(weights))
  }
  total
}
```

#### 2.8.2 The contract and the consumption

`c.own` admits the foreign buffer contract of §2.7.2 with a longer extent:
the memory at `p` holds `n` elements of `T` with Oak's layout, stays
mapped, and is not written by anything else, from `c.own` until
`c.disown`. It is recorded as an `OAK-B0110` assumption naming the owner.
`c.disown(b)` is rejected while any view or span of `b` is live
(`OAK-B0000`, "cannot be handed back while borrow is live"), and after it
every use of `b` — a borrow, `len`, a second `disown` — is
`OAK-B0111`, use after consumption. Freeing is the runtime's: the program
passes the returned pointer to whatever allocated it. A buffer that is
never disowned is a leak, not unsoundness; the discipline profiles may
later require the pair.

#### 2.8.3 Lowering and interpretation

`Buffer[T]` lowers to the span struct `{ T *base; u32 len }`; `c.own` fills
it, `view(&b)`/`span(&b)` copy the pair into the view or span struct,
`len(b)` reads `len`, and `c.disown(b)` reads `base`. The operands of
`c.own` are evaluated as those of `c.borrow` are (§2.7.4). No copy of the
memory, no allocation, no destructor. Every element access goes through
the bounds-checked view and span helpers against `n`. The interpreter has
no foreign memory and rejects `c.own` and `c.disown`.

#### 2.8.4 Arenas over a buffer (`import("arena")`)

`stdlib/arena.oak` is bump allocation over an owner's element index space:
an `Arena { used, capacity, reservations, fail_at }` hands out **offsets**,
never memory, and may carry a failure plan for allocation-failure testing
(`arena_failing`: reservations fail once `fail_at` have succeeded).
`arena_reserve(a, count, align)` returns a `Reservation { ok, offset,
arena }` — the aligned start of a range that fits after every earlier
reservation, and the arena after it, or `ok = false` with the arena
unchanged; `arena_align_up` rounds without wrapping (an offset that cannot
be rounded becomes the largest `u32`, which no capacity admits);
`arena_reset` and `arena_remaining` complete the surface. The program
carves the ranges it reserved with `subslice` over `view(&b)` or
`span(&b)`, so the borrow checker's rules decide what may be live at once:
any number of views, or one span and its reborrows. Everything is `u32`
arithmetic that the interpreter and the backends compute identically.

#### 2.8.5 Custody states

**Status: implemented and tested** (`compiler/e2e_buffer_custody_test.go`;
the ml pilot's request F5, `docs/notes/ml-language-requests-2026-09.md`).
The DMA and ownership states of `50-borrowing.md` §11, on `Buffer`:

```oak
submit:   (b: Buffer[f32, Host]):   Buffer[f32, Device] = c.extern("mlrt_submit")
complete: (b: Buffer[f32, Device]): Buffer[f32, Host]   = c.extern("mlrt_complete")

unsafe {
  host: Buffer[f32] = c.own[f32](p, n)          // Buffer[f32, Host]
  fill(span(&host))
  device: Buffer[f32, Device] = submit(host)    // host is consumed
  back: Buffer[f32] = complete(device)          // device is consumed
  total = sum(view(&back))
  free(c.disown(back))
}
```

- `Buffer[T, S]` is a buffer in **custody state** `S`, a bare marker name;
  `Buffer[T]` is `Buffer[T, Host]`. `Host` is the initial state, the one
  `c.own` produces. States are phantom: every `Buffer[T, S]` has one
  representation, and `Buffer[f32, Host]` and `Buffer[f32, Device]` are
  distinct types. A state may not name a declared type.
- **Only a `Host` buffer can be borrowed or handed back.** `view(&b)`,
  `span(&b)`, and `c.disown(b)` on a buffer in another state are type
  errors naming the state: CPU code cannot touch device-owned memory
  because it lacks the state, not because the pointer is gone.
- **A custody transition is an extern binding** with exactly one
  `Buffer[T, From]` parameter and the return type `Buffer[T, To]`
  (`To ≠ From`, same `T`); any other extern shape over a `Buffer` is
  `OAK-F0116`. The binding is the trust boundary as for every extern
  (§2.3): the runtime's function receives the buffer as `T *base, size_t
  len` and returns nothing; the Oak result is the argument re-typed —
  the same resource in its next state, nothing copied. Ordinary Oak
  functions still take no `Buffer` (§2.8.1).
- **Calling a transition consumes the binding**: the argument is the
  `Buffer` binding itself, rejected while any view or span of it is live
  (`OAK-B0000`), dead afterward (`OAK-B0111`), and the call stands only as
  the initializer of a new `Buffer[T, To]` binding — the buffer always has
  exactly one live name.
- Lowering: the call is `( mlrt_submit( b.base, (size_t)b.len ), (oak_span_T){ b.base, b.len } )`,
  the prototype `extern void mlrt_submit( T *b, size_t b_len );`. The
  interpreter has no foreign memory and rejects the calls as it rejects
  `c.own`.

`Oak.BufferCustody` (`spec/lean/Oak/BufferCustody.lean`) instantiates the
typestate calculus of `112-protocols.md` §5a with `Host ⇄ Device`: the
round trip types (`round_trip`), a device handle only comes from a submit
(`device_from_submit`), borrowing is admitted only at host
(`no_borrow_in_device`, `borrow_state_is_host`), and the wrong-way
transitions have no derivation.

Each conditional arm starts with the incoming custody. After the arms
rejoin, a binding may be used only if it is still live on every path
reaching that use. An iteration may move an outer binding on a path that
breaks out of the loop. Moving it on a path back to the loop condition
would allow a second move on the next iteration and is rejected. Bindings
declared within the body receive fresh custody each iteration.
`Oak.BufferCustodyControl.no_custody_fault` proves this rule for a tracked
binding under arbitrary branch choices, nested loops, and breaks.

##### Runtime completion obligation

A custody transition's normal return is the runtime's assertion that the
resulting state is valid. In particular, `Device -> Host` is a **completion
boundary**, not a request to begin completion. Before returning it must:

1. identify the submitted allocation, range, device, and operation generation;
2. establish that every device operation capable of accessing that range has
   completed or been cancelled and joined, with no later access possible;
3. perform the target's required ordering, visibility, and cache-coherence
   operations before CPU access resumes; and
4. retain the allocation until those obligations have been discharged.

A timeout, a cancellation request, or observing an unrelated queue event does
not satisfy these conditions. Cancellation may return host custody only after
quiescence; it need not establish successful computation or valid result data.
The caller must distinguish custody recovery from successful work.

The current C ABI returns `void` and Oak unconditionally retypes the original
buffer after a normal return. It cannot express a recoverable failure that
leaves the buffer in device custody. Such a runtime must keep waiting, use its
explicit non-returning failure policy, or use a separately designed result
protocol; it must not return normally and lend premature host authority.

These are trusted extern obligations. The compiler checks state and borrow
usage, but emits no fence, wait, event validation, or cache maintenance on the
runtime's behalf. `Oak.BufferCustody` proves the typestate laws only. The
completion regression includes an intentionally premature runtime that fails
the program's result check; this negative control makes the trust boundary
observable, not verified. Target-specific completion refinement remains open.

#### 2.8.6 Buffers in records

**Status: implemented and tested** (`compiler/e2e_buffer_fields_test.go`;
the follow-up to the ml pilot's F5). A record may declare a field of type
`Buffer[T, S]`, and the record then **carries the custody**: the
resource-consumption machinery of `50-borrowing.md` §9 applied to a field.

```oak
Weights:   type = struct { data: Buffer[f32], scale: f32 }
Submitted: type = struct { data: Buffer[f32, Device], device: u32 }

unsafe {
  host: Buffer[f32] = c.own[f32](p, n)
  w: Weights = Weights { data: host, scale: 2.0 }   // host moves in; w holds it
  before: f32 = total(view(&w.data)) * w.scale      // borrowed through the field
  d: Buffer[f32, Device] = submit(w.data)           // w is consumed
  s: Submitted = Submitted { data: d, device: 1 }   // a state with a device identity
  back: Buffer[f32] = complete(s.data)              // s is consumed
  free(c.disown(back))
}
```

- **The literal moves the buffer in.** A Buffer field's value is the
  Buffer binding itself, by name — an expression in that position is an
  error — and the literal stands only as the initializer of a named
  binding (`w: Weights = Weights { ... }`). The named buffer is rejected
  while a view or span of it is live (`OAK-B0000`) and is dead afterward
  (`OAK-B0111`): the buffer has exactly one live name, now the record's.
- **The record is the owner.** `view(&w.data)`, `span(&w.data)`, and
  `len(w.data)` work as on a binding, in Host custody only, and the
  borrows are borrows of `w`. `submit(w.data)` and `c.disown(w.data)`
  move the buffer out and **consume the whole record**: every later use
  of `w` — the buffer field or any other field — is `OAK-B0111`. Read the
  scalar fields you need before the move.
- **Never a value.** A record holding a Buffer is built by its literal
  and by nothing else: it cannot be copied into another binding, passed
  as an argument, returned, or placed in an array, and its Buffer field is
  never reassigned (`w.data = other` is an error naming the literal).
  Deeper nesting — a record holding such a record, an array of them — is
  outside this increment.
- **A custody state with more than a name** is a record over the buffer:
  `Submitted { data: Buffer[f32, Device], device: u32 }` is a device
  handle with the device beside it, built where the transition returns
  and consumed where the buffer comes back. `Oak.BufferCustody.Tagged`
  models it: borrowing through the record is at host
  (`tagged_borrow_state_is_host`), completing through it moves the
  handle (`complete_tagged`).
- Lowering: the field is the buffer's `{ base, len }` struct, so
  `view(&w.data)` copies the pointer and the count and a transition
  passes `( w.data ).base, (size_t)( w.data ).len` as it does for a
  binding. The interpreter has no foreign memory and rejects `c.own`, so
  no such record exists there.

**What stays outside.** A package-level `Buffer` loaded once, nested
records and arrays over buffers, and carving several writable ranges from
one buffer at once (the disjoint-region proof of `50-borrowing.md` §6, or
an `unsafe` disjointness assumption).

#### 2.8.7 Diagnostics

| Code | Meaning |
| --- | --- |
| `OAK-F0107` | `c.own` outside an `unsafe` block, or not the initializer of a named binding |
| `OAK-F0116` | an extern binding over a `Buffer` that is not a custody transition |
| `OAK-B0110` | (warning) the foreign buffer contract assumed for an owner |
| `OAK-B0111` | a buffer used after `c.disown` or after a custody transition moved it |
| `OAK-B0000` | `c.disown` or a custody transition while a view or span of the buffer is live |

### 2.9 C ABI exports from any package

Status: implemented (`export("symbol")`, `OAK-F0108`, `OAK-F0109`, `OAK-C0602`).

The C header of a build (`oak build --header out.h`, §2.6) lists the root
package's `pub` functions under their C names: `oak_<name>`, or
`oak_0_<name>` when the generated C uses `oak_<name>` itself (`pub store`
is `oak_0_store`, because `oak_store` is the bounds-checked store of the
prelude; a character of the name outside ASCII is spelled `_U` and six
hexadecimal digits, as everywhere in the generated C, so `pub café` is
`oak_caf_U0000e9`; `90-backend.md`, "C identifier mangling"). That rule
alone puts
every C ABI entry point of a program into the root package: a numeric
runtime whose kernels, checks, and benchmarks are all C-callable grows a
root file of thousands of lines. An **export marker** lets a `pub` function
of *any* package name its own C symbol:

```oak
package ops

export("oak_ml_add") pub add: (a: i32, b: i32): i32 = a + b
```

#### 2.9.1 Grammar and meaning

`export("symbol")` precedes a `pub` function declaration; `export` is a
contextual identifier, so `export := 1` stays an ordinary binding. The symbol
is a string literal that must satisfy the C identifier grammar of §2.3
(`OAK-F0102`'s pattern). The marked function is defined in the generated C
under the elaborator's internal name for every Oak caller, and additionally
under `symbol` as a forwarding function the C compiler inlines; both the
prototype and the header carry `symbol` with the function's parameter and
result types spelled exactly as §2.6 spells them for the root's exports
(records as their typedefs, owned arrays as wrapper structs, views and spans
as the view and span structs, a variadic tail as a view). The forwarding
wrapper is the only C-visible name the marker adds; nothing about the Oak
name, visibility, or calling convention of the function changes.

**The symbol is a label.** The wrapper is not spelled under the symbol.
It is an identifier of the emitter's, `oak_export_` and the symbol, bound
to the symbol by an assembler label that holds it as a string:

```c
i32 oak_export_oak_ml_add( i32 a, i32 b ) __asm__(OAK_EXPORT_LABEL("oak_ml_add"));
i32 (oak_ml_add)( i32 a, i32 b );
```

So the object defines the symbol the program asked for, whatever the
headers of the unit make of that spelling. Written as an identifier, the
symbol was theirs to change: `export("sv_onstack")` beside the
`<stdlib.h>` of macOS, which has `#define sv_onstack sv_flags`, defined
`sv_flags`, and a symbol that a header defines as a function-like macro
stopped the C compiler.

The second line declares the symbol under its own name and defines
nothing. It is there for the headers of the unit: one that declares a
function of that name has its declaration compared with the export's, as
C compares two declarations of one function. `export("sleep")` of a
function from `u64` to `u64`, in a unit whose `<unistd.h>` declares
`unsigned sleep(unsigned)`, stops the C compiler at conflicting types, as
it did when the wrapper was spelled under the symbol, and with the
library's own types it builds. The name stands in parentheses, where a
function-like macro of it is not a call. Six trials on two C compilers
hold the line to that (Apple Clang, and `zig cc` for aarch64-linux-musl):
a symbol no header has builds; `sleep` with the library's types builds
and with others stops; a symbol that is a function-like macro builds and
the object defines the symbol asked; `sv_onstack` builds and the object
defines `sv_onstack`; a symbol a header defines as a value (`#define
zq_value 12`) stops the C compiler in its own words, as before. The line
refuses nothing that built when the wrapper was spelled under the symbol,
and it builds nothing that was refused over a declaration
(`TestAnExportIsDefinedUnderTheSymbolAsked`).

An extern binding names its symbol after macro
replacement (§2.3), so that a host can give a binding a function of its
own with a definition on the C compiler's command line. An extern binding
whose symbol the program itself exports is bound by the export's label
instead, the string, so the two meet under the symbol asked: a symbol
redirected by a host's definition is an extern's alone, and no definition
of the host renames an export or a binding of the program's own export.
Like an extern binding, an export needs a C compiler with assembler
labels, and the unit stops at an `#error` under one that has none.

#### 2.9.2 What the header lists

The header has two parts, each deterministic:

1. the root package's `pub` functions under their C names (`oak_<name>`,
   or the escaped `oak_0_<name>`), in declaration order, as before — a root
   `pub` function **with** a marker appears under its symbol only (the
   marker replaces the implicit name in the header; the generated C still
   defines the function's own C name for the root's own callers, with
   internal linkage, `90-backend.md` §9a);
2. every explicit export of the program, from any package, sorted by symbol,
   each preceded by a comment naming its package and Oak name.

The functions of the core prelude are spliced into the root's program
(`83-modules.md` §9) and are not the root's: none is listed, and none is a
symbol of the object.

A dependency's `pub` functions without a marker are **not** part of the C
surface. Before this section they leaked into the header under the
elaborator's internal names (`oak_example_dcom_sml_sops__add`), which embed
the module path and are stable for nobody; the marker is now the only way a
non-root function reaches the header. Exports of a dependency *module*
appear when the root module imports the package (transitively), because the
build compiles exactly the packages it reaches; a package that is not
reached contributes no code and no exports.

Types named by an exported signature are emitted the way the C file emits
them: a root type as `oak_Name` (or the spelling it was placed at when
that one, or the name of one of its constructors or tags, is in use:
`90-backend.md`, "C identifier mangling"), a dependency type under its
internal name. A field spelled like a C keyword appears as
`oak_id_<name>`, and so does every parameter of a prototype, whatever it
is spelled like (§2.6).
Exporting a type under a chosen C name is a separate request (a
`export("...")` marker on a type declaration) and is not provided here.

#### 2.9.3 Rules and diagnostics

| Code | Meaning |
| --- | --- |
| `OAK-F0108` | two exports would share one C symbol: two markers, or a marker and a root `pub` function's implicit `oak_<name>`; the diagnostic names both functions and their packages. Also a marker whose symbol the generated C already uses: the C name of a function or of a top-level binding, a name the unit defines (`u8`, `main`), or a spelling it keeps for itself under `oak_` (a helper, an escaped name; `90-backend.md`, "C identifier mangling"). The C stage reports the second kind |
| `OAK-F0109` | the marker's symbol is not a C identifier (a C keyword is not one), or the function has no single C ABI shape: not `pub`, a method, an extern binding (its foreign symbol is already its C name), or a generic template (export a concrete wrapper instead) |
| `OAK-C0602` | the marker's symbol is a function of the host that the generated C names: one its text binds by an assembler label or calls, one an extern binding of the standard library names, one the harness of a test build calls, or, in a hosted unit, one of the five a C compiler calls on its own. The C stage reports it, once the unit is written |

The parser rejects a marker that is not followed by a `pub` function
declaration (a value, a type, a private function). Symbols are program-unique
because the C linker has one namespace: the check runs over the elaborated
program, so exports of every reached package are compared together with the
root's implicit exports. A signature the header cannot represent (a string,
a closure) is rejected when the header is emitted, as for root exports
(§2.6).

**An export under a function of the host** (`OAK-C0602`). An export
defines its symbol in the program, and the linker has one namespace: a
unit that itself names a function of that symbol, meaning the host's, is
given the export. Three programs showed it. Each passed `oak vet`, built
with every command, and exited 7 where the same program under a symbol
nobody names exits 42:

- `export("write")`, in a program that writes through the host boundary,
  wrote nothing. The boundary binds the host's `write` by an assembler
  label, and the label was the program's function.
- `export("getentropy")` with the library's types left the buffer that the
  entropy shim fills as it was. The shim calls `getentropy` by name.
- `export("bzero")` with the library's types left an array of 8,192 bytes
  uncleared. No text of the unit names `bzero`: the C compiler calls it
  where the unit clears storage.

So an export is refused when its symbol is

- one the unit's text binds by an assembler label
  (`__asm__(OAK_HOST_LABEL("write"))`) or calls, an identifier that a
  parenthesis follows. The names are read off the emitted unit
  (`codegen/host_references.go`), which holds the host sections its
  program uses. No list of a host's functions is kept: a section added to
  the emitter is read by being emitted;
- one that an extern binding of a package of the standard library names
  (`objc_getClass`). An extern binding of the program's own packages is
  not the host's: it names the export (§2.9.1);
- in a test build, one the harness of `oak test` calls. The harness
  stands before and after the program in one C file and calls `fork`,
  `pipe`, `poll` and `waitpid` by name: `export("fork")` with the library's
  types, in a package whose one test passes, had the test reported as
  failing (`harness:missing-result`). The runner hands its text to the
  compilation, which reads it as it reads the unit; so does the export of
  a fuzz target's harness (`oak test --emit-fuzz-harness`), whose text
  calls `longjmp`;
- in a hosted unit, one of the five functions a C compiler may call on
  its own where a unit copies, fills or compares storage: `memcpy`,
  `memmove`, `memset` and `memcmp`, which GCC requires of every
  environment
  ([Language Standards Supported by GCC](https://gcc.gnu.org/onlinedocs/gcc/Standards.html)),
  and `bzero`, which Clang calls on macOS. A freestanding program is
  expected to provide the four, and may export all five.

The diagnostic stands at the export and shows the place of the unit that
names the symbol:

```text
error[OAK-C0602]: main.oak:5:21: export symbol "write" is a function of the host that the generated C calls
  = note: the generated C binds it at its line 11: extern ptrdiff_t oak_host_libc_write(int fd, const void *buf, size_t len) __asm__(OAK_HOST_LABEL("write"));
  = note: an export defines its symbol in the program, so a call through that binding would reach zq_own and not the host's write
  = help: export the function under a symbol the generated C does not call
```

Every command that generates C says it: `oak build` (with `--native` and
with `--emit-c` too), `oak run`, `oak test`, `oak install`, and the
prover's explorer, which compiles the program to run it. `oak vet` does
not. It generates no code and has no target, and which names a unit calls
is known once the unit is written; the same holds of the second kind of
`OAK-F0108` above, which the C stage reports.

The reading is of the unit's text, and the text is one for every target,
so the refusal is wider than the calls one target's object makes. It
refuses a symbol the text calls only in a branch that target's
preprocessor drops (on macOS: `free`, `getauxval`, `posix_memalign`, and
`syscall`, which is bound by a label for Linux on RISC-V), and a symbol the
text uses as a macro of a header or as a builtin of the C compiler
(`offsetof`, `signbit`, the vector intrinsics, `__builtin_trap`). Those
are names an export takes no call under. What the text cannot show is a
function the C compiler calls on its own that is not among the five.
`TestAnObjectImportsWhatItsUnitNames` holds both to the objects: it
compiles the feature units with the host's C compiler at every
optimization level, reads each object's symbol table, and requires every
symbol an object imports to be one the reading finds, one of the five,
one an extern binding names, or a name C reserves for the implementation
that the test lists for the host. `TestAnExportUnderANameTheUnitNamesIsRefused`
exports under every name the reading yields for a unit with every host
section and requires each refusal, and
`TestAnExportUnderAFunctionTheHarnessCalls` (`testrunner/`) runs a
package that exports `fork` and its twin.

Not refused: an export under a function that a header declares and that
neither the unit's text nor the C compiler calls (`sleep`, `alarm`). It
builds when its types are the library's (§2.9.1) and defines that symbol
for the link. Whether a program may do so is not settled.

#### 2.9.4 API snapshots

An explicit export is part of a package's public surface: the snapshot
(`82-package-semver.md`) records the symbol as the function's ABI identity
(`c-export <symbol>`), so renaming or removing an export is a major change
and adding a marker to a published function is classified as an ABI change
too — conservative, since a consumer linking the old symbol set is unaffected
by an addition, but the snapshot laws classify any ABI difference as major.

### 2.10 Calls through a foreign function pointer

Status: implemented (`c.Fn[...]`, `c.fn_at`, `OAK-F0113`, `OAK-B0122`;
`compiler/e2e_ffi_fnptr_test.go`). Motivated by ml roadmap D3: a `c.Ptr`
from `dlsym` invoked with a declared signature, so the runtime's dispatch
loop over compiled kernels can move out of Zig.

An extern binding (§2.3) names a symbol the linker resolves. A function
whose address is known only at run time — a kernel `dlsym` found in a
library `dlopen` loaded — has no symbol Oak can name. This section gives it
a **declared signature and a scope** instead, in the shape of §2.7: a
foreign pointer becomes a callable value for the extent of one unsafe block,
under a contract the program states, and for nothing else.

#### 2.10.1 The type and the form

`c.Fn[(params) -> ret]` is the type of a foreign function of the given
signature. Its parameter types and its return type obey exactly the extern
rule (§2.3, `OAK-F0101`): `c.*` types, proven-layout structs by value, and
`()` for the return. The type exists in one position only — the annotation
of a local binding, inside an `unsafe` block, that `c.fn_at` initializes:

```oak
dlopen: (path: c.Ptr, mode: c.Int): c.Ptr = c.extern("dlopen")
dlsym: (handle: c.Ptr, name: c.String): c.Ptr = c.extern("dlsym")

kernel_length: (text: []u8): u64 {
  handle: c.Ptr = dlopen(c.null(), c.Int(i32(2)))
  p: c.Ptr = dlsym(handle, c.String("strlen"))
  n: u64 = 0
  unsafe {
    strlen_at: c.Fn[(c.String) -> c.UInt64] = c.fn_at(p)
    n = u64(strlen_at(c.cstr(text)))
  }
  n
}
```

- `c.fn_at(p)` takes one `c.Ptr` and is admitted only inside an `unsafe`
  block, as the initializer of a named binding (`OAK-F0107`, the placement
  rule of `c.borrow`), and that binding must carry a `c.Fn` annotation
  (`OAK-F0113`): the annotation *is* the declared ABI, as an extern binding's
  signature is; Oak never infers a foreign signature.
- `c.Fn` anywhere else — a record field, a global, a parameter, a return
  type, an array element, a binding outside `unsafe` or without `c.fn_at` —
  is `OAK-F0113`. A foreign function pointer never crosses back into Oak
  semantics: it is not an Oak function value, cannot be captured, compared,
  stored, or passed to Oak code, and is dropped when its block ends.
- A signature naming a type that cannot cross the boundary (an Oak scalar,
  a view, a string) is `OAK-F0113` at that type.

#### 2.10.2 Calls

A call `f(args)` through a `c.Fn` binding is checked **exactly as a call to
an extern binding of the annotated signature**: the same argument forms
(`c.span_of`/`c.span_mut_of` §2.5.2, `c.cstr` §2.5.3, `c.argv_of` §2.5.6,
`c.out` §2.5.7, `c.null()`, `c.*` scalars, structs by value), the same
arity and type rules, the same borrow uses for the call's extent. The
backend lowers the binding to an opaque pointer and every call to a cast
and a call, `((ret (*)(params))f)(args)`, with each C spelling taken from
the same table extern prototypes use — so the cast is precisely the
prototype an extern binding of that signature would have declared, and no
program text reaches the generated C except through that table.

**Effects.** The effect checker (`60-effects-allocation.md`) cannot know
what a function at a run-time address does; a call through a `c.Fn` binding
is a call through a function value whose effects nothing declares, so a
function that `forbids` any effect and reaches such a call fails closed with
`OAK-E0103`, exactly as a call through an Oak function value does. A
declared-effects form for foreign pointers is deliberately not provided in
this increment.

#### 2.10.3 The contract, recorded

`c.fn_at` is a trust assumption of the same kind as `c.borrow`'s (§2.7): the
program asserts that the pointer is a function of the annotated signature,
callable for the block's extent. The borrow checker records it on every
binding as **`OAK-B0122`**, a warning with the recorded-assumption
treatment: `oak vet` and the REPL's `:obligations` list it, the strict
profile rejects the module unless its `oak.mod` says `admit OAK-B0122`
(`85-discipline.md` §7), and admitting the foreign-buffer contract
(`OAK-B0110`) does not admit this one — they are different claims about
different things. The one check the compiler can make it makes: `c.fn_at`
of a NULL pointer traps at the conversion, naming the Oak source position
as an assertion does, so a call through the binding never dereferences NULL.

The interpreter rejects `c.fn_at` (it has no foreign code to call), as it
rejects every native-only form (§4).

### 2.11 Target constants

Status: implemented (`c.const`, `OAK-F0114`; `compiler/e2e_ffi_const_test.go`;
`stdlib/timenative.oak` was the first consumer, until wasi-libc's pointer-typed
`clockid_t` moved it to code-generator shims, `90-backend.md` §2a). Motivated by oak #211 and
ml roadmap D6: the runtime-in-Oak touches `CLOCK_MONOTONIC`, `O_RDONLY`,
`SEEK_SET`, `EINTR`, `PROT_READ`, the signal numbers — values a C header
defines and every target defines differently.

A **target constant** is a top-level binding whose value is a C constant
the target's headers define:

```oak
CLOCK_REALTIME: c.Int = c.const("CLOCK_REALTIME", "<time.h>")
CLOCK_MONOTONIC: c.Int = c.const("CLOCK_MONOTONIC", "<time.h>")
clock_gettime: (id: c.Int, ts: c.Ptr): c.Int effects { Os.Syscall } = c.extern("clock_gettime")
Timespec: type = struct { sec: i64, nsec: i64 }

monotonic_nanos: (): i64 {
  ts: Timespec = Timespec { sec: i64(0), nsec: i64(0) }
  r: c.Int = clock_gettime(CLOCK_MONOTONIC, c.out(ts))
  i32(r) != i32(0) ? { i64(0) } | { ts.sec * i64(1000000000) + ts.nsec }
}
```

Oak never learns the value. The C backend emits the identifier and the C
compiler resolves it for the target it compiles for — `CLOCK_MONOTONIC` is 1
on Linux and 6 on Darwin, and the same Oak source is right on both. What Oak
checks is the shape, and the shape is what makes the emission injection-free.

#### 2.11.1 The form

- `NAME: c.T = c.const("IDENTIFIER", "HEADER")` is admitted **only as a
  top-level binding with an explicit `c.*` integer annotation** — `c.Int`,
  `c.UInt`, `c.Int32`, `c.UInt32`, `c.Int64`, `c.UInt64`, `c.Long`,
  `c.ULong`, `c.Size`. A local binding, an expression position, an Oak
  type, `c.Ptr`, or `c.String` is `OAK-F0114` (pointers and strings are not
  constants a header spells; floats have no boundary constants in this
  increment).
- The identifier is a string literal satisfying the C identifier grammar
  of `OAK-F0102` (`[A-Za-z_][A-Za-z0-9_]*`); the header is a string literal
  spelled `<name.h>`, `<dir/name.h>`, or `"name.h"` — identifier characters,
  dots, hyphens, and slashes, no `..` segment. Anything else is `OAK-F0114`.
  Both are re-validated in the backend before they reach the generated
  source, as extern symbols are.
- The binding is read-only: assignment to it is `OAK-F0114`. It is **not a
  compile-time constant for Oak**: a later global initialized from it is the
  ordinary `OAK-T0501` case (a C `static const` is not a constant
  expression either), and the layout builtins do not fold it.
- Reading it is ordinary safe Oak — a `c.Int` value that converts through
  the §2.2 rows or passes at a `c.Int` extern parameter, as above.

#### 2.11.2 What the backend emits

At the head of the generated C, before every other header, the program's
distinct target-constant headers are included, preceded by a POSIX.1-2008
feature-test macro when none is defined (strict `-std=c99` builds on glibc
otherwise withhold `clock_gettime` and the `CLOCK_*` identifiers from
`<time.h>`); a freestanding build (`OAK_FREESTANDING`, or a non-hosted
compiler) fails with an `#error`, because a target constant needs the
target's headers. Each constant is a file-scope
`static const int oak_const_NAME = IDENTIFIER;` — the initializer is the
header's definition, a constant expression on the target; the `oak_const_`
prefix keeps the binding clear of the identifier itself, which on Darwin is a
macro over an enumerator.

A foreign header may declare functions the program also binds with
`c.extern` — `<time.h>` declares `clock_gettime`, `<fcntl.h>` declares
`open` — with its own types. The binding's declaration never meets the
header's: **every extern binding is declared under Oak's own identifier,
bound to the symbol by an assembler label** (§2.3), in a program with
target constants as in any other:

```c
extern int oak_extern_clock_gettime( int id, void * ts ) __asm__(OAK_EXTERN_LABEL(clock_gettime));
```

Every call names `oak_extern_clock_gettime`. The prototype Oak asserts is
unchanged, the header's declaration stands beside it untouched, and the
linker still binds the one symbol.

#### 2.11.3 Elsewhere

The interpreter rejects `c.const` (it has no target whose headers define the
value, §4). The Lean extraction renders the binding as an `opaque` constant
of the `c.*` scalar's Lean type (`95-extraction.md` §3): a theorem about a
function that reads it holds for every value, which is exactly the claim the
program makes. A target constant carries no effect and records no
assumption — the trust it asks for is the extern rule's (§2.3): that the
named header defines the named identifier with the annotated type is the
author's assertion, checked by the C compiler as far as C checks it (an
undefined identifier fails the build; a wrong width converts silently, as a
wrong extern prototype would).

### 2.12 Objective-C message sends

Status: implemented (`c.msg_send`, `OAK-F0115`, `OAK-B0122`;
`compiler/e2e_ffi_objc_test.go`; `stdlib/objc.oak`). Motivated by ml
roadmap D5: Metal in Oak — device, library, pipeline, encoder, dispatch,
sync — is seven hundred lines of Objective-C message sends, and every one
of them is a call to `objc_msgSend` under a signature the caller knows and
the runtime does not check. Zig spells that as a cast of `objc_msgSend` to
a function pointer type; this section gives Oak the same thing with the
signature checked at the call, and nothing more. Oak learns no
Objective-C: a class, an instance, and a selector are opaque `c.Ptr`
values, resolved by the runtime's own functions (`objc_getClass`,
`sel_registerName`, ordinary externs the `objc` package declares), and
every send states its own ABI.

#### 2.12.1 The form

```oak
import("objc")

length_of: (text: []u8): u64 {
  string_class: c.Ptr = objc.objc_class(str_bytes("NSString\0"))
  alloc: c.Ptr = objc.objc_sel(str_bytes("alloc\0"))
  init_utf8: c.Ptr = objc.objc_sel(str_bytes("initWithUTF8String:\0"))
  length: c.Ptr = objc.objc_sel(str_bytes("length\0"))
  n: u64 = 0
  unsafe {
    fresh: c.Ptr = c.msg_send[() -> c.Ptr](string_class, alloc)
    s: c.Ptr = c.msg_send[(c.String) -> c.Ptr](fresh, init_utf8, c.cstr(text))
    n = u64(c.msg_send[() -> c.UInt64](s, length))
  }
  n
}
```

`c.msg_send[(params) -> ret](receiver, selector, args...)` is a call and
only a call: the bracket carries a boundary function type — the one place a
function type appears in expression position, and the parser reads it with
the type grammar — and the parenthesized list starts with the receiver
(`id`) and the selector (`SEL`), both `c.Ptr`, followed by exactly the
declared arguments.

- The bracketed signature obeys the extern rule (§2.3, `OAK-F0101`) as a
  `c.Fn` signature does (§2.10): `c.*` types and proven-layout structs by
  value for the parameters, those or `()` for the return; a type that
  cannot cross the boundary is `OAK-F0113` at that type. A struct return by
  value (`NSRange`, `MTLSize`) is admitted, because on arm64 it comes back
  through the same entry point (below).
- The call is checked **exactly as a call to an extern binding of type
  `(c.Ptr, c.Ptr, params) -> ret`**: the same argument forms (`c.span_of`,
  `c.cstr`, `c.argv_of`, `c.out`, `c.null()`, scalars, structs), the same
  arity and type rules, the same borrow uses for the call's extent. The
  receiver and the selector are the two leading pointers; there is no
  Oak-side notion of which class answers which selector.
- `c.msg_send` is admitted only inside an `unsafe` block (`OAK-F0115`), only
  as the callee of a call; the bracket must be a function type and the call
  must name at least the receiver and selector (`OAK-F0115`); `c.msg_send`
  without its bracket is `OAK-F0115` with the form spelled out.
- **arm64 only, in this increment.** On arm64 every message goes through
  `objc_msgSend` itself; other Objective-C targets route struct returns
  through `objc_msgSend_stret` and floating-point returns through
  `objc_msgSend_fpret`, and this form does not select among them. The
  backend emits an `#error` for any other target, so a program that sends
  messages fails to build rather than misdispatching; the receiver-and-
  selector prefix and the checked signature are target-independent, so
  lifting the restriction is a backend change alone.

#### 2.12.2 Lowering

The backend declares the runtime's entry point once per program that sends
messages, with no prototype — `extern void objc_msgSend(void);` — and
lowers every send to a cast and a call:

```c
(( uint64_t (*)( void *, void * ) )( objc_msgSend ))( s, length )
(( void * (*)( void *, void *, const char * ) )( objc_msgSend ))( fresh, init_utf8, oak_cstr_u8( text, "main.oak", 12 ) )
```

Each C spelling comes from the same table extern prototypes use, so the cast
is precisely the prototype an extern binding of `(c.Ptr, c.Ptr, params) ->
ret` would have declared. The receiver, the selector and the arguments are
evaluated once each, in the order written, and each may be any expression
of its type, another send among them: `[[NSString alloc]
initWithUTF8String:]` is one send whose receiver is a send
(`90-backend.md` §15). The runtime library itself is not a link input
Oak names: the framework the module declares (`framework Foundation`,
`framework Metal`; `83-modules.md` §4.6) brings `libobjc` with it. A program
without message sends emits no mention of `objc_msgSend`.

#### 2.12.3 The contract, recorded

A send asserts that the selector's implementation on that receiver has the
bracketed signature — the same kind of claim `c.fn_at` makes about a pointer
(§2.10.3), made per call rather than per binding. The borrow checker records
every send as **`OAK-B0122`**, worded for the selector, with the
recorded-assumption treatment: `oak vet` and `:obligations` list it, the
strict profile rejects the module unless its `oak.mod` says `admit
OAK-B0122` (`85-discipline.md` §7), and the one admission covers both forms
because they are the one claim — a foreign function of a declared
signature — while `admit OAK-B0110` covers neither. The effect checker
treats a send as a call through a function value whose effects nothing
declares: a function that `forbids` any effect and reaches one fails closed
with `OAK-E0103` (`60-effects-allocation.md`). The runtime's nil-receiver
rule (a message to NULL returns zero) is the runtime's; Oak does not check
the receiver.

The interpreter rejects `c.msg_send` (it has no Objective-C runtime, §4),
before evaluating the arguments. The Lean extraction fails closed on it, as
on every foreign call (`95-extraction.md` §4).

#### 2.12.4 The `objc` package

`stdlib/objc.oak` (`import("objc")`, Darwin-only, library package) declares
the runtime's lookups as ordinary externs and wraps them for Oak bytes:
`objc_class(name)` (`objc_getClass` over `c.cstr` of a NUL-terminated view)
and `objc_sel(name)` (`sel_registerName`). It deliberately models nothing
else: no class hierarchy, no method signatures, no retain/release policy —
those are the sender's, stated at each `c.msg_send`. Metal itself is not
attempted here; `compiler/e2e_ffi_objc_test.go` drives Foundation
(`NSString` length, `NSNumber` round trip, an `NSRange` returned by value
through `NSValue`) as the acceptance case.

## 3. The abstract assembly interface

### 3.1 Shape

Each architecture is a compiler-known library of **instruction functions**
(`arm64` today; `x64`, `rv64` reserved — the `rv64` *assembler* lane of
`94-assembler.md` §9 is landed, its instruction-function library is not). An instruction function:

- has an ordinary Oak type over fixed-width Oak integers — no `c.*` types,
  no pointers, no flags registers;
- is **total**: its result is defined for every input, using the
  architecture's own totalization where the instruction has one (ARM `CLZ` of
  zero is the operand width, and so is Oak's);
- is semantically specified in Lean (`Oak.Intrinsics`) and implemented three
  ways that must agree: the interpreter (Go), the target lowering (the real
  instruction), and the portable lowering (a branch-free C sequence).

This is the Go position: one abstract machine the programmer targets, with
per-backend realizations. Raw inline assembly, if ever admitted, will be a
separate unit form (an `asm` translation unit with a pseudo-register calling
contract, like Go's `.s` files) — never inline in Oak function bodies. That
unit form is a design direction, not part of v1.

### 3.2 v1 AArch64 catalog

| Function | Type | Instruction | Semantics |
| --- | --- | --- | --- |
| `arm64.rev32` | `(u32) -> u32` | `REV` | reverse the 4 bytes |
| `arm64.rev64` | `(u64) -> u64` | `REV` | reverse the 8 bytes |
| `arm64.rbit32` | `(u32) -> u32` | `RBIT` | reverse the 32 bits |
| `arm64.rbit64` | `(u64) -> u64` | `RBIT` | reverse the 64 bits |
| `arm64.clz32` | `(u32) -> u32` | `CLZ` | leading zeros; `clz32(0) = 32` |
| `arm64.clz64` | `(u64) -> u64` | `CLZ` | leading zeros; `clz64(0) = 64` |
| `arm64.cnt32` | `(u32) -> u32` | `CNT` + `ADDV` | population count; `cnt32(0) = 0` |
| `arm64.cnt64` | `(u64) -> u64` | `CNT` + `ADDV` | population count; `cnt64(0) = 0` |
| `arm64.rorv32` | `(u32, u32) -> u32` | `RORV` | rotate toward the low end by the count modulo 32 |
| `arm64.rorv64` | `(u64, u64) -> u64` | `RORV` | rotate toward the low end by the count modulo 64 |
| `arm64.umulh` | `(u64, u64) -> u64` | `UMULH` | the high word of the 128-bit unsigned product |

Laws proven in `Oak.Intrinsics`: `rev` and `rbit` are involutions that
preserve width; `clz` is bounded by the width, hits the width exactly at
zero, and is zero exactly when the top bit is set; `popcount` is bounded
by the width, zero on the zero word, the width on the all-ones word, and
complementary under bitwise not (`popcount_not`: the free-bit count
`cnt64(^word)` is `64 - cnt64(word)`, the allocator bitmap law).
`umulh a b` is `⌊a · b / 2^64⌋`: it and the wrapping product are the two
words of the product over the naturals (`umulh_mul`), it commutes, and it
is zero against 0 and 1. `rorv` is `BitVec.rotateRight`, which reduces its
count modulo the width as the instruction does (`rorv32_mod`,
`rorv64_mod`), and is the identity at zero.

There is no carry row. `ADCS` and `SBCS` read and write the carry flag, and
an instruction function is a function of Oak integers with no flags
register; a carry chain is therefore not expressible as a call, and
`bits.add_carry` and `bits.sub_borrow` have no instruction function to
equal (`74-bits.md` §3).

### 3.3 Lowering

On an AArch64 C target the backend emits the instruction via a
`static inline` helper with inline assembly, so the guarantee is the
instruction itself. On every other target it emits a portable C99 sequence:
`__builtin_bswap` for `rev`, a guarded `__builtin_clz` (the guard supplies
the total `clz(0) = width` case the builtin leaves undefined),
the SWAR sequence for `cnt`, and the branch-free swap network for
`rbit`. `cnt` is the one row whose instruction form is not inline
assembly: AArch64 has no scalar population count — `CNT` counts the byte
lanes of a vector register and `ADDV` sums them — and the backend emits
the compiler's own `__builtin_popcount`, which lowers to exactly `fmov`,
`cnt`, `addv`, `fmov`, so that a loop over a bitmap is still widened across
lanes; an inline-assembly form pinning a vector register serialized the
scan at half the speed of the SWAR loop (`benchmarks/kernels`). Both lowerings are exercised by the
executable test suite; the interpreter implementation is the third witness.
The portable `rorv` is the shift pair with both counts masked below the
width; the portable `umulh` is the product by 32-bit halves, which needs
no integer wider than its operands and so builds for 32-bit targets
without a 128-bit type.

The native AArch64 lane (`94-assembler.md` §9) lowers each row to the
instruction itself, `cnt` to `fmov`, `cnt`, `addv`, `umov`, and expands a
function whose body is one expression over these rows at its calls
(`94-assembler.md` §9.as). The verifier reads a call as the term its ISA
lowering gives the instruction, so a natively lowered body that calls a
row is compared with its Oak body term for term.

## 4. Interpreter semantics

The interpreter implements every intrinsic (via checked host operations) so
`arm64.*` programs run identically under interpretation and compilation.
Extern bindings are **not callable** under interpretation: evaluating a call
to one is a diagnosed error, because the interpreter has no foreign world to
call into. Programs that need the boundary are native-backend programs.
