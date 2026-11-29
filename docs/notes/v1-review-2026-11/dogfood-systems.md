# dogfood-systems: Oak used as an embedded and systems programmer would use it

Reviewer `dogfood-systems`. Snapshot `specification` @ `6152059b` (`$OAK`); every
reproduction re-run with `$OAK_HEAD` (`40d236d3`) on an empty build cache
(`bugs/recheck.sh`). Host: darwin/arm64, load average 190 to 300 during the whole
session, so absolute times are inflated; ratios are what to read.

`$WORK` below is
`probes/dogfood-systems`.

## Summary

Five programs were built from the user-facing documents alone, and all five work:
a DNS header-and-question codec with 8 tests and 15 theorems, a generic ring
buffer, a block allocator and an intrusive list over caller storage, C interop in
both directions, the codec running on an emulated Cortex-M3 and on AArch64 `virt`,
and verified builds for `linux/arm64` and `darwin/arm64`.

Getting there took a workaround for each defect in section 3. The most serious:

- **The default C backend silently miscompiles a natural idiom**
  (`n: u32 = f() ? | .Ok(n) => n + u32(1) | .Err(e) => u32(0)` leaves `n` at 0).
  The native and verified lanes compute the right value, and `oak prove` decides a
  theorem that the default executable violates (finding 1, 2).
- **The proof workflow stops at `Result`.** Scalar functions, records of scalars,
  owned arrays and spans of local arrays decide in about two seconds for fifteen
  theorems. Anything that touches a `Result[T, E]` or `Option[T]` value is `open`
  at 32 bits, and its Lean projection is false as stated (finding 5). The native
  verifier shows the same boundary: one label walker is *proven* in 1 s returning
  `u32` and only *witnessed* after 7 to 16 s returning `Result` (finding 6).
- **"Embedded" holds for `freestanding/arm64` through the C lane and not yet
  elsewhere.** Cortex-M objects build and run, but Oak has no MMIO, no interrupt
  control and no vector table there; an image linked by Oak's own linker can touch
  no device at all (findings 7, 10, 11, 21).

Decisions that cannot be changed after a freeze: the storage of `Bool` in records
(a 4-byte C `enum` today), where `Option`/`Result` come from in a module package,
the `c.*` conversion table, the generated header's shape, and what `decided`
promises about the executable (section 4).

## 1. Scope covered

**Read (user-facing only):** `README.md`, `TOUR_OF_OAK.md`, `book/` (layout,
values and places, intrusive, memory order), `docs/spec/10-syntax.md`,
`40-records.md`, `65-machine-memory.md`, `92-ffi.md`, `94-assembler.md` §1 to §7,
`96-aarch64-mmio.md` §1 to §2, `125-verification.md` §1 to §3, `76-bytes.md`,
`78-endian.md`, `83-modules.md` §4.6 and §9, `90-backend.md` §2a, `docs/targets.md`,
`testrunner/README.md`, `stdlib/README.md` (ring, intrusive, host), `examples/`.

**Compiler source read four times** (the assignment counts each as a
documentation failure; two of them are):

| Read | Why | Documentation failure? |
| --- | --- | --- |
| `parser/return.go:37` | to confirm why `return` in a loop fails in a module (finding 3) | no: a bug, the docs are right |
| `borrowchecker/derived_borrow_test.go:245` | the spec says disjoint sub-spans coexist and mine were rejected (finding 14) | **yes**: the spec does not say only bare literals count |
| `asm/loops.go:5119` | to check whether "exceeded its budget" depends on machine load (it does not: counters) | **yes**: the budget and how to raise it are undocumented |
| `buildcache/buildcache.go` header | `$OAK_HEAD` reported `(cached)` for a snapshot build; the key covers the emitted C, so this is correct | no |

**Built and ran:** everything in section 9. Tests: 20 pass (8 + 5 + 4 + 3) at the
snapshot and at head. Theorems: 26 stated, 17 decided, 6 open, 3 refuted as
intended.

**Not reached:** `freestanding/riscv64` and `riscv32`, `linux/riscv64`; `oak fmt`,
`oak doc`, the LSP; atomics beyond one ISR counter; `oak test --target`;
`--emit-fuzz-harness`. Linux executables were built and inspected but not run (no
user-mode QEMU). The newest `specification` (`639a30f1`) was read, not run.

## 2. What is solid (only what I exercised)

- **Freestanding objects have no libc dependency.** `freestanding/arm64`: the only
  undefined symbol is the weak `oak_host_write`. `freestanding/arm`: that plus
  `__aeabi_memclr4`. Both build in about 1.5 s through zig. The Cortex-M3 firmware
  (7,212 bytes of text with my 62-line startup) printed `dns: ok` on
  `qemu-system-arm -M mps2-an385` at the first attempt.
- **`oak prove` on scalar and array code is fast and its refutations are useful.**
  `oak prove dns`: 13 decided, 1 open, 1 refuted in 2.2 s. The refutation of my
  planted bug reads `refuted pad4_never_shrinks: counterexample n=4294967294`. Two
  writes at a symbolic `u32` offset through a span of a local array, read back
  through a view, decide at the bit level (`put_get_disjoint`, 20,169 BDD nodes).
- **The certificate rung works end to end**: `--solver sat` re-decides the package
  with LRAT certificates "checked in Go and in Oak" in 3.7 s.
- **`oak test`**: unit, property, model-based and fuzz tests worked first time;
  20,000 fuzz cases in 17 s with `--workers 4`; `--sanitize` found nothing in 4,000
  property cases.
- **The borrow checker rejected six aliasing and escape probes** (two overlapping
  blocks, use of a suspended parent, an escaping span, a span stored in a plain
  record, a span beside a view, a span stashed in a global) with usable messages
  (`OAK-B0108`, `B0107`, `B0109`, `B0105`, `B0101`), and a region-parameterised
  record (`Cursor[R]` holding `Span[u8, R]`) is accepted. The seventh probe, two
  constant halves of one span, is finding 14.
- **Generics with const capacity** (`Ring[T, N: u32]`, `List[T, N: u32]`) and
  phantom-typed handles work; a `Handle[Timer]` passed to a `List[Task, 4]` is
  rejected ("type parameter T bound to both Task and Timer").
- **FFI basics**: a packed 12-byte record returned by value from C, an
  out-pointer, a view and a span crossing the boundary, `link native/cdns.o` in
  `oak.mod`, and `export("symbol")` called from a C `main` all worked first time.
- **`--verified` on pure functions**: 12 bodies proven, a Mach-O or static ELF
  written by Oak's own linker in about 1.4 s, fresh verification, no C compiler.
  Its refusal message is grouped by reason and names each body.
- **Typed MMIO on AArch64** compiles to exactly one `str w9, [x8]`.
- **`OAK-T0701`** ("unsigned `+` on u32 inside an ordering guard wraps before the
  comparison") caught a real guard in my label walker.
- **Emitted C is readable, and clang's output for it is tight**: the label
  walker's loop is 23 Thumb-2 instructions (47 for the function), with the
  redundant bounds check eliminated and the constants folded.

## 3. Findings

Status is CONFIRMED unless marked. "Head" means `$OAK_HEAD` on an empty cache.

### 1. The C backend miscompiles a match whose payload binder has the name of the binding it initializes

**critical** (miscompile from safe code, no diagnostic). CONFIRMED, reproduces at
head.

```oak
import(std)

get: (x: u32): Result[u32, u32] = x > u32(100) ? .Err(x) | .Ok(x)

main: (): i32 {
  n: u32 = get(u32(41)) ? | .Ok(n) => n + u32(1) | .Err(e) => u32(0)
  n == u32(42) ? 0 | 1
}
```

```
$ oak build -o a shadow_same_type.oak && ./a; echo $?          -> 1   (--opt 0 and --opt 1)
$ oak build --native   -o a shadow_same_type.oak && ./a; echo $? -> 0
$ oak build --verified -o a shadow_same_type.oak && ./a; echo $? -> 0
```

Emitted C: the arm declares a second `n`, and the assignment goes to it.

```c
u32 n = 0;
if ( oak__scrutinee_16.tag == oak_Result_u32_u32_tag_Ok ) {
  u32 n = oak__scrutinee_16.payload.Ok;
  n     = oak_add_u32( n, ((u32)( 1 )) );      /* writes the inner n */
}
```

When the two types differ the C compiler happens to refuse
(`assigning to 'oak_Pair' from incompatible type 'int'`), so the defect is silent
exactly when it type-checks in C. A payload named after an *earlier* local is
accepted and correct (`bugs/match-shadow/t1003.oak` exits 0), so the checker
allows a payload to shadow; only the binding under initialization breaks. I wrote this line three times in my first test
file; it is what a Rust programmer writes (`let n = match r { Ok(n) => n, .. }`).

Newer `specification` has `b1bf37ab` (#834), which hoists a scrutinee that its own
payload shadows. Its tests cover `b ? | .Full(b) => b` and not a declaration
shadowed by a payload, and the diff does not rename the payload or the
destination. Whether it fixes this case is SUSPECTED not; I did not run that
commit.

### 2. A `decided` theorem says nothing about the default executable

**high** for the v1 direction. CONFIRMED, reproduces at head.

```oak
import(std)

get: (x: u8): Result[u8, u8] = x > u8(100) ? .Err(x) | .Ok(x)

bump: (x: u8): u8 {
  n: u8 = get(x) ? | .Ok(n) => n + u8(1) | .Err(e) => u8(0)
  n
}

bump_law: theorem (x: u8) { !(x <= u8(100)) || bump(x) == x + u8(1) }

main: (): i32 = bump(u8(41)) == u8(42) ? 0 | 1
```

```
$ oak prove proved_but_wrong.oak            -> decided   bump_law: all 256 cases      (exit 0)
$ oak build -o a proved_but_wrong.oak && ./a; echo $?   -> 1
$ oak prove --witness proved_but_wrong.oak  -> refuted   bump_law: the compiled program disagrees with the interpreter (all 256 cases)
```

`--witness` is the only link between a verdict and the C lane. It is off by
default, and it covers exhaustively decided theorems only: in my package the nine
bit-level verdicts were never run in the compiled program. For a `--verified`
build the per-body equality proof closes the gap; for the default build nothing
does. A user who reads "decided" will assume it describes the binary they ship.

### 3. `return` inside `while` is rejected in every module package

**high**. CONFIRMED, reproduces at head. Works in a single file without a
`package` clause; `10-syntax.md` §2e uses exactly this shape as its example.

```oak
package p

pub find: (v: []u32, want: u32): u32 {
  i: u32 = u32(0)
  while i < len(v) {
    v[i] == want ? { return i }
    i = i + u32(1)
  }
  len(v)
}
```

```
error[OAK-M0108]: 3:38: .../p/p.oak: identifier "return.value" contains the reserved sequence .
error[OAK-M0108]: 3:38: .../p/p.oak: identifier "return.done" contains the reserved sequence .
```

The lowering's own locals (`return__value`, `return__done`, `parser/return.go:37`)
trip the module loader's rule against `__`, and the message prints `.` where the
sequence was. I rewrote two loops with a result variable and `break`.

### 4. A top-level `static_assert` over a layout builtin makes `oak prove` refuse the package

**high**: layout assertions and theorems are the two things a wire-format author
writes in one file. CONFIRMED, reproduces at head, every `--solver`.

```oak
P: type = struct(packed) { a: u8, b: u16 }
static_assert(size_of[P]() == u32(3))

t: theorem (x: u8) { x + u8(0) == x }
```

```
$ oak prove toplevel.oak
oak prove: prove: loading the program in the interpreter: size_of is compile-time layout introspection; unavailable in the interpreter
(exit 2)
```

The same assertion inside a function body is accepted (`decided t: all 256
cases`), which is the workaround I used (`dns.layout_claims`). `40-records.md`
§6b does say the layout builtins are unavailable in the interpreter; it does not
say that a package using them at top level cannot be proved, and the two
placements behave differently.

### 5. The bit-level decider stops at `Result`, `Option`, record equality and generic records; the Lean fallback is false as stated

**high** for the v1 direction. CONFIRMED.

The theorem I wanted first:

```oak
header_round_trip: theorem (h: Header) {
  buf: [12]u8
  wrote: Bool = encode_header(span(&buf), h) ? | .Ok(n) => n == u32(12) | .Err(e) => false
  back: Bool = decode_header(view(&buf)) ? | .Ok(d) => d == h | .Err(e) => false
  !(h.opcode < u8(16) && h.rcode < u8(16)) || (wrote && back)
}
```

```
open  header_round_trip: the domain exceeds 65536 cases; stated for Lean (bit-level: the body contains a match scrutinee outside the subset)
```

What each reformulation reported:

| Shape | Verdict detail |
| --- | --- |
| `r: Result[u32, Error] = f(...)` then match on `r` | `the body contains a local of type Result[u32, Error]` |
| `o: Option[u16] = g(...)` | `the body contains a local of type Option[u16]` |
| `d: Header = of_bytes(b)` then `d == h` | `the body contains the aggregate d in scalar position` |
| `of_bytes(bytes(h)) == h` | `a call to header_of_bytes returning Header in scalar position` |
| `_ = encode_header(span(&buf), h)` | `an expression statement before the end of a block` |
| local `[1]Ring[u8, 4]` | `the body contains a local of type [1]Ring[u8, 4]` |
| parameter `start: R[u8, 4]` (a generic record instance) | `parameter start: R_u8_4 is not a declared record` |
| a monomorphic `Parsed: type = \| Good: u16 \| Bad: u32` returned and matched | **decided** (8,852 BDD nodes) |
| field-by-field comparison of two `Header` values | **decided** (169 BDD nodes) |

So I split the codec into a pure core over `[12]u8` and thin `Result` wrappers, and
proved the core in both directions (`header_core_round_trip`,
`header_bytes_canonical`: every 12 bytes whose reserved bits are zero). The wrappers, which are the public
API, stay unproved. `endian.read_u16_be` returns `Result`, so the standard
library's own codecs cannot appear in a decidable theorem either.

The Lean rung does not rescue the open theorem. The projection states it for every
fuel:

```lean
def encode_header.loop1 ... : Nat → Option (Array UInt8 × UInt32)
  | 0 => none
  ...
theorem header_round_trip_holds (h : Header) (fuel : Nat) : header_round_trip h fuel = some true := by
```

Both functions loop, so the statement is false at `fuel = 0`.
`oak prove --lean out.lean --check` (Lean 4.33.1, 2 min 33 s) reported
`(Lean: The prover found a potentially spurious counterexample:)`, cut off after
the colon. `95-extraction.md` line 72 fixes this statement shape, so a theorem
whose body reaches a `while` cannot be awarded `proved` by `--check`.

### 6. Native verification: `Result` turns a 1-second proof into a slow non-proof, and `--verified` refuses a realistic parser

**high** for the v1 direction. CONFIRMED, two fresh runs each
(`05-verified/loop-cost/`).

| Same label walker, `--native --verify-fresh` | Wall | Verdict |
| --- | --- | --- |
| returns `u32` | 1.19 s, 0.82 s | `proven equal to its Oak body at the bit level — data-dependent loop coupled inductively` |
| returns `Result[u32, ScanError]` | 15.7 s, 7.1 s | `agrees with its Oak body on 368 concrete inputs (evidence, not proof: the coupling search exceeded its budget)` |

The whole DNS codec, fresh:

| Program | `--native` darwin | `--verified` darwin | `--native` linux | `--verified` linux | Bodies |
| --- | --- | --- | --- | --- | --- |
| pure core (12 bodies) | 1.70 s | 1.47 s, built | 2.22 s | 1.38 s, built | 12 proven |
| full codec (22 bodies) | 64.3 s | 99.2 s, refused | 99.0 s | 94.7 s, refused | 18 proven, 3 witnessed, 1 left to C |
| ring + pool (16 bodies) | 12.7 s | 12.4 s, refused | 19.8 s | 12.2 s, refused | 12 proven, 1 witnessed, 2 trusted, 1 left to C |

```
oak build: verified profile: 5 bodies are not proven (docs/spec/94-assembler.md §9):
  witnessed: root trap-domain obligation around the loops is not proven (2): dns.decode_question, dns.encode_question
  left to the C backend: identifier wrote (1): main
  proven, resting on a callee that is not proven (1): dns.encode_query (via dns.encode_question)
  witnessed: the coupling search exceeded its budget (1): dns.scan_name
```

The list is good; what to do about it is not stated anywhere. There is no flag to
raise the budget, "identifier wrote" does not say that a payload binder of a
`Result` with a payload-carrying error is the obstacle, and neither function in
the first line contains a loop. Library operations do verify (`ring.push`,
`ring.pop`, `pool.alloc`, `pool.free`, each "and the span memory it writes"), but
any caller holding a `[*]Ring[u8, 4]` local is `trusted`, so a verified library
cannot be used from a verified program.

### 7. A static placed with `(section: "...")` is dropped at the default optimization level

**high** for embedded use: silent, and the feature exists for memory another party
reads. CONFIRMED, reproduces at head, on `freestanding/arm` and `freestanding/arm64`.

```oak
window: [8]u32 (section: ".shared")

publish: (v: u32): () {
  window[0] = v
  window[1] = v + u32(1)
}

main: (): i32 {
  publish(u32(0xC0DE))
  0
}
```

```
$ oak build --target freestanding/arm64 -o window.o window.oak
$ llvm-objdump -h window.o | grep -c shared          -> 0
$ oak build --opt 0 --target freestanding/arm64 ...  -> .shared  00000020
```

Emitted: `__attribute__((section(".shared"))) static oak_arr_u32_8 window = {0};`.
A `static` object that is only written is dead to the C compiler, so the object
and both stores disappear. A table that is only read is folded the same way
(`table: [4]u32 (section: ".isr_data") = ...`: no section). `65-machine-memory.md`
presents this clause as "the surface a ring or grant window needs to live exactly
where a stage-2 mapping expects it".

### 8. `==` on a value of a generic ADT instance is accepted by the checker and fails in the C compiler

**high** (an accepted program does not build). CONFIRMED, reproduces at head.
Spec versus implementation: `30-adts-patterns.md` §14 lists "a generic
instantiation" among the comparisons refused with `OAK-T0601`; the checker does
not refuse it.

```oak
import(std)

first: (v: []u8): Option[u8] = len(v) == u32(0) ? .None | .Some(v[0])

main: (): i32 {
  empty: [0]u8
  got: Option[u8] = first(view(&empty))
  got == .None ? 0 | 1
}
```

```
program.c:16541:14: error: invalid operands to binary expression ('oak_Option_u8' (aka 'struct oak_Option_u8') and 'oak_Option_u8')
```

The same with a user `Maybe[T]`. A monomorphic `MaybeByte` builds and runs. The
specified refusal would make `opt == .None` illegal for the standard `Option`,
which is the comparison every user writes first; the better fix is to emit the
equality function for the instantiation.

### 9. A pattern match in operand or argument position is emitted as a comment

**high** (an accepted program does not build). CONFIRMED, reproduces at head.

```oak
import(std)

half: (x: u32): Option[u32] = (x & 1) == u32(0) ? .Some(x / u32(2)) | .None

main: (): i32 {
  sum: u32 = u32(100) + (half(u32(8)) ? | .Some(v) => v | .None => u32(0))
  sum == u32(104) ? 0 | 1
}
```

```
program.c:16498:71: error: expected expression
 16498 |     u32 sum   = oak_add_u32( ((u32)( 100 )), ( /* match expression */ ) )  ;
```

Also as a call argument (`twice(half(8) ? ...)`). A Bool conditional in the same
position works.

### 10. No device access outside the AArch64 C lane

**high** for the "embedded" claim. CONFIRMED.

- `freestanding/arm` (and, by the same guard, every non-AArch64 target): the typed
  MMIO surface is `#error "arm64 MMIO register construction requires an AArch64
  target"`, reported as a C preprocessor error, not an Oak diagnostic. This is the
  specified behavior (`96-aarch64-mmio.md`; the book: "fails closed"), so it is a
  gap, not a defect: there is no other way to reach a register. On Cortex-M the
  UART in my demo is C (`board/startup.c`).
- `freestanding/arm64` with Oak's own linker: `main left to the C backend (the
  instruction function arm64.mmio_write_wo_u32)`, then `a natively linked program
  lowers every body`. Externs are refused too (`host__oak_uhost_uwrite is an
  extern binding to oak_host_write_call; a natively linked program has no C to
  provide it`), and there are no writable globals. An `oak-image` can therefore
  compute a value and report it through semihosting, and nothing else.
- `freestanding/arm64` through the C lane works: the same 19-line Oak program,
  14 lines of startup assembly and an 11-line linker script print `oak: ok` on the
  PL011 of `qemu-system-aarch64 -M virt`.

### 11. `Bool` is a C `enum` in record layout: four bytes, and dependent on the C compiler's enum ABI

**high** as a freeze risk. CONFIRMED for the size and for the `-fshort-enums`
failure; SUSPECTED that this is what a default `arm-none-eabi-gcc` build hits (that
toolchain is not installed here; GNU Arm Embedded defaults to short enums).

```oak
Flags: type = struct { a: Bool, b: Bool, c: u8 }
Wire: type = struct(packed) { a: Bool, c: u8 }
main: (): i32 {
  static_assert(size_of[Flags]() == u32(12))
  static_assert(offset_of[Flags](c) == u32(8))
  static_assert(size_of[Wire]() == u32(5))
  0
}
```

This builds. My 12-field `Header` is 40 bytes, 20 of them in five `Bool` fields.
The header emits `typedef enum oak_Bool { ... } Bool;` and uses it as a member
type. `92-ffi.md` §2.6 itself says of union tags "an enum's width is
implementation-defined, and the tag's is not", and gives tags a fixed `u32`.

```
$ zig cc -target thumb-freestanding-eabi -mcpu=cortex_m3 -fshort-enums -c fw-m3.c
fw-m3.c:577:67: error: 'oak_layout_size_..._Header' declared as an array with a negative size
```

It fails closed, which is right, but it means no record with a `Bool` builds under
that ABI. `40-records.md` §6 gives sizes for the fixed-width scalars only;
`size_of[Bool]()` is rejected ("requires a declared record, tagged union, or
primitive type, got Bool"); `c.Bool` is `_Bool`, one byte.

### 12. `c.Long`, `c.ULong` and inbound `c.Size` have no conversion, so libc bindings must misdeclare

**high** for FFI. CONFIRMED, reproduces at head.

```oak
c_labs: (v: c.Long): c.Long = c.extern("labs")
main: (): i32 {
  a: i64 = i64(c_labs(c.Long(i64(0 - 5))))
  a == i64(5) ? 0 | 1
}
```

```
error[OAK-T0000]: 3:29: no conversion constructs c.Long from an Oak value (docs/spec/92-ffi.md section 2.2)
error[OAK-T0000]: 3:22: primitive constructor i64 requires a primitive integer argument, got c.Long
```

`u64(strlen_result)` fails the same way for `c.Size`; §2.2 says so ("its inverse
is a checked narrowing, which is not provided in v1"). For `c.Long` the table
simply has no row. The spec's example in
§2.5.1, `i64(write(c.Int(fd), c.span_of(bytes)))` with `write: ...: c.Long`,
therefore does not compile. The spec's working example declares `strlen` as
returning `c.UInt64`; following it produces a clang warning on every build
(`incompatible redeclaration of library function 'strlen'`) and is the wrong
prototype on ILP32, where `size_t` is 32 bits. One binding cannot be right on
both `linux/arm64` and `freestanding/arm`.

### 13. The generated C header is not usable as a public header

**high** as a freeze risk (the header is the C ABI surface). CONFIRMED, same at
head. For a package `dnsapi` with four `export(...)` functions:

- It begins `/* Generated C header from Oak: package main. */` with
  `#ifndef OAK_MAIN_H`. Every package gets this guard, so a C file cannot include
  two Oak headers.
- It is 1,503 lines and 70 KB. Under "exported functions" it lists fifteen
  prototypes I never wrote (`oak_ring_check`, `oak_intrusive_init`,
  `oak_id_pool_allocate`, ...), from the core prelude. `92-ffi.md` §2.9.2 says a
  dependency's unmarked functions "are **not** part of the C surface".
- It defines 83 `static` or `inline` functions and typedefs `u8`, `u32`, `i64`,
  `byte`, `rune`, `f32`, `Bool` into the including file's global namespace.
- Dependency types appear as `oak_example_dcom_scinterop_sdns__Header`.
- Compiled with `-Wall -Wextra`, the generated C produces 122 warnings; a file
  that only includes the header gets none.

It does work: `native/cmain.c` builds a span and a view by hand, calls the four
functions and prints `C called Oak: 29-byte query, id 0x1234, sizeof(oak_Decoded) = 44`.

### 14. Disjoint sibling reborrows are accepted only for bare integer literals

**medium**. Spec versus implementation: `50-borrowing.md` §7 says sibling
reborrows "may coexist when the compiler statically proves their regions pairwise
disjoint". CONFIRMED.

```oak
main: (): i32 {
  buf: [16]u8
  parent: [*]u8 = span(&buf)
  left: [*]u8 = parent[0:8]
  right: [*]u8 = parent[8:16]
  left[0] = u8(1)
  right[0] = u8(2)
  0
}
```

- Snapshot: `error[OAK-B0108]: 5:24: writable reborrow "right" may overlap live
  reborrow "left" of span "parent"`. This is the program of the checker's own
  `TestFrontEndDisjointSpanSplit`, inside a function body.
- Head: accepted. **Fixed at head by `2c9142b8`** (#831, the only commit in the
  range that touches `borrowchecker/`).
- Head, with `parent[u32(0):u32(8)]` and `parent[u32(8):u32(16)]`, or
  `subslice(parent, u32(0), u32(8))`: still `OAK-B0108`. Every other Oak
  expression needs the `u32(...)` spelling, so this is what users will write.

Consequence for an allocator: two blocks of a pool cannot be held as spans at
once (`pool.bytes_of`), which is expected; that two constant halves cannot is not.

### 15. Parse errors carry no position

**medium**. CONFIRMED, reproduce at head. Five in one session:

| Source | Message, in full |
| --- | --- |
| `[3]u8{ 1, 2, 3, }` (trailing comma; records accept one) | `parse failed: expected list item` |
| `[1]R[u8, 4]{ ... }` | `parse failed: expected next token to be '(', received {` |
| `raw_of(Handle[Task] { raw: u32(3) })` | `parse failed: expected next token to be ')', received {; unexpected ')': nothing is open here` |
| `cond \|\| { stmts; expr }` | `error[OAK-P0000]: .../laws.oak: expected ',' or '}' after record field value` |
| `c: *Counter` (as the Tour writes it) | `parse failed: unexpected token in type expression: * ("*"); unexpected ')': nothing is open here; ...` |

In a 180-line test file the third one took a bisection. `OAK-M0107` (unused
import) and `import: declaration "ring_push" conflicts with a standard library
export` have no line either.

### 16. `Option` and `Result` are in scope in a module package only as a side effect

**medium**, and a freeze risk. CONFIRMED.

- `package dns` with `import("endian")`: `Result` resolves, because any library
  import loads the core prelude (`83-modules.md` §9).
- `package ring` with no import: `error[OAK-T1002]: ADT type Option not found`.
  `oak vet ring` had reported `ring: no recorded assumptions` one step earlier,
  because generic bodies are not checked until instantiated.
- The fix is the flat `import(std)`. Then a function named `ring_push` is refused
  (`conflicts with a standard library export`), and `oak vet pool` prints 848
  lines: 199 warnings in `stdlib.oak` and 25 infos with no file name
  (`info[OAK-T0701]: 3580:60: ...`), none about my package.
- A single file needs `import(std)` for `Result`; without it the error points at
  the constructor, not the annotation (`1:50: ADT type Result not found`).

### 17. C-lane freestanding objects carry every function of every imported package

**medium** for microcontrollers. CONFIRMED on the Cortex-M3 object: 6,220 bytes of
code, of which at least 3,374 bytes (54 %) are 33 functions my program never calls
(`oak_endian__read_uu64_ule`, `oak_deque_check`, `oak_id_pool_*`, ...), all global,
all in one `.text`, so `--gc-sections` removes nothing. The Oak linker does prune
("48 function(s) main does not reach were not lowered"). SUSPECTED remedy:
`-ffunction-sections -fdata-sections` in the driver's freestanding argv.

### 18. The default solver leaves index arithmetic open that `--solver sat` decides, and nothing decides 32-bit multiply-and-divide bounds

**medium** for the v1 direction. CONFIRMED.

```oak
slot: (head: u32, i: u32, capacity: u32): u32 = (head + i) % capacity
slot_in_range: theorem (head: u32, i: u32, capacity: u32) { capacity == u32(0) || slot(head, i, capacity) < capacity }
```

- `oak prove ring` (default): `open slot_in_range: the bit-level decision exceeded
  its node budget`; also at 16 bits. 23.3 s for the package.
- `oak prove --solver sat ring`: `decided ... (an LRAT certificate of 5902 steps
  ...)`, 16.3 s. The open verdict does not mention the other solver.
- The allocator's key bound, `index < len / block` implies
  `index * block <= len - block`, is open on every rung: `the Oak solver's model
  is not a counterexample on the terms (it falsifies only the abstraction of an
  uninterpreted operation), so its verdict does not count`. It decides at 8 bits
  by enumeration only.

### 19. A generic record literal cannot name its type arguments

**medium**. CONFIRMED. `Handle[Task] { raw: b }` is a parse error as an argument
and `undefined variable: Handle` as an initializer; `Handle { raw: b }` as an
argument to a generic function gives `record literal Handle needs its type
arguments from context`. Phantom-typed handles therefore need a constructor
function (`handle_of[Task](b)`) or an annotated local for every use.

### 20. `h: () -> () = f` declares a function, not a variable

**medium**, a grammar freeze risk. CONFIRMED on one probe:

```oak
h: () -> () = vectors[1]
```

```
error[OAK-T1101]: main.oak:9:3: function h: expected return type (), got fn() -> ()
```

`10-syntax.md` §3 shows `handler: (i32, i32) -> i32 = addi32` as a variable of
function type and `addu8: (a, b: u8) -> u8 = a + b` as a function. With an empty
parameter list the two readings collide and the function reading wins.

### 21. Interrupt-driven firmware cannot be written in Oak on Cortex-M

**medium** (a gap; most of it can be added later). CONFIRMED.

- A vector table is not expressible: `error[OAK-T0501]: global vectors has an
  initializer that is not a compile-time constant` for an array of function
  values. It stays in C or assembly.
- A handler is: `export("SysTick_Handler") pub systick: (): ()` produces the global
  symbol and an `ldrex`/`strex` loop on Cortex-M3.
- On Cortex-M0 the same file fails in the C compiler on the lock-free assertion
  (documented in `65-machine-memory.md` §6). Oak has no interrupt mask or
  critical-section primitive for Cortex-M, so an M0 or M0+ has no way to share
  state with a handler.
- A bounds failure reaches the board as a bare fault. My run printed
  `probe: tables ok` then `board: fault`; the `oak: <what> at <file>:<line>` line
  that assertions send through `oak_host_write` is not sent for an index trap.
- Bit fields do not exist (`40-records.md` §7 lists them as future); I packed the
  DNS flag word by hand and proved it (`flags_round_trip`).

### 22. Verdict details are not stable from run to run

**low**. CONFIRMED: the same theorem reported `22306 BDD nodes` in one run and
`20169 BDD nodes, control bits first` in the next, and `flags_round_trip` gained
and lost `control bits first`. The racing variable orders decide which line is
printed, so proof logs cannot be diffed in CI.

### 23. Smaller defects and papercuts

All CONFIRMED at the snapshot.

- **low**: the first `oak prove` on a machine compiles the solver (38 s here) and
  prints four clang warnings from a 46,000-line generated file
  (`program.c:2184:10: warning: returning 'const void *' ...`).
- **low**: one bad conversion yields three errors, the second misleading:
  `cannot widen u16 to u8 ...`, then `undefined variable: u8`, then `function hi8:
  expected return type u8, got ()`. The first is excellent (it names
  `u8_trunc_u16`).
- **low**: `while i < len(v)` is not a canonical bounded loop for the strict
  profile (`the bound is neither a constant, an unmodified variable, nor their
  quotient`); `n: u32 = len(v)` first is. The README's `sum` example uses the
  rejected shape.
- **low**: `oak vet --profile strict dns` prints "7 recorded assumption(s); the
  strict profile rejects them" about standard-library loops and exits 0.
- **low**: `OAK_CFLAGS` without `OAK_CC` is ignored silently (a link error
  follows). The help text says "(with OAK_CC)".
- **low**: native verdict lines and the header print mangled names
  (`example_dcom_sfirmware_sdns__pack_uflags` for `dns.pack_flags`); test names
  print the absolute package path.
- **low**: an error inside an inlined callee is positioned in it:
  `error[OAK-B0108]: inline:block_of:2:2:67: ...` for a mistake at line 11.
- **low**, code generation: for `pack_flags` the verified native lane emits 29
  instructions with five `cbz` and six redundant `and wN, wN, #0xffff` (one
  directly after `ldrb`); clang `-O1` emits 24, branch-free, with `bfi` and `ldp`.
- **low**: `.ARM.exidx` is 536 of the 6,858 bytes of the Cortex-M object although
  the driver passes `-fno-unwind-tables`.

### 24. Documentation errors

CONFIRMED by building the documented form, except the first and last rows (two
documents compared, not built).

| Document | Says | Actual |
| --- | --- | --- |
| `TOUR_OF_OAK.md` | `int == i64` on 64-bit systems; "for locals ... `int`/`uint` are fine" | README: `int`/`uint` are 32-bit on every current target. `x: int = 5` passes the checker and fails in the C compiler (known: `targets-rv64-cross` F1) |
| `TOUR_OF_OAK.md` | `*T` pointers, `&t.ready`, `fn (t: *Task) hook(...)` | `*` is a parse error in a type |
| `TOUR_OF_OAK.md` | arms with `->`; "Next steps: SPEC.md" | `10-syntax.md` §1: "`->` is not a match-arm spelling" |
| `stdlib/README.md` | "Const parameters on functions ... are not implemented" | `push[T, N: u32]` works |
| `92-ffi.md` §2.5.1 | `i64(write(...))` over `c.Long` | does not compile (finding 12) |
| `examples/bytes/bytes.oak` | `fn ... -> Bool =`, `import io`, `null` | does not parse (`expected next token to be '(', received IDENTITY`, no position); the README warns in general terms |
| `examples/hypervisor/*` | read as bootable examples | four fragments; no document shows a QEMU command line (I took it from `94-assembler.md` line 5067) |

### Outside my scope

This assignment cuts across areas, so most findings have another owner. For the
coordinator: C backend 1, 7, 8, 9, 11, 13, 17; verification 2, 4, 5, 6, 18, 22;
parser and diagnostics 3, 15, 19, 20; borrow checker 14; modules and standard
library 16; FFI 12; targets 10, 21. Section 13 says which of them the four
reports I was allowed to skim already contain.

## 4. Freeze risks

| # | Surface | Why it is painful to keep | Decision | Recommendation |
| --- | --- | --- | --- | --- |
| 1 | `Bool` storage in records and at the FFI | 4-byte C `enum`; size unspecified; breaks under `-fshort-enums`; differs from `c.Bool` | fix its size and C spelling | one byte, emitted as `uint8_t`, stated in `40-records.md` §6; `size_of[Bool]()` admitted |
| 2 | Where `Option`/`Result` come from | side effect of any std import, or the flat prelude with its name collisions | a real import or a true prelude | make the core types visible in every package with no import; retire the collision rule with `import(std)` |
| 3 | `c.*` conversions | `c.Long`, `c.ULong`, inbound `c.Size` unusable; bindings are LP64-only | complete the table | checked `u64(c.Size)`, `i64(c.Long)`, add `c.SSize`; make the spec examples compile in CI |
| 4 | Generated header | guard, export set, type names and typedef pollution become an ABI promise | define the header as a product | guard from the package or output name; only marked exports and root `pub`; `oak_`-prefixed scalars; no definitions in the header |
| 5 | Symbol mangling | `example_dcom_sfirmware_sdns__pack_uflags` is in objects, headers and diagnostics | freeze or hide | freeze the scheme in `90-backend.md` and demangle in every diagnostic |
| 6 | What `decided` promises | users will read it as a property of the binary | define it | say "of the source semantics" in the verdict, and make `--witness` (extended to sampled bit-level theorems) the default when a C compiler is present |
| 7 | Lean statement shape | `∀ fuel, f fuel = some true` is false for loops | change before anyone depends on it | `∃ fuel` or a computed sufficient bound |
| 8 | `(section: ...)` | does not guarantee the object exists | define | the clause implies external linkage or `used`, and volatile access when the static is never read |
| 9 | MMIO names | `arm64.mmio_*` is the only spelling; `96-aarch64-mmio.md` already plans a portable `mmio` | decide before code is written against it | freeze the portable namespace now, keep `arm64.*` as an alias |
| 10 | Grammar corners | `h: () -> () = f`; no `T[Args] { ... }` literal; trailing comma in array literals; block as an operand | settle each | variable reading needs an explicit marker or the function reading needs parameters named; admit `T[Args] { }`; admit the trailing comma |
| 11 | In-place mutation idiom | `r: [*]Ring[T, N]` and `r[0].count` everywhere, for want of a reference | decide whether this is the 1.0 idiom | if yes, document it in the Tour; if no, add the borrowed-record form before the library's signatures freeze |
| 12 | Canonical loop shape | `while i < len(v)` fails the strict profile | widen or document | accept `len(x)` of an unmodified view or span as a bound |
| 13 | Verdict vocabulary | `decided/refuted/proved/open` and `proven/witnessed/trusted` appear in CLI output and exit codes | freeze the words, not the details | stable machine-readable verdict line (`--json`) with the detail in a separate field |

## 5. Gaps against a 1.0 user's expectations

| Gap | Can it be added compatibly after 1.0? |
| --- | --- |
| Theorems over `Result`/`Option` and generic records | yes technically; no for the stated v1 direction: it is the first thing every user will try |
| MMIO and volatile access on Cortex-M and RISC-V | yes, if the portable namespace is reserved now (risk 9) |
| Interrupt mask, critical section, vector table, handler attribute | yes |
| A trap or panic hook, and a message for bounds failures | yes |
| Bit fields | yes (`40-records.md` §7 reserves the axis) |
| Device access, externs and globals in `--link oak` images | yes |
| An object or static-library output for hosted targets (today: `--emit-c` and compile it yourself) | yes |
| Linking a system library (`link` takes files only; `OAK_CC` plus `OAK_CFLAGS` is the route) | yes |
| Linker-script control | yes; today the user links, which is acceptable |
| Dead-code elimination on the C lane | yes |
| A bootable example in `examples/` | yes |
| Word-level reasoning for `%`, `/`, `*` at 32 bits | yes |

## 6. Debt and maintainability

- **Three C-backend defects came from my first three test files** (findings 1, 8, 9),
  each a form the checker accepts. A generator that enumerates expression
  positions for a match, a generic ADT and a shadowing binder, compiled on both
  lanes and compared, would have found all three; `bugs/` holds seed programs.
- **The C lane and the native lane disagree on finding 1** and the lane-agreement
  machinery did not see it, because the program is not in its corpus. Naming the
  payload after the destination should be one of its mutations.
- **`oak vet` does not check generic bodies** until something instantiates them,
  so a library package of templates vets clean while it cannot compile.
- **The module loader checks compiler-generated names** against user rules
  (finding 3). Any other lowering that invents a `__` name has the same failure.
- **The flat prelude is concatenated into user diagnostics** (`stdlib.oak:830:5`,
  and bare `3580:60`).
- **Spec examples are not compiled**: finding 12's example and the README's loop
  shape (finding 23) would both fail a doc test.

## 7. Recommended work items

Sizes: S ≤ 2 days, M ≤ 2 weeks, L ≤ 2 months. P0 must precede 1.0.

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| DS-01 | Fix the payload-shadows-destination miscompile | finding 1 | `bugs/match-shadow/shadow_same_type.oak` exits 0 on the C lane at `--opt 0..3`; a lane-agreement test with a payload named after its destination, for a declaration, an assignment and a `return` | S | P0 | |
| DS-02 | Tie theorems to the executable | finding 2 | `oak prove` without flags runs every exhaustively decided theorem and at least 256 sampled cases of every bit-level one in the compiled program when a C compiler resolves; `proved_but_wrong.oak` is `refuted` by default; the verdict line names the semantics it is about | M | P0 | DS-01 |
| DS-03 | `return` in loops inside module packages | finding 3 | `bugs/return-in-loop-module` builds and exits 0; the reserved-sequence rule exempts compiler-generated names and prints the sequence | S | P0 | |
| DS-04 | `static_assert` under `oak prove` | finding 4 | `bugs/prove-static-assert/toplevel.oak` reports `decided t` | S | P0 | |
| DS-05 | Sum types and record equality in the bit-level decider | finding 5 | `header_round_trip` in `01-wire/dns/laws.oak` is `decided`; so are the five shapes in `01-wire/scratch` now reported as "local of type Result/Option" or "aggregate in scalar position" | L | P0 | |
| DS-06 | Lean statement shape for looping theorems | finding 5 | a test evaluates the projection of a theorem whose body reaches a `while` at `fuel = 0` and the generated statement is not refuted there; `oak prove --lean out.lean --check` reports `proved` for `header_round_trip` while the deciders still leave it open | M | P0 | |
| DS-07 | Loop coupling for aggregate results | finding 6 | `05-verified/loop-cost/scan_result.oak` is `proven` in under 5 s; `oak build --verified ./image` in `04-freestanding` succeeds | L | P0 | |
| DS-08 | `(section:)` keeps the object | finding 7 | `bugs/section-static/window.oak` at `--opt 1..3` has a `.shared` section of 32 bytes and two stores in `publish` | S | P0 | |
| DS-09 | Generic ADT equality and match-as-operand in the C backend | findings 8, 9 | `bugs/generic-adt-eq/opt_eq.oak` and `bugs/match-operand/operand*.oak` build and exit 0 | M | P0 | |
| DS-10 | Fix `Bool` storage | finding 11 | a record with `Bool` fields builds with `-fshort-enums` and without; `size_of[Bool]() == u32(1)`; `40-records.md` §6 states it | M | P0 | |
| DS-11 | Complete the `c.*` conversion table | finding 12 | `conv-probe/conv.oak` builds; `strlen` bound as `c.Size` and read as `u64` builds without a clang warning on LP64 and ILP32; every code block of `92-ffi.md` compiles in a test | M | P0 | |
| DS-12 | Header as a product | finding 13 | two generated headers include in one C file; `dnsapi.h` lists exactly four prototypes and the types they name; `cc -Wall -Wextra -Werror` accepts a file that includes it | M | P0 | DS-10 |
| DS-13 | Core types in every package | finding 16 | `package ring` with no import resolves `Option`; a user function named `ring_push` is accepted; `oak vet` reports only the vetted module's findings unless asked | M | P0 | |
| DS-14 | Positions on every parse and module diagnostic | finding 15 | the five inputs of finding 15 each report `file:line:col`; a test asserts no diagnostic of class P or M lacks a position | S | P0 | |
| DS-15 | Grammar corners before the freeze | findings 19, 20, 15 | `T[Args] { ... }` parses in every expression position; a trailing comma is accepted in array literals; `h: () -> () = f` has one documented reading with a diagnostic for the other | M | P0 | |
| DS-16 | Region facts through typed literals and constants | finding 14 | `borrow-probes/p5b_typed_bounds` and `p5c_subslice` build; a named `u32` constant as a bound is accepted | S | P1 | |
| DS-17 | Portable MMIO | finding 10 | the 19-line UART program builds for `freestanding/arm` with a volatile store in the object and no `#error`; an unsupported target is an Oak diagnostic | M | P1 | freeze risk 9 |
| DS-18 | Device access in Oak-linked images | finding 10 | `mmio-uart` builds with `--link oak-image` and prints on QEMU `virt` | L | P1 | |
| DS-19 | Function sections on the C lane | finding 17 | the Cortex-M firmware linked with `--gc-sections` has no `oak_deque_*` symbol; text under 4 KB | S | P1 | |
| DS-20 | Solver fallback and hints | finding 18 | default `oak prove ring` decides `slot_in_range`, or its open verdict names `--solver sat` | S | P1 | |
| DS-21 | Division and multiplication at word level | finding 18 | `block_within_storage` in `02-structures/pool/laws.oak` is decided | L | P1 | |
| DS-22 | Interrupt and trap surface for Cortex-M | finding 21 | a vector table and a critical section written in Oak build for `cortex_m0`; an index trap sends `oak: index out of range at file:line` through `oak_host_write` | L | P2 | DS-17 |
| DS-23 | Stable verdict output | finding 22 | two runs of `oak prove --json dns` are byte-identical | S | P1 | |
| DS-24 | Retire or regenerate the Tour; compile documented examples | finding 24 | every `oak` block in README, Tour and `stdlib/README.md` is built by a test | M | P1 | |
| DS-25 | A bootable freestanding example | section 5 | `examples/freestanding/` holds the startup, linker script and QEMU command for `arm64` and `arm`, run in CI | S | P1 | |

**The ten most valuable**, in order: DS-01, DS-05, DS-02, DS-07, DS-03, DS-04,
DS-10, DS-08, DS-09, DS-13. **Must precede a freeze** because they change
semantics, layout, names or formats: DS-10, DS-11, DS-12, DS-13, DS-15, DS-06,
DS-08, and the definition half of DS-02. The rest of P0 are defects a 1.0 user
hits in the first hour.

## 8. Open questions for the maintainer

1. **Is `Bool` one byte in records?** Recommended: yes, and say so in the spec
   before any record layout is promised.
2. **Does `decided` claim anything about the default build?** Recommended: no, and
   the output should say so, with the compiled witness run by default.
3. **Is "embedded" at 1.0 a claim about `freestanding/arm`?** Recommended: claim
   `freestanding/arm64` (C lane) as supported, list `freestanding/arm` and
   `riscv32` as "builds and runs C-backed code; device access through C", and
   make no firmware claim for `--link oak` images until DS-18.
4. **Is `r: [*]T` with `r[0]` the 1.0 way to mutate a record in place?**
   Recommended: decide before the standard library's signatures freeze.
5. **Should the proof machinery or the language move on `Result`?** The decider
   handles a monomorphic sum type today. Recommended: extend the decider (DS-05)
   rather than ask users to avoid the standard error type.
6. **Should `--verified` have a documented budget flag**, so that a `witnessed`
   body can be retried at a higher cost? Recommended: yes, with the cost printed.
7. **Is the flat `import(std)` part of 1.0?** Recommended: no; DS-13 removes the
   last reason a module package needs it.

## 9. The programs (all under `$WORK`)

| Path | What | Result |
| --- | --- | --- |
| `01-wire/dns/dns.oak` | DNS header and question codec: packed `WireHeader`, `Header`, `Error` ADT, endianness helpers, flag packing, bounds-safe label walker | 297 lines |
| `01-wire/dns/dns_test.oak` | 5 unit tests, 2 properties, 1 fuzz target | 8 pass; 20,000 fuzz cases pass |
| `01-wire/dns/laws.oak` | 15 theorems | 13 decided, 1 open (finding 5), 1 refuted as planted |
| `01-wire/main.oak` | hex dump and decode of a query | exit 0 |
| `01-wire/scratch/` | the theorem shapes probed for finding 5 | |
| `02-structures/ring/` | `Ring[T, N: u32]`, tests, 7 theorems | 5 pass; 2 decided (4 with `--solver sat`), 1 refuted as planted |
| `02-structures/pool/` | block allocator with an intrusive free list over caller storage, tests, 4 theorems | 4 pass; 2 decided, 1 open, 1 refuted as planted |
| `02-structures/ilist/` | intrusive doubly linked list with typed handles | 3 pass |
| `02-structures/borrow-probes/`, `handle-probe/` | programs the checker must reject | all rejected, except the spec-versus-implementation case of finding 14 |
| `03-cinterop/main.oak`, `native/cdns.c`, `oak.mod` | Oak calls libc and my C file | exit 0 |
| `03-cinterop/dnsapi/`, `native/cmain.c`, `out/dnsapi.h` | C calls exported Oak functions | prints and exits 0 |
| `04-freestanding/main.oak`, `board/startup.c`, `board/mps2.ld` | the codec on Cortex-M3 under QEMU | `dns: ok`, exit 0 |
| `04-freestanding/image-core/` | closed program, `--link oak-image`, QEMU `virt` | exit 42 as intended |
| `04-freestanding/mmio-uart/`, `board/start-arm64.S`, `board/virt-arm64.ld` | bare-metal UART through typed MMIO | `oak: ok`, exit 7 as intended |
| `04-freestanding/embedded-probe/`, `isr-probe/`, `vectors-probe/` | tables, sections, alignment, a handler, a trap | finding 21 |
| `05-verified/*.log` | every native and verified verdict of section 3, finding 6 | |
| `05-verified/loop-cost/` | the two walkers of finding 6 | |
| `bugs/` | one directory per reproduction | |
| `bugs/recheck.sh <oak> <label>` | re-runs findings 1, 2, 3, 4, 7, 8, 9, 14 and three inputs of 15 on an empty cache | output for both binaries matches this report |

**How extra objects and libraries are linked** (asked for by the assignment):

- Oak calling C: `link native/cdns.o` (or a `.a`) in `oak.mod`, a path inside the
  module root; `oak build`, `run` and `test` pass it after the emitted C. A path
  with `..` is `OAK-M0112`. A missing symbol is the system linker's own error.
- Flags and system libraries: `OAK_CC=cc OAK_CFLAGS="-lz"`; `OAK_CFLAGS` alone is
  ignored.
- C calling Oak: `oak build --emit-c -o out/dnsapi.c --header out/dnsapi.h
  ./dnsapi`, then `cc -Iout out/dnsapi.c native/cmain.c`. A view is
  `{ const u8 *base; u32 len; }`, a span the same without `const`.
- Freestanding: `oak build --target freestanding/arm --cpu cortex_m3 -o fw.o .`
  gives a relocatable object; the user supplies startup, `oak_host_write`,
  `__aeabi_memclr4` and the linker script.

## 10. How the proof workflow served a systems programmer

**Times** (wall, loaded machine; `oak prove` on `01-wire/dns`, 15 theorems):

| Command | Wall | Result |
| --- | --- | --- |
| first `oak prove` ever (builds the solver) | 38.3 s | 1 decided |
| `oak prove dns` | 2.2 s | 13 decided, 1 open, 1 refuted |
| `--solver oak --cross none` | 2.6 s | same |
| `--solver go` | 2.4 s | same |
| `--solver sat` | 3.7 s | same, with LRAT certificates of 195 to 96,070 steps |
| `--witness` | 3.5 s | 4 exhaustive theorems "witnessed in the compiled program" |
| `--lean out.lean` | 5.5 s | 394-line projection |
| `--lean ... --check` | 2 min 33 s | the open theorem stays open |
| `oak prove ring` | 23.3 s | 2 decided, 4 open (three node budgets), 1 refuted |
| `oak prove --solver sat ring` | 16.3 s | 4 decided, 2 open, 1 refuted |
| `oak prove pool` | 13.8 s | 2 decided, 1 open, 1 refuted |

**What the verdict lines said**, and what I would need in order to trust them:

- `decided be16_round_trip: all 65536 cases`: I trust this as a statement about
  the interpreter. For the binary I need `--witness`, which exists.
- `decided flags_round_trip: at the bit level (89 BDD nodes, control bits first;
  the Oak solver); the Go decider agrees`: two independent deciders agree on the
  lowered term. I need to know that the term is my function. Nothing printed says
  which functions were inlined or how spans were modeled, and no compiled witness
  runs. A `--explain` that prints the lowered obligation would let me read it.
- `refuted pad4_never_shrinks: counterexample n=4294967294`: immediately
  checkable by hand. This is the most valuable line the tool prints.
- `open ...: the bit-level decision exceeded its node budget`: no hint that
  another solver decides it, and no flag for the budget.
- `open ...: stated for Lean (bit-level: the body contains a local of type
  Result[u32, Error])`: precise about the construct. It took fifteen probes
  (`01-wire/scratch`) to learn the subset, because `125-verification.md` §3
  describes it in one 907-word table cell; a table of admitted constructs would
  have saved an hour.
- Native: `proven equal to its Oak body at the bit level (16-bit result, 22 BDD
  nodes)` and `... and the span memory it writes (dst)` are clear. `witnessed` and
  `trusted` are honest words. `left to the C backend (identifier wrote)` is not
  actionable.

**Verdict.** For bit manipulation, length arithmetic and fixed-layout encoding,
the workflow is already better than anything I have used from C or Rust without
an external prover: I stated fifteen properties of a codec in its own language
and had answers in two seconds, one of them a counterexample to a bug I planted.
It replaced Lean for those theorems outright, about seventy times faster than the
Lean check on the same file. It does not yet reach the code a systems programmer
most needs proved: the fallible, looping, buffer-walking functions. There the
decider declines, the Lean statement is false, the native verifier witnesses
instead of proving, and the one link to the shipped binary is an opt-in flag.
Closing that gap is four related pieces of work (DS-02, DS-05, DS-06, DS-07), and
until it is closed "proved" in Oak means "the arithmetic core is proved".

## 11. Can Oak claim "embedded and freestanding" at 1.0?

| Target and route | Claim I would make today | Evidence | What blocks more |
| --- | --- | --- | --- |
| `freestanding/arm64`, C lane | **yes**: freestanding firmware in Oak | no libc symbol; typed MMIO is one store; booted on QEMU `virt` with 14 lines of startup | finding 7 (sections), finding 1 |
| `freestanding/arm` (Cortex-M3/M4/M7), C lane | **partly**: portable logic runs; the board support is C | codec ran on `mps2-an385`; handler symbol exported | no MMIO, no interrupt control, no vector table (10, 21); `Bool` ABI (11); dead code (17) |
| `freestanding/arm` Cortex-M0/M0+ | **no** for interrupt-driven code | atomics fail closed, by design | no critical-section primitive |
| `freestanding/arm64`, `--link oak` or `oak-image` | **demonstration only** | 8 KB image, 12 proven bodies, exit status through semihosting | no MMIO, externs or globals (10) |
| `--verified` on `linux/arm64`, `darwin/arm64` | **yes for pure functions**, no for a parser | 1.4 s, 12 of 12 proven; full codec refused | finding 6 |
| RISC-V, amd64 | not assessed | | |

## 12. Friction log, in the order it happened

| # | Tried | Got | Did instead | Finding |
| --- | --- | --- | --- | --- |
| 1 | first `oak prove laws.oak` | 38 s and four clang warnings | waited | 23 |
| 2 | `u8(v >> 8)` on a `u16` | three errors, one "undefined variable: u8" | `u8_trunc_u16` | 23 |
| 3 | `oak vet dns` | seven warnings about `<stdlib>/bytes.oak` | filtered them | 16 |
| 4 | `return` in a `while`, in a package | `identifier "return.value" contains the reserved sequence .` | result variable and `break` | 3 |
| 5 | `while i < len(dotted)` | `no statically evident bound` | bound `len` to a local | 23 |
| 6 | array literal with a trailing comma | `parse failed: expected list item` | removed it | 15 |
| 7 | `q: Bool = f() ? \| .Ok(q) => ...` | C error from clang | renamed the binder | 1 |
| 8 | `n: u32 = f() ? \| .Ok(n) => n` | built; wrong value | renamed the binder | 1 |
| 9 | `Result` in a single file | `ADT type Result not found` at the constructor | `import(std)` | 16 |
| 10 | `oak prove dns` with top-level `static_assert` | `size_of ... unavailable in the interpreter` | moved the claims into a function | 4 |
| 11 | round trip through `Result` | `open` | pure core over `[12]u8` | 5 |
| 12 | `d == h` on records in a theorem | `open` | field by field | 5 |
| 13 | `\|\| { block }` | parse error, no position | `cond ? { } \| true` | 15 |
| 14 | `--lean --check` | "potentially spurious counterexample:" | none | 5 |
| 15 | my own `ring_push` with `import(std)` | `conflicts with a standard library export` | renamed | 16 |
| 16 | `c: *Counter` from the Tour | parse error | `[*]T` of one element | 24 |
| 17 | two constant sub-spans of a span | `OAK-B0108` | one at a time | 14 |
| 18 | `Option` in a package with no import | `ADT type Option not found` after a clean `vet` | `import(std)` | 16 |
| 19 | `got == .None` | C error | a match | 8 |
| 20 | `Handle[Task] { raw: b }` | parse error, no position; then "needs its type arguments" | `handle_of[Task](b)` | 19 |
| 21 | a match inside `a + (...)` | `( /* match expression */ )` | bound it first | 9 |
| 22 | `[1]R[u8, 4]{ start }` | parse error, no position | zero-initialised and assigned | 15 |
| 23 | `Ring[u8, 4]` as a theorem parameter or local | `open` | scalars; then gave up on that theorem | 5 |
| 24 | `(head + i) % capacity < capacity` | node budget | `--solver sat` | 18 |
| 25 | `u64(strlen(...))` | no conversion from `c.Size` | declared `c.UInt64`, got a clang warning | 12 |
| 26 | `c.span_mut_of(span(&x))` | "takes a named view or span binding" (a good message) | bound it | |
| 27 | the header for four exports | 70 KB, guard `OAK_MAIN_H` | used it as is | 13 |
| 28 | `--link oak-image` with `host` | "an extern binding ... has no C to provide it" | closed program | 10 |
| 29 | the same without `host` | `main left to the C backend (a span value str_bytes(...))`, then `(identifier wrote)` | pure-core `main` | 6 |
| 30 | MMIO in an `oak-image` | "left to the C backend (the instruction function ...)" | C lane and my own startup | 10 |
| 31 | MMIO on Cortex-M | `#error` from the C compiler | C | 10 |
| 32 | `(section: ".noinit")` | no such section in the object | none | 7 |
| 33 | index out of range on the board | `board: fault`, no Oak message | none | 21 |
| 34 | a vector table as data | `not a compile-time constant` | C | 21 |
| 35 | `--verified` on the codec | refused after 99 s | verified the pure core only | 6 |

## 13. Overlap with other reviewers

Filled in after the programs and this log were written, from the summaries of
`c-backend.md`, `borrowing-ownership.md`, `targets-rv64-cross.md` and
`adt-patterns-records.md` only.

| My finding | In the four reports? |
| --- | --- |
| 1. payload shadows the binding it initializes (miscompile) | **not found there.** `c-backend` lists 26 findings without it; `borrowing-ownership` F1 is a different defect (payload-binder names in provenance tracking) |
| 2. `decided` versus the default executable | not found there |
| 3. `return` in a loop in a module (`OAK-M0108`) | not found there (`borrowing-ownership` F16 quotes the `return__value` cell in an unrelated `B0101` message) |
| 4. top-level `static_assert` blocks `oak prove` | not found there |
| 5, 6. `Result`/`Option` outside the decider and the loop coupling; Lean fuel | not found there |
| 7. `(section:)` static dropped | not found there; `targets-rv64-cross` F12 is a different defect of the same clause (invalid on Mach-O) |
| 8. `==` on a generic ADT instance | **known**: `adt-patterns-records` F9 |
| 9. match as an operand | **known**: `c-backend` finding 12(b), `adt-patterns-records` F1 and F6 |
| 10. no MMIO outside AArch64; nothing in Oak-linked images | not found there; `targets-rv64-cross` F7 and F8 cover neighbouring limits (trap in an image hangs; raw C errors for ILP32) |
| 11. `Bool` is a C `enum` | **known**: `c-backend` finding 18, where the ABI break is SUSPECTED. This report confirms the 4-byte layout with `static_assert` and the build failure under `-fshort-enums` (with zig's clang, not `arm-none-eabi-gcc`) |
| 12. `c.Long`/`c.Size` conversions | partly known: `c-backend` finding 13 has the `strlen` redeclaration warning; the missing conversions and the non-compiling spec example are new |
| 13. generated header | **known** for the guard, the unprefixed typedefs and the inline helpers: `c-backend` finding 14. New here: standard-library prototypes listed as exports against §2.9.2, the size, the `package main` banner |
| 14. disjoint siblings | partly known: `borrowing-ownership` probe `p29` (`subslice` of a span parameter, `B0108`). New here: bare literals are fixed at head, `u32(...)` bounds are not |
| 15. parse errors without positions | not found there |
| 16. `Option`/`Result` scope, flat-prelude collisions, `vet` noise | not found there |
| 17. dead standard-library code in objects | **known**: `targets-rv64-cross` F5 |
| 18 to 20. solver fallback, generic record literal, `h: () -> ()` | not found there |
| 21. bounds trap without a message | **known**: `c-backend` finding 15. The vector-table and Cortex-M0 points are new |
| global C `main` in a freestanding object (seen, not written up above) | **known**: `targets-rv64-cross` F6 |
| `link` takes files only | **known**: `c-backend` finding 20 |
