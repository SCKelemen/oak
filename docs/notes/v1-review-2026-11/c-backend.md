# Oak v1.0.0 readiness review: the C backend and the C FFI (`c-backend`)

Snapshot `6152059b` (`$OAK`), re-checked against `$OAK_HEAD`. Every finding below is marked
**reproduces at head** or **fixed at head**. `$OAK_HEAD version` prints no commit; it does not
contain #826, which merged to `origin/specification` as `df791979` after that binary was built.
The only changes in my scope between the snapshot and `origin/specification` are #826
(`codegen/codegen.go`, `mono.go`, `records.go`), an SDK-link hook in `cbuild.go`, and a
host-shim cleanup in `codegen/ffi.go`. None of them touches a finding below.

All probes live under
`probes/c-backend/`
(35 probe directories, 205 `.oak` files; the minimal reproductions quoted here are in `final/`).

## 1. Scope covered

**Read.** `cbuild.go` (all), `toolchain/toolchain.go` (all), `docs/spec/90-backend.md` (all),
`docs/spec/92-ffi.md` (§1–§2.6, §2.9–§2.10), `docs/spec/20-types.md` §11–§11.1a,
`docs/spec/10-syntax.md` §2, §2a, §2c, §3b, §3d, `docs/spec/83-modules.md` §4.6,
`docs/spec/40-records.md` §6a, `docs/spec/50-borrowing.md` §8d; in `codegen/`: `identifiers.go`,
`arithmetic.go`, `slices.go`, and the parts of `codegen.go`, `globals.go`, `sequence.go`,
`ffi.go`, `byte_pack.go`, `header.go` that the findings cite; `C_BACKEND_SPEC.md` (skimmed);
issues #174, #171; PR #826 (description and diff); CI workflow compiler usage.

**Ran.** 35 probe programs plus three generated families (30 out-of-bounds shapes, 38 extent-proof
shapes, about 75 name-collision programs). Each main probe was emitted with
`oak build --emit-c`, compiled with Apple clang 21.0.0, Homebrew LLVM clang 23.1.1 and
`zig cc` 0.16 (clang 21.1.8), at `-O0` and `-O2`, with `-fsanitize=undefined,address
-fno-sanitize-recover=all` (UBSan only under zig) and without sanitizers, and compared with
`oak build` (`-O1`). Where a value was in doubt I compared with an independent Python model, the
interpreter (`oak repl`) and the native lane (`oak build --native`).

**Not covered.** SIMD emission (`codegen/simd.go`, 49 KB), atomics and compare-exchange, CPU
dispatch, AArch64 system intrinsics (`eret`, `sysreg`, `tlbi`, barriers), protocol table lowering,
tail loops and trampolines, `defer`/`try` lowering, `Buffer` custody, Objective-C sends,
`c.argv_of`/`c.out`. **No real GCC is installed here** (`/usr/bin/gcc` is Apple clang), so every
GCC-specific statement is SUSPECTED. No user-mode QEMU, so cross builds were compiled, not run.
MSVC was not tried (see §3.0).

## 2. What is solid (only what I checked)

- **Run-time integer arithmetic.** `+ - * / %` and unary minus on `u8..u64`, `i8..i64`, `u128`,
  with mixed-width promotion, across all boundary pairs: zero sanitizer hits, identical output on
  all eight compiler/level combinations, and the three checksums equal an independent Python
  model (`p01`, `p06`, `p07`). `MIN / -1 = MIN`, `MIN % -1 = 0`, division by zero traps.
- **Shifts.** Variable counts below the width are exact; a count equal to the width traps (`p08`).
- **Integer conversions and float→int.** `trunc`, `saturating`, `bits` at every boundary; float
  `trunc` traps out of range, `saturating` clamps and maps NaN to 0, for `1e300`, `±inf`, NaN and
  the `2^31`, `2^63`, `2^64` edges. The range test precedes every C cast (`p10`, `p11`).
- **Floating point.** No contraction: the `#pragma STDC FP_CONTRACT OFF` alone keeps
  `a*b+c` unfused under clang `-O2`; deleting it changes the result, so it is load-bearing
  (`p12`). NaN comparisons, `±inf`, `-0.0`, `f32` rounding are IEEE.
- **Bounds checks.** 30 out-of-bounds shapes (locals, globals, record fields, nested arrays, spans
  of records, match payload arrays, `subslice`, view slices, array slices) all trap, in the
  sanitized `-O0` build and the plain `-O2` build, with no sanitizer report (`p13`).
- **Bounds-check elision (#171).** The extents checker refused all 26 adversarial facts I wrote
  (wrapping `at + 8 <= len`, underflowing `len - 8`, `i <= len`, index mutated after the guard,
  fact about another view, `||` guards, post-loop index, `n*4 <= len` with a wrapping product).
  The 12 accesses it did prove were all valid (`p31`).
- **ADT matches in return and statement position.** Tag-guarded `if` chains ending in
  `__builtin_trap()`; an invalid tag is a fail-stop, not undefined behavior
  (`codegen/codegen.go:1339-1398`, `1425-1558`).
- **Zero initialization.** Value-less scalars get `= 0`, aggregates `= {0}`
  (`codegen/codegen.go:4729-4755`).
- **Cross builds.** `linux/arm64`, `linux/amd64`, `freestanding/arm`, `freestanding/riscv64`,
  `wasip1/wasm32` all build from this darwin/arm64 host through `zig cc`.
- **One exported library.** `oak build --header` plus the emitted C compiled and ran correctly
  with a C consumer using records, a view, a span, a tagged union and an `export("...")` symbol.
- **Driver hygiene.** The C compiler is an argv, never a shell; the build-cache key covers the
  compiler identity, flags, target and link inputs (`cbuild.go:156-232`).

## 3. Findings

### 3.0 Answers to the assignment questions, in brief

1. **Dialect and flags.** `oak build`/`run`/`install` invoke
   `<cc> [target args] -std=c99 -ffp-contract=off -Wno-parentheses-equality -O<n> [-static] [-c]
   -o out program.c [asm.o] [link inputs] -lm`, `n` from `--opt`/`OAKOPT`, default **1**
   (`cbuild.go:96-141`, `156-232`). There is no `-fwrapv`, `-fno-strict-aliasing`, `-fno-builtin`,
   `-w`, `-g` or stack protection flag. `oak test` uses a different dialect:
   `-std=c11 -O1 -g -ffp-contract=off -DOAK_CHECK_DISPATCH=1` (`testrunner/native.go:196`).
   Compiler resolution: `OAK_CC` → host `cc` → `zig cc --target=` → `clang --target=` (needs
   `OAK_SYSROOT` when hosted) → a prefixed GNU gcc (`toolchain/toolchain.go:68-146`).
   CI runs on `ubuntu-24.04` (so `cc` is GCC 13), `ubuntu-24.04-arm`, `macos-15`, with zig in a
   few workflows and `riscv64-unknown-elf-gcc`; there is no compiler-version matrix. MSVC cannot
   work. The emitted C is GNU C, not ISO C99; it relies on: `__builtin_trap`,
   `__builtin_{add,sub,mul}_overflow`, `__builtin_nan/inf/signbit/bswap/clz/popcount/unreachable`;
   `__attribute__((weak, always_inline, constructor, section, packed, aligned, noreturn))`;
   `__asm__` labels and inline assembly; `unsigned __int128`; C11 `_Alignof`, `_Atomic`,
   `_Generic` under `-std=c99`; `__typeof__` (fallback); `return <void expression>;` in `void`
   functions; non-prototype definitions `f(  )`. Implementation-defined behavior relied on:
   two's complement, 8-bit bytes, IEEE 754 with `FLT_EVAL_METHOD == 0` (asserted), `enum` width
   for `Bool`, union punning, and the type of unsuffixed decimal constants above `INT_MAX`.
2. **Undefined-behavior audit:** findings 1–9 and §2.
3. **#174:** cannot be reproduced; fixed. **#171:** implemented by extent proofs. See finding 21.
4. **Mangling and visibility:** findings 11 and 14.
5. **FFI:** findings 13, 14, 20; soundness: an extern signature is not checked against a header
   by design (`92-ffi.md` §2.3), and it *is* checked by accident against whatever libc headers the
   preamble includes (finding 13).
6. **Raw C failures after #826:** finding 16.
7. **Host toolchain:** §4 item 5, §8 question 2, work item CB-12.

### Critical

**1. An indexed store into an owned array evaluates its index twice: once for the bounds check
and once for the write, so the write is unchecked.** *critical, CONFIRMED, reproduces at head.*
`#define oak_store(base, len, i, v) do { if ((u64)(i) >= (u64)(len)) { __builtin_trap(); }
(base)[(i)] = (v); } while (0)` (`codegen/codegen.go:2520`), used by
`emitIndexAssignment` (`codegen/codegen.go:4608-4618`). Clang evaluates the stored value before
re-reading the index.

```oak
cursor: u32 = 0
next_byte: (): u8 {
  i: u32 = 0
  while i < u32(1) {
    cursor = cursor + u32(1000)
    i = i + u32(1)
  }
  u8(7)
}

main: (): i32 {
  buf: [4]u8
  buf[cursor] = next_byte()
  i32(buf[0])
}
```

(The loop only keeps `next_byte` from being inlined at source level.)
`oak build -o p.bin p.oak && ./p.bin; echo $?` prints **0**; Oak's left-to-right rule gives 7.
Emitted: `oak_store( buf.v, 4, (u64)( cursor ), oak_next_byte(  ) );`.
`cc -std=c99 -O0 -fsanitize=local-bounds,array-bounds -fno-sanitize-trap=all p.c` →
`runtime error: access out of bounds ... in oak_main`. The byte is written at `buf + 1000`.
With a call as the index (`a[next()] = u8(255)`, `next` returning 7 then 8 on `[8]u8`):
`AddressSanitizer: stack-buffer-overflow ... WRITE of size 1 ... [32, 40) 'a' <== Memory access
at offset 40 overflows this variable` on Apple clang and LLVM clang, `-O0` and `-O2` (`p15b`).
Why it matters: memory corruption from safe code in the default build route; a global cursor
advanced by the producer of the stored value is an ordinary program.

**2. An owned-array slice `a[lo:hi]` emits each bound twice; the check uses the first value and
the view length the second.** *critical, CONFIRMED, reproduces at head.*
`codegen/slices.go:67-77`.

```oak
calls: u32 = 7
next: (): u32 {
  i: u32 = 0
  while i < u32(1) {
    calls = calls + u32(1)
    i = i + u32(1)
  }
  calls
}

sum: (v: []u8): u32 {
  total: u32 = 0
  i: u32 = 0
  while i < len(v) {
    total = total + u32(v[i])
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  a: [8]u8 = [1, 1, 1, 1, 1, 1, 1, 1]
  secret: [8]u8 = [100, 100, 100, 100, 100, 100, 100, 100]
  n: u32 = sum(a[0:next()])
  m: u32 = sum(secret[0:1])
  i32_bits_u32(n + m - u32(100))
}
```

Emitted: `(oak_view_u8){ ( a ).v + oak_arr_slice_low( (u64)( 0 ), (u64)( oak_next(  ) ), 8 ),
(u32)( (u64)( oak_next(  ) ) - (u64)( 0 ) ) }`: a 9-element view of an 8-element array.
`AddressSanitizer: stack-buffer-overflow ... READ of size 1 ... 'a' <== Memory access at offset 40
overflows this variable`. Unsanitized exit codes differ by compiler and level: zig 8,
Apple clang `-O0` 74, `-O2` 229, `oak build` 175. Why it matters: out-of-bounds read of adjacent
stack data through a view that every later index check trusts.

**3. `string` literals are spelled as C string literals with greedy `\xHH` escapes and no trigraph
protection, so bytes change and the stated length can exceed the C array.** *critical, CONFIRMED,
reproduces at head.* `codegen/codegen.go:598-638`; the driver's `-std=c99` enables trigraphs.

```oak
main: (): i32 {
  s: string = "what??!"
  v: []u8 = str_bytes(s)
  i32(v[6])
}
```

C: `static const u8 str_lit_0[] = "what??!";` is the 6-byte array `what|\0`, used with
`.len = 7`. ASan reports `global-buffer-overflow`; the program exits 1, not 33. In the larger
probe (`p20`) the report reads `0 bytes after global variable 'str_lit_3' ... of size 6`, the
LLVM clang 23 `-O2` sanitized binary looped until killed, and zig `-O0` and the plain builds
returned 0.

```oak
main: (): i32 {
  s: string = "bell\x07a!"
  v: []u8 = str_bytes(s)
  i32(v[4])
}
```

exits **122** (`'z'`), not 7: C reads `\x07a` as one escape. `"\x00abc"` is a raw C error
(`hex escape sequence out of range`). Any non-ASCII or control byte followed by `[0-9a-fA-F]`
is affected, for example `"é1"`. `text_literal(...)` is emitted as a numeric array and is correct.
Why it matters: silent data corruption and an out-of-bounds read from a literal.

**4. Fixed-width arithmetic in global initializers and in literal-only expressions is emitted as
plain C operators, so it follows C's integer promotion and signed-overflow rules instead of
Oak's.** *critical, CONFIRMED, reproduces at head.* The emitter skips the helpers when
`cg.constantContext` or when both operands are literal-only (`codegen/codegen.go:3225-3235`,
`3251-3252`, `3343`); a global initializer is folded by the interpreter only when it contains an
identifier or a named conversion (`codegen/globals.go:326-335`, `typechecker/globals.go:390-409`).

```oak
g: u16 = u16(u8(200) + u8(100))
main: (): i32 {
  l: u16 = u16(u8(200) + u8(100))
  g == l ? 0 | 1
}
```

exits **1**: `static const u16 g = ((u16)( ( ((u8)( 200 )) + ((u8)( 100 )) ) ));` is 300, the
local is 44, `oak repl` says 44. In the same binary `g_z: u16 = g + u16(1)` is folded by the
interpreter to 45 while `g` reads 300 (`p04`). Also wrong as globals: `u16(u8(255) << u8(4))`
(4080, Oak 240), `u32(u16(65535) * u16(65535))` (4294836225, Oak 1; also C signed overflow),
`u32(u8(3) - u8(5))` (4294967294, Oak 254). In a function body
`x: u8 = (200 + 100) / 2` is 150 in C and 22 in the interpreter, and
`y: u32 = (4000000000 + 4000000000) / 2` is 4000000000, not 1852516352 (`t/lit.oak`).
`x: i32 = 2147483647 + 1` is C signed overflow in a constant expression; the user sees
clang's `-Winteger-overflow` with a temp path. Spec: `20-types.md` §11.1 ("wrap mod `2^N` in that
width at the expression itself ... `u16 * u16` never overflows an intermediate `int`");
`90-backend.md` §7. Why it matters: a constant has a different value from the same expression in
a function, and `STATUS.md:97` records this row as proved and refined.

**5. Bitwise complement `^x` on `u8`/`u16` is emitted as C `~( x )` and not truncated.**
*critical, CONFIRMED, reproduces at head.* `codegen/codegen.go:3353-3359`.

```oak
wide: (a: u8): u64 = u64(^a)
main: (): i32 {
  wide(u8(0)) == u64(255) ? 0 | 1
}
```

`oak build` → exit **1**; `oak build --native` → exit **0** (the verifier proves the native
body). Also on the C path: `^a == u8(255)` is false, `^a > u8(7)` is false,
`u32(^b) + u32(1)` for `b: u16 = 1` is 4294967295, and `table[u32(^x)]` on a `[256]u8` traps for
every `x` (`p09`, `p32`). The interpreter has the same defect (`u64(^a)` prints `-1`), which is
why differential tests against it are silent. Why it matters: the two build routes disagree on a
basic operator.

**6. A scalar match on a call evaluates the call once per arm.** *critical, CONFIRMED, reproduces
at head.* Spec: `30-adts-patterns.md:129` ("evaluate the scrutinee exactly once").
`codegen/codegen.go:3927-3948` (expression form), `1489-1501` (statement form; the hoist at
`1457-1479` covers only ADT scrutinees), `1340-1350` (return form).

```oak
calls: u32 = 0
next: (): u32 {
  i: u32 = 0
  while i < u32(1) {
    calls = calls + u32(1)
    i = i + u32(1)
  }
  calls
}
pick: (): u32 = next() ?
  | 0 => u32(100)
  | 1 => u32(200)
  | _ => u32(300)
main: (): i32 {
  r: u32 = pick()
  r == u32(200) && calls == u32(1) ? 0 | 1
}
```

exits **1**. Emitted: `( ( oak_next(  ) == 0 ) ? 100 : ( oak_next(  ) == 1 ) ? 200 : 300 )`: the
wrong arm is selected and the side effect runs three times.

**7. An inferred declaration `x := expr` is declared as C `i32` unless the initializer is a direct
call to a program function, a typed record literal, a qualified variant or a float.** *critical,
CONFIRMED, reproduces at head.* `codegen/codegen.go:4708-4724`, `5062-5091`.

```oak
main: (): i32 {
  a: u64 = 1099511627776
  x := a + u64(3)
  x == u64(1099511627779) ? 0 | 1
}
```

exits **1**: `i32 x = oak_add_u64( a, ((u64)( 3 )) );`. Also truncated: `x := u64(...)`,
`x := arr[0]`, `x := p.a`, `x := -a`, `x := a > b ? a | b`, `x := a << u64(2)` (`p24`).
`v := view(&a)` and `s := "hello"` fail in the C compiler. The standard library never uses `:=`
inside a function, so nothing exercises it. `10-syntax.md` §2 presents the form as part of the
language.

### High

**8. A bare global read next to a call that writes it is never sequenced.** *high; the missing
sequencing is CONFIRMED and reproduces at head; a visible gcc/clang divergence is SUSPECTED (needs
GCC).* `unhoistable` returns true for every identifier (`codegen/sequence.go:156-159`), and
`groupNeedsSequencing` does not count unhoistable members (`377-386`). For
`c: u32 = g + tick(u32(9))` and `d: u32 = tick(u32(1)) + g`, with `tick` writing `g`, the C is
`oak_add_u32( g, oak_tick( ((u32)( 9 )) ) )` and `oak_add_u32( oak_tick( ((u32)( 1 )) ), g )`
(`p33`). `90-backend.md` §15 says a member that reads a global is sensitive and is hoisted, and
`10-syntax.md` §3d uses exactly this case. C leaves the argument order unspecified; clang happens
to go left to right. Finding 1 is the same hole observed through a macro. To confirm: run `p33`
through GCC on Linux.

**9. A span or view over a field of a `struct(packed)` record is a misaligned typed pointer.**
*high, CONFIRMED, reproduces at head.*

```oak
P: type = struct(packed) { tag: u8, words: [4]u64 }
fill: (s: [*]u64, x: u64): () {
  i: u32 = 0
  while i < len(s) {
    s[i] = x
    i = i + u32(1)
  }
}
main: (): i32 {
  p: P
  fill(span(&p.words), u64(10))
  p.words[3] == u64(10) ? 0 | 1
}
```

UBSan (Apple clang, LLVM clang, zig): `runtime error: store to misaligned address ... for type
'u64' ..., which requires 8 byte alignment`. It runs on arm64 and is undefined behavior in C: it
can fault on strict-alignment targets (`freestanding/arm`, RISC-V) and permits aligned vector
moves on amd64. The checker already knows the field has no alignment fact
(`compiler/e2e_feature_pass_test.go:78`).

**10. `int`, `uint`, `uptr`, `byte` and `rune` type-check and then fail in the C compiler.**
*high, CONFIRMED, reproduces at head.* `main: (): i32 { x: int = 3; 0 }` (on separate lines) →
`error: use of undeclared identifier 'oak_int'` (`unknown type name` in a signature); the same
for the other four. `parseTypeExpression` has no case for them and falls to `oak_<name>`
(`codegen/codegen.go:3994-4024`); the preamble's `typedef u8 byte; typedef u32 rune;` are unused.
`90-backend.md` §2a and `STATUS.md:97` describe the machine-sized names as working. The standard
library uses none of them. This needs a keep-or-remove decision before the freeze.

**11. User names share C's namespace, so a valid Oak program can fail in the C compiler, and which
programs fail depends on the target's libc.** *high, CONFIRMED, reproduces at head.*
`cIdent` mangles only C keywords, `_`-prefixed and `oak_`-prefixed value names
(`codegen/identifiers.go:13-39`); functions and types are `oak_<name>`
(`codegen/codegen.go:3956-3968`), the same prefix as the emitter's helpers. Results (`p28`):

| Oak declaration | C compiler error |
| --- | --- |
| global `stdout`, `stderr` | `redefinition of '__stdoutp' with a different type` (macOS only: a macro there) |
| global or local `NULL`, `EOF`, `INT8_MIN`, `int` | `expected identifier or '('` |
| global `remove`, `printf`, `size_t`, `uint8_t`, `FILE` | `redefinition ... as different kind of symbol` |
| global `u8`, `i32`, `f32`, `u128`, `rune`, `string`, `Bool`, `Comparison` | `redefinition ... as different kind of symbol` |
| function `add_u32`, `neg_u8`, `div_i32`, `shl_u8`, `assert`, `assert_eq_u32`, `lv_idx`, `cstr_len`, `eq_string`, `is_valid_utf8`, `pun_i32`, `view_index_u8` | `redefinition of` / `conflicting types for 'oak_...'` |
| function `index`, `store` | `too few arguments provided to function-like macro invocation` |
| function `Color_Red` beside `Color: type = Red \| Green`; function `Bool_True`, `view_u8` | conflicts with a constructor, enumerator or typedef |
| type `view_u8`, `arr_u8_2`, `Comparison`, `Color_tag` | conflicts with emitter typedefs |

These fail closed, but with raw C text. Because the helper namespace is the user namespace, every
helper added in a 1.x release can break an existing program. The method-mangling proof
(`Oak.MethodMangling`) covers only methods against functions.

**12. Three match and declaration shapes that type-check produce invalid C.** *high, CONFIRMED,
reproduce at head.*
(a) `classify: (n: i32): i32 = n ? 0 => 10 | other => other + 1` →
`error: use of undeclared identifier 'other'` (`codegen/codegen.go:1390-1393`, `3879-3883`,
`3942-3944`: the binder is never declared).
(b) An ADT match used as an operand, `u32(10) + (c ? | .Red => u32(1) | _ => u32(2))`, emits
`oak_add_u32( ((u32)( 10 )), ( /* match expression */ ) )` → `error: expected expression`
(`codegen/codegen.go:3916-3918`).
(c) `v := view(&a)` and `s := "hello"` (finding 7).

**13. Extern prototypes are declared under the real C name in a translation unit that already
includes libc headers; variadic C functions cannot be bound correctly.** *high, CONFIRMED,
reproduces at head.*
`c_printf: (fmt: c.String, a: c.Int): c.Int = c.extern("printf")` →
`error: conflicting types for 'printf'`; `c_puts: (s: c.Ptr): c.Int = c.extern("puts")` likewise.
The spec's own example `c_strlen: (s: c.String): c.UInt64 = c.extern("strlen")` prints
`warning: incompatible redeclaration of library function 'strlen'` on darwin
(`uint64_t` is `unsigned long long` there) and nothing on Linux. So a binding is checked against a
header only when the preamble happens to include it (`<stdio.h>` always when hosted, `<math.h>`
with floats), with raw C diagnostics that differ by target. `92-ffi.md` §2.3 says the backend
"does not include foreign headers".
Where no header is in scope nothing is checked, and a fixed-arity binding of a variadic function
is silently mis-called on darwin/arm64:

```oak
c_open: (path: c.String, flags: c.Int, mode: c.Int): c.Int = c.extern("open")
c_close: (fd: c.Int): c.Int = c.extern("close")

main: (): i32 {
  fd: c.Int = c_open(c.String("probe_created.txt"), c.Int(i32(513)), c.Int(i32(420)))
  i32(c_close(fd))
}
```

creates the file with mode `--wx--x---` instead of `-rw-r--r--`. `open`, `fcntl`, `ioctl`,
`printf` have no correct binding (§2.3: "Extern bindings take no variadic parameter").

**14. Every function has external linkage, two Oak-built objects cannot be linked together, and
two generated headers cannot be included together.** *high, CONFIRMED, reproduces at head.*
`nm -g lib.o` lists the private `_oak_helper` and `_oak_scale` (the internal twin of
`export("mylib_scale")`). Linking two objects that both import `host`:
`duplicate symbol '_oak_intrusive_check'`, `'_oak_host__host_ustderr'`, ... (23 duplicates).
Both headers open with `#ifndef OAK_MAIN_H` even with `package one` / `package two`, so the second
is skipped (`call to undeclared function 'oak_twice'`). The header defines unprefixed `u8`, `i32`,
`f32`, `Bool`, `string`, `byte`, `rune`, `Comparison` and more than 20 `static inline` helpers in the
consumer's namespace. A hello-world executable keeps 16 unused standard-library functions as
global symbols.

### Medium

**15. Bounds, shift, division and conversion traps are silent.** *medium, CONFIRMED, reproduces at
head.* An out-of-range index exits 133 with 0 bytes on stderr; `assert` prints
`oak: assertion failed at as.oak:3` and trapping arithmetic names its call site. A 1.0 user
debugging an index error gets `Trace/BPT trap: 5`.

**16. C-stage failures that still reach the user as raw C compiler output after #826.** *medium,
CONFIRMED.* #826 covers three cases (a record without a layout, an ELF section spelling on
darwin, an export named like an internal symbol), and the first is still a C compiler error with
a readable array name. Remaining, all reproduced: findings 3 (`hex escape sequence out of
range`), 4 (`-Winteger-overflow` warnings), 7, 10, 11, 12, 13. The emitter also writes about 45
distinct fail-closed markers (`OAK_UNSUPPORTED_*`, `OAK_UNRESOLVED_*`, `OAK_INVALID_*` and
similar); apart from the two global-initializer ones, which come with an Oak error, they are
undeclared identifiers by design. The driver neither captures nor rewrites compiler output and passes no `-w`.

**17. `oak build` and `oak test` compile the same generated C in different dialects, and the
driver passes no defensive flags.** *medium, CONFIRMED.* `-std=c99` versus `-std=c11`
(`cbuild.go:96`, `testrunner/native.go:196`). No `-fno-strict-aliasing`, `-fwrapv` or
`-fstack-clash-protection`. I found no strict-aliasing violation reachable from safe code
(`view_as` keeps the scalar type; arenas are index-based), and run-time arithmetic does not need
`-fwrapv`, so the first two are defense in depth. Owned arrays are stack values copied on call and
return (`90-backend.md` §10), so a large frame on Linux can step over the guard page without
`-fstack-clash-protection` (SUSPECTED; needs a Linux run).

**18. `Bool` is a C `enum`.** *medium, CONFIRMED by reading; the ABI break is SUSPECTED.*
`typedef enum oak_Bool {...} Bool;` is 4 bytes by implementation choice. `92-ffi.md` §2.6 avoids
an enum for union tags for this reason. Under `-fshort-enums` (the default of
`arm-none-eabi-gcc`) it is 1 byte and the layout assertions fail the build; across the FFI a
`[]Bool` is 4-byte elements where C code expects `bool`. To confirm: build a record with a `Bool`
field for `freestanding/arm` with `OAK_CC=arm-none-eabi-gcc`.

**19. The contraction guard is clang-only.** *medium, SUSPECTED (no GCC here).* The pragma is under
`#if defined(__clang__)`. Driver builds are safe (`-std=c99 -ffp-contract=off`), but C written by
`--emit-c` and compiled with GCC's default GNU mode contracts `a*b+c` on arm64. To confirm:
compile `p12/p.c` with `gcc -O2` on Linux/arm64 and compare the first output line (0 expected).

**20. Native link inputs are limited to `link <file.a|.o>` inside the module and
`framework <Name>`.** *medium, CONFIRMED by spec (`83-modules.md` §4.6).* No system library
(`-lz`, `-lsqlite3`), no per-target object selection, no user C source; `OAK_CFLAGS` places
arguments before `program.c`, so `-l` given there is order-fragile with static archives.

**21. Issue status.** *CONFIRMED.* **#174** does not reproduce at the snapshot or at head: all
three shapes from the issue emit checked accesses (`oak_span_index_i64( items, (u64)( 0 ) )`,
`( lease ).base[ oak_lv_idx( ... ) ]`) and run; I found no regression test naming it. **#171** is
implemented by extent proofs rather than by one hoisted check: `sha256_compress_view` loads
`( block ).base[ i*4 + k ]` with no check under `len(block) >= 64` and `i < 16`; the unit emitted
for a program using `hash.sha256` holds 41 direct `.base[...]` accesses against 1
`oak_view_index_u8` call and 7 checked span reads, and SHA-256("abc") is correct. The additive guard `at + C <= len(v)` stays checked, which is right because it can
wrap; the form that proves is `len(v) >= C && at <= len(v) - C`.

### Low

**22. `STATUS.md:97` overstates the arithmetic row.** *low, CONFIRMED.* The Lean refinement and
`codegen/arithmetic_refinement_test.go` pin the helper *bodies*. Whether a helper is used at a
site is unproved, and wrong in findings 4 and 5.

**23. `C_BACKEND_SPEC.md` contradicts the implementation.** *low, CONFIRMED.* "No macro
metaprogramming" versus `OAK_ARITH_U`, `OAK_SHIFT_HELPERS`, `oak_store`, `oak_index`,
`core_slice`; it lists the FFI as "still to be fully specified". Findings 1 and 2 are macro bugs
that rule would have prevented.

**24. `view_as` computes `len * K` in `u32`.** *low, SUSPECTED.* `codegen/codegen.go:3609-3611`.
A wrapped product gives a shorter view, not an unsafe one. Needs a view of at least `2^32 / K`
records to confirm.

**25. File names reach C string literals through Go's `%q`.** *low, SUSPECTED.*
`codegen/arithmetic.go:196`, `codegen/codegen.go:3569`, `3736`, `codegen/ffi.go:131`, `150`,
`224`. Go and C escapes differ (finding 3's greedy `\x`). Needs a source path with a control byte
followed by a hex digit.

**26. `-pedantic` output.** *low, CONFIRMED.* `void function ... should not return void
expression`, 139 `-Wstatic-in-inline`, 24 `-Wstrict-prototypes`, 12 `'_Alignof' is a C11
extension` on one small program. Harmless today; it is the evidence that the dialect is GNU C.

### Outside my scope

- **Front end.** `x: i64 = -9223372036854775808` is rejected with `OAK-T1501 literal
  -9223372036854775808 does not fit in type i64` (snapshot and head); `i32` minimum is accepted.
- **Interpreter.** `oak repl`: `a: u8 = 0` then `u64(^a)` prints `-1` (finding 5's twin).
- **Checker.** Value names `u8`, `i32`, `f32`, `string`, `Bool` are accepted as globals and locals.

## 4. Freeze risks

1. **C symbol names are an ABI.** Root `pub` functions are implicit exports named `oak_<name>`;
   private functions, standard-library functions and internal twins are also global symbols.
   Decide what is promised. Recommendation: only `export("...")` symbols are stable; everything
   else is `static` or in a prefix documented as unstable; root `pub` stops being an implicit
   export before 1.0.
2. **Which Oak programs are valid depends on libc.** With today's blacklist a global named
   `stdout` compiles on Linux and not on macOS. Recommendation: stop including libc headers in the
   user translation unit (move reporting and host shims into a runtime unit), spell fixed-width
   types with compiler builtins, and keep helpers in a prefix users cannot spell (`oak__`,
   since `__` is already reserved by `83-modules.md`).
3. **Exported data layouts.** `string` is `{u8* data; u32 len}`, views and spans
   `{T* base; u32 len}`, `Bool` an `enum`, tags `u32`. Once headers ship these are frozen.
   Recommendation: fix `Bool` to a fixed-width typedef now; record the 32-bit length as a
   deliberate limit in `STABILITY.md`.
4. **`int`, `uint`, `uptr`, `byte`, `rune`.** They exist in the checker and not in the backend
   (finding 10). Recommendation: remove `int`/`uint`; make `byte`/`rune` real aliases; add `uptr`
   only with an FFI use.
5. **The compiler requirement.** `STABILITY.md` says nothing about the C dialect or supported
   compilers. Recommendation: state "GNU C99 with C11 atomics; GCC ≥ 11, clang ≥ 14, Apple clang
   ≥ 15, zig cc at a pinned version; MSVC not supported" and test exactly that matrix.
6. **Defaults.** `--opt` defaults to 1 and `-std=c99` (with trigraphs) is the build dialect.
   Changing either later is compatible in meaning but visible in performance and in finding 3.
7. **Trap behavior.** A trap is exit 133 on macOS and a different signal elsewhere, with or
   without a message. `oak help exit-codes` should define what a trapped program looks like.
8. **`:=`, scalar-match binders, ADT matches as operands.** Specified, and broken or miscompiled
   in the default build. Either they work at the freeze or they leave the frozen language.
9. **FFI rules.** The trust rule, the no-variadic rule, "struct fields must be Oak scalars"
   (the diagnostic says Oak scalars never cross raw), and the `link` grammar.

## 5. Gaps against a 1.0 user's expectations

| Gap | Addable after 1.0 compatibly? |
| --- | --- |
| Variadic extern bindings (`printf`, `open`, `fcntl`, `ioctl`) | Yes; but the silent mis-call (finding 13) should be documented or rejected before |
| `errno` access | Yes |
| Callbacks from C into Oak function values (`qsort`, signal handlers); today only `export` plus a C shim | Yes |
| Linking system libraries, per-target objects, user C sources | Yes |
| More than one Oak library in a process; C++-safe headers (`extern "C"`), prefixed typedefs | Header content is ABI: decide before |
| Located messages for bounds/shift/division traps | Yes |
| A build that needs no C compiler on tier 1 (`--link oak` covers only fully native programs) | Yes |
| MSVC / Windows | Yes (new target) |
| Debug information (`--debug`, PR #828) | Yes |
| Dead-code elimination of unused standard-library functions | Yes |

## 6. Debt and maintainability

- **The emitter re-derives types from syntax.** `localContainerOf`, `classifyContainer`,
  `parseTypeExpression` and `inferLocalType` rebuild by name what the checker already knows, with
  fail-open defaults: `return "void"` (`codegen/codegen.go:4086`), `varType = "i32"` (`4723`),
  a raw unchecked subscript for an unclassified container (`3396-3400`), `"ADT"` as a type name
  (`3821`). Findings 7, 10, 12 and #174 are this one design. `tc.ExpressionTypeAt` already exists
  and `sequence.go` uses it.
- **Macros carry semantics.** `oak_store`, `oak_index`, `core_slice` and the two-emission slice
  are where findings 1 and 2 live. No test asserts "each Oak operand is emitted exactly once".
- **Several match emitters** (`emitMatchReturn`, `emitMatchStatement`, `emitADTMatch`,
  `emitScalarMatch`, `emitMatchExpressionInline`) with different guarantees; two carry
  "simplified" / "for now" comments (`3882-3883`, `3904-3905`, `3917`).
- **`codegen/codegen.go` is 219 KB** with the preamble as Go string literals, one of them a
  single 3.8 KB line (`2520`).
- **The differential tests share a blind spot.** The interpreter and the C path agree on a wrong
  answer for `^` on narrow types; only the native lane is right. `e2e_evaluation_order_test.go`
  has no global-read case, and no test matches on an effectful scalar scrutinee.
- **Sanitizers exist (`oak test --sanitize`) but do not gate the C lane's own corpus** at
  `-O0` and `-O2` across compilers; findings 1–3 are found by ASan in seconds.
- **What a native replacement for the Lean helper proofs needs** (the maintainer's v1 direction):
  the proved object today is helper text, pinned by string comparison. Oak's own bit-level decider
  can state `oak_add_T`, `oak_shl_T`, the conversions and complement as fixed-width theorems
  (exhaustive at 8 and 16 bits, bit-blasted at 32 and 64). The missing half is site selection:
  that needs either per-body translation validation of the C lane against the checked Oak body,
  as the native lane has, or an explicit statement that proofs attach to the native lane only and
  the C lane is tested, not validated. Today `STATUS.md` reads as if the C lane were covered.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion (testable) | Size | Priority | Depends on |
| --- | --- | --- | --- | --- | --- | --- |
| CB-01 | Emit every operand once: replace `oak_store` and the owned-array slice with single-evaluation forms | Findings 1, 2: unchecked writes and oversized views | `final/` repro for finding 1 exits 7; `p14` and `p15b` trap or run clean under ASan at `-O0`/`-O2`; new test `TestEachOperandEmittedOnce` counts call occurrences for a call in every index, bound, scrutinee and store position | S | P0 | — |
| CB-02 | Emit `string` literals as numeric initializers (as `text_literal` already is) | Finding 3 | `"what??!"`, `"bell\x07a!"`, `"\x00abc"`, `"é1"` round-trip byte-exact; `sizeof(str_lit_N)` ≥ `.len` asserted in the emitted C | S | P0 | — |
| CB-03 | Fold every constant-context and literal-only scalar expression with the interpreter; truncate `^` to the operand width (and fix the interpreter) | Findings 4, 5 | `f4.oak`, `f5.oak` exit 0 on the C path; a table test compares each operator on `u8`/`u16`/`i8`/`i16` as global, local and `--native` | S | P0 | — |
| CB-04 | One match lowering: scrutinee evaluated once, catch-all binders declared, ADT matches usable as operands | Findings 6, 12 | `f6.oak` exits 0; `classify` and `u32(10) + (c ? ...)` build and return the interpreter's value | M | P0 | — |
| CB-05 | Type inferred declarations from the checker; delete the `i32` default | Finding 7 | `f7.oak` exits 0; `v := view(&a)`, `s := "x"` build; an unknown type is an Oak error, never `i32` | S | P0 | — |
| CB-06 | Hoist scalar global reads beside effectful siblings | Finding 8 | `p33` emits temporaries for `g + tick()` and `tick() + g`; `e2e_evaluation_order_test.go` gains both cases and passes on GCC and clang | S | P0 | — |
| CB-07 | Decide and implement the platform types | Finding 10, freeze risk 4 | Each of `int`, `uint`, `uptr`, `byte`, `rune` either builds and runs or is rejected by the checker with a diagnostic | S | P0 | maintainer decision |
| CB-08 | Separate namespaces: no libc headers in the user unit, helpers under `oak__`, non-exported functions `static` | Findings 11, 14; freeze risks 1, 2 | Every row of finding 11's table builds and exits 42 on darwin and Linux; `nm -g` of a library shows only `export` symbols and the runtime's | M | P0 | CB-15 design |
| CB-09 | Packed-field borrows: reject, or lower through an unaligned element type | Finding 9 | `f9.oak` is rejected with an Oak diagnostic, or runs clean under `-fsanitize=alignment` | S | P0 | — |
| CB-10 | `Bool` as a fixed-width typedef | Finding 18, freeze risk 3 | `sizeof(Bool)` is asserted in the emitted C and equal on every target with `-fshort-enums` on and off | S | P0 | — |
| CB-11 | C-lane gate: the e2e corpus under ASan+UBSan at `-O0` and `-O2`, plus a generated-expression differential test (C lane, native lane, interpreter) | Would have caught findings 1–7 | CI job fails on any sanitizer report or three-way disagreement; seeded with the `final/` programs | M | P0 | CB-01..05 |
| CB-12 | Supported-compiler statement and CI matrix; one dialect for build and test | §3.0 Q1/Q7, finding 17 | `STABILITY.md` names compilers and versions; CI builds and runs the corpus with each; `oak env` prints the resolved compiler and version; `cbuild.go` and `testrunner/native.go` share one flag list | M | P0 (statement), P1 (matrix) | — |
| CB-13 | C-stage failure policy | Finding 16 | A failing C compile prints one Oak-coded diagnostic naming the saved C file; warnings from generated code are not shown; a pre-emission pass turns each `OAK_UNSUPPORTED_*` site into a positioned Oak error | M | P1 | — |
| CB-14 | Located trap messages for bounds, shifts, division, conversions | Finding 15 | An out-of-range index prints `oak: index out of range at file:line` in hosted builds; a flag disables the strings | M | P1 | — |
| CB-15 | FFI declarations that cannot meet libc's; variadic bindings | Finding 13 | `c.extern("printf")`, `("puts")`, `("strlen")` build without C diagnostics on darwin and Linux; a variadic binding form creates the file in the `open` repro with mode 0644 | M | P1 (variadics P2) | CB-08 |
| CB-16 | Linkable libraries: shared runtime object, unique header guards, prefixed header typedefs, `extern "C"` | Finding 14 | Two Oak libraries link into one C program and both headers include in one unit, in C and C++ | M | P1 | CB-08 |
| CB-17 | Link inputs: system libraries, per-target selectors, C sources | Finding 20 | A module linking `z` builds for the host and one cross target | M | P2 | — |
| CB-18 | Close #174 with a regression test; close or narrow #171 | Finding 21 | A test holding the three #174 shapes; #171 updated with the proving guard form | S | P1 | — |
| CB-19 | Documentation truth: retire `C_BACKEND_SPEC.md`, correct `STATUS.md:97`, state the C lane's verification status | Findings 22, 23 | The row distinguishes helper bodies from site selection; the legacy file is removed or marked superseded | S | P1 | — |
| CB-20 | Linux hardening and size: `-fstack-clash-protection`, section garbage collection, default `-O2` for `oak build` | Finding 17; performance direction | A 1 GiB local array on linux faults at the guard page; hello-world carries no unused `oak_` functions | S | P1 | — |

## 8. Open questions for the maintainer

1. **Is the C lane inside the v1 verification claim?** Recommendation: no. Say that proofs attach
   to natively lowered bodies (`--verified`), and hold the C lane to CB-11 until it has per-body
   validation.
2. **Is "needs a C compiler" acceptable on tier 1, and should one be pinned or bundled?**
   Recommendation: accept it for 1.0 with a named, tested compiler set; do not bundle; document
   `zig cc` at a pinned version as the hermetic choice for cross builds and WASI; treat
   `--link oak` as the route to a compiler-free tier 1 after 1.0.
3. **Keep `int`, `uint`, `uptr`, `byte`, `rune`?** Recommendation in freeze risk 4.
4. **Are root `pub` functions implicit C exports?** Recommendation: no; `export("...")` only.
5. **Readable C or collision-proof C?** Recommendation: keep user names verbatim and remove what
   they can collide with (CB-08), rather than prefixing every user identifier.
6. **Default `--opt`.** Recommendation: 2 for `oak build` and `oak install`, 1 for `oak run` and
   `oak test`.
7. **Should a fixed-arity binding of a known-variadic libc function be rejected?** Recommendation:
   yes for the common POSIX set until variadic bindings exist, with the trust rule restated in the
   diagnostic.
