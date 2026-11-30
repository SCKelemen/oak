# 12. FFI and Targets

Oak has no inline C and no inline assembly inside function bodies. Foreign
libraries cross a typed boundary through the compiler-known `c` library, where
ABI types, pointer lifetimes, and trust assumptions are explicit.

## `c.*` types and `c.extern`

Every parameter and non-unit return type of a `c.extern("symbol")` binding
must be a `c.*` type (or a proven-layout `struct` / boundary tagged union
passed by value):

| Oak `c.*` type | C type | Explicit Oak conversion |
| --- | --- | --- |
| `c.Int8`..`c.Int64`, `c.UInt8`..`c.UInt64` | `int8_t`..`int64_t`, `uint8_t`..`uint64_t` | `c.Int32(x)` / `i32(x)` (same-width bijection) |
| `c.Int` / `c.UInt` | `int` / `unsigned int` | `c.Int(x)` / `i32(x)` |
| `c.Size` | `size_t` | `c.Size(u32_val)` (widening injection) |
| `c.Float` / `c.Double` | `float` / `double` | `c.Float(x)` / `f32(x)` |
| `c.Ptr` / `c.String` | `void *` / `const char *` | Opaque in Oak (`c.null()`, `c.String("lit")`, `c.cstr`, `c.span_of`) |

Passing Oak buffers to C uses argument forms that take a named view or span
binding and exist only inside extern calls, so the raw pointer can never escape
the call:

- `c.span_of(v)` expands a named read-only `[]T` view into two consecutive `(c.Ptr, c.Size)` arguments (element count, not bytes).
- `c.span_mut_of(s)` expands a named writable `[*]T` span into `(c.Ptr, c.Size)` with exclusive write authority for the call.
- `c.cstr(v)` passes a named NUL-terminated `[]u8` view (checked at the call) or NUL-terminated string literal for one `c.String` parameter.

```oak
c_abs: (n: c.Int): c.Int effects { } = c.extern("abs")
c_strlen: (s: c.String): c.UInt64 effects { } = c.extern("strlen")
c_strnlen: (buf: c.Ptr, limit: c.Size): c.Size effects { } = c.extern("strnlen")
c_bzero: (dst: c.Ptr, count: c.Size): () effects { } = c.extern("bzero")

main: (): i32 {
  mag: i32 = i32(c_abs(c.Int(-42)))

  // c.String("...") terminates a string literal; c.cstr checks named []u8 views.
  lit_len: u64 = u64(c_strlen(c.String("oak")))
  buf: [4]u8 = [4]u8{ 111, 97, 107, 0 }
  view_len: u64 = u64(0)
  {
    ro: []u8 = view(&buf)
    view_len = u64(c_strlen(c.cstr(ro)))
    _ = c_strnlen(c.span_of(ro))
  }
  {
    rw: [*]u8 = span(&buf)
    c_bzero(c.span_mut_of(rw))
  }

  ok: Bool = mag == 42 && lit_len == u64(3) && view_len == u64(3) && buf[0] == u8(0)
  ok ? 0 | 1
}
```

Putting a raw Oak integer type directly in an extern signature is rejected
with `OAK-F0101`:

```oak reject=OAK-F0101
bad_extern: (id: u32): c.Ptr = c.extern("lookup_device")
```

## Owned foreign buffers: `Buffer[T]`, `c.own`, and `c.disown`

For runtime-sized allocations returned by C (or a device runtime), `Buffer[T]`
provides single-owner custody inside Oak:

1. `b: Buffer[T] = c.own[T](ptr, count)` inside `unsafe` takes ownership of
   `count` elements of `T` (recorded as `OAK-B0110`).
2. `view(&b)`, `span(&b)`, and `len(b)` work like an owned array — every index
   is bounds-checked against `count`, and borrow exclusivity applies.
3. `c.disown(b)` returns the original `c.Ptr` for `free` and consumes `b`, so
   neither `b` nor any borrow of it can be used afterward (`OAK-B0111`).

```oak
c_malloc: (n: c.Size): c.Ptr effects { Memory.Allocate } = c.extern("malloc")
c_free: (p: c.Ptr): () effects { } = c.extern("free")

fill_seq: (dst: [*]u8): () {
  i: u32 = u32(0)
  while i < len(dst) {
    dst[i] = u8_trunc_u32(i + u32(1))
    i = i + u32(1)
  }
}

sum_bytes: (src: []u8): u32 {
  total: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(src) {
    total = total + u32(src[i])
    i = i + u32(1)
  }
  total
}

main: (): i32 {
  n: u32 = u32(6)
  p: c.Ptr = c_malloc(c.Size(n))
  total: u32 = u32(0)
  unsafe {
    buf: Buffer[u8] = c.own[u8](p, n)
    fill_seq(span(&buf))
    total = sum_bytes(view(&buf))
    c_free(c.disown(buf))
  }
  total == u32(21) ? 0 | 1
}
```

## Exporting C symbols and generating headers

Any `pub` function can export an explicit C ABI symbol with `export("symbol")`.
Passing `--header out.h` to `oak build` emits a self-contained C header
containing all exported struct/tagged-union typedefs (with compile-time layout
assertions) and prototypes for every exported function:

```oak
export("oak_tour_scale") pub scale: (x: u32, factor: u32): u32 = x * factor

main: (): i32 {
  scale(u32(6), u32(7)) == u32(42) ? 0 | 1
}
```

## Targets, `--native`, and `--verified`

Select a compilation target with `--target os/arch` (or `OAKOS`/`OAKARCH`).
`--native` lowers eligible bodies directly through Oak's AArch64 or RV64
backend; `--link oak` uses Oak's assembler and linker without invoking a C
compiler; and `--verified` implies `--link oak` and admits the build only when
**every** reached function body receives a `proven` verdict (refusing C
fallbacks and `trusted`/`witnessed` bodies). `--verified` is a scoped compiler
admission policy over lowered bodies, not a proof of the OS loader, libc, or
hardware.

| Target | Route |
| --- | --- |
| `darwin/arm64`, `linux/arm64`, `freestanding/arm64` | C backend and Oak-native AArch64 (`--native`, `--link oak`, `--verified`) |
| `linux/riscv64`, `freestanding/riscv64` | C backend and Oak-native RV64 (`--native`, `--link oak`, `--verified`) |
| `darwin/amd64`, `linux/amd64`, `freestanding/amd64` | C backend through external C compiler |
| `freestanding/arm`, `freestanding/riscv32` | C backend through cross compiler (`--cpu` selects MCU baseline) |
| `wasip1/wasm32` | C backend compiled against wasi-libc (runs under Wasmtime) |
| `core/wasm32` | Experimental direct OptIR-to-Wasm emission (import-free subset; `--verified` refused) |

```sh
# Emit a C header beside an object or executable.
oak build --header build/tour.h -o build/tour.o tour.oak

# Cross-compile through C or WASI.
oak build --target linux/arm64 -o build/app-arm64 .
oak build --target linux/riscv64 -o build/app-rv64 .
oak build --target wasip1/wasm32 -o build/app.wasm .
oak build --target freestanding/arm -o build/fw.o .
oak build --target core/wasm32 -o build/demo.wasm demo.oak

# Lower natively with Oak's assembler/linker, or require every body to prove.
oak build --native -o build/demo demo.oak
oak build --verified --target darwin/arm64 -o build/demo-macos demo.oak
oak build --verified --target linux/arm64 -o build/demo-arm64 demo.oak
oak build --verified --target linux/riscv64 -o build/demo-rv64 demo.oak
```

For full FFI details (including `c.out`, `c.argv_of`, `c.const`, `c.Fn`,
`Buffer[T, S]` custody states, and `arm64.*` intrinsics), see
[92-ffi.md](../spec/92-ffi.md) and the [target maturity matrix](../targets.md).

---

Previous: [Chapter 11: Proving and Protocols](11-proving-and-protocols.md) ·
[Tour Index](README.md)
