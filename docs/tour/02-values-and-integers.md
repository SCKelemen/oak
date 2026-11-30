# 2. Values and Integers

Oak has fixed-width machine integers, IEEE 754 floating-point types, `Bool`,
and UTF-8 `string`. Every width is explicit and every potentially lossy
operation is named.

## Core value types

| Type | Width / Representation | Notes |
| --- | --- | --- |
| `u8`, `u16`, `u32`, `u64`, `u128` | 8, 16, 32, 64, 128-bit unsigned | Wrapping `+ - *`; trapping `/ %` and shifts; unsigned-only bitwise ops. |
| `i8`, `i16`, `i32`, `i64` | 8, 16, 32, 64-bit two's-complement signed | Wrapping `+ - *`; trapping `/ %`; no `i128` and no signed bitwise ops. |
| `f32`, `f64` | IEEE 754 binary32 / binary64 | Exact round-to-nearest-even; no reassociation or contraction; never traps. |
| `Bool` | `true` or `false` | Capitalized; conditions require `Bool` (no integer truthiness). |
| `string` | Validated UTF-8 text | Distinct from raw bytes (`[]u8`); `str_bytes(s)` exposes its bytes. |

Storage-only float formats (`f16`, `bf16`, `f8e4m3`, `f8e5m2`) also exist for
buffers and convert explicitly to and from `f32`.

## Fixed-width arithmetic and bitwise operations

Integer literals take their width from context (`x: u8 = 255`, `0xFF`,
`0b1010`, or canonical radix form `16rFF`). Arithmetic operators `+`, `-`, `*`,
and unary `-` are **total** and wrap modulo `2^N` in the operand's width:

- `/` and `%` trap on division by zero; `MIN / -1` yields `MIN` with remainder `0`.
- Bitwise `&`, `|`, `^`, `<<`, `>>`, and prefix complement `^x` require the
  same **unsigned** width on both sides.
- Shifts are never undefined behavior: a constant shift count reaching the
  operand's bit width is a compile error, and a variable count reaching the
  width traps at run time.

```oak
main: (): i32 {
  wrapped: u8 = u8(255) + u8(1)
  neg: u8 = -u8(1)

  mask: u32 = 0xFF00 | 0x000F
  cleared: u32 = mask & ^u32(0x000F)
  shifted: u32 = cleared >> u32(8)

  wide_a: u128 = u128(1) << u128(64)
  wide_b: u128 = wide_a + u128(42)

  ok: Bool = wrapped == u8(0) && neg == u8(255) && shifted == u32(0xFF) && wide_b > wide_a
  ok ? 0 | 1
}
```

A constant shift count at or beyond the operand width is rejected at compile
time (`OAK-T1503`):

```oak reject=OAK-T1503
bad_shift: (x: u32): u32 = x << 32
```

Mixing signedness or applying bitwise operators to signed integers is rejected
(`OAK-T1103`):

```oak reject=OAK-T1103
bad_mask: (x: i32): i32 = x & i32(0xFF)
```

## Explicit conversions and checked arithmetic

Value-preserving widening uses the target constructor (`u64(x)` from `u32`,
`i64(x)` from `i32` or `u32`, `u128(x)` from `u64`). Every narrowing or
signedness change uses an explicit `{target}_{op}_{source}` name:

- `trunc` — low bits, wraps modulo `2^N` (`u32_trunc_u64`).
- `saturating` — clamps to the target range (`u8_saturating_u32`).
- `bits` — same-width bit-pattern reinterpretation (`i32_bits_u32`, `u32_bits_i32`).
- `checked` — returns `Result[target, Overflow]` (requires `Result` and `Overflow`, provided by `import(std)`).

When wrapping is not what you want — offsets, capacities, counters — spell the
exact overflow behavior with `{type}_checked_{add,sub,mul}`,
`{type}_saturating_{add,sub,mul}`, or `{type}_trapping_{add,sub,mul}` (for
widths up to 64 bits):

```oak
import(std)

main: (): i32 {
  big: u64 = u64(0x1_0000_002A)
  low: u32 = u32_trunc_u64(big)
  clamped: u8 = u8_saturating_u32(u32(500))
  as_signed: i32 = i32_bits_u32(u32(0xFFFFFFFF))

  sat: u8 = u8_saturating_add(u8(250), u8(20))
  exact: u32 = u32_trapping_add(u32(40), u32(2))

  overflowed: Bool = u32_checked_add(u32(0xFFFFFFFF), u32(1)) ?
    | .Ok(_) => false
    | .Err(_) => true

  ok: Bool = low == u32(42) && clamped == u8(255) && as_signed == -i32(1)
    && sat == u8(255) && exact == u32(42) && overflowed
  ok ? 0 | 1
}
```

## Floats, `Bool`, and `string`

Floating-point literals require a decimal point or exponent (`1.0`, `2.5e-3`,
`0x1.8p1`) and never mix silently with integer literals. Every operation rounds
to nearest even with no contraction (`a * b + c` is two roundings; single
rounding is `fma(a, b, c)`). Widening `f64(x)` is exact; narrowing and integer
conversions are explicit (`f32_round_f64`, `f32_round_i32`,
`i32_saturating_f32`, `i32_trunc_f32`, `u32_bits_f32`).

Strings hold validated UTF-8 text. Adjacent string literals fold at parse time
with `+` (runtime `string` values have no `+`, because concatenation requires
storage). `str_bytes` projects a `string` to its read-only byte view `[]u8`:

```oak
main: (): i32 {
  x: f32 = 3.0
  y: f32 = 4.0
  hyp: f32 = sqrt(fma(x, x, y * y))
  wide: f64 = f64(hyp)
  rounded: i32 = i32_saturating_f32(hyp)
  nan_check: Bool = !is_nan(wide) && is_finite(wide)

  label: string = "oak" + "-" + "lang"
  raw: []u8 = str_bytes(label)
  // 'o' is ASCII 111
  text_ok: Bool = len(raw) == u32(8) && raw[0] == u8(111)

  (rounded == i32(5) && nan_check && text_ok) ? 0 | 1
}
```

---

Previous: [Chapter 1: First Program](01-first-program.md) ·
Next: [Chapter 3: Functions and Control](03-functions-and-control.md)
