# 5. ADTs and Pattern Matching

Oak represents alternatives, optional values, and recoverable errors with
**closed nominal sum types** (algebraic data types) and exhaustive `?` pattern
matching. There are no exceptions and no null pointers.

## Declaring and matching sum types

A sum type lists its variants separated by `|`. A colon introduces a variant's
payload type; a bare variant carries unit:

```oak
RectSize: type = struct {
  width: u32
  height: u32
}

Shape: type =
  | Circle: u32
  | Rect: RectSize
  | Empty

area_approx: (s: Shape): u32 = s ?
  | .Circle(r) => u32(3) * r * r
  | .Rect(d) => d.width * d.height
  | .Empty => u32(0)

main: (): i32 {
  a: Shape = Shape.Circle(u32(4))
  b: Shape = .Rect(RectSize { width: u32(5), height: u32(6) })
  c: Shape = .Empty

  same: Bool = c == Shape.Empty
  ok: Bool = area_approx(a) == u32(48) && area_approx(b) == u32(30) && area_approx(c) == u32(0) && same
  ok ? 0 | 1
}
```

Constructors use `Type.Variant(payload)` when naming the type explicitly, or
`.Variant(payload)` when the expected type determines it (never legacy
`Type::Variant`). Match arms are evaluated in source order using `=>`, and
concrete sum types with comparable payloads support `==` and `!=`.

## Exhaustiveness checking

Every match over a closed sum type must cover all reachable cases. Forgetting a
variant is a compile-time error (`OAK-T0201`):

```oak reject=OAK-T0201
Signal: type =
  | Stop
  | Caution
  | Go

speed_limit: (s: Signal): u32 = s ?
  | .Stop => u32(0)
  | .Go => u32(50)
```

Redundant arms (`OAK-T0202`) are rejected as well. For open domains such as
`u32`, literal arms require a final wildcard `_` or binding arm to cover the
remainder.

## `Option[T]`, `Result[T, E]`, and `try` propagation

The standard prelude (`import(std)`) and every standard library package define
the two standard sum types:

- `Option[T]: type = Some: T | None` — presence or absence.
- `Result[T, E]: type = Ok: T | Err: E` — success payload or typed error.

Inside a function returning `Result[T, E]` or `Option[T]`, `try` propagates
`.Err(e)` (or `.None`) immediately and binds the `.Ok` (or `.Some`) payload.
`try` is desugared directly into a nested `?` match before type checking, so it
adds no exception runtime and follows the exact same borrow rules as a
hand-written match:

```oak
import(std)

ParseErr: type =
  | Empty
  | NotDigit

digit_value: (b: u8): Result[u32, ParseErr] {
  b >= u8(48) && b <= u8(57) ? .Ok(u32(b - u8(48))) | .Err(.NotDigit)
}

parse_two_digits: (src: []u8): Result[u32, ParseErr] {
  len(src) < u32(2) ? {
    .Err(.Empty)
  } | {
    tens: u32 = try digit_value(src[0])
    ones: u32 = try digit_value(src[1])
    .Ok(tens * u32(10) + ones)
  }
}

first_byte: (src: []u8): Option[u8] =
  len(src) == u32(0) ? .None | .Some(src[0])

first_digit: (src: []u8): Option[u32] {
  ch: u8 = try first_byte(src)
  ch >= u8(48) && ch <= u8(57) ? .Some(u32(ch - u8(48))) | .None
}

main: (): i32 {
  parsed_ok: Bool = parse_two_digits(str_bytes("42")) ?
    | .Ok(n) => n == u32(42)
    | .Err(_) => false

  parsed_err: Bool = parse_two_digits(str_bytes("4x")) ?
    | .Ok(_) => false
    | .Err(e) => e == ParseErr.NotDigit

  opt_ok: Bool = first_digit(str_bytes("7a")) ?
    | .Some(n) => n == u32(7)
    | .None => false

  (parsed_ok && parsed_err && opt_ok) ? 0 | 1
}
```

Because `try` re-raises by returning the enclosing block's value, it is legal
only in tail-result blocks of a `Result` or `Option` function — never inside a
`while` loop or a subexpression (`OAK-M0401`):

```oak reject=OAK-M0401
import(std)

ErrKind: type = | Bad

step: (n: u32): Result[u32, ErrKind] = n == u32(0) ? .Err(.Bad) | .Ok(n)

bad_loop: (n: u32): Result[u32, ErrKind] {
  i: u32 = u32(0)
  while i < n {
    _ = try step(i)
    i = i + u32(1)
  }
  .Ok(n)
}
```

---

Previous: [Chapter 4: Records and Structs](04-records-and-structs.md) ·
Next: [Chapter 6: Arrays, Views, Spans, and Borrowing](06-arrays-views-spans-and-borrowing.md)
