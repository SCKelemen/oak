# 6. Arrays, Views, Spans, and Borrowing

Contiguous memory in Oak uses three distinct types. Every view and span carries
its length, is bounds-checked unless statically discharged, and is tracked by
the borrow checker without requiring lifetime annotations in ordinary code.

| Type | Ownership | Access | Created with |
| --- | --- | --- | --- |
| `[N]T` | Owned fixed-size array | Read and write | `[N]T{ ... }` or `[e1, ...]` |
| `[]T` | Borrowed read-only view | Read only (`{base, len}`) | `view(&owner)`, `view(span)`, `subslice` |
| `[*]T` | Borrowed writable span | Exclusive read and write (`{base, len}`) | `span(&owner)`, `subslice` |

## Views, spans, lexical scopes, and lending a span as a view

Borrowing follows two core exclusivity rules:

- Any number of read-only views (`[]T`) of an owner may coexist, while the
  owner cannot be mutated.
- A writable span (`[*]T`) has exclusive access to its region: while it is
  live, neither the owner nor any other borrow of that region may be used.

Borrows are lexically scoped to their block. Ending a `{ ... }` block releases
a span so the owner can be viewed again. You can also temporarily lend a live
writable span as a read-only view with `view(s)`: while the view lives, `s` is
suspended and becomes usable again as soon as the view ends.

```oak
sum: (values: []u32): u32 {
  total: u32 = u32(0)
  i: u32 = u32(0)
  while i < len(values) {
    total = total + values[i]
    i = i + u32(1)
  }
  total
}

bump_and_check: (s: [*]u32): u32 {
  s[0] = s[0] + u32(9)
  // Temporarily lend the writable span as a read-only view for one call.
  total: u32 = sum(view(s))
  // Direct access to s resumes once the call finishes.
  s[3] = total
  s[3]
}

main: (): i32 {
  data: [4]u32 = [4]u32{ 1, 2, 3, 4 }
  {
    writable: [*]u32 = span(&data)
    _ = bump_and_check(writable)
  }
  // Writable borrow ended; reading through view(&data) is valid.
  all: []u32 = view(&data)
  tail: []u32 = subslice(all, 2, 2)
  (data[0] == u32(10) && tail[0] == u32(3) && tail[1] == u32(19)) ? 0 | 1
}
```

## Disjoint writable reborrows and region-indexed returns

Slicing a named writable span with `subslice(s, start, count)` creates a
writable reborrow. While a child reborrow is live, direct use of the parent
span is suspended, **but two sibling reborrows may coexist when the compiler
proves their ranges disjoint** (for example, literal bounds over a span whose
owner length is known) — letting you split one buffer into independent halves
in safe code.

Functions may also return a borrowed view or span when the signature ties the
result to an input parameter's region:

- When exactly one parameter has a matching view/span type, the region may be
  elided (`drop_first: (xs: []u8): []u8`).
- When several parameters exist, name the region explicitly with `View[T, R]`
  or `Span[T, R]`. Regions are erased before code generation and add zero
  runtime cost.

```oak
pick_first[R]: (first: View[u8, R], second: []u8): View[u8, R] =
  subslice(first, u32(1), len(first) - u32(1))

drop_first: (xs: []u8): []u8 = subslice(xs, u32(1), len(xs) - u32(1))

swap_first: (a: [*]u32, b: [*]u32): () {
  tmp: u32 = a[0]
  a[0] = b[0]
  b[0] = tmp
}

main: (): i32 {
  nums: [4]u32 = [4]u32{ 10, 20, 30, 40 }
  {
    whole: [*]u32 = span(&nums)
    // Ranges [0, 2) and [2, 4) over [4]u32 are statically disjoint.
    left: [*]u32 = subslice(whole, 0, 2)
    right: [*]u32 = subslice(whole, 2, 2)
    swap_first(left, right)
  }

  a: [4]u8 = [4]u8{ 1, 2, 3, 4 }
  b: [2]u8 = [2]u8{ 9, 8 }
  picked: []u8 = pick_first(view(&a), view(&b))
  tail: []u8 = drop_first(picked)

  ok: Bool = nums[0] == u32(30) && nums[2] == u32(10) && len(tail) == u32(2) && tail[0] == u8(3)
  ok ? 0 | 1
}
```

## Borrow checker rejections

Using an owner directly while a writable span has exclusive access fails with
`OAK-B0102`:

```oak reject=OAK-B0102
conflict_owner: (): u32 {
  data: [2]u32 = [2]u32{ 1, 2 }
  s: [*]u32 = span(&data)
  s[0] = u32(5)
  data[0]
}
```

Passing the same writable span to two writable parameters (or creating
overlapping writable reborrows) fails with `OAK-B0108`:

```oak reject=OAK-B0108
write_both: (a: [*]u32, b: [*]u32): () {
  a[0] = u32(1)
  b[0] = u32(2)
}

alias_call: (): () {
  data: [2]u32 = [2]u32{ 0, 0 }
  s: [*]u32 = span(&data)
  write_both(s, s)
}
```

## `unsafe` and recorded assumptions

When disjointness depends on runtime indices that the static analyzer cannot
prove, you can assert disjointness inside an explicit `unsafe { ... }` block.
`unsafe` does **not** disable typing or bounds checking — every index access
stays bounds-checked — and the compiler records the assumption as an auditable
warning (`OAK-B0110`):

```oak
swap_dynamic: (buf: [*]u32, i: u32, j: u32): () {
  assert(i != j)
  unsafe {
    a: [*]u32 = subslice(buf, i, u32(1))
    b: [*]u32 = subslice(buf, j, u32(1))
    tmp: u32 = a[0]
    a[0] = b[0]
    b[0] = tmp
  }
}

main: (): i32 {
  vals: [3]u32 = [3]u32{ 10, 20, 30 }
  swap_dynamic(span(&vals), u32(0), u32(2))
  (vals[0] == u32(30) && vals[2] == u32(10)) ? 0 | 1
}
```

Under `--profile strict` ([Chapter 8](08-effects-and-discipline.md)), any
unadmitted `OAK-B0110` assumption rejects the build unless the module's
`oak.mod` explicitly records `admit OAK-B0110`:

```oak reject=OAK-B0110
swap_unchecked: (buf: [*]u32, i: u32, j: u32): () {
  unsafe {
    a: [*]u32 = subslice(buf, i, u32(1))
    b: [*]u32 = subslice(buf, j, u32(1))
    a[0] = b[0]
  }
}
```

---

Previous: [Chapter 5: ADTs and Pattern Matching](05-adts-and-matching.md) ·
Next: [Chapter 7: Generics and Refinements](07-generics-and-refinements.md)
