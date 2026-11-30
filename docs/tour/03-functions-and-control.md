# 3. Functions and Control

Oak keeps control flow small and expression-oriented: functions, `?`
conditionals, lexical blocks, `while`, `break`, `return`, `defer`, and
compiler-lowered tail recursion.

## Functions, `?` conditionals, blocks, `while`, `break`, and `return`

Functions are declared as `name: (params): Ret = expr` or with a block body
`name: (params): Ret { ... }`. Parameters sharing a type may be grouped
(`a, b: i32`).

- `?` is both conditional expression (`cond ? a | b`) and one-armed statement
  guard (`cond ? { ... }`). There are no `if`/`else` keywords.
- A bare `{ ... }` block introduces a lexical scope whose bindings end at `}`
  and whose assignments reach enclosing locals.
- `while` repeats while a `Bool` condition holds; `break` exits the innermost
  `while`; `return e` exits the enclosing function from any depth.

```oak
clamp_i32: (v, lo, hi: i32): i32 = v < lo ? lo | (v > hi ? hi | v)

find_first: (xs: []u32, target: u32): u32 {
  len(xs) == u32(0) ? { return u32(0) }
  found: u32 = len(xs)
  i: u32 = u32(0)
  while i < len(xs) {
    xs[i] == target ? {
      found = i
      break
    }
    i = i + u32(1)
  }
  found
}

main: (): i32 {
  data: [5]u32 = [5]u32{ 4, 8, 15, 16, 23 }
  idx: u32 = find_first(view(&data), u32(15))

  acc: i32 = 1
  {
    step: i32 = 41
    acc = acc + step
  }

  ok: Bool = clamp_i32(-5, 0, 10) == 0 && idx == u32(2) && acc == 42
  ok ? 0 | 1
}
```

Loop and assertion conditions must be `Bool` — integers and other types are
rejected with no implicit truthiness (`OAK-T1102`):

```oak reject=OAK-T1102
non_bool_loop: (x: i32): i32 {
  while x {
    break
  }
  x
}
```

## Deferred statements (`defer`)

`defer` schedules a single statement — a call, an assignment, or a discard —
to run when its **enclosing block** exits, after the block's result value is
computed and before the block yields it. Multiple `defer` statements in one
block run in LIFO (reverse) order, and `break` or `return` runs every pending
`defer` for each block it exits.

`defer` is a static AST reordering with zero heap allocation and no closures:
the deferred statement evaluates when it runs, reading current bindings.

```oak
push_log: (out: [*]u32, cursor: [*]u32, value: u32): () {
  idx: u32 = cursor[0]
  out[idx] = value
  cursor[0] = idx + u32(1)
}

record_trace: (out: [*]u32): u32 {
  pos_storage: [1]u32 = [1]u32{ 0 }
  cursor: [*]u32 = span(&pos_storage)
  {
    defer push_log(out, cursor, u32(30))
    defer push_log(out, cursor, u32(20))
    push_log(out, cursor, u32(10))
  }
  cursor[0]
}

main: (): i32 {
  log: [3]u32 = [3]u32{ 0, 0, 0 }
  written: u32 = record_trace(span(&log))
  ok: Bool = written == u32(3) && log[0] == u32(10) && log[1] == u32(20) && log[2] == u32(30)
  ok ? 0 | 1
}
```

## Guaranteed constant-stack tail recursion

Oak rejects unbounded stack-consuming recursion (`OAK-D0101`, covered in
[Chapter 8](08-effects-and-discipline.md)) and guarantees constant-stack
lowering for tail recursion itself, rather than hoping a C optimizer performs
tail-call elimination:

- **Self tail recursion** compiles directly to a loop (`while (1)` with
  parameter rebinding) even at `--opt 0`.
- **Mutual tail recursion** between package functions with matching parameter
  types and return type compiles to a single-frame state-machine trampoline.

Both forms run at arbitrary depth without growing the call stack:

```oak
sum_tail: (n: u32, acc: u32): u32 =
  n == u32(0) ? acc | sum_tail(n - u32(1), acc + n)

is_even: (n: u32): Bool = n == u32(0) ? true | is_odd(n - u32(1))
is_odd: (n: u32): Bool = n == u32(0) ? false | is_even(n - u32(1))

main: (): i32 {
  // Deep recursion runs in one stack frame even at -O0.
  total: u32 = sum_tail(u32(1000), u32(0))
  even: Bool = is_even(u32(100000))
  odd: Bool = is_odd(u32(99999))
  (total == u32(500500) && even && odd) ? 0 | 1
}
```

---

Previous: [Chapter 2: Values and Integers](02-values-and-integers.md) ·
Next: [Chapter 4: Records and Structs](04-records-and-structs.md)
