# 8. Effects and Discipline

Oak checks two operational guarantees across the call graph at compile time:
**effects** (what a function is allowed to do) and **discipline** (bounded
stack depth, bounded loops, and zero unreviewed warnings).

## Effect classes, `effects`, and `forbids`

Effects are named `Namespace.Name` classes. Core classes include:

| Effect class | Meaning |
| --- | --- |
| `Memory.Allocate` | Dynamic allocation (entered via `effects` clauses on allocators/externs) |
| `Thread.Block` | Blocking wait or synchronization |
| `Os.Syscall` | Operating system call |
| `Host.Read`, `Host.Write`, `Host.Entropy` | Standard library host I/O and entropy boundaries |
| `Memory.AtomicLoad`, `Memory.AtomicStore`, `Memory.AtomicRMW` | Atomic memory operations (charged automatically by atomic builtins) |

Programs may also introduce domain-specific classes (such as `Device.Launch` or
`Cache.Write`) simply by naming them in an `effects { ... }` clause.

- `effects { ... }` declares the effects a function performs.
- `forbids { ... }` rejects any transitive call path reaching a listed effect
  (`OAK-E0101`), or reaching an extern or unrowed callback whose effects are
  unknown (`OAK-E0103`).
- A function type can carry an **effect row** (`(u32) -> u32 effects { }`):
  every value stored into or passed to that type is checked against the row
  (`OAK-E0105`), and calls through the value contribute only the row's effects.

```oak
alloc_slot: (n: u32): u32 effects { Memory.Allocate } = n

double_it: (x: u32): u32 = x + x

Step: type = struct {
  run: (u32) -> u32 effects { }
}

apply_pure: (f: (u32) -> u32 effects { }, x: u32): u32 forbids { Memory.Allocate } = f(x)

run_step: (s: Step, x: u32): u32 forbids { Memory.Allocate } {
  cb: (u32) -> u32 effects { } = s.run
  cb(x)
}

main: (): i32 {
  // Initialization phase may call allocating code.
  reserved: u32 = alloc_slot(u32(4))

  // Hot path forbids Memory.Allocate, even through function values and struct fields.
  step: Step = Step { run: double_it }
  a: u32 = apply_pure(double_it, reserved)
  b: u32 = run_step(step, u32(21))
  (a == u32(8) && b == u32(42)) ? 0 | 1
}
```

Reaching a forbidden effect anywhere down the call graph is rejected with
`OAK-E0101` naming the full call path:

```oak reject=OAK-E0101
reserve_mem: (n: u32): u32 effects { Memory.Allocate } = n

helper: (n: u32): u32 = reserve_mem(n)

hot_path: (n: u32): u32 forbids { Memory.Allocate } = helper(n)
```

## Safe recursion and bounded loops

Oak's discipline analyzer enforces bounded execution:

- **No unbounded stack recursion (`OAK-D0101`):** any call cycle containing a
  non-tail call is rejected in **every** profile (default and strict alike).
  Use tail recursion ([Chapter 3](03-functions-and-control.md)) or a loop
  instead.
- **Canonical bounded loops (`OAK-D0103`):** a `while` loop whose condition is
  `i < bound` (or safe `i <= bound`) with an invariant bound and unconditional
  `i = i + k` advance where the counter cannot wrap is statically recognized as
  bounded. Any other `while` loop records an `OAK-D0103` warning.

Non-tail recursion is always rejected (`OAK-D0101`):

```oak reject=OAK-D0101
fact: (n: u32): u32 = n <= u32(1) ? u32(1) | n * fact(n - u32(1))
```

A loop without a statically evident bound records `OAK-D0103` — a warning in
`default` profile and a hard error under `--profile strict`:

```oak reject=OAK-D0103
halve_until_zero: (n: u32): u32 {
  cur: u32 = n
  steps: u32 = u32(0)
  while cur > u32(0) {
    cur = cur >> u32(1)
    steps = steps + u32(1)
  }
  steps
}
```

## `--profile strict`, `steady`, and `admit` in `oak.mod`

Select the discipline profile on the command line or permanently per module in
`oak.mod`:

```sh
oak vet --profile strict ./...
oak build --profile strict -o build/app .
oak test --profile strict ./...
```

In `oak.mod`, a module can enforce `profile strict`, mark allocation-free
steady-state entry points with `steady <package-path> <function>` (checked as
`forbids { Memory.Allocate }`, reporting `OAK-E0104`), and explicitly audit
accepted assumptions with `admit <code>`:

```oak-mod
module example.com/worker
oak 0.1.0
profile strict
steady example.com/worker/engine handle_frame
admit OAK-B0110
```

Profiles and admissions are **per module**: a strict application is not blocked
by warnings inside a dependency, and an `admit` line keeps the assumption
visible in `oak vet` while documenting that the module's maintainers reviewed
and accepted it.

---

Previous: [Chapter 7: Generics and Refinements](07-generics-and-refinements.md) ·
Next: [Chapter 9: Modules and Packages](09-modules-and-packages.md)
