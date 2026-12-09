# 11. Proving and Protocols

Oak embeds specifications directly in source code using ordinary typed `Bool`
expressions. A `theorem` is typechecked, borrow-checked, and compiled like any
other function, and discharged by `oak prove`.

## Verdicts

`oak prove` runs a discharge ladder — finite exhaustive evaluation for small
domains, bit-level decision diagrams and SAT certificates for wide machine
integers, and optional Lean projection — and assigns every obligation one of
four verdicts:

| Verdict | Meaning |
| --- | --- |
| `decided` | Established automatically over the entire parameter domain (exhaustively or at the bit level). |
| `refuted` | Disproved with a concrete counterexample assignment printed in the report. |
| `proved` | Checked by an external proof checker (such as Lean via `--lean --check`). |
| `open` | Outside the automatic deciders' budget or subset; the reason is reported explicitly. |

## Writing theorems

A theorem declares universally quantified parameters and a `Bool` body (the
`: Bool` return type is implicit). Bounded quantifiers `forall (x: T) { ... }`
and `exists (x: T) { ... }` work over finite domains (`Bool`, `u8`, `i8`,
`u16`, `i16`, and payload-free sum types):

```oak prove
Color: type = Red | Green | Blue

next_color: (c: Color): Color = c ?
  | .Red => .Green
  | .Green => .Blue
  | .Blue => .Red

// Decided exhaustively over all 3 Color values.
color_cycle: theorem (c: Color) {
  next_color(next_color(next_color(c))) == c
}

// Decided exhaustively over u8 (256 cases) with a bounded quantifier.
u8_additive_inverse: theorem (x: u8) {
  exists (y: u8) { x + y == u8(0) }
}

// Decided at the bit level over all 2^64 pairs of (u32, u32).
add_commutes: theorem (x: u32, y: u32) { x + y == y + x }
xor_cancel: theorem (x: u32, y: u32) { (x ^ y) ^ y == x }
```

When a claim is false, `oak prove` refutes it with a concrete counterexample
rather than guessing:

```oak prove=refuted
// False: subtraction is not commutative (for example x=0, y=1).
sub_commutes: theorem (x: u8, y: u8) { x - y == y - x }
```

## Algebraic operator and function laws

Binary functions and `operator(...)` definitions may declare `laws { ... }`
naming `associative`, `commutative`, `identity(e)`, and `idempotent`. Laws
authorize regrouping inside `order bounded { ... }` blocks, and `oak prove`
automatically generates and discharges `law_<fn>_<law>` theorems for every
decidable operand type:

```oak prove
bit_or: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)), idempotent } =
  a | b

add_u32: (a: u32, b: u32): u32 laws { associative, commutative, identity(u32(0)) } =
  a + b
```

## Protocol state machines and invariants

A `protocol` declaration defines a finite state machine with optional typed
`data`, `init`, guarded transitions (`when ... then { ... }`), fairness
assumptions (`fair`), and liveness goals (`eventually`). From one declaration,
Oak synthesizes the executable scaffolding (`NameState`, `NameStep`,
`NameData`, `name_initial`, `name_legal`, `name_next`, plus a runtime
conformance monitor `NameMonitor`) and checks protocol properties in `oak prove`.

The `invariant` keyword, not parameter names, selects protocol-invariant
semantics. An invariant's parameter types identify `(s: NameState, d: NameData)`
(or `(s: NameState)` for a data-less protocol); a plain `theorem` remains a
universal claim. `oak prove` automatically generates the invariant's base-case
(`__base`) and inductive-step (`__step`) obligations and decides both alongside
any `eventually` liveness goals:

```oak prove
Quantum: protocol = {
  data { budget: u32 }
  init { budget: u32(2) }
  initial Running
  tick: Running -> Running when data.budget > u32(1) then { data.budget = data.budget - u32(1) }
  tick: Running -> Yielded when data.budget <= u32(1) then { data.budget = u32(2) }
  resume: Yielded -> Running
  fair tick
  fair resume
  eventually Yielded
  eventually Running -> Yielded
}

// Base case and inductive preservation over u32 are generated and decided automatically.
budget_in_range: invariant (s: QuantumState, d: QuantumData) {
  d.budget >= u32(1) && d.budget <= u32(2)
}
```

## Running `oak prove` and `oak protocol`

```sh
# Discharge every theorem, law, protocol invariant, and liveness entry.
oak prove examples/verification_quantum.oak

# Emit structured JSON verdicts with source locations and counterexamples.
oak prove --json examples/verification_quantum.oak

# Project a protocol to TLA+ and a TLC model-checker configuration.
oak protocol --tla Quantum -o Quantum.tla --cfg Quantum.cfg examples/verification_quantum.oak
```

For a deeper treatment of the discharge ladder, counterexample replay,
invariant synthesis, fairness, and `--verified` builds, see the companion guide
[Proving with Oak](../proving/README.md), the normative contracts in
[125-verification.md](../spec/125-verification.md) and
[112-protocols.md](../spec/112-protocols.md), and the runnable example in
[examples/verification_quantum.oak](../../examples/verification_quantum.oak).

---

Previous: [Chapter 10: Testing](10-testing.md) ·
Next: [Chapter 12: FFI and Targets](12-ffi-and-targets.md)
