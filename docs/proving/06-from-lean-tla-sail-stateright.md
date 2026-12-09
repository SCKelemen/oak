# 06. Coming from Lean 4, TLA+, Stateright, and Sail

If you already use proof assistants, model checkers, or ISA specification
languages, Oak's verification surface is designed to look familiar while keeping
specifications inside the executable language. This chapter maps concepts from
Lean 4, TLA+/Apalache, Stateright, and Sail onto Oak — and states clearly where
external tools still carry obligations Oak does not automate today.

## From Lean 4

| Lean 4 concept | Oak equivalent | Notes |
| --- | --- | --- |
| `theorem f (x : UInt32) : P x = true` | `f: theorem (x: u32) { P(x) }` | Parameters are implicitly universally quantified; result is `Bool` |
| `by decide` / `by bv_decide` / `by omega` | `oak prove` (word-level, exhaustive, ROBDD, `--solver sat`) | Fully automatic — no tactic script; dual-checked LRAT under `--solver sat` |
| `List.all` / `List.any` over finite types | `forall (x: u8) { ... }`, `exists (x: u8) { ... }` | ROBDD cofactor elimination in milliseconds; extracts to `List.all`/`List.any` |
| Subtype `{ v : UInt16 // v < 8 }` | `Slot: type = u16 where value < u16(8)` | Checked construction `Slot(v)` traps on violation unless discharged |
| Algebraic typeclass laws (`Std.Associative`, etc.) | `laws { associative, commutative, idempotent, identity(e) }` | Checked automatically on both scalar functions and scalar-field records |
| `def` + separate specification proof | One executable Oak function + `theorem` in the same file | No translation gap between the code you run and the code you prove |

**Side-by-side** (a bit-vector theorem in Lean 4 vs. Oak):

```lean
theorem align8_idempotent (x : UInt32) :
    (((x + 7) &&& (~~~7)) + 7) &&& (~~~7) = (x + 7) &&& (~~~7) := by
  bv_decide
```

```oak prove
align8: (x: u32): u32 = (x + u32(7)) & (^u32(7))

align8_idempotent: theorem (x: u32) {
  align8(align8(x)) == align8(x)
}
```

**What Oak replaces natively today**: fixed-width arithmetic, bitwise, shift,
rotation, division/remainder algebra, finite records and sum types, bounded
quantifiers, operator laws, and finite-state protocols — with instant
counterexamples and in-editor CodeLens.

**Where `oak prove --lean` still carries open obligations**: unbounded induction
over recursive functions or dynamically sized lists/trees, floating-point
rounding error bounds (like `Oak.FloatBounds`), polymorphic metatheory, and
non-algebraic wide nonlinear arithmetic. Export open theorems with:

```sh
oak prove --lean out.lean file.oak
oak prove --lean out.lean --check file.oak
```

Write manual proofs in a separate `.lean` file importing `out.lean` (never edit
the generated projection). With `--check`, Oak runs Lean and appends `#print
axioms` for every open statement, promoting a row to `proved` only when Lean
succeeds using at most `propext`, `Classical.choice`, and `Quot.sound` (no
`sorryAx`, and no unguarded observation of which NaN an operation yielded).

## From TLA+ and Apalache

| TLA+ / Apalache concept | Oak equivalent | Notes |
| --- | --- | --- |
| `VARIABLES state, budget` | `data { budget: u32 }` + `initial Running` | Control state and data record live in one `protocol` declaration |
| `Init == ...` | `initial S` + `init { ... }` | Compiles directly into `name_initial()` and `name_initial_data()` |
| Action `Tick == state = "Running" /\ ...` | `tick: Running -> Running when ... then { ... }` | Guards and effects use ordinary Oak expressions |
| `INVARIANT BudgetOK` | `budget_ok: invariant (s: NameState, d: NameData) { ... }` | Proved inductively at bit level or by finite reachable-state BFS |
| `WF_vars(Tick)` / `SF_vars(Go)` | `fair tick` / `strongly fair go` | Checked natively by Emerson–Lei fair-trap search |
| `<>Yielded`, `Running ~> Yielded` | `eventually Yielded`, `eventually Running -> Yielded` | Checked on reachable states in `oak prove` and exported to `Liveness` |
| `Cardinality({k \in 0..N-1 : f[k]})` | `count(data.f)`, `all(...)`, `any(...)`, `none(...)` | Single declaration drives both Oak helper fold and TLA+ `FiniteSets` |

Two critical semantic differences to keep in mind:

1. **First-match vs. every-line guards**: Oak's executable `name_next` takes the
   first matching guarded line in declaration order, whereas TLA+ explores every
   enabled disjunct. Watch the `Name: guards of <step> from <State>` advisory
   row in `oak prove` — when it is `decided`, both readings are identical.
2. **Exact fixed-width arithmetic**: Oak protocol fields wrap at their machine
   width (`u8`, `u32`, etc.), whereas TLA+ models often use unbounded `Nat`/`Int`
   (which can hide wrap-around bugs that `oak prove` catches immediately).

When you need unbounded environment assumptions, custom temporal formulas beyond
`<>` and `~>`, or existing TLC/Apalache pipelines, generate the TLA+ model from
the Oak protocol with `oak protocol --tla Name --cfg out.cfg file.oak` and verify
any hand-written module against it with `oak protocol --conform`.

## From Stateright

| Stateright (Rust) concept | Oak equivalent | Notes |
| --- | --- | --- |
| `impl Model for MyModel` (`State`, `Action`) | `MyModel: protocol = { ... }` | Generates `MyModelState`, `MyModelStep`, `MyModelData` automatically |
| `Property::always(...)` | `name: invariant (s: NameState, d: NameData) { ... }` | Tries inductive proof first (scales to `u32`!), falls back to BFS |
| `Property::eventually(...)` | `eventually Target` / `eventually From -> Target` + `fair` | Fair-trap search built into `oak prove` |
| `Checker::spawn_bfs()` | Reachable-state exploration in `oak prove` | Bounded by `--cases`; replays traces on violation |
| Runtime model checking / simulation | `NameMonitor` (`name_observe`, `name_conforms`) + `derive.test_generate` | Same `NameStep` drives randomized simulation and conformance checks |

In Stateright, the Rust `Model` is typically a separate abstraction from your
production state machine, and you maintain the correspondence manually (see Oak's
own bounded pilot in `spec/stateright/`). In Oak, the `protocol` declaration
generates the executable transition functions, runtime monitor, and static
typestate handle directly — so the state machine you prove is the one you ship.
For open network/actor models with arbitrary message reordering and large
asynchronous topologies, you can pair a `protocol` conformance monitor with
Oak's deterministic simulation harness (`oak test`) or an external actor model
checker.

## From Sail

| Sail concept | Oak equivalent | Notes |
| --- | --- | --- |
| `bits(32)` / `bits(64)` bitvectors | `u32` / `u64` with total wrapping arithmetic and shifts | Fixed machine widths (`u8`, `u16`, `u32`, `u64`, `i8`..`i64`) |
| `mapping clause encdec` | Pure Oak `encode` / `decode` functions + `theorem` | Encode/decode round-trip over all \(2^{32}\) words decides in milliseconds |
| `function clause execute` | Pure `step` over a state record (`struct`) | Inlines cleanly into bit-level ROBDD and word-level proofs |
| External SMT / Lean export | Built-in word-level, ROBDD, and dual-checked SAT/LRAT | Plus native code validation via `oak build --verified` |

Here is a self-contained mini-ISA encode/decode/execute specification written
directly in Oak — both the round-trip law over all \(2^{32}\) encodings and the
register-preservation property of `step` decide automatically:

```oak prove
// 32-bit instruction format: [31:24]=op, [23:16]=rd (0..3), [15:0]=imm16
Inst: type = struct {
  op: u8
  rd: u8
  imm: u16
}

Regs: type = struct {
  r0: u32
  r1: u32
  r2: u32
  r3: u32
}

encode_inst: (ins: Inst): u32 =
  (u32(ins.op) << u32(24)) | (u32(ins.rd) << u32(16)) | u32(ins.imm)

decode_inst: (word: u32): Inst = Inst {
  op: u8_trunc_u32(word >> u32(24)),
  rd: u8_trunc_u32((word >> u32(16)) & u32(255)),
  imm: u16_trunc_u32(word & u32(65535))
}

// Opcode 1: rd = rd + zero_extend(imm)
step_inst: (s: Regs, word: u32): Regs {
  ins: Inst = decode_inst(word)
  ins.op != u8(1) ? s |
    ins.rd == u8(0) ? Regs { r0: s.r0 + u32(ins.imm), r1: s.r1, r2: s.r2, r3: s.r3 } |
    ins.rd == u8(1) ? Regs { r0: s.r0, r1: s.r1 + u32(ins.imm), r2: s.r2, r3: s.r3 } |
    ins.rd == u8(2) ? Regs { r0: s.r0, r1: s.r1, r2: s.r2 + u32(ins.imm), r3: s.r3 } |
    ins.rd == u8(3) ? Regs { r0: s.r0, r1: s.r1, r2: s.r2, r3: s.r3 + u32(ins.imm) } |
    s
}

// Decoding an encoded instruction recovers every field
encdec_roundtrip: theorem (ins: Inst) {
  decode_inst(encode_inst(ins)) == ins
}

// Executing ADD-imm into r1 updates r1 and leaves r0, r2, r3 untouched
step_add_imm_r1: theorem (s: Regs, imm: u16) {
  word: u32 = encode_inst(Inst { op: u8(1), rd: u8(1), imm: imm })
  next: Regs = step_inst(s, word)
  next.r0 == s.r0 && next.r1 == s.r1 + u32(imm) && next.r2 == s.r2 && next.r3 == s.r3
}
```

**Where Sail still applies**: Oak does not yet have arbitrary bit-widths (such
as `bits(5)` or `bits(12)` as first-class types without masking) or a full
executable model of architectural MMU translation, exception levels, and
weak-memory hardware axioms. Oak's own ARM64 and RV64 native verifier models
remain bridged to Arm's Sail ASL and `sail-riscv` in Lean (see
[Chapter 05](05-verified-builds-and-tcb.md) and
[126-verification-chain.md](../spec/126-verification-chain.md)).
