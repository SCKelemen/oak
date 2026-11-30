# Proving with Oak

Oak uses one language for programs, properties, and proofs. A proposition is an
ordinary `Bool` expression, universal quantification is a function parameter
list, a finite-state model is a `protocol` declaration, and a contract is an
`assert` or a `where` refinement. Because theorems are checked by the same type
and borrow checker that compiles your program, specifications cannot drift from
executable code into unparsed comment strings.

## Quick start

Save a file with theorems beside the functions they specify and run `oak prove`:

```oak prove
add_commutes: theorem (x: u8, y: u8) { x + y == y + x }

xor_roundtrip: theorem (x: u32, k: u32) { (x ^ k) ^ k == x }

div_mod_identity: theorem (x: u64, y: u64) {
  y == u64(0) || (x / y) * y + (x % y) == x
}
```

```sh
oak prove laws.oak
```

Each theorem is discharged automatically by the cheapest sound rung that covers
it: `add_commutes` by finite enumeration over all 65,536 byte pairs,
`xor_roundtrip` and `div_mod_identity` in zero BDD nodes by word-level algebra.
When a theorem is false — or can trap on any input — `oak prove` refutes it
with a concrete counterexample.

## The mental model

Verification in Oak is built on three principles from the language specification:

1. **No separate assertion language.** A `theorem` is a monomorphic `Bool`
   function checked by the same type, borrowing, and effect rules as runtime
   code. You can call a theorem directly from tests or debug checks, and you
   can prove theorems inside `*_test.oak` files alongside private package
   helpers.
2. **Honest, distinct verdicts.** Oak never collapses verification into a single
   "verified" bit. Theorem proving reports `decided`, `refuted`, `proved`, or
   `open`. Testing reports `tested`. Native machine-code validation reports
   `proven`, `witness-checked`, `trusted`, or `mismatch`. Every claim carries
   the exact evidence behind it.
3. **One declaration, every view.** A `protocol` declaration generates
   executable transition functions, a conformance monitor, static typestate
   handles, inductive and reachable-state proofs in `oak prove`, and optional
   TLA+ exports — all from one source of truth.

## Chapters

| Chapter | What it covers |
| --- | --- |
| [01. Theorems and verdicts](01-theorems-and-verdicts.md) | `theorem` syntax, `oak prove` and `--json`, verdicts, traps as refutations, counterexamples, LSP CodeLens & diagnostics, `*_test.oak` |
| [02. Discharge ladder and budgets](02-discharge-ladder-and-budgets.md) | Witness fast-path, word-level algebra & hypothesis propagation, exhaustive enumeration, ROBDDs, SAT + LRAT certificates, budgets, scaling advice |
| [03. Quantifiers, laws, and refinements](03-quantifiers-laws-and-refinements.md) | `forall`/`exists` with bounded witnesses, `laws { ... }` on records & scalar functions, `where` refinements, `static_assert`, constant tables |
| [04. Protocols and liveness](04-protocols-and-liveness.md) | `protocol` machines, inductive vs reachable-state BFS invariants, guard-exclusivity advisories, `eventually` liveness & fairness, TLA+ export |
| [05. Verified builds and the TCB](05-verified-builds-and-tcb.md) | `--native`, `--link oak`, `--verified`, per-body verdicts, compositional call summaries, `$OAKPROOFCACHE` & `--verify-fresh`, honest TCB table |
| [06. Coming from Lean 4, TLA+, Stateright, and Sail](06-from-lean-tla-sail-stateright.md) | Side-by-side translation tables, what Oak replaces natively today, and where Lean extraction (`--lean`) or external tools still apply |

## Normative specifications

This guide teaches how to use Oak's proof and verification tools in practice.
For complete normative rules and formal audit records, see:

- [Verification specification](../spec/125-verification.md) — theorems, the discharge ladder, SAT/LRAT certificates, and Lean extraction
- [Protocols specification](../spec/112-protocols.md) — `protocol` projections, typestate handles, monitors, and TLA+ conformance
- [Verification chain audit](../spec/126-verification-chain.md) — hop-by-hop status from source to executable per target
- [Assembler and native verification](../spec/94-assembler.md) — native lowering verdicts, compositional summaries, and `--verified`
- [Target support matrix](../targets.md) — per-target code generation and verification boundaries
- [Editor setup](../editors.md) — configuring `oak lsp` for inline proof CodeLens and diagnostics
