# 02. The Discharge Ladder and Budgets

When you run `oak prove`, each theorem moves down a deterministic **discharge
ladder**. Earlier rungs are faster and cheaper; later rungs handle harder
semantic obligations; every rung fails closed so a budget limit or unsupported
construct becomes `open`, never a false `decided`.

```text
  theorem (checked AST + semantic model)
     │
     ├─► 1. Witness fast-path (boundary + 256 xorshift inputs; 8,192 quant-step cap)
     │        └─ false or trap confirmed ─────────────────────────────► refuted
     │
     ├─► 2. Word-level algebra & equality-hypothesis propagation (0 BDD nodes)
     │        └─ claim holds + all traps impossible ──────────────────► decided
     │
     ├─► 3. Exhaustive finite evaluation (domain ≤ --cases, default 65,536;
     │      skipped before bit-level when body/callee has a `while` loop)
     │        └─ all cases hold / counterexample found ───────────────► decided / refuted
     │
     ├─► 4. Bit-level ROBDD race (Go + Oak solver; 3 variable orders; 2,000,000 nodes)
     │        └─ tautology / confirmed counterexample or trap ────────► decided / refuted
     │
     ├─► 5. SAT + LRAT certificate rung (--solver sat; default max(200k, 100*clauses))
     │        └─ LRAT accepted by Go & Oak kernels / confirmed model ─► decided / refuted
     │
     └─► 6. Lean projection (--lean out.lean [--check])
              └─ Lean checks with standard axioms only ───────────────► proved  (else open)
```

## Rung 1: Witness fast-path

Before constructing any symbolic diagram, the bit-level decider evaluates the
lowered theorem on a deterministic witness suite: boundary values of each
parameter (`0`, `1`, max unsigned, signed min/max, powers of two), pairwise
combinations of the first two parameters, and 256 pseudo-random inputs from a
fixed xorshift sequence.

Wrong theorems fail here in milliseconds with zero BDD nodes. To prevent nested
quantifiers from hanging the witness pass, total quantifier body evaluations are
capped at **8,192 steps** (`witnessQuantifierStepBudget`): hitting that cap
aborts the witness pass inconclusively and hands the theorem straight to the
sound word-level and ROBDD deciders.

## Rung 2: Word-level algebra and equality-hypothesis propagation

Before any bit-blasting runs, `oak prove` applies two sound word-level passes
in time linear in the term DAG:

1. **Equality-hypothesis propagation** harvests parameter equalities implied by
   disjunctions (`x != K || ...`), conjunctions (`!(x == K && ...)`), and
   conditionals (`x == K ? ... | true`), including parameter aliasing (`x == y`),
   and substitutes them into sibling terms and trap conditions. Speculative
   branch specialization is capped at **16,384 visits** (`hypothesisVisitLimit`);
   exhaustion discards the rewrite cleanly and leaves the original term intact.
2. **Word-level polynomial and bitwise normalization** reduces each expression
   modulo \(2^w\) to a canonical polynomial over interned atoms (products stop
   distributing past **2,048 monomials**), canonicalizes associative/commutative
   bitwise chains (`^`, `&`, `|`) with complement cancellation (`x & ^x == 0`,
   `x | ^x == ^0`) and absorption (`x & (x | y) == x`), and proves direct
   unsigned bounds under known-nonzero divisors (`b != 0`) or valid shift counts.

All of the following 64-bit theorems decide in **0 BDD nodes** — including
64-bit multiplication and division identities that would otherwise blow up every
bit-blaster:

```oak prove
// 64-bit division, remainder, and shift bounds (0 BDD nodes)
u64_divmod: theorem (x: u64, y: u64) { y == u64(0) || (x / y) * y + (x % y) == x }
u64_div_le: theorem (x: u64, y: u64) { y == u64(0) || x / y <= x }
u64_rem_lt: theorem (x: u64, y: u64) { y == u64(0) || x % y < y }
u64_shr_le: theorem (x: u64, n: u64) { n >= u64(64) || (x >> n) <= x }

// Bitwise AC, cancellation, absorption, and ring identities (0 BDD nodes)
poly_xor_cancel: theorem (x: u64, y: u64, z: u64) { ((x + y) ^ z) ^ (y + x) == z }
absorb_and_or: theorem (x: u64, y: u64) { x & (x | y) == x }
diff_squares: theorem (x: u64, y: u64) { (x + y) * (x - y) == x * x - y * y }

// Equality-hypothesis propagation (constant pinning and parameter aliasing)
pin_u64_mul: theorem (x: u64, y: u64) {
  x == u64(1000003) && y == u64(999983) ? x * y == u64(999985999949) | true
}
pin_param_eq: theorem (x: u64, y: u64, z: u64) {
  x != y || (x + z) * x == (y + z) * y
}
```

The word-level layer **only proves** (or simplifies trap obligations proved
impossible); it never refutes. False claims and reachable traps fall through to
the witness pass and bit-level decider.

## Rung 3: Exhaustive finite evaluation (`--cases`)

When the Cartesian product of a theorem's parameter domains is at most
`--cases` (default **65,536**), and neither the theorem nor any callee contains
a `while` loop, `oak prove` evaluates the body on every input in declaration
order (last parameter varying fastest).

Eligible finite parameter types are `Bool`, `u8`, `i8`, `u16`, `i16`,
payload-free sum types, `where` refinements of finite integers (enumerating only
admitted values), and declared records of those types:

```oak prove
Mode: type = Read | Write | Admin

Flags: type = struct {
  active: Bool
  level: u8
}

// 3 * 2 * 256 = 1,536 cases: decided exhaustively
mode_or_level: theorem (m: Mode, f: Flags) {
  is_admin: Bool = m == Mode.Admin
  bonus: u8 = is_admin ? u8(1) | u8(0)
  f.level + bonus - bonus == f.level && (!f.active || f.active)
}
```

Three subtleties of the exhaustive rung:

- **Empty domains**: a theorem with an empty parameter domain (such as a `where`
  refinement with zero admitted values) holds vacuously in `all 0 cases`.
- **Loop-heavy bodies**: if the theorem or a callee has a `while` loop, the
  prover tries the bit-level rung *first* (where an unrolled loop is a single
  term) and falls back to enumeration only if the bit level declines.
- **NaN honesty**: floating-point operations leave the sign, quiet bit, and
  payload of any NaN result implementation-defined. Every rung tracks whether a
  claim inspects which NaN an operation yielded; claims that depend on one
  implementation's NaN stay `open` rather than falsely deciding.

## Rung 4: Bit-level ROBDD decider (`--solver`)

Parameters wider than `--cases` (`u32`, `u64`, `i32`, `i64`, `f32`, `f64`,
records, fixed arrays, and sum types) lower into the assembler verifier's
fixed-width term language and are bit-blasted into complement-edge Reduced
Ordered Binary Decision Diagrams (ROBDDs) with a node budget of **2,000,000
nodes** (`asm.NodeBudget`).

Three variable orders race concurrently over the same terms — the first to
settle cancels the others:

1. **`interleaved`** (always): bit `j` of every leaf adjacent — keeps adders and
   comparisons linear.
2. **`blocks`** ("parameters in blocks", when there are multiple root
   parameters): each root parameter's leaves grouped together — keeps
   independent aggregate normalizations linear.
3. **`control`** ("control bits first", when the theorem has a proper subset of
   branch/shift control leaves): guard and shift-count bits ordered before data
   bits.

Data-dependent loops in theorems are unwound progressively at **4**, **16**, and
**64** iterations, with an explicit obligation proving the loop has exited by
the unrolling depth.

```oak prove
// Bit-level arithmetic/bitwise identities beyond pure polynomial equality
or_minus_and_is_xor: theorem (x: u64, y: u64) { (x | y) - (x & y) == x ^ y }
twos_complement_sub: theorem (x: u32, y: u32) { x - y == x + (^y) + u32(1) }

// Data-dependent loop unwound and proved to exit within 4 iterations
find_zero_bounded: (a: [4]u32): u32 {
  i: u32 = u32(0)
  while i < u32(4) && a[i] != u32(0) { i = i + u32(1) }
  i
}

find_zero_in_bounds: theorem (a: [4]u32) {
  idx: u32 = find_zero_bounded(a)
  idx <= u32(4) && (idx == u32(4) || a[idx] == u32(0))
}
```

### Selecting the solver backend (`--solver` and `--cross`)

| Flag | Behavior |
| --- | --- |
| `--solver oak` *(default)* | Runs the self-hosted Oak ROBDD solver (`prove/solver/bdd.oak`) across variable-order workers; with `--cross go` *(default)*, the Go decider replays the winning order and must agree on verdict and node count |
| `--solver go` | Runs the in-process Go ladder directly (no child solver binary) |
| `--solver sat` | Runs the Go ladder, then the SAT + LRAT certificate rung for bit-level obligations |
| `--solver self` | Runs the self-hosted Oak proof shell end-to-end on a single file (after Go frontend validation); with `--cross go`, every row must match the Go ladder |
| `--solver wasm` | Runs the Oak bit-level solver inside a WASI Preview 1 module (`--solver-module` selects `solver.wasm`) |
| `--cross none` | Skips Go proof-decision cross-checking (frontend type/borrow checking always runs) |

## Rung 5: SAT + LRAT certificates (`--solver sat`)

ROBDDs blow up on wide bit-mixing circuits (for example multi-operand shifts and
multipliers or complex page-scaling bounds) where CDCL SAT solvers thrive.
`--solver sat` encodes bit-level obligations via Tseitin CNF, runs the CDCL SAT
solver written in Oak (`prove/solver/sat.oak`) — or an external solver named by
`OAK_SAT_SOLVER` (such as CaDiCaL) — and **never trusts the solver**:

- An `UNSATISFIABLE` verdict promotes a theorem to `decided` **only** when its
  LRAT proof certificate is bound to the exact original CNF formula and accepted
  by **two independent checking kernels**: Go (`internal/lrat`) and Oak
  (`prove/solver/lrat.oak`).
- A `SATISFIABLE` model counts as `refuted` only after `prove/solver/model.oak`
  verifies the assignment against the original CNF and source-term evaluation
  confirms the counterexample.

```sh
oak prove --solver sat --conflicts 500000 wide_bounds.oak
OAK_SAT_SOLVER=cadical oak prove --solver sat wide_bounds.oak
oak prove --cnf ./dimacs-out wide_bounds.oak
```

`--conflicts N` sets a flat conflict cap per obligation; the default (`0`)
scales automatically to `max(200_000, 100 * clauses)`.

## Budgets, `--timeout`, and structuring fast theorems

Pass `--timeout D` (e.g. `--timeout 30s` or `--timeout 5m`) to cap wall-clock
execution for CI. If the timer expires, `oak prove` terminates the solver and
all child processes immediately, prints no verdict for undecided rows, and exits
with status **`124`** — clock expiry never fabricates an `open` row.

### What stays fast vs. where bit-blasting stops

| Pattern | Typical rung & speed | Notes |
| --- | --- | --- |
| 64-bit `x * y == y * x`, `(x / y) * y + x % y == x`, `x / y <= x`, `x % y < y`, bitwise AC/absorption | Word-level (0 BDD nodes, milliseconds) | Guard `y == 0` before `/` or `%` |
| Linear arithmetic (`+`, `-`, constant `*`, shifts, rotates, comparisons) over 2–4 wide operands | ROBDD (milliseconds) | Constant powers of two fold to shifts/masks |
| Finite domains \(\le 65,536\) without loops | Exhaustive (milliseconds) | Narrow domains with `where` refinements |
| Non-algebraic variable \(\times\) variable multiplication (e.g. overflow/ordering properties of `x * y` without polynomial cancellation) | Stops around ~10 bits in ROBDDs and SAT | Factor into bounded widths, constant multipliers, or export with `--lean` |
| Uninterpreted ops needing algebraic laws (non-power-of-two `a + (b - a) / 3 < b`, float `+` commutativity) | `open` (abstraction counterexample rejected by concrete replay) | Export to Lean (`--lean`) or narrow domain for exhaustive checking |
| Recursion or data-dependent loops exceeding 64 iterations | `open` at bit level | Rewrite bounded loops with fixed caps, or prove via Lean |

Here is a concrete comparison: an uninterpreted division inequality beyond the
built-in division bounds stays `open` cleanly, while a direct power-of-two
midpoint stays `decided`:

```oak prove expect=midpoint_div3_open:open,midpoint_shift_decided:decided
// Open: non-power-of-two division beyond rem < y and q <= x
midpoint_div3_open: theorem (a: u32, b: u32) { !(a < b) || a + (b - a) / u32(3) < b }

// Decided: power-of-two shift avoids uninterpreted division entirely
midpoint_shift_decided: theorem (a: u32, b: u32) { !(a < b) || a + ((b - a) >> u32(1)) < b }
```

Practical habits that keep proofs fast:

1. **Put guards first in short-circuit form** (`y == u64(0) || ...`, `i >= u32(4) || ...`) so trap obligations disappear during word-level simplification.
2. **State algebraic identities directly** without extra casts or masks that obscure polynomial structure.
3. **Use `where` refinements** on protocol payloads and finite parameters so exhaustive enumeration inspects only admitted values (e.g. 4 slots instead of 65,536 `u16` values).
4. **Reach for `--solver sat` before `--lean`** when a fixed-width bit-vector claim exceeds the 2,000,000-node ROBDD limit without needing induction.
