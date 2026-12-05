# 01. Theorems and Verdicts

## Declaring a theorem

A theorem uses the same parameter and body syntax as a function, with `theorem`
in the kind slot and an implicit `Bool` result type:

```oak prove
Color: type = Red | Green | Blue
next_color: (c: Color): Color = c ? | .Red => .Green | .Green => .Blue | .Blue => .Red

add_commutes: theorem (x: u8, y: u8) { x + y == y + x }           // brace-block form
wraps_u8: theorem (x: u8) = x + u8(255) == x - u8(1)              // expression form
color_cycle: theorem (c: Color) { next_color(next_color(next_color(c))) == c }
```

`theorem` is contextual (`name: theorem (`), so `theorem` remains a legal
identifier elsewhere. A theorem claims that its body returns `true` without
trapping for **every** assignment of its parameters. Shape rules (`OAK-V0001`):
monomorphic, no method receiver, no variadic tail, no effect clause, and no
foreign binding.

Because a theorem compiles as an ordinary `(params): Bool` function, code and
tests can call it directly (`oak build` type-checks theorems without running
the prover, so an `open` theorem never breaks a build):

```oak
clamp_hi: (x: u32, hi: u32): u32 = x > hi ? hi | x
clamp_bounded: theorem (x: u32, hi: u32) { clamp_hi(x, hi) <= hi }
main: (): i32 { clamp_bounded(u32(100), u32(50)) ? i32(0) | i32(1) }
```

## Running `oak prove`

Run `oak prove` on a single file or a package directory (default `.`):

```sh
oak prove laws.oak
oak prove ./pkg
oak prove --json laws.oak
```

| Exit code | Meaning |
| --- | --- |
| `0` | Every non-advisory theorem and property is `decided` or `proved` (or the package declares no theorems) |
| `1` | At least one non-advisory theorem or property is `refuted` or `open` |
| `2` | Usage error, missing file, or compiler/type-checking error |
| `124` | `--timeout` expired before every theorem reached a verdict |

Plain-text output prints one row per theorem in source order, followed by a
summary line:

```text
decided   wrap_ok: all 256 cases; enumerated in Oak; the Go interpreter agrees
refuted   never_zero: counterexample x = 255 (enumerated in Oak); the Go interpreter agrees
refuted   bad_shift: the body traps at x=0, n=32 (lowered and decided in Oak); the Go lowering and decider agree (3 nodes)
open      open_rec: parameter x: u32 is not a finite scalar, enum, or record type; stated for Lean (bit-level: the body contains a call to count_down (recursive))
oak prove: 1 decided, 1 open, 2 refuted
```

## Machine-readable output (`oak prove --json`)

Pass `--json` for deterministic, structured output (schema version `1`) suitable
for CI gates, scripts, and editor integrations:

```json
{
  "schema_version": 1,
  "verdicts": [
    {
      "name": "wrap_ok",
      "status": "decided",
      "detail": "all 256 cases",
      "file": "laws.oak",
      "line": 2,
      "column": 1,
      "end_line": 2,
      "end_column": 8
    },
    {
      "name": "never_zero",
      "status": "refuted",
      "detail": "counterexample x = 255",
      "file": "laws.oak",
      "line": 3,
      "column": 1,
      "end_line": 3,
      "end_column": 11,
      "counterexample": {
        "x": "255"
      }
    }
  ],
  "summary": {
    "total": 2,
    "decided": 1,
    "refuted": 1,
    "open": 0
  }
}
```

Key fields on each verdict object:

- `name`, `status`, `detail`: theorem or property name, verdict word, and provenance detail.
- `file`, `line`, `column`, `end_line`, `end_column`: 1-based source coordinates (UTF-16 columns).
- `order`, `nodes`: present when decided at the bit level (winning BDD variable order and node count).
- `advisory`: `true` for informational rows such as guard-exclusivity checks (never affect exit status).
- `invariant`: `true` for protocol invariant summary rows.
- `counterexample`: parsed parameter-to-value map when `status` is `"refuted"`.
- `trace`: concrete action-rank trace (`{"actions": [...]}`) when a protocol invariant is refuted by reachable-state exploration.

(`--json` is supported with `--solver oak`, `go`, `sat`, and `wasm`; it is not
supported with `--solver self`.)

## Verdicts: exact meanings and limits

| Verdict | Produced by | What it establishes | What it does NOT establish |
| --- | --- | --- | --- |
| `decided` | `oak prove` (word-level, exhaustive, ROBDD, or dual-checked SAT/LRAT) | The body returns `true` and never traps for every input in the declared domain under Oak's semantics | Does not verify the C compiler or OS; for machine-code equivalence use `oak build --verified` |
| `refuted` | `oak prove` | A concrete input makes the body return `false` or trap; the theorem is false | On a protocol invariant's generated `__step` row, a refutation may be an unreachable state (see [Chapter 04](04-protocols-and-liveness.md)) |
| `proved` | `oak prove --lean out.lean --check` | Lean checked the extracted statement and its `#print axioms` stayed within `propext`, `Classical.choice`, `Quot.sound` (and no unguarded NaN observation) | Does not prove the Lean extractor or the C/native backend |
| `open` | `oak prove` | No automated decider settled the claim (e.g. recursion, unbounded domain, budget exceeded, NaN-dependent observation) | Does **not** mean the claim is false; it remains an unproved obligation |

Keep theorem verdicts separate from two other scales in Oak:

- `oak test` produces `tested` (example-based or randomized property runs; weaker than `decided`).
- `oak build --native` / `--verified` produces per-body machine-code verdicts: `proven`, `witness-checked`, `trusted`, or `mismatch` (covered in [Chapter 05](05-verified-builds-and-tcb.md)).

## Traps refute theorems — they never decide

Oak arithmetic wraps modulo \(2^w\), but several operations **trap** at runtime:
division or remainder by zero, variable shift count \(\ge\) operand bit width,
out-of-bounds array/span indexing, a failed `assert`, or a `where` refinement
construction whose predicate fails.

In `oak prove`, every reachable trap condition is recorded as a proof obligation
that must be proved impossible **before** the claim itself can be `decided`. If
any parameter assignment reaches a trap, the theorem is **`refuted`** with
`the body traps at ...`:

```oak prove expect=wrap_ok:decided,never_zero:refuted,bad_shift:refuted,unguarded_div:refuted,open_rec:open
count_down: (n: u32): u32 = n == u32(0) ? u32(0) | count_down(n - u32(1))

wrap_ok: theorem (x: u8) { x + u8(0) == x }

// Refuted with counterexample x = 255 (u8 wraps to 0)
never_zero: theorem (x: u8) { x + u8(1) != u8(0) }

// Refuted by trap: shift count n = 32 reaches the u32 width
bad_shift: theorem (x: u32, n: u32) { (x << n) == (x << n) }

// Refuted by trap: division by zero when y = 0 (even though both sides match!)
unguarded_div: theorem (x: u64, y: u64) { x / y == x / y }

// Open: recursive callee is outside the automated bit-level subset
open_rec: theorem (x: u32) { count_down(x) == u32(0) }
```

Notice `bad_shift` and `unguarded_div`: even a syntactically reflexive claim
`e == e` is **refuted** if `e` can trap! Guard potentially trapping operations
with a short-circuit precondition first (`n >= u32(32) || ...` or
`y == u64(0) || ...`). Notice also that short-circuit order matters:
`x / y <= x || y == u64(0)` evaluates `x / y` first and still traps at `y = 0`.

## Reading counterexamples

Counterexamples format every parameter according to its declared Oak type across
all solver modes:

- **Unsigned integers** (`u8`..`u64`): decimal (`x = 255`, `x=4294967295`).
- **Signed integers** (`i8`..`i64`): signed decimal (`b=-2`, never unsigned wrap).
- **Floats** (`f32`, `f64`): exact hexadecimal float (`x=0x1.8p+00`), `+Inf`, `-Inf`, or `NaN(0x7fc00000)` preserving exact payload bits.
- **Records and sum types**: structural literals (`f = {alpha: true, beta: false}`, `c = Red`).
- **Traps**: prefixed with `the body traps at <assignment>` (or `the body traps` when the theorem takes no parameters).

## In-editor feedback: LSP CodeLens and diagnostics

When you connect your editor to `oak lsp --stdio` (see [Editor setup](../editors.md)),
the language server runs Oak's in-process Go ladder automatically on file save
under a 2-second default budget — without ever spawning `cc`, `lean`, or any
external solver binary:

- **CodeLens actions** appear above every `theorem` (`▶ Prove theorem`) and
  every `protocol` declaring invariants or liveness properties (`▶ Prove protocol`).
  Clicking a lens invokes `oak.proveTheorem` or `oak.proveFile` and updates the
  inline badge to `✓ decided (...)`, `✗ refuted: ...`, or `○ open: ...`.
  A protocol's lens counts every invariant the package's program states over
  it, wherever the theorem stands (another file, a test file, a nested module),
  for a protocol at the top of the file and for one of a module nested in it.
  Its reach is the file's own package: an invariant that an importer of the
  package states is reported at that theorem, in the importer's file.
  While one of its properties has no verdict yet (a single theorem was proved
  alone), the lens says how many are decided,
  `▶ Prove protocol (1 of 2 properties decided)`, and not that the protocol is.
- **Per-theorem caching**: verdicts are cached by a SHA-256 digest of non-theorem
  package declarations plus each standalone theorem's body, so editing one theorem
  re-proves only that theorem while sibling badges stay instant cache hits.
- **Proof diagnostics**:
  - `OAK-V0101` (**error**): a theorem or protocol property was `refuted` (message includes the counterexample).
  - `OAK-V0102` (**warning**): a theorem or protocol property is `open` (including when the 2-second editor budget expires; run `oak prove` on the CLI for full budgets or SAT certificates).
  - `decided` and `proved` theorems emit no diagnostics.

## Theorems inside `*_test.oak` files

Running `oak prove <dir>` on a package directory loads its `*_test.oak` files
together with the package's regular `.oak` files — the exact same program
`oak test` compiles. That lets you keep package-internal proofs beside your
tests with full access to private functions and test helpers.

Four rules apply to test-file theorems:

1. Passing a single file (`oak prove foo_test.oak`) checks that file alone,
   without the rest of its package. Pass the directory (`oak prove ./pkg`) to
   prove test-file theorems against the package.
2. Any theorem that reaches `import(testing)`'s foreign reporting hooks
   (`testing_fail_host`, `testing_discard`, etc.) stays `open` rather than
   `decided` because the test host is outside the prover. Pure helpers such as
   byte-tape readers evaluate normally.
3. `oak prove --witness <dir>` compiles its compiled-witness binary from the
   non-test files; decided test-file theorems keep their decider verdict and are
   counted under `witness left to the interpreter`.
4. `oak test` does not discharge theorems; `oak test --list` displays them and
   reminds you that `oak prove` checks them.
