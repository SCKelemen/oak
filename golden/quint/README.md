# Quint examples as golden tests

Each file here ports one or more specifications from the
[Quint examples](https://github.com/quint-co/quint/tree/main/examples)
to Oak protocols and theorems, and pins, for every row `oak prove`
reports, the status Oak must reach and the verdict Quint's own sources
give. `go test ./prove/ -run TestQuintGolden` checks them
(`prove/quint_golden_test.go`). The design and the gaps they expose are in
[the Quint and Lean note](../../docs/notes/quint-lean-2026-11.md).

Ported from quint-co/quint at commit `42c827c` (2026-11-27), Apache
License 2.0. The ports are translations, not copies: each file names its
source with a `// quint:` line and states every modeling decision that
differs from the original.

## Expectation lines

```text
// expect "<row>" <decided|refuted|open|proved> quint=<holds|violated|witness|none> ["<detail substring>"]
```

- `<row>` is the row name `oak prove` prints (a theorem, a liveness entry
  such as `ring_live1`, or an exclusivity row such as `RingDemon: guards of
  move from Running`).
- The status is what Oak must report. `quint=` is Quint's verdict, taken
  from the specification's comments, its tests, or the examples README:
  `holds` requires `decided` (or `proved`); `violated` requires `refuted`;
  `witness` is an observation (a reachable state, written in Oak as an
  invariant whose refutation is the witness) and requires `refuted`; `none`
  marks a row with no Quint counterpart.
- The optional quoted substring pins evidence in the row's detail, such as
  the reachable-state count.

The set of rows is exact. A row without an expectation, an expectation
without a row, a status change, or an expectation that contradicts Quint
fails the test, so a change in what the prover can decide shows up here as
a reviewed edit to the golden rather than silently.

## Current corpus

| File | Quint source | What it pins |
| --- | --- | --- |
| `two_phase_commit.oak` | `classic/distributed/TwoPhaseCommit/two_phase_commit.qnt` | `agreement`, the inductive strengthening of `consistency`, is decided by induction, its step at the bit level; `consistency`, which is not inductive, holds on all 288 reachable states of three participants; the all-committed observation is witnessed. |
| `fairness.oak` | `language-features/weakFairness.qnt`, `strongFairness.qnt` | Weak fairness makes `eventually Done` hold and its absence refutes it; the kettle needs strong fairness on the sensor step. |
| `ewd426.oak` | `classic/distributed/ewd426/ewd426.qnt` | Dijkstra's K-state token ring converges from every configuration (`Ring`, one step per node), and its invariants `token_exists` and `values_in_range` are decided by induction, their steps at the bit level over the refined data fields. `RingDemon` keeps Quint's exact fairness and pins the first-line reading's divergence from Quint's nondeterministic daemon. |

## Adding an example

1. Pick a Quint specification whose state fits a protocol's data record
   (fixed-width scalars, `Bool`, fixed arrays, declared records) at a small
   fixed parameter, or say in the file why the port narrows it.
2. Write the port with a `// quint:` source line and a paragraph per
   modeling decision: how sets become flag arrays, how a nondeterministic
   initial state becomes boot steps, how Quint's per-action fairness maps
   to Oak's per-step fairness.
3. Run `oak prove --solver go file.oak`, compare every row with Quint's
   stated verdict, and write the `// expect` lines. A disagreement is a
   finding: record it in the note before choosing what the golden says.
