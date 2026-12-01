# Certificates for diagram verdicts (B10, PE-12)

Proposed 2026-12-01 by the prover session. The owner's answer to Q45 decides
who owns it. This note designs the diagram class of the road map's B10
([v1-roadmap-2026-11](v1-roadmap-2026-11.md),
[prover inventory](v1-roadmap-2026-12/prover.md), G14). For
each evidence class, B10 asks for a certificate format, a checker written in
Oak, and a Go twin, and `oak prove --require certificate` to fail on any row
whose class has none.

## Why the diagram class first

The rows that read `decided … at the bit level (N BDD nodes …)` are most of
what the bit level decides. A second implementation checks them, by
replaying the winning order to the same node count; no certificate does.
The clause certificate (SAT and LRAT) exists, but it is a second search over
the same clauses, and it often fails where the diagram succeeds:
- products, and anything with many arithmetic gates;
- the bounded search decided over the control skeleton (#1184, #1186).

A certificate made from the diagram's own work costs time in proportion to
that work, with no new search. A row the diagram decides becomes a row the
kernels check.

## The method: extended resolution from the diagram's operations

This follows R. E. Bryant and M. J. H. Heule, *Generating Extended
Resolution Proofs with a BDD-Based SAT Solver* (TACAS 2021; ACM TOCL 2023),
and Bryant's proof-generating package TBUDDY (FMCAD 2022).

- **A variable per node.** A node u = (x, hi, lo) gets an extension variable
  u, defined by u ↔ ITE(x, hi, lo): four clauses.
  - The engine's complement edges (edge = 2·node + c, `prove/solver/bdd.oak`)
    are negated literals, so negation costs nothing.
  - The false terminal is one variable fixed false, defined once.
- **A justification per apply.** Each recursive call apply(op, f, g) = h emits
  a few clauses, derived by reverse unit propagation (RUP) from the defining
  clauses of f, g and h at the top variable and the two children's
  justifications.
  - For AND, the justification is (¬f ∨ ¬g ∨ h) and, where the circuit needs
    the converse, (¬h ∨ f) and (¬h ∨ g).
  - The hints are known clause ids.
  - The apply cache keeps a result's justification ids beside the result, so a
    cache hit costs no new step.
- **The link to the obligation's clauses.** The clause engine
  (`prove/solver/cnf.oak`) and the diagram engine walk the terms together
  under a mode word (`STATE_MODE`), with the same folds and the unique table
  as the gate memo.
  - Each Tseitin gate g of the certificate rung's formula therefore has a
    diagram node u_g from the same step of the walk.
  - The proof derives g ↔ u_g from g's Tseitin clauses and the apply
    justification. Both directions are needed, since gates negate.
  - A parameter bit's variable is the diagram's variable, under the variable
    order of the race's winning slot.
  - At the end, the obligation's unit clause ("some trap fires or the claim is
    false") gives u_root through root → u_root. When the diagram proved the
    theorem, u_root is the false terminal, and that gives the empty clause.
- **One formula.** The formula is the certificate rung's: the same encoder,
  byte for byte. A diagram certificate and a clause certificate certify the
  same formula, and the step from source to clauses has one owner. On the
  scalar fragment, that step is the second reader's obligation,
  `asm.CheckedScalarTranslation`.

## The kernels

Both LRAT kernels, `internal/lrat` (Go) and `prove/solver/lrat.oak` (Oak),
accept RUP steps only today. They get one new step, a definition: `define v
x hi lo`.
- **Freshness.** The variable v is greater than every variable so far.
- **Clauses.** The step adds the four ITE clauses under consecutive ids.
- **Soundness.** A definition over a fresh variable is a conservative
  extension, since every model of the formula extends to v. RUP stays the
  only inference.
- **Changes.** The word protocol (`prove/lrat.go` `EncodeLRATWords`,
  `lrat.oak`) gets a step tag of its own. The soundness statement behind the
  kernels (`Oak.RupCheck`, the `Oak.LRAT*` development) grows by that case.

## Where it runs

- **Only when asked.** Proof logging runs under `oak prove --require
  certificate` (or `--certify diagram`), in the release corpus, and in the
  self shell's cross-check. It never runs in the default path's hot loop (G18).
- **Replay.** The race keeps its three slots. The winning order is rebuilt
  once with logging, so a certified row costs about one more construction of
  the winning diagram.
- **Budget.** Proof size grows with apply calls, not nodes; at a 2M-node
  budget the worst case may be tens of millions of steps. There is a step
  budget, a count as G18 requires. A row past it stays decided and is marked
  uncertified, and `--require certificate` fails on it.

## Scope, in order

1. The bit-level verdicts of the solver written in Oak over problems with no
   quantifier and no select slot: `solve_lowered` on the default path, the
   self shell's race, and a loop's exit check (`discharge_obligations`).
2. The control skeleton. Its formula is the original's with each data
   comparison replaced by a free outcome, so the original's clauses are a
   restriction of it. Substituting each outcome by its comparison's gate keeps
   every RUP step valid. A skeleton certificate becomes one for the original
   formula.
3. Select slots. Their consistency constraints, the Ackermann constraints,
   must be clauses of the formula, emitted by the clause engine.
4. Quantifiers. Elimination by cofactors needs its own justification, as in
   Bryant and Heule's later work on quantification proofs.

The other classes of B10 are separate items with their own formats:
- **Enumeration.** The case list is replayable by the evaluator written in Oak.
- **Word-level normal form.** The Oak rung (#1218) is a second
  implementation. A certificate is a trace of rewrites, each an identity
  modulo 2^w (X5).
- **Reachable-state closure, counterexamples and native verdicts.** These
  follow the prover inventory's streams.

## Measures

- **Size and time.** Measure steps and check time in both kernels over the
  default-path rows and `spec/oak` before fixing the budget.
- **Acceptance.** Every diagram-decided row in `spec/oak` and `regressions/`
  gets a certificate both kernels accept, unless it is past the budget; count
  those.
- **Tampering.** Both kernels reject a proof with a flipped literal, a wrong
  hint, a definition over a used variable, or a definition out of order.

## Milestones

| Step | Work | Estimate |
| --- | --- | --- |
| 1 | The definition step in both kernels, with tests and its soundness statement | 1 week |
| 2 | Proof logging in `bdd.oak`'s apply (AND, OR, XOR, ITE) under a mode flag; justification ids in the apply cache | 2 weeks |
| 3 | The gate-to-node equivalences from the shared walk and the obligation's last steps; end to end on the scalar laws | 2 weeks |
| 4 | Corpus measurement, `--require certificate` for the diagram class, and the release check | 1 to 2 weeks |
| 5 | The control skeleton (substitution), then select slots, then quantifiers | later |

That is about two months to step 4, as the inventory estimates for the chain.

## Open questions

- **Q45.** Who owns it.
- **The budget.** Does a row past the proof budget count against G14, or is it
  reported apart?
- **The release check.** Does it require diagram certificates for every row,
  or for a named corpus first?
