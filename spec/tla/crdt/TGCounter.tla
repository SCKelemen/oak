----------------------------- MODULE TGCounter -----------------------------
(* G-Counter (Shapiro et al. 2011, specification 6).                         *)
(* Join is Oak `gcounter_merge` / `vv_merge` and Lean `vvJoin`               *)
(* (CrdtCounterLaws.lean), `Oak.CausalFrontier.join`: the pointwise maximum, *)
(* written as the same compare-and-select. The delta of an increment is the  *)
(* single-entry state, as in `gcounter_apply_delta` / Lean `singleton`.      *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps

Bottom == [r \in Replicas |-> 0]
Join(a, b) == [r \in Replicas |-> IF a[r] < b[r] THEN b[r] ELSE a[r]]
Deltas(r, s, id) ==
  {[delta |-> [x \in Replicas |-> IF x = r THEN s[r] + 1 ELSE 0], meta |-> "inc"]}

RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
             ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + Sum(f, S \ {x})

\* The counter value is the number of increments delivered.
Agrees(s, events) == Sum(s, Replicas) = Cardinality(events)
=============================================================================
