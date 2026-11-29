----------------------------- MODULE AEBCounter -----------------------------
(* Bounded (escrow) counter (Balegas et al., "Extending Eventually           *)
(* Consistent Cloud Services with Numeric Invariants", SRDS 2015, section    *)
(* III-B, figure 2) with the bound K = 0: Oak `bcounter_*`, Lean             *)
(* `Bounded.lattice` (CrdtBoundedLaws.lean). R[i][i] is the rights replica i *)
(* created, R[i][j] the rights i transferred to j, u[i] the rights i         *)
(* consumed; Join is the pointwise maximum. Each replica is one actor and    *)
(* writes its own row and its own word of u only. The guards of decrement    *)
(* and transfer read the local rights in the replica's current state.        *)
EXTENDS Integers, FiniteSets
CONSTANTS Replicas, MaxOps
VARIABLES state, net, seen, log

ZeroU == [i \in Replicas |-> 0]
ZeroR == [i \in Replicas |-> ZeroU]
Bottom == [R |-> ZeroR, u |-> ZeroU]
Max(a, b) == IF a < b THEN b ELSE a
Join(a, b) == [R |-> [i \in Replicas |-> [j \in Replicas |-> Max(a.R[i][j], b.R[i][j])]],
               u |-> [i \in Replicas |-> Max(a.u[i], b.u[i])]]

RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
             ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + Sum(f, S \ {x})

\* localRights of figure 2: created and received, minus given and consumed.
Held(s, i) == Sum([j \in Replicas |-> s.R[j][i]], Replicas)
Given(s, i) == Sum([j \in Replicas |-> IF j = i THEN 0 ELSE s.R[i][j]], Replicas)
Local(s, i) == Held(s, i) - Given(s, i) - s.u[i]
\* value of figure 2 with K = 0.
Value(s) == Sum([i \in Replicas |-> s.R[i][i]], Replicas) - Sum(s.u, Replicas)

\* The delta of a mutation is its single changed word.
Entry(i, j, v) == [x \in Replicas |-> [y \in Replicas |-> IF x = i /\ y = j THEN v ELSE 0]]
IncDeltas(r, s) == {[delta |-> [R |-> Entry(r, r, s.R[r][r] + 1), u |-> ZeroU], meta |-> "inc"]}
DecDeltas(r, s) ==
  {[delta |-> [R |-> ZeroR, u |-> [x \in Replicas |-> IF x = r THEN s.u[r] + 1 ELSE 0]], meta |-> "dec"]}
TransferDeltas(r, s) ==
  {[delta |-> [R |-> Entry(r, j, s.R[r][j] + 1), u |-> ZeroU], meta |-> "transfer"] : j \in Replicas \ {r}}
Deltas(r, s, id) ==
  IncDeltas(r, s)
    \cup (IF Local(s, r) >= 1 THEN DecDeltas(r, s) ELSE {})
    \cup (IF Local(s, r) >= 1 THEN TransferDeltas(r, s) ELSE {})

\* The numeric invariant, at every replica, for what was delivered to it:
\* the value is the increments minus the decrements delivered and is not
\* negative, and no replica has spent more rights than it holds.
Agrees(s, events) ==
  /\ Value(s) + Cardinality({e \in events : e.meta = "dec"}) =
       Cardinality({e \in events : e.meta = "inc"})
  /\ Value(s) >= 0
  /\ \A i \in Replicas : Local(s, i) >= 0

INSTANCE AntiEntropy
=============================================================================
