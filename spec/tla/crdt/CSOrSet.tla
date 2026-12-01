------------------------------- MODULE CSOrSet -------------------------------
(* The causal delta anti-entropy layer over the add-wins observed-remove     *)
(* set, with the two statements that out-of-order deltas break (docs/spec/   *)
(* 106-crdt.md sections 7 and 15).                                           *)
EXTENDS TOrSet
CONSTANTS Writers, SeenDurable, Loss, MaxFaults, Echo
VARIABLES X, c, base, D, A, S, E, net, seen, log, Hist, causal, faults
INSTANCE CausalSync

\* At most one entry per actor per element, at every replica, in every
\* reachable state.
Bound ==
  \A i \in Replicas : \A x \in Elems : \A r \in Replicas :
    Cardinality({p \in X[i].e : p[1] = x /\ p[2][1] = r}) <= 1

\* The causal context is a version vector: per actor it is a prefix of the
\* sequence numbers, so the Oak state needs no cloud.
VectorContext ==
  \A i \in Replicas : \A d \in X[i].c : \A n \in 1..d[2] : <<d[1], n>> \in X[i].c
=============================================================================
