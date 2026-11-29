-------------------------------- MODULE AELww --------------------------------
(* LWW-Register (Shapiro et al. 2011, specification 8). Less is Oak          *)
(* `lww_less` and Lean `lwwLess`: lexicographic on (ts, actor, value); Join  *)
(* is `lww_merge` / `lwwJoin`. A writer stamps one above its register, a     *)
(* Lamport clock; actors are the replica numbers.                            *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps, Values
VARIABLES state, net, seen, log

Bottom == [ts |-> 0, actor |-> 0, value |-> 0]
Less(a, b) ==
  \/ a.ts < b.ts
  \/ a.ts = b.ts /\ (a.actor < b.actor \/ (a.actor = b.actor /\ a.value < b.value))
Join(a, b) == IF Less(a, b) THEN b ELSE a
Deltas(r, s, id) ==
  {[delta |-> [ts |-> s.ts + 1, actor |-> r, value |-> v], meta |-> "write"] : v \in Values}

\* The register holds the maximum (timestamp, actor) write delivered.
Agrees(s, events) ==
  /\ \A e \in events : ~Less(s, e.delta)
  /\ events # {} => \E e \in events : e.delta = s
  /\ events = {} => s = Bottom

INSTANCE AntiEntropy
=============================================================================
