------------------------------- MODULE AEOrMap -------------------------------
(* Observed-remove map with register values over the dot store (Almeida et  *)
(* al. 2018, section 7, figure 17, "ORMap": Causal<DotMap<K, V>> with one   *)
(* causal context shared by the map and its values, flattened to entries    *)
(* <<key, value, dot>>). Oak `ormap_*` packs (key, value) into one word,    *)
(* the map key in the high 32 bits and the value in the low 32.             *)
(*                                                                           *)
(* Join is Lean `DotStore.join` (CrdtDotsLaws.lean), clause for clause, and  *)
(* Oak `dots_merge`: the join of TOrSet with the dot in the third place.     *)
(* The put is Lean `assignDelta` with drop = "this map key" (`OrMap.put` of  *)
(* CrdtMapLaws.lean; Oak `ormap_put_delta`); the key removal is Lean         *)
(* `clearDelta` with the same drop (`OrMap.remove`; Oak                      *)
(* `ormap_remove_delta`): it has no dot and no entry, and its context is     *)
(* the dots of the entries of the key that the remover holds.                *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps, Keys, Values
VARIABLES state, net, seen, log

Bottom == [e |-> {}, c |-> {}]

Join(a, b) ==
  [e |-> (a.e \cap b.e) \cup {p \in a.e : p[3] \notin b.c} \cup {p \in b.e : p[3] \notin a.c},
   c |-> a.c \cup b.c]

NextDot(r, s) == <<r, Cardinality({d \in s.c : d[1] = r}) + 1>>
\* The dots of the entries of the map key: what a put or a removal of it
\* observes.
DotsOf(s, k) == {p[3] : p \in {q \in s.e : q[1] = k}}

PutDelta(r, s, k, v) ==
  [delta |-> [e |-> {<<k, v, NextDot(r, s)>>}, c |-> {NextDot(r, s)} \cup DotsOf(s, k)],
   meta |-> [kind |-> "put", key |-> k, value |-> v, dot |-> NextDot(r, s), obs |-> DotsOf(s, k)]]

RemoveDelta(r, s, k) ==
  [delta |-> [e |-> {}, c |-> DotsOf(s, k)],
   meta |-> [kind |-> "rm", key |-> k, value |-> 0, dot |-> <<0, 0>>, obs |-> DotsOf(s, k)]]

Deltas(r, s, id) ==
  {PutDelta(r, s, k, v) : k \in Keys, v \in Values} \cup {RemoveDelta(r, s, k) : k \in Keys}

\* Oak `ormap_contains`, Lean `OrMap.has`: some entry of the key survives.
Present(s) == {p[1] : p \in s.e}

\* The delivered puts that no delivered event has observed. A put observes
\* the entries of its key that it replaces; a removal observes the entries
\* of its key that it clears.
Surviving(events) ==
  {a \in events : a.meta.kind = "put" /\ \A m \in events : a.meta.dot \notin m.meta.obs}

\* Observed-remove and update-wins, in two statements. Membership: a key is
\* present exactly when some delivered put of it is unobserved, so a put
\* concurrent with a removal of its key survives wherever both are
\* delivered, and a key whose every put was observed by a removal or a
\* later put is absent or holds the later put. Siblings: the entries are
\* exactly the unobserved delivered puts, so a surviving key holds only
\* what no remover and no later writer had observed, and other keys are
\* untouched.
Agrees(s, events) ==
  /\ Present(s) = {w.meta.key : w \in Surviving(events)}
  /\ s.e = {<<w.meta.key, w.meta.value, w.meta.dot>> : w \in Surviving(events)}

INSTANCE AntiEntropy
=============================================================================
