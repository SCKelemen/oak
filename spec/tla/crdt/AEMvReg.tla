------------------------------- MODULE AEMvReg -------------------------------
(* Multi-value register over the dot store (Almeida et al. 2018, section     *)
(* 7.4): the same join as TOrSet (Lean `DotStore.join`); a write is Lean     *)
(* `assignDelta` dropping every entry (Oak `mvreg_write_delta`).             *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps, Values
VARIABLES state, net, seen, log

Bottom == [e |-> {}, c |-> {}]
Join(a, b) ==
  [e |-> (a.e \cap b.e) \cup {p \in a.e : p[2] \notin b.c} \cup {p \in b.e : p[2] \notin a.c},
   c |-> a.c \cup b.c]
NextDot(r, s) == <<r, Cardinality({d \in s.c : d[1] = r}) + 1>>
Dots(s) == {p[2] : p \in s.e}
Deltas(r, s, id) ==
  {[delta |-> [e |-> {<<v, NextDot(r, s)>>}, c |-> {NextDot(r, s)} \cup Dots(s)],
    meta |-> [value |-> v, dot |-> NextDot(r, s), obs |-> Dots(s)]] : v \in Values}

\* The register holds exactly the maximal concurrent writes: those no
\* delivered write had observed (Lean `ofHistory`, `register_join`).
Agrees(s, events) ==
  s.e = {<<w.meta.value, w.meta.dot>> :
           w \in {a \in events : \A m \in events : a.meta.dot \notin m.meta.obs}}

INSTANCE AntiEntropy
=============================================================================
