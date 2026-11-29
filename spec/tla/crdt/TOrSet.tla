------------------------------- MODULE TOrSet -------------------------------
(* Add-wins observed-remove set over a dot store (Almeida et al. 2018,       *)
(* section 7.4; Bieniusa et al. 2012). A state is [e, c]: entries            *)
(* <<element, dot>> and the causal context, a set of dots.                   *)
(*                                                                           *)
(* Join is Lean `DotStore.join` (CrdtDotsLaws.lean), clause for clause, and  *)
(* Oak `dots_merge`. The add is Lean `assignDelta` with drop = "this         *)
(* element" (Oak `awset_add_delta`), the remove is Lean `clearDelta` (Oak    *)
(* `awset_remove_delta`). The context here is the abstract dot set; its      *)
(* compact representation is CausalContext.tla.                              *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps, Elems

Bottom == [e |-> {}, c |-> {}]

Join(a, b) ==
  [e |-> (a.e \cap b.e) \cup {p \in a.e : p[2] \notin b.c} \cup {p \in b.e : p[2] \notin a.c},
   c |-> a.c \cup b.c]

NextDot(r, s) == <<r, Cardinality({d \in s.c : d[1] = r}) + 1>>
DotsOf(s, x) == {p[2] : p \in {q \in s.e : q[1] = x}}

AddDelta(r, s, x) ==
  [delta |-> [e |-> {<<x, NextDot(r, s)>>}, c |-> {NextDot(r, s)} \cup DotsOf(s, x)],
   meta |-> [kind |-> "add", elem |-> x, dot |-> NextDot(r, s), obs |-> DotsOf(s, x)]]

RemoveDelta(r, s, x) ==
  [delta |-> [e |-> {}, c |-> DotsOf(s, x)],
   meta |-> [kind |-> "rm", elem |-> x, dot |-> <<0, 0>>, obs |-> DotsOf(s, x)]]

Deltas(r, s, id) == {AddDelta(r, s, x) : x \in Elems} \cup {RemoveDelta(r, s, x) : x \in Elems}

\* Add-wins and no resurrection, in one statement: an element is present
\* exactly when some delivered add of it has not been observed (removed or
\* replaced) by any delivered event. A remove concurrent with an add has
\* not observed it, so the add survives; an element whose every add was
\* observed-removed is absent.
Agrees(s, events) ==
  {p[1] : p \in s.e} =
    {x \in Elems : \E a \in events :
       /\ a.meta.kind = "add" /\ a.meta.elem = x
       /\ \A m \in events : a.meta.dot \notin m.meta.obs}
=============================================================================
