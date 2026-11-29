------------------------------- MODULE AERwSet -------------------------------
(* Remove-wins observed-remove set over the dot store (Almeida et al. 2018,  *)
(* section 7, figure 16, "RWSet": Causal<DotMap<E, DotMap<B, DotSet>>>,      *)
(* flattened to entries <<element, polarity, dot>>; polarity TRUE is an add  *)
(* event, FALSE a remove event). Oak `rwset_*` packs (element, polarity)     *)
(* into the key 2 * element + polarity.                                      *)
(*                                                                           *)
(* Join is Lean `DotStore.join` (CrdtDotsLaws.lean), clause for clause, and  *)
(* Oak `dots_merge`: the join of TOrSet with the dot in the third place.     *)
(* The add and the remove are both Lean `assignDelta` with drop = "either    *)
(* key of this element" (`rwAdd`, `rwRemove` of CrdtRemoveWinsLaws.lean; Oak *)
(* `rwset_add_delta`, `rwset_remove_delta`): unlike the remove of TOrSet, a  *)
(* remove here is an event with a dot and leaves an entry.                   *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps, Elems
VARIABLES state, net, seen, log

Bottom == [e |-> {}, c |-> {}]

Join(a, b) ==
  [e |-> (a.e \cap b.e) \cup {p \in a.e : p[3] \notin b.c} \cup {p \in b.e : p[3] \notin a.c},
   c |-> a.c \cup b.c]

NextDot(r, s) == <<r, Cardinality({d \in s.c : d[1] = r}) + 1>>
\* The dots of the element's entries, of either polarity.
DotsOf(s, x) == {p[3] : p \in {q \in s.e : q[1] = x}}

AddDelta(r, s, x) ==
  [delta |-> [e |-> {<<x, TRUE, NextDot(r, s)>>}, c |-> {NextDot(r, s)} \cup DotsOf(s, x)],
   meta |-> [kind |-> "add", elem |-> x, dot |-> NextDot(r, s), obs |-> DotsOf(s, x)]]

RemoveDelta(r, s, x) ==
  [delta |-> [e |-> {<<x, FALSE, NextDot(r, s)>>}, c |-> {NextDot(r, s)} \cup DotsOf(s, x)],
   meta |-> [kind |-> "rm", elem |-> x, dot |-> NextDot(r, s), obs |-> DotsOf(s, x)]]

Deltas(r, s, id) == {AddDelta(r, s, x) : x \in Elems} \cup {RemoveDelta(r, s, x) : x \in Elems}

\* Oak `rwset_contains`, Lean `rwHas`: an add entry and no remove entry.
Elements(s) ==
  {x \in Elems : (\E p \in s.e : p[1] = x /\ p[2]) /\ ~(\E p \in s.e : p[1] = x /\ ~p[2])}

\* A delivered event of `kind` on x that no delivered event has observed
\* (an event observes the entries of the element it replaces).
Unobserved(events, kind, x) ==
  \E a \in events :
    /\ a.meta.kind = kind /\ a.meta.elem = x
    /\ \A m \in events : a.meta.dot \notin m.meta.obs

\* Remove-wins, in one statement: an element is present exactly when some
\* delivered add of it is unobserved and no delivered remove of it is. A
\* remove concurrent with an add has not been observed by it, so the element
\* is absent wherever both are delivered; an add that observed the remove
\* (and that nothing delivered has observed) restores the element.
Agrees(s, events) ==
  Elements(s) =
    {x \in Elems : Unobserved(events, "add", x) /\ ~Unobserved(events, "rm", x)}

INSTANCE AntiEntropy
=============================================================================
