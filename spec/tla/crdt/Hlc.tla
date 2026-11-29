-------------------------------- MODULE Hlc --------------------------------
(* Hybrid logical clocks: Kulkarni, Demirbas, Madappa, Avva, Leone,          *)
(* "Logical Physical Clocks" (2014), figure 5, as the pair (l, c). The Oak   *)
(* package packs the pair into one word, l above a 16-bit c, where the two   *)
(* rules below are `hlc_now` = max(state + 1, pt << 16) and `hlc_recv` =     *)
(* hlc_now(max(state, remote), pt); the Lean statements are                  *)
(* `hlc_now_spec`, `hlc_now_increases`, `hlc_recv_dominates`                 *)
(* (CrdtRegisterLaws.lean). The packed carry out of c is not modeled: c is   *)
(* shown bounded by the event count here, far below 65536.                   *)
EXTENDS Integers, FiniteSets

CONSTANTS
  \* @type: Set(Int);
  Nodes,
  \* @type: Int;
  MaxPt,
  \* @type: Int;
  Skew,
  \* @type: Int;
  MaxEvents

VARIABLES
  \* @type: Int -> Int;
  pt,
  \* @type: Int -> Int;
  l,
  \* @type: Int -> Int;
  c,
  \* @type: Set({l: Int, c: Int});
  msgs,
  \* @type: Int;
  events,
  \* @type: Int -> {l: Int, c: Int};
  last

vars == <<pt, l, c, msgs, events, last>>

Max2(a, b) == IF a < b THEN b ELSE a

\* Lexicographic order on timestamps.
\* @type: ({l: Int, c: Int}, {l: Int, c: Int}) => Bool;
Before(a, b) == a.l < b.l \/ (a.l = b.l /\ a.c < b.c)

Init ==
  /\ pt = [n \in Nodes |-> 0]
  /\ l = [n \in Nodes |-> 0]
  /\ c = [n \in Nodes |-> 0]
  /\ msgs = {}
  /\ events = 0
  /\ last = [n \in Nodes |-> [l |-> 0, c |-> 0]]

\* Physical clocks advance, staying within Skew of each other.
Tick(n) ==
  /\ pt[n] < MaxPt
  /\ \A m \in Nodes : pt[n] + 1 - pt[m] <= Skew
  /\ pt' = [pt EXCEPT ![n] = @ + 1]
  /\ UNCHANGED <<l, c, msgs, events, last>>

\* Send or local event.
Send(n) ==
  /\ events < MaxEvents
  /\ LET l2 == Max2(l[n], pt[n])
         c2 == IF l2 = l[n] THEN c[n] + 1 ELSE 0
     IN /\ l' = [l EXCEPT ![n] = l2]
        /\ c' = [c EXCEPT ![n] = c2]
        /\ msgs' = msgs \cup {[l |-> l2, c |-> c2]}
  /\ events' = events + 1
  /\ UNCHANGED <<pt, last>>

\* Receive event of message m.
\* @type: (Int, {l: Int, c: Int}) => Bool;
Recv(n, m) ==
  /\ events < MaxEvents
  /\ LET l2 == Max2(Max2(l[n], m.l), pt[n])
         c2 == IF l2 = l[n] /\ l2 = m.l THEN Max2(c[n], m.c) + 1
               ELSE IF l2 = l[n] THEN c[n] + 1
               ELSE IF l2 = m.l THEN m.c + 1
               ELSE 0
     IN /\ l' = [l EXCEPT ![n] = l2]
        /\ c' = [c EXCEPT ![n] = c2]
  /\ last' = [last EXCEPT ![n] = m]
  /\ events' = events + 1
  /\ UNCHANGED <<pt, msgs>>

Next == \E n \in Nodes : Tick(n) \/ Send(n) \/ (\E m \in msgs : Recv(n, m))

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ pt \in [Nodes -> 0..MaxPt]
  /\ l \in [Nodes -> 0..MaxPt]
  /\ c \in [Nodes -> 0..MaxEvents]
  /\ events \in 0..MaxEvents
  /\ msgs \in SUBSET [l : 0..MaxPt, c : 0..MaxEvents]
  /\ last \in [Nodes -> [l : 0..MaxPt, c : 0..MaxEvents]]

SkewHolds == \A n, m \in Nodes : pt[n] - pt[m] <= Skew

\* Theorem 3 of the paper: l never passes the largest physical clock, so
\* l - pt stays within the skew.
Bounded ==
  /\ \A n \in Nodes : \E m \in Nodes : l[n] <= pt[m]
  /\ \A x \in msgs : \E m \in Nodes : x.l <= pt[m]
BoundedDrift == \A n \in Nodes : l[n] - pt[n] <= Skew

\* The logical counter is bounded by the number of events.
CounterBounded ==
  /\ \A n \in Nodes : c[n] <= events
  /\ \A x \in msgs : x.c <= events

\* Every received timestamp is dominated by the receiver's clock.
Dominates == \A n \in Nodes : (last[n].l = 0 /\ last[n].c = 0) \/ Before(last[n], [l |-> l[n], c |-> c[n]])
LastSane == \A n \in Nodes : (last[n].l = 0 /\ last[n].c = 0) \/ last[n] \in msgs

\* Inductive invariant (checked with Apalache).
IndInv == TypeOK /\ SkewHolds /\ Bounded /\ CounterBounded /\ Dominates /\ LastSane

Safety == BoundedDrift /\ CounterBounded /\ Dominates

\* Constant initializers for Apalache (--cinit).
CInit2 == Nodes = {1, 2} /\ MaxPt = 4 /\ Skew = 1 /\ MaxEvents = 6
CInit3 == Nodes = {1, 2, 3} /\ MaxPt = 3 /\ Skew = 2 /\ MaxEvents = 5

\* Timestamps strictly increase per node at every send and receive.
Increases ==
  [][\A n \in Nodes : (l'[n] # l[n] \/ c'[n] # c[n]) =>
       Before([l |-> l[n], c |-> c[n]], [l |-> l'[n], c |-> c'[n]])]_vars
=============================================================================
