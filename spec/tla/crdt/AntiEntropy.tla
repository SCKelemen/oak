---------------------------- MODULE AntiEntropy ----------------------------
(* State-based anti-entropy, generic over a join (Shapiro et al. 2011,       *)
(* section 2.3; delta-mutators as in Almeida, Shoker, Baquero 2018,          *)
(* section 4). Replicas apply local mutators and send their full state; the  *)
(* network is a set, so duplication and reordering are free, and messages    *)
(* can be lost. A type module defines Bottom, Join, Deltas and Agrees and    *)
(* instantiates this module.                                                 *)
(*                                                                           *)
(* Correspondence: Join is the Lean `Semilattice.join` of the type           *)
(* (Oak/Stdlib/Crdt*Laws.lean) and the Oak merge named in the type module.   *)
(* TLC checks this protocol on bounded instances; it says nothing about the  *)
(* compiled code.                                                            *)
EXTENDS Naturals, FiniteSets

CONSTANTS
  Replicas,          \* a finite set of naturals 1..n
  MaxOps,            \* the operation budget
  Bottom,            \* the initial state
  Join(_, _),        \* the merge
  Deltas(_, _, _),   \* Deltas(r, s, id): the mutations replica r may perform
                     \* in state s as event id, each [delta, meta]
  Agrees(_, _)       \* Agrees(s, events): the type-specific reading of a
                     \* state against the events delivered to it

VARIABLES
  state,   \* state[r]: the replica's CRDT state
  net,     \* messages in transit: [state, seen]
  seen,    \* ghost: seen[r], the ids of the mutations delivered to r
  log      \* ghost: every mutation performed, [id, delta, meta]

vars == <<state, net, seen, log>>

RECURSIVE JoinSet(_)
JoinSet(S) == IF S = {} THEN Bottom
              ELSE LET x == CHOOSE x \in S : TRUE IN Join(x, JoinSet(S \ {x}))

Delivered(r) == {e \in log : e.id \in seen[r]}

Init ==
  /\ state = [r \in Replicas |-> Bottom]
  /\ net = {}
  /\ seen = [r \in Replicas |-> {}]
  /\ log = {}

Mutate(r) ==
  /\ Cardinality(log) < MaxOps
  /\ LET id == Cardinality(log) + 1 IN
     \E m \in Deltas(r, state[r], id) :
       /\ state' = [state EXCEPT ![r] = Join(@, m.delta)]
       /\ log' = log \cup {[id |-> id, delta |-> m.delta, meta |-> m.meta]}
       /\ seen' = [seen EXCEPT ![r] = @ \cup {id}]
  /\ UNCHANGED net

Send(r) ==
  /\ net' = net \cup {[state |-> state[r], seen |-> seen[r]]}
  /\ UNCHANGED <<state, seen, log>>

\* The message stays in the set: it may be delivered again, to anyone.
Receive(r) ==
  \E m \in net :
    /\ state' = [state EXCEPT ![r] = Join(@, m.state)]
    /\ seen' = [seen EXCEPT ![r] = @ \cup m.seen]
    /\ UNCHANGED <<net, log>>

Drop == \E m \in net : net' = net \ {m} /\ UNCHANGED <<state, seen, log>>

\* Fair eventual delivery: some state of r eventually reaches s.
Gossip(r, s) ==
  /\ state' = [state EXCEPT ![s] = Join(@, state[r])]
  /\ seen' = [seen EXCEPT ![s] = @ \cup seen[r]]
  /\ UNCHANGED <<net, log>>

Next ==
  \/ \E r \in Replicas : Mutate(r) \/ Send(r) \/ Receive(r)
  \/ Drop
  \/ \E r, s \in Replicas : Gossip(r, s)

Spec == Init /\ [][Next]_vars /\ \A r, s \in Replicas : WF_vars(Gossip(r, s))

\* Safety.
\* No invented state: a replica holds exactly the join of what it was given.
NoInvention == \A r \in Replicas : state[r] = JoinSet({e.delta : e \in Delivered(r)})

\* Strong eventual consistency, safety half.
SEC == \A r, s \in Replicas : seen[r] = seen[s] => state[r] = state[s]

\* The type-specific property.
TypeProperty == \A r \in Replicas : Agrees(state[r], Delivered(r))

\* A replica's state only grows.
Monotone == [][\A r \in Replicas : Join(state[r], state'[r]) = state'[r]]_vars

\* Liveness: under fair delivery, once updates stop every replica holds the
\* join of everything.
Converges == <>[](\A r \in Replicas : state[r] = JoinSet({e.delta : e \in log}))
=============================================================================
