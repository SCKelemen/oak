-------------------------- MODULE DeltaReplication --------------------------
(* Delta-state anti-entropy: Almeida, Shoker, Baquero, "Delta State          *)
(* Replicated Data Types" (2018), Algorithm 2 (causal delta-merging): a      *)
(* durable state X and sequence counter c, a volatile delta buffer D and     *)
(* acknowledgement map A, delta-intervals joined into one message,           *)
(* acknowledgements, garbage collection of acknowledged deltas, and the      *)
(* fallback to the full state when the buffer no longer reaches back to      *)
(* what the receiver acknowledged.                                           *)
(*                                                                           *)
(* The Oak package ships the lattice operations this protocol composes       *)
(* (`dots_merge`, `dots_apply_delta`, the `_delta` mutators); the buffer,    *)
(* the counters and the acknowledgements are the caller's. This module is    *)
(* the reference for a caller that builds them.                              *)
EXTENDS Naturals, FiniteSets

CONSTANTS Replicas, MaxOps, Bottom, Join(_, _), Deltas(_, _, _), Agrees(_, _)

VARIABLES
  X,      \* X[i]: durable CRDT state
  c,      \* c[i]: durable sequence counter
  D,      \* D[i]: volatile buffer, a set of [n, d, ids]
  A,      \* A[i][j]: volatile, the sequence number j acknowledged to i
  net,    \* messages in transit
  seen,   \* ghost: ids of the mutations joined into X[i]
  log,    \* ghost: every mutation performed
  H       \* ghost: H[i], every [n, ids] i ever buffered, never collected

vars == <<X, c, D, A, net, seen, log, H>>

RECURSIVE JoinSet(_)
JoinSet(S) == IF S = {} THEN Bottom
              ELSE LET x == CHOOSE x \in S : TRUE IN Join(x, JoinSet(S \ {x}))

Delivered(r) == {e \in log : e.id \in seen[r]}
Min(S) == CHOOSE x \in S : \A y \in S : x <= y

Init ==
  /\ X = [i \in Replicas |-> Bottom]
  /\ c = [i \in Replicas |-> 0]
  /\ D = [i \in Replicas |-> {}]
  /\ A = [i \in Replicas |-> [j \in Replicas |-> 0]]
  /\ net = {}
  /\ seen = [i \in Replicas |-> {}]
  /\ log = {}
  /\ H = [i \in Replicas |-> {}]

Buffer(i, d, ids) ==
  /\ D' = [D EXCEPT ![i] = @ \cup {[n |-> c[i], d |-> d, ids |-> ids]}]
  /\ H' = [H EXCEPT ![i] = @ \cup {[n |-> c[i], ids |-> ids]}]
  /\ c' = [c EXCEPT ![i] = @ + 1]

\* on operation: apply the delta-mutator, buffer the delta.
Op(i) ==
  /\ Cardinality(log) < MaxOps
  /\ LET id == Cardinality(log) + 1 IN
     \E m \in Deltas(i, X[i], id) :
       /\ X' = [X EXCEPT ![i] = Join(@, m.delta)]
       /\ log' = log \cup {[id |-> id, delta |-> m.delta, meta |-> m.meta]}
       /\ seen' = [seen EXCEPT ![i] = @ \cup {id}]
       /\ Buffer(i, m.delta, {id})
  /\ UNCHANGED <<A, net>>

\* The causal delta-merging condition: the buffer must reach back to what j
\* acknowledged, or the full state is sent instead.
Contiguous(i, j) == D[i] # {} /\ Min({e.n : e \in D[i]}) <= A[i][j]

\* periodically: ship the delta-interval, or the full state.
Send(i, j) ==
  /\ i # j
  /\ A[i][j] < c[i]
  /\ LET interval == {e \in D[i] : e.n >= A[i][j]}
         msg == IF Contiguous(i, j)
                THEN [d |-> JoinSet({e.d : e \in interval}), ids |-> UNION {e.ids : e \in interval}]
                ELSE [d |-> X[i], ids |-> seen[i]]
     IN net' = net \cup {[t |-> "delta", from |-> i, to |-> j, d |-> msg.d, ids |-> msg.ids, n |-> c[i]]}
  /\ UNCHANGED <<X, c, D, A, seen, log, H>>

\* on receive delta: join and buffer it when it inflates the state; always
\* acknowledge. The message stays in the set (duplication).
RecvDelta(i, j) ==
  \E m \in net :
    /\ m.t = "delta" /\ m.from = i /\ m.to = j
    /\ IF Join(X[j], m.d) # X[j]
       THEN /\ X' = [X EXCEPT ![j] = Join(@, m.d)]
            /\ Buffer(j, m.d, m.ids)
       ELSE UNCHANGED <<X, c, D, H>>
    \* Ghost: the mutations are delivered even when the delta adds nothing
    \* (a remove of an absent element is the bottom state).
    /\ seen' = [seen EXCEPT ![j] = @ \cup m.ids]
    /\ net' = net \cup {[t |-> "ack", from |-> j, to |-> i, n |-> m.n]}
    /\ UNCHANGED <<A, log>>

\* on receive ack.
RecvAck(j, i) ==
  \E m \in net :
    /\ m.t = "ack" /\ m.from = j /\ m.to = i
    /\ A' = [A EXCEPT ![i][j] = IF @ < m.n THEN m.n ELSE @]
    /\ UNCHANGED <<X, c, D, net, seen, log, H>>

\* garbage collect the deltas every neighbour acknowledged.
GC(i) ==
  /\ LET low == Min({A[i][j] : j \in Replicas \ {i}}) IN
     D' = [D EXCEPT ![i] = {e \in @ : e.n >= low}]
  /\ UNCHANGED <<X, c, A, net, seen, log, H>>

\* A crash loses the volatile buffer and acknowledgements.
Crash(i) ==
  /\ D' = [D EXCEPT ![i] = {}]
  /\ A' = [A EXCEPT ![i] = [j \in Replicas |-> 0]]
  /\ UNCHANGED <<X, c, net, seen, log, H>>

Drop == \E m \in net : net' = net \ {m} /\ UNCHANGED <<X, c, D, A, seen, log, H>>

Next ==
  \/ \E i \in Replicas : Op(i) \/ GC(i) \/ Crash(i)
  \/ \E i, j \in Replicas : Send(i, j) \/ RecvDelta(i, j) \/ RecvAck(j, i)
  \/ Drop

\* Fair delivery: sends are retried, and a message sent again and again is
\* eventually received.
Spec ==
  /\ Init /\ [][Next]_vars
  /\ \A i, j \in Replicas :
       WF_vars(Send(i, j)) /\ SF_vars(RecvDelta(i, j)) /\ SF_vars(RecvAck(j, i))

\* Safety: the same statements as full-state anti-entropy, so delta-based
\* replication reaches only states full-state replication reaches.
NoInvention == \A i \in Replicas : X[i] = JoinSet({e.delta : e \in Delivered(i)})
SEC == \A i, j \in Replicas : seen[i] = seen[j] => X[i] = X[j]
TypeProperty == \A i \in Replicas : Agrees(X[i], Delivered(i))

\* An acknowledgement is sound: whatever i buffered below the number j
\* acknowledged has reached j. This is what garbage collection relies on,
\* and what a non-contiguous delta-interval breaks.
AckSound ==
  \A i, j \in Replicas : \A h \in H[i] : (i # j /\ h.n < A[i][j]) => h.ids \subseteq seen[j]

Monotone == [][\A i \in Replicas : Join(X[i], X'[i]) = X'[i]]_vars

Converges == <>[](\A i \in Replicas : X[i] = JoinSet({e.delta : e \in log}))
=============================================================================
