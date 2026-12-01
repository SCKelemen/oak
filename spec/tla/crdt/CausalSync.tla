----------------------------- MODULE CausalSync -----------------------------
(* The causal delta anti-entropy layer of the Oak crdt package               *)
(* (stdlib/crdt_sync.oak, docs/spec/106-crdt.md section 15): Almeida,        *)
(* Shoker, Baquero, "Delta State Replicated Data Types" (2018), section 6.1, *)
(* Algorithm 2, with the receiver enforcing the causal delta-merging         *)
(* condition (Definition 6) itself.                                          *)
(*                                                                           *)
(* Where DeltaReplication.tla is the paper's algorithm, this module is the   *)
(* Oak layer, action for action:                                             *)
(*                                                                           *)
(*   Op         a `_delta` mutator followed by `sync_record`                 *)
(*   Send       `sync_send`: the interval from the acknowledged counter, or  *)
(*              the full state when the log starts after it; with Echo, the  *)
(*              echo message when the counter is inside the neighbor's echo, *)
(*              and the interval up to the echo when it is below it          *)
(*   SendAhead  `sync_send` with a counter that is not the acknowledged one  *)
(*              (a sender that sends ahead of the acknowledgements, or whose *)
(*              hint is wrong): safety must not depend on the sender's hint  *)
(*   RecvData   `sync_receive`: refuse an interval that starts after `seen`, *)
(*              ignore one that ends at or below it, otherwise join, log     *)
(*              the change (or cut the log, for a full state) and advance    *)
(*   RecvEcho   `sync_receive` of an echo message: refuse one that starts    *)
(*              after `seen`, otherwise advance `seen` to its end; nothing   *)
(*              is joined                                                    *)
(*   RecvAck    `sync_ack`                                                   *)
(*   GC         `sync_collect`                                               *)
(*   Trim       a full log dropping its oldest record (`sync_record`,        *)
(*              `sync_receive`)                                              *)
(*   Crash      a restart with the durable state only: `sync_open(c)`, the   *)
(*              acknowledged counters zero, the echoes empty, `seen` kept or *)
(*              lost                                                         *)
(*                                                                           *)
(* Echo (section 15.12): what a replica numbers while it receives from a     *)
(* neighbor is that neighbor's echo (`sync_echo`: the latest such run), and  *)
(* is not sent back to it. With Echo = FALSE the echoes stay empty and the   *)
(* module is the layer without them, state for state.                        *)
(*                                                                           *)
(* The network is a set: a message stays after it is received (duplication), *)
(* any message may be received next (reordering), and Drop removes one       *)
(* (loss).                                                                   *)
(*                                                                           *)
(* Abstractions, stated: an interval travels as the join of its deltas and   *)
(* is applied and logged in one step, where the Oak code sends the deltas    *)
(* one by one and applies and logs each; a message always reaches up to the  *)
(* sender's current counter, where the Oak code may send a prefix that fits  *)
(* its buffer. TLC checks this protocol on bounded instances; it says        *)
(* nothing about the compiled code.                                          *)
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS
  Replicas, MaxOps, Bottom, Join(_, _), Deltas(_, _, _), Agrees(_, _),
  Writers,       \* the replicas that mutate; the others only relay
  SeenDurable,   \* TRUE: a crash keeps `seen`; FALSE: it may lose it
  Loss,          \* TRUE: messages can be removed from the network
  MaxFaults,     \* a budget for Crash, Trim and SendAhead steps; 0: no budget
  Echo           \* TRUE: a neighbor is not sent what it sent (section 15.12)

VARIABLES
  X,      \* X[i]: the CRDT state (durable)
  c,      \* c[i]: SyncLog.next, the number of the next change (durable)
  base,   \* base[i]: SyncLog.base, the log holds base[i] .. c[i] - 1
  D,      \* D[i]: the log, a set of [n, d, ids] (volatile)
  A,      \* A[i][j]: what i believes j acknowledged (volatile, a hint)
  S,      \* S[j][i]: the changes of i applied at j, `seen` (durable or not)
  E,      \* E[i][j]: the echo of j at i, [lo, hi): changes of i that are
          \* what j sent it (volatile)
  net,    \* messages in transit
  seen,   \* ghost: ids of the mutations joined into X[i]
  log,    \* ghost: every mutation performed
  Hist,   \* ghost: Hist[i][k + 1] is X[i] when c[i] was k
  causal, \* ghost: every join so far met the causal delta-merging condition
  faults  \* ghost: the Crash, Trim and SendAhead steps taken, when budgeted

vars == <<X, c, base, D, A, S, E, net, seen, log, Hist, causal, faults>>

\* The budget bounds the instance, not the protocol: with MaxFaults = 0
\* the three kinds of step are always enabled and are not counted.
Fault == MaxFaults = 0 \/ faults < MaxFaults
Spend == faults' = IF MaxFaults = 0 THEN faults ELSE faults + 1

RECURSIVE JoinSet(_)
JoinSet(T) == IF T = {} THEN Bottom
              ELSE LET x == CHOOSE x \in T : TRUE IN Join(x, JoinSet(T \ {x}))

Leq(a, b) == Join(a, b) = b
Delivered(r) == {e \in log : e.id \in seen[r]}
Min(T) == CHOOSE x \in T : \A y \in T : x <= y
Max2(a, b) == IF a < b THEN b ELSE a

NoEcho == [lo |-> 0, hi |-> 0]
\* `sync_echo`: the echo after a receive that moved the counter from
\* `before` to `after`. The run extends the echo when it starts where the
\* echo ends, and replaces it otherwise.
Echoed(e, before, after) ==
  IF after = before THEN e
  ELSE IF e.lo < e.hi /\ e.hi = before THEN [lo |-> e.lo, hi |-> after]
  ELSE [lo |-> before, hi |-> after]

Init ==
  /\ X = [i \in Replicas |-> Bottom]
  /\ c = [i \in Replicas |-> 0]
  /\ base = [i \in Replicas |-> 0]
  /\ D = [i \in Replicas |-> {}]
  /\ A = [i \in Replicas |-> [j \in Replicas |-> 0]]
  /\ S = [i \in Replicas |-> [j \in Replicas |-> 0]]
  /\ E = [i \in Replicas |-> [j \in Replicas |-> NoEcho]]
  /\ net = {}
  /\ seen = [i \in Replicas |-> {}]
  /\ log = {}
  /\ Hist = [i \in Replicas |-> <<Bottom>>]
  /\ causal = TRUE
  /\ faults = 0

\* The state changed to x: it gets the number c[i], and the delta is logged.
Record(i, x, d, ids) ==
  /\ X' = [X EXCEPT ![i] = x]
  /\ D' = [D EXCEPT ![i] = @ \cup {[n |-> c[i], d |-> d, ids |-> ids]}]
  /\ c' = [c EXCEPT ![i] = @ + 1]
  /\ Hist' = [Hist EXCEPT ![i] = Append(@, x)]
  /\ UNCHANGED base

\* A local mutation. A delta that changes nothing (the removal of an absent
\* element) is not a change and is not numbered.
Op(i) ==
  /\ i \in Writers
  /\ Cardinality(log) < MaxOps
  /\ LET id == Cardinality(log) + 1 IN
     \E m \in Deltas(i, X[i], id) :
       /\ log' = log \cup {[id |-> id, delta |-> m.delta, meta |-> m.meta]}
       /\ seen' = [seen EXCEPT ![i] = @ \cup {id}]
       /\ IF Join(X[i], m.delta) # X[i]
          THEN Record(i, Join(X[i], m.delta), m.delta, {id})
          ELSE UNCHANGED <<X, c, base, D, Hist>>
  /\ UNCHANGED <<A, S, E, net, causal, faults>>

\* The changes lo .. up - 1 of i.
IntervalTo(i, j, lo, up) ==
  LET recs == {e \in D[i] : e.n >= lo /\ e.n < up} IN
  [t |-> "data", from |-> i, to |-> j, lo |-> lo, hi |-> up, full |-> FALSE,
   d |-> JoinSet({e.d : e \in recs}), ids |-> UNION {e.ids : e \in recs}]

Interval(i, j, lo) == IntervalTo(i, j, lo, c[i])

Full(i, j) ==
  [t |-> "data", from |-> i, to |-> j, lo |-> 0, hi |-> c[i], full |-> TRUE,
   d |-> X[i], ids |-> seen[i]]

\* The log reaches back to lo, or the full state is sent instead.
Covers(i, lo) == base[i] <= lo

\* The counter lo is inside the echo of j at i, and the echo is this log's;
\* or it is below the echo and inside the log.
InEcho(i, j, lo) == Echo /\ E[i][j].lo <= lo /\ lo < E[i][j].hi /\ E[i][j].hi <= c[i]
BelowEcho(i, j, lo) ==
  Echo /\ base[i] <= lo /\ lo < E[i][j].lo /\ E[i][j].lo < E[i][j].hi /\ E[i][j].hi <= c[i]

\* "My changes lo .. hi - 1 are what you sent me."
EchoMsg(i, j, lo) == [t |-> "echo", from |-> i, to |-> j, lo |-> lo, hi |-> E[i][j].hi]

\* What `sync_send` writes for j from the counter lo.
Message(i, j, lo) ==
  IF InEcho(i, j, lo) THEN EchoMsg(i, j, lo)
  ELSE IF BelowEcho(i, j, lo) THEN IntervalTo(i, j, lo, E[i][j].lo)
  ELSE IF Covers(i, lo) THEN Interval(i, j, lo) ELSE Full(i, j)

Send(i, j) ==
  /\ i # j
  /\ A[i][j] < c[i]
  /\ net' = net \cup {Message(i, j, A[i][j])}
  /\ UNCHANGED <<X, c, base, D, A, S, E, seen, log, Hist, causal, faults>>

\* A send from a counter the neighbor has not acknowledged.
SendAhead(i, j) ==
  /\ i # j
  /\ Fault /\ Spend
  /\ \E lo \in (A[i][j] + 1)..c[i] :
       /\ lo < c[i]
       /\ (Covers(i, lo) \/ InEcho(i, j, lo))
       /\ net' = net \cup {Message(i, j, lo)}
  /\ UNCHANGED <<X, c, base, D, A, S, E, seen, log, Hist, causal>>

Ack(j, i, n, refused) == [t |-> "ack", from |-> j, to |-> i, n |-> n, refused |-> refused]

\* The causal delta-merging condition, at the receiver: an interval that
\* starts after what j has applied of i is refused.
Refuses(j, m) == m.lo > S[j][m.from]

\* The receipt of the data message m at j.
Deliver(j, m) ==
  LET i == m.from IN
  /\ IF Refuses(j, m)
     THEN /\ net' = net \cup {Ack(j, i, S[j][i], TRUE)}
          /\ UNCHANGED <<X, c, base, D, S, seen, Hist, causal>>
     ELSE IF m.hi <= S[j][i]
     THEN /\ net' = net \cup {Ack(j, i, S[j][i], FALSE)}
          /\ UNCHANGED <<X, c, base, D, S, seen, Hist, causal>>
     ELSE LET x == Join(X[j], m.d) IN
          /\ causal' = (causal /\ Leq(Hist[i][m.lo + 1], X[j]))
          /\ seen' = [seen EXCEPT ![j] = @ \cup m.ids]
          /\ S' = [S EXCEPT ![j][i] = m.hi]
          /\ net' = net \cup {Ack(j, i, m.hi, FALSE)}
          /\ IF x = X[j] THEN UNCHANGED <<X, c, base, D, Hist>>
             ELSE IF m.full
             THEN \* a full state that adds something: numbered, not logged
                  /\ X' = [X EXCEPT ![j] = x]
                  /\ c' = [c EXCEPT ![j] = @ + 1]
                  /\ Hist' = [Hist EXCEPT ![j] = Append(@, x)]
                  /\ D' = [D EXCEPT ![j] = {}]
                  /\ base' = [base EXCEPT ![j] = c[j] + 1]
             ELSE Record(j, x, m.d, m.ids)
  \* What j numbered while it received from i is the echo of i.
  /\ E' = IF Echo THEN [E EXCEPT ![j][i] = Echoed(@, c[j], c'[j])] ELSE E
  /\ UNCHANGED <<A, log, faults>>

\* The message stays in the set (duplication).
RecvData(i, j) ==
  \E m \in net : m.t = "data" /\ m.from = i /\ m.to = j /\ Deliver(j, m)

\* The receipt of the echo message m at j: nothing is joined. An echo that
\* starts after what j has applied of i would skip changes, and is refused
\* as an interval is.
DeliverEcho(j, m) ==
  LET i == m.from IN
  /\ IF m.lo > S[j][i]
     THEN /\ net' = net \cup {Ack(j, i, S[j][i], TRUE)}
          /\ UNCHANGED S
     ELSE /\ S' = [S EXCEPT ![j][i] = Max2(@, m.hi)]
          /\ net' = net \cup {Ack(j, i, Max2(S[j][i], m.hi), FALSE)}
  /\ UNCHANGED <<X, c, base, D, A, E, seen, log, Hist, causal, faults>>

RecvEcho(i, j) ==
  \E m \in net : m.t = "echo" /\ m.from = i /\ m.to = j /\ DeliverEcho(j, m)

\* The receipt of the acknowledgement m at i. A neighbor that refused is
\* waiting at m.n: the sender sends again at once, from there.
Acked(i, m) ==
  /\ A' = [A EXCEPT ![i][m.from] = IF m.refused THEN m.n ELSE Max2(@, m.n)]
  /\ net' = IF m.refused /\ m.n < c[i] THEN net \cup {Message(i, m.from, m.n)} ELSE net
  /\ UNCHANGED <<X, c, base, D, S, E, seen, log, Hist, causal, faults>>

RecvAck(j, i) ==
  \E m \in net : m.t = "ack" /\ m.from = j /\ m.to = i /\ Acked(i, m)

\* A receipt that is applied: the message is neither refused nor a
\* duplicate. The fairness condition is on these.
RecvUseful(i, j) ==
  \E m \in net :
    /\ m.t = "data" /\ m.from = i /\ m.to = j
    /\ ~Refuses(j, m) /\ m.hi > S[j][i]
    /\ Deliver(j, m)

RecvEchoUseful(i, j) ==
  \E m \in net :
    /\ m.t = "echo" /\ m.from = i /\ m.to = j
    /\ m.lo <= S[j][i] /\ m.hi > S[j][i]
    /\ DeliverEcho(j, m)

\* Garbage collect the records every neighbor acknowledged.
GC(i) ==
  /\ LET low == Min({A[i][j] : j \in Replicas \ {i}}) IN
     /\ low > base[i]
     /\ D' = [D EXCEPT ![i] = {e \in @ : e.n >= low}]
     /\ base' = [base EXCEPT ![i] = low]
  /\ UNCHANGED <<X, c, A, S, E, net, seen, log, Hist, causal, faults>>

\* A full log drops its oldest record.
Trim(i) ==
  /\ Fault /\ Spend
  /\ D[i] # {}
  /\ D' = [D EXCEPT ![i] = {e \in @ : e.n > base[i]}]
  /\ base' = [base EXCEPT ![i] = @ + 1]
  /\ UNCHANGED <<X, c, A, S, E, net, seen, log, Hist, causal>>

\* A crash keeps X and c; the log, the acknowledged counters and the echoes
\* are lost; `seen` is lost too unless it is kept durably.
Crash(i) ==
  /\ Fault /\ Spend
  /\ D' = [D EXCEPT ![i] = {}]
  /\ E' = [E EXCEPT ![i] = [j \in Replicas |-> NoEcho]]
  /\ base' = [base EXCEPT ![i] = c[i]]
  /\ A' = [A EXCEPT ![i] = [j \in Replicas |-> 0]]
  /\ \/ UNCHANGED S
     \/ ~SeenDurable /\ S' = [S EXCEPT ![i] = [j \in Replicas |-> 0]]
  /\ UNCHANGED <<X, c, net, seen, log, Hist, causal>>

\* Loss. A message that is never received is lost already, so the safety
\* runs lose nothing with Loss = FALSE and are much smaller; the liveness
\* runs need it, to show that fairness of delivery is enough against it.
Drop == Loss /\ \E m \in net : net' = net \ {m} /\ UNCHANGED <<X, c, base, D, A, S, E, seen, log, Hist, causal, faults>>

Next ==
  \/ \E i \in Replicas : Op(i) \/ GC(i) \/ Trim(i) \/ Crash(i)
  \/ \E i, j \in Replicas : Send(i, j) \/ SendAhead(i, j) \/ RecvData(i, j) \/ RecvEcho(i, j) \/ RecvAck(j, i)
  \/ Drop

\* Fair delivery: sends are retried, and a message sent again and again is
\* eventually received, whether it is then applied or refused (a refusal
\* is how the sender learns where the receiver is); so is an
\* acknowledgement. The condition on RecvUseful says the same of a message
\* the receiver would apply. It is stated apart because the network is a
\* set that never forgets: a network that delivered one refused or
\* duplicated message forever, and never the one the receiver needs, would
\* otherwise count as fair. An echo message is a message like the others:
\* the two conditions are on the receipt of either kind.
Spec ==
  /\ Init /\ [][Next]_vars
  /\ \A i, j \in Replicas :
       /\ WF_vars(Send(i, j))
       /\ SF_vars(RecvData(i, j) \/ RecvEcho(i, j))
       /\ SF_vars(RecvUseful(i, j) \/ RecvEchoUseful(i, j))
       /\ SF_vars(RecvAck(j, i))

\* Safety: the statements of full-state anti-entropy.
NoInvention == \A i \in Replicas : X[i] = JoinSet({e.delta : e \in Delivered(i)})
SEC == \A i, j \in Replicas : seen[i] = seen[j] => X[i] = X[j]
TypeProperty == \A i \in Replicas : Agrees(X[i], Delivered(i))

\* The causal delta-merging condition (Definition 6): every interval
\* [lo, hi) of i was joined into a state that held X_i^lo.
CausalMerging == causal

\* What `seen` means: j holds everything i held at the change S[j][i].
SeenSound ==
  \A i, j \in Replicas : i # j => S[j][i] <= c[i] /\ Leq(Hist[i][S[j][i] + 1], X[j])

\* What an echo means: what i held at the end of the echo of j is what it
\* held at the start joined with things j holds. So a j that holds what i
\* held at `lo` holds what i held at `hi`, which is SeenSound for the `seen`
\* an echo message sets.
EchoSound ==
  \A i, j \in Replicas :
    (i # j /\ E[i][j].lo < E[i][j].hi) =>
      /\ E[i][j].hi <= c[i]
      /\ Leq(Hist[i][E[i][j].hi + 1], Join(Hist[i][E[i][j].lo + 1], X[j]))

\* The log is exactly the deltas of the changes base .. c - 1.
LogCovers ==
  \A i \in Replicas :
    /\ {e.n : e \in D[i]} = {n \in 0..c[i] : base[i] <= n /\ n < c[i]}
    /\ \A e \in D[i] : Hist[i][e.n + 2] = Join(Hist[i][e.n + 1], e.d)

\* Every change delivers a mutation the replica had not seen, so a replica
\* numbers at most MaxOps changes.
Numbered == \A i \in Replicas : c[i] <= MaxOps

\* Convergence at quiescence, as a state predicate: replicas that have
\* applied each other's every change are equal.
QuiescentEqual ==
  (\A i, j \in Replicas : i # j => S[j][i] = c[i]) => \A i, j \in Replicas : X[i] = X[j]

Monotone == [][\A i \in Replicas : Join(X[i], X'[i]) = X'[i]]_vars

\* Liveness under fair delivery: once updates stop, every replica holds
\* the join of everything.
Converges == <>[](\A i \in Replicas : X[i] = JoinSet({e.delta : e \in log}))
=============================================================================
