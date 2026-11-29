------------------------------ MODULE SharedV7 ------------------------------
(* The shared version 7 generator of stdlib/uuidshared.oak (uuidshared_v7).

   A hand-written model of the algorithm, not of the compiled code. The
   generator is one word, timestamp * (C + 1) + counter with the counter in
   0..C, exactly the packing timestamp << 16 | counter with C = 65535 scaled
   down. Each of N threads makes K calls. A call reads the clock, reads the
   word, and then tries to install the word's successor; a value is the
   word a call installed (the random bits of a UUID play no part in the
   properties: two values with equal words are counted as equal).

     Tick   the clock moves to any reading in 0..MaxClock: it can stall
            (no step), advance, or go backward
     Read   a thread starts a call: it records the clock and the word
     Cas    Atomic = TRUE: a compare-exchange. If the word is still the one
            read, it becomes Next(word read, clock read) and the call
            returns that value; otherwise the thread takes the current word
            and tries again with the same clock reading.
            Atomic = FALSE (the seeded defect): a plain store of
            Next(word read, clock read), whatever the word now is.

   Next is uuidshared_next: the clock reading with counter zero when it is
   past the word's timestamp, otherwise the word plus one, which carries
   into the timestamp when the counter is full.

   Steps are atomic and totally ordered: memory orderings are not modelled.
   Relaxed order is enough because the cell is the only shared state and the
   modifications of one atomic object are totally ordered at every order.

   Distinct       no two calls returned the same value
   Increasing     the values are strictly increasing in the order the
                  compare-exchanges succeeded
   PerThread      each thread's own values are strictly increasing
   NotBehind      a value's word is at or above the clock reading its call
                  was made from, even when the clock went backward
   LockFree       a thread whose compare-exchange is about to fail is
                  failing because some call returned since it read the word *)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    \* @type: Int;
    N,
    \* @type: Int;
    K,
    \* @type: Int;
    MaxClock,
    \* @type: Int;
    C,
    \* @type: Bool;
    Atomic

VARIABLES word, clock, pc, seen, now, left, log, mine, readLen

vars == <<word, clock, pc, seen, now, left, log, mine, readLen>>

Threads == 1..N

Pack(ts) == ts * (C + 1)

Next(w, t) == IF Pack(t) > w THEN Pack(t) ELSE w + 1

Init ==
    /\ word = 0
    /\ clock = 0
    /\ pc = [t \in Threads |-> "read"]
    /\ seen = [t \in Threads |-> 0]
    /\ now = [t \in Threads |-> 0]
    /\ left = [t \in Threads |-> K]
    /\ log = <<>>
    /\ mine = [t \in Threads |-> <<>>]
    /\ readLen = [t \in Threads |-> 0]

Tick ==
    /\ \E c \in 0..MaxClock : clock' = c
    /\ clock' # clock
    /\ UNCHANGED <<word, pc, seen, now, left, log, mine, readLen>>

Read(t) ==
    /\ pc[t] = "read"
    /\ left[t] > 0
    /\ seen' = [seen EXCEPT ![t] = word]
    /\ now' = [now EXCEPT ![t] = clock]
    /\ readLen' = [readLen EXCEPT ![t] = Len(log)]
    /\ pc' = [pc EXCEPT ![t] = "cas"]
    /\ UNCHANGED <<word, clock, left, log, mine>>

\* The call returns the value `v`, made from the clock reading now[t].
Return(t, v) ==
    /\ word' = v
    /\ log' = Append(log, <<v, now[t]>>)
    /\ mine' = [mine EXCEPT ![t] = Append(@, v)]
    /\ left' = [left EXCEPT ![t] = @ - 1]
    /\ pc' = [pc EXCEPT ![t] = "read"]
    /\ UNCHANGED <<clock, seen, now, readLen>>

Cas(t) ==
    /\ pc[t] = "cas"
    /\ IF Atomic /\ word # seen[t]
       THEN /\ seen' = [seen EXCEPT ![t] = word]
            /\ readLen' = [readLen EXCEPT ![t] = Len(log)]
            /\ UNCHANGED <<word, clock, pc, now, left, log, mine>>
       ELSE Return(t, Next(seen[t], now[t]))

Step == Tick \/ \E t \in Threads : Read(t) \/ Cas(t)

Spec == Init /\ [][Step]_vars

TypeOK ==
    /\ word \in Nat
    /\ clock \in 0..MaxClock
    /\ pc \in [Threads -> {"read", "cas"}]
    /\ left \in [Threads -> 0..K]
    /\ Len(log) <= N * K

Value(i) == log[i][1]

Distinct == \A i, j \in 1..Len(log) : i # j => Value(i) # Value(j)

Increasing == \A i \in 1..Len(log) : i > 1 => Value(i - 1) < Value(i)

PerThread == \A t \in Threads : \A i \in 1..Len(mine[t]) : i > 1 => mine[t][i - 1] < mine[t][i]

NotBehind == \A i \in 1..Len(log) : Value(i) >= Pack(log[i][2])

LockFree == \A t \in Threads : (pc[t] = "cas" /\ word # seen[t]) => Len(log) > readLen[t]

=============================================================================
