--------------------------- MODULE ConcurrentBloom ---------------------------
(* The concurrent Bloom insert and query of
   stdlib/probabilistic/filters_concurrent.oak (bloom_add_shared,
   bloom_contains_shared; the blocked forms have the same shape).

   A hand-written model of the algorithm, not of the compiled code. The
   filter is two words; a word is the set of bits set in it. Inserter t
   inserts key t, whose two probes are bit t of word 1 and bit t of word 2,
   so every pair of inserters meets in both words on different bits: the
   shape in which a read-modify-write that is not atomic loses a bit.
   Readers pick any key and read its probe words one at a time.

     Write     Atomic = TRUE: one atomic fetch-or of the probe's bit
     Load,     Atomic = FALSE (the seeded defect): the or as two steps, a
     Write     read of the word and then a store of the value read with
               the bit set, as a plain `word = word | bit` is
     Start     a reader chooses a key and records whether that key's insert
               had already returned
     Read      the reader reads one probe word and ands the bit in

   Steps are atomic and totally ordered: memory orderings are not modelled.
   The relaxed order is enough for the property because the property only
   speaks of a query that starts after the insert returned, and that
   "after" has to come from a happens-before edge in the program.

   NoFalseNegative  a finished query that started after its key's insert
                    returned answered present
   Complete         when every inserter has returned, every key's bits are
                    set
   OnlyInserted     a word holds only bits whose insert has written them *)
EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Int;
    N,
    \* @type: Int;
    R,
    \* @type: Bool;
    Atomic

VARIABLES words, ipc, iat, seen, rpc, rkey, rat, rall, rafter

vars == <<words, ipc, iat, seen, rpc, rkey, rat, rall, rafter>>

Inserters == 1..N
Readers == (N + 1)..(N + R)
Words == 1..2

\* Probe i of key k is bit k of word i.
ProbeWord(k, i) == i
ProbeBit(k, i) == k

Init ==
    /\ words = [w \in Words |-> {}]
    /\ ipc = [t \in Inserters |-> "load"]
    /\ iat = [t \in Inserters |-> 1]
    /\ seen = [t \in Inserters |-> {}]
    /\ rpc = [r \in Readers |-> "idle"]
    /\ rkey = [r \in Readers |-> 1]
    /\ rat = [r \in Readers |-> 1]
    /\ rall = [r \in Readers |-> TRUE]
    /\ rafter = [r \in Readers |-> FALSE]

Advance(t) ==
    /\ iat' = [iat EXCEPT ![t] = @ + 1]
    /\ ipc' = [ipc EXCEPT ![t] = IF iat[t] = 2 THEN "done" ELSE "load"]

Load(t) ==
    /\ ipc[t] = "load"
    /\ seen' = [seen EXCEPT ![t] = words[ProbeWord(t, iat[t])]]
    /\ ipc' = [ipc EXCEPT ![t] = "write"]
    /\ UNCHANGED <<words, iat, rpc, rkey, rat, rall, rafter>>

Write(t) ==
    /\ ipc[t] = "write"
    /\ words' = [words EXCEPT ![ProbeWord(t, iat[t])] =
                    (IF Atomic THEN @ ELSE seen[t]) \cup {ProbeBit(t, iat[t])}]
    /\ Advance(t)
    /\ UNCHANGED <<seen, rpc, rkey, rat, rall, rafter>>

Start(r) ==
    /\ rpc[r] = "idle"
    /\ \E k \in Inserters :
        /\ rkey' = [rkey EXCEPT ![r] = k]
        /\ rafter' = [rafter EXCEPT ![r] = (ipc[k] = "done")]
    /\ rpc' = [rpc EXCEPT ![r] = "reading"]
    /\ rat' = [rat EXCEPT ![r] = 1]
    /\ rall' = [rall EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<words, ipc, iat, seen>>

Read(r) ==
    /\ rpc[r] = "reading"
    /\ rall' = [rall EXCEPT ![r] = @ /\ (ProbeBit(rkey[r], rat[r]) \in words[ProbeWord(rkey[r], rat[r])])]
    /\ rat' = [rat EXCEPT ![r] = @ + 1]
    /\ rpc' = [rpc EXCEPT ![r] = IF rat[r] = 2 THEN "finished" ELSE "reading"]
    /\ UNCHANGED <<words, ipc, iat, seen, rkey, rafter>>

Next ==
    \/ \E t \in Inserters : Load(t) \/ Write(t)
    \/ \E r \in Readers : Start(r) \/ Read(r)

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ words \in [Words -> SUBSET Inserters]
    /\ ipc \in [Inserters -> {"load", "write", "done"}]
    /\ iat \in [Inserters -> 1..3]
    /\ rpc \in [Readers -> {"idle", "reading", "finished"}]
    /\ rat \in [Readers -> 1..3]

NoFalseNegative ==
    \A r \in Readers : (rpc[r] = "finished" /\ rafter[r]) => rall[r]

Complete ==
    (\A t \in Inserters : ipc[t] = "done") =>
        \A k \in Inserters, w \in Words : k \in words[w]

OnlyInserted ==
    \A w \in Words : \A k \in words[w] : iat[k] > w
=============================================================================
