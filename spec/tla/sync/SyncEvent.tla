------------------------------ MODULE SyncEvent ------------------------------
(* The manual-reset event of stdlib/sync.oak over the parking port: thread 1
   sets the event once, threads 2..N wait for it. (event_reset is not
   modeled: it only moves a set event back to unset.)

   A hand-written model of the algorithm, not of the compiled code. The
   word is 0 unset, 1 set, 2 unset with a waiter marked.

     Set         event_set: exchange 1; owes a wake of every waiter when
                 the prior word was 2
     SeeSet      event_wait_step pc 0 / pc 1 reads 1
     Prepare     pc 0 answers Prepare
     Mark        pc 1: compare-exchange 0 -> 2 (or reads 2)
     Sleep, Decline, Reprepare   the port and pc 2
     Wake        the port's wake(key, all)
     Spurious    a commit returns without a wake

   The property a condition variable is used for — no signal lost between
   the predicate check and the wait — is NoLostWakeup with WaitersReturn:
   the check is SeeSet/Mark, the wait is Sleep, and a Set between them
   makes the ticket stale. *)
EXTENDS Integers, FiniteSets

CONSTANT
    \* @type: Int;
    N

VARIABLES
    \* @type: Int;
    word,
    \* @type: Int -> Str;
    pc,
    \* @type: Int -> Bool;
    fresh

vars == <<word, pc, fresh>>

CInit2 == N = 2
CInit3 == N = 3
CInit4 == N = 4

Threads == 1..N
Setter == 1
Waiters == 2..N

PcValues == {"setting", "waking", "done", "waiting", "prepared", "marked", "asleep", "woken",
             "returned"}

Init ==
    /\ word = 0
    /\ pc = [t \in Threads |-> IF t = Setter THEN "setting" ELSE "waiting"]
    /\ fresh = [t \in Threads |-> FALSE]

Set(t) ==
    /\ pc[t] = "setting"
    /\ word' = 1
    /\ pc' = [pc EXCEPT ![t] = IF word = 2 THEN "waking" ELSE "done"]
    /\ UNCHANGED fresh

SeeSet(t) ==
    /\ pc[t] \in {"waiting", "prepared"}
    /\ word = 1
    /\ pc' = [pc EXCEPT ![t] = "returned"]
    /\ UNCHANGED <<word, fresh>>

Prepare(t) ==
    /\ pc[t] = "waiting"
    /\ word # 1
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED word

Mark(t) ==
    /\ pc[t] = "prepared"
    /\ word # 1
    /\ word' = 2
    /\ pc' = [pc EXCEPT ![t] = "marked"]
    /\ UNCHANGED fresh

Sleep(t) ==
    /\ pc[t] = "marked"
    /\ fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "asleep"]
    /\ UNCHANGED <<word, fresh>>

Decline(t) ==
    /\ pc[t] = "marked"
    /\ ~fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<word, fresh>>

Reprepare(t) ==
    /\ pc[t] = "woken"
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED word

Wake(t) ==
    /\ pc[t] = "waking"
    /\ pc' = [u \in Threads |->
                IF u = t THEN "done" ELSE IF pc[u] = "asleep" THEN "woken" ELSE pc[u]]
    /\ fresh' = [u \in Threads |-> FALSE]
    /\ UNCHANGED word

Spurious(t) ==
    /\ pc[t] = "asleep"
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<word, fresh>>

Run(t) ==
    \/ Set(t) \/ SeeSet(t) \/ Prepare(t) \/ Mark(t) \/ Sleep(t) \/ Decline(t)
    \/ Reprepare(t) \/ Wake(t)

Next == \E t \in Threads : Run(t) \/ Spurious(t)

Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Run(t))

---------------------------------------------------------------------------
(* Safety *)

TypeOK ==
    /\ word \in 0..2
    /\ pc \in [Threads -> PcValues]
    /\ fresh \in [Threads -> BOOLEAN]

(* A waiter returns only after the set. *)
ReturnsAfterSet ==
    \A t \in Waiters : pc[t] = "returned" => pc[Setter] \in {"waking", "done"}

(* No lost wakeup: a waiter sleeps only while the word carries the mark
   that makes event_set wake, or that wake is owed. *)
NoLostWakeup ==
    (\E t \in Threads : pc[t] = "asleep" \/ (pc[t] = "marked" /\ fresh[t])) =>
        (word = 2 \/ \E u \in Threads : pc[u] = "waking")

IndInv ==
    /\ TypeOK
    /\ pc[Setter] \in {"setting", "waking", "done"}
    /\ \A t \in Waiters : pc[t] \in {"waiting", "prepared", "marked", "asleep", "woken", "returned"}
    /\ (word = 1) <=> (pc[Setter] # "setting")
    /\ ReturnsAfterSet
    /\ NoLostWakeup

Safety == ReturnsAfterSet /\ NoLostWakeup

---------------------------------------------------------------------------
(* Liveness, under Spec's weak fairness: every waiter returns. *)
WaitersReturn == \A t \in Waiters : <>(pc[t] = "returned")

=============================================================================
