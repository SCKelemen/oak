---------------------------- MODULE SyncWaitGroup ----------------------------
(* The wait group of stdlib/sync.oak over the parking port. Threads 1..N-1
   are tasks, thread N waits for them.

   A hand-written model of the algorithm, not of the compiled code. The
   word is `count` and the waiter mark `waited`.

   The contract (Go's, restated in sync.oak): an add that raises the count
   from zero must be ordered before the wait it is meant to hold back. With
   Misuse = FALSE the count is raised to N-1 before any thread runs, and
   the waiter returns only after every task is done. With Misuse = TRUE
   each task adds itself concurrently with the wait; the waiter can then
   read zero before a task has added, and return early —
   SyncWaitGroup.misuse.cfg has TLC print that trace. The module states the
   contract; it does not make the misuse safe.

     Add         wg_add(1), a task adding itself (Misuse only)
     Done        wg_done: the compare-exchange that lowers the count; the
                 task that reaches zero clears the mark and owes a wake of
                 every waiter if it was set
     WaitZero    wg_wait_step pc 0 / pc 1 reads a zero count
     Prepare     pc 0 answers Prepare
     Mark        pc 1: set the mark (or find it set)
     Sleep, Decline, Reprepare   the port and pc 2
     Wake        the port's wake(key, all)
     Spurious    a commit returns without a wake *)
EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Int;
    N,
    \* @type: Bool;
    Misuse

VARIABLES
    \* @type: Int;
    count,
    \* @type: Bool;
    waited,
    \* @type: Int -> Str;
    pc,
    \* @type: Int -> Bool;
    fresh

vars == <<count, waited, pc, fresh>>

CInit2 == N = 2 /\ Misuse = FALSE
CInit3 == N = 3 /\ Misuse = FALSE
CInit4 == N = 4 /\ Misuse = FALSE

Threads == 1..N
Tasks == 1..(N - 1)
Waiter == N

PcValues == {"adding", "working", "waking", "finished",
             "waiting", "prepared", "marked", "asleep", "woken", "returned"}

Init ==
    /\ count = IF Misuse THEN 0 ELSE N - 1
    /\ waited = FALSE
    /\ pc = [t \in Threads |-> IF t = Waiter THEN "waiting" ELSE IF Misuse THEN "adding" ELSE "working"]
    /\ fresh = [t \in Threads |-> FALSE]

Add(t) ==
    /\ pc[t] = "adding"
    /\ count' = count + 1
    /\ pc' = [pc EXCEPT ![t] = "working"]
    /\ UNCHANGED <<waited, fresh>>

Done(t) ==
    /\ pc[t] = "working"
    /\ count' = count - 1
    /\ waited' = IF count = 1 THEN FALSE ELSE waited
    /\ pc' = [pc EXCEPT ![t] = IF count = 1 /\ waited THEN "waking" ELSE "finished"]
    /\ UNCHANGED fresh

WaitZero(t) ==
    /\ pc[t] \in {"waiting", "prepared"}
    /\ count = 0
    /\ pc' = [pc EXCEPT ![t] = "returned"]
    /\ UNCHANGED <<count, waited, fresh>>

Prepare(t) ==
    /\ pc[t] = "waiting"
    /\ count # 0
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<count, waited>>

Mark(t) ==
    /\ pc[t] = "prepared"
    /\ count # 0
    /\ waited' = TRUE
    /\ pc' = [pc EXCEPT ![t] = "marked"]
    /\ UNCHANGED <<count, fresh>>

Sleep(t) ==
    /\ pc[t] = "marked"
    /\ fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "asleep"]
    /\ UNCHANGED <<count, waited, fresh>>

Decline(t) ==
    /\ pc[t] = "marked"
    /\ ~fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<count, waited, fresh>>

Reprepare(t) ==
    /\ pc[t] = "woken"
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<count, waited>>

Wake(t) ==
    /\ pc[t] = "waking"
    /\ pc' = [u \in Threads |->
                IF u = t THEN "finished" ELSE IF pc[u] = "asleep" THEN "woken" ELSE pc[u]]
    /\ fresh' = [u \in Threads |-> FALSE]
    /\ UNCHANGED <<count, waited>>

Spurious(t) ==
    /\ pc[t] = "asleep"
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<count, waited, fresh>>

Run(t) ==
    \/ Add(t) \/ Done(t) \/ WaitZero(t) \/ Prepare(t) \/ Mark(t) \/ Sleep(t)
    \/ Decline(t) \/ Reprepare(t) \/ Wake(t)

Next == \E t \in Threads : Run(t) \/ Spurious(t)

Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Run(t))

---------------------------------------------------------------------------
(* Safety *)

TypeOK ==
    /\ count \in 0..N
    /\ waited \in BOOLEAN
    /\ pc \in [Threads -> PcValues]
    /\ fresh \in [Threads -> BOOLEAN]

Working == {t \in Tasks : pc[t] = "working"}

(* The count is the tasks added and not yet done. *)
CountInvariant == count = Cardinality(Working)

(* The wait returns only at zero, after every task is done (under the
   contract; violated under Misuse). *)
ReturnsAfterAll ==
    pc[Waiter] = "returned" => \A t \in Tasks : pc[t] \in {"waking", "finished"}

(* No lost wakeup: the waiter sleeps only while the mark that makes the
   last wg_done wake is set, or that wake is owed. *)
NoLostWakeup ==
    (\E t \in Threads : pc[t] = "asleep" \/ (pc[t] = "marked" /\ fresh[t])) =>
        (waited \/ \E u \in Threads : pc[u] = "waking")

IndInv ==
    /\ TypeOK
    /\ Misuse = FALSE
    /\ \A t \in Threads : pc[t] # "adding"
    /\ \A t \in Tasks : pc[t] \in {"working", "waking", "finished"}
    /\ pc[Waiter] \in {"waiting", "prepared", "marked", "asleep", "woken", "returned"}
    /\ CountInvariant
    /\ ReturnsAfterAll
    /\ waited => count # 0
    /\ NoLostWakeup

Safety == CountInvariant /\ ReturnsAfterAll /\ NoLostWakeup

---------------------------------------------------------------------------
(* Liveness, under Spec's weak fairness: the wait returns. *)
WaitReturns == <>(pc[Waiter] = "returned")

=============================================================================
