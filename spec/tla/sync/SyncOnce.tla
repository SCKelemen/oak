------------------------------- MODULE SyncOnce -------------------------------
(* The once cell of stdlib/sync.oak over the parking port: N threads each
   call syncnative.once_enter once (and once_leave if they won).

   A hand-written model of the algorithm, not of the compiled code. The
   word is 0 new, 1 running, 2 running with a waiter marked, 3 done.

     Call        a thread calls once_enter
     Begin       once_try_begin answers Run: compare-exchange 0 -> 1; the
                 thread runs the initializer (runs counts the entries)
     Ready       once_is_done / once_try_begin answers Ready: the word is 3
     Busy        once_try_begin answers Busy; once_wait_step pc 0 answers
                 Prepare
     WaitDone    once_wait_step pc 1 reads 3
     Mark        once_wait_step pc 1: compare-exchange 1 -> 2 (or reads 2)
     Sleep, Decline, Reprepare   the port and pc 2
     Complete    once_complete: exchange 3; owes a wake of every waiter
                 when the prior word was 2
     Wake        the port's wake(key, all)
     Spurious    a commit returns without a wake *)
EXTENDS Integers, FiniteSets

CONSTANT
    \* @type: Int;
    N

VARIABLES
    \* @type: Int;
    word,
    \* @type: Int;
    runs,
    \* @type: Int -> Str;
    pc,
    \* @type: Int -> Bool;
    fresh

vars == <<word, runs, pc, fresh>>

CInit2 == N = 2
CInit3 == N = 3
CInit4 == N = 4

Threads == 1..N

PcValues == {"idle", "calling", "running", "waking", "prepared", "marked", "asleep", "woken",
             "returned"}

Init ==
    /\ word = 0
    /\ runs = 0
    /\ pc = [t \in Threads |-> "idle"]
    /\ fresh = [t \in Threads |-> FALSE]

Call(t) ==
    /\ pc[t] = "idle"
    /\ pc' = [pc EXCEPT ![t] = "calling"]
    /\ UNCHANGED <<word, runs, fresh>>

Begin(t) ==
    /\ pc[t] = "calling"
    /\ word = 0
    /\ word' = 1
    /\ runs' = runs + 1
    /\ pc' = [pc EXCEPT ![t] = "running"]
    /\ UNCHANGED fresh

Ready(t) ==
    /\ pc[t] = "calling"
    /\ word = 3
    /\ pc' = [pc EXCEPT ![t] = "returned"]
    /\ UNCHANGED <<word, runs, fresh>>

Busy(t) ==
    /\ pc[t] = "calling"
    /\ word \in {1, 2}
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<word, runs>>

WaitDone(t) ==
    /\ pc[t] = "prepared"
    /\ word = 3
    /\ pc' = [pc EXCEPT ![t] = "returned"]
    /\ UNCHANGED <<word, runs, fresh>>

Mark(t) ==
    /\ pc[t] = "prepared"
    /\ word \in {1, 2}
    /\ word' = 2
    /\ pc' = [pc EXCEPT ![t] = "marked"]
    /\ UNCHANGED <<runs, fresh>>

Sleep(t) ==
    /\ pc[t] = "marked"
    /\ fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "asleep"]
    /\ UNCHANGED <<word, runs, fresh>>

Decline(t) ==
    /\ pc[t] = "marked"
    /\ ~fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<word, runs, fresh>>

Reprepare(t) ==
    /\ pc[t] = "woken"
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<word, runs>>

Complete(t) ==
    /\ pc[t] = "running"
    /\ word' = 3
    /\ pc' = [pc EXCEPT ![t] = IF word = 2 THEN "waking" ELSE "returned"]
    /\ UNCHANGED <<runs, fresh>>

Wake(t) ==
    /\ pc[t] = "waking"
    /\ pc' = [u \in Threads |->
                IF u = t THEN "returned" ELSE IF pc[u] = "asleep" THEN "woken" ELSE pc[u]]
    /\ fresh' = [u \in Threads |-> FALSE]
    /\ UNCHANGED <<word, runs>>

Spurious(t) ==
    /\ pc[t] = "asleep"
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<word, runs, fresh>>

Run(t) ==
    \/ Begin(t) \/ Ready(t) \/ Busy(t) \/ WaitDone(t) \/ Mark(t) \/ Sleep(t)
    \/ Decline(t) \/ Reprepare(t) \/ Complete(t) \/ Wake(t)

Next == \E t \in Threads : Call(t) \/ Run(t) \/ Spurious(t)

Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Run(t))

---------------------------------------------------------------------------
(* Safety *)

TypeOK ==
    /\ word \in 0..3
    /\ runs \in 0..1
    /\ pc \in [Threads -> PcValues]
    /\ fresh \in [Threads -> BOOLEAN]

(* The initializer is entered at most once. *)
AtMostOnce == runs <= 1

(* Every caller that has returned (or has only its wake left to deliver)
   did so after the initializer completed. *)
ReturnsAfterDone ==
    \A t \in Threads : pc[t] \in {"returned", "waking"} => word = 3 /\ runs = 1

(* No lost wakeup: a waiter sleeps only while the word carries the mark
   that makes once_complete wake, or that wake is owed. *)
NoLostWakeup ==
    (\E t \in Threads : pc[t] = "asleep" \/ (pc[t] = "marked" /\ fresh[t])) =>
        (word = 2 \/ \E u \in Threads : pc[u] = "waking")

IndInv ==
    /\ TypeOK
    /\ (word = 0) <=> (runs = 0)
    /\ (word \in {1, 2}) <=> (\E t \in Threads : pc[t] = "running")
    /\ \A t, u \in Threads : pc[t] = "running" /\ pc[u] = "running" => t = u
    /\ ReturnsAfterDone
    /\ NoLostWakeup

Safety == AtMostOnce /\ ReturnsAfterDone /\ NoLostWakeup

---------------------------------------------------------------------------
(* Liveness, under Spec's weak fairness: every call returns. Done is
   stable, so this is starvation freedom, not only deadlock freedom. *)
EveryCallReturns ==
    \A t \in Threads : (pc[t] # "idle") ~> (pc[t] = "returned")

=============================================================================
