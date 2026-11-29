------------------------------ MODULE SyncMutex ------------------------------
(* The mutex of stdlib/sync.oak (Drepper's three-state lock) over the parking
   port's event count, with N threads that lock and unlock forever.

   A hand-written model of the algorithm, not of the compiled code. Each
   action is one step of mutex_lock_step, mutex_unlock, or the port:

     Arrive        a thread calls syncnative.mutex_lock
     Fast          mutex_try_lock / mutex_lock_step pc 0: compare-exchange 0 -> 1
     Prepare       pc 1 answers Prepare; the driver reads the key's wake epoch
     Take, Mark    pc 2: exchange 2 into the word; prior 0 takes the lock,
                   prior nonzero leaves the thread marked, about to commit
     Sleep         the port's commit with a ticket no wake has passed
     Decline       the port's commit with a stale ticket: returns at once
     Reprepare     pc 3 answers Prepare again
     UnlockQuiet   mutex_unlock: exchange 0, prior 1
     UnlockWake    mutex_unlock: exchange 0, prior 2; a wake is owed
     WakeOne/None  the port's wake(key, 1): the epoch advances, one sleeper
                   (if any) wakes
     Spurious      a commit returns without a wake of its key

   The port is an event count, not a futex: Oak's FFI cannot pass the state
   word's address to futex(2), so "wait if the word still equals 2" is
   replaced by "wait unless a wake came after my prepare". fresh[t] is that
   comparison: the ticket t holds is fresh until the next wake. This is the
   exact content of comparing a ticket with the epoch, without the unbounded
   counter. The kernel's compare-and-block atomicity corresponds to Sleep
   and Decline each being one action that reads fresh[t]. *)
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

(* Constant initializers for Apalache (--cinit). *)
CInit2 == N = 2
CInit3 == N = 3
CInit4 == N = 4

Threads == 1..N

PcValues == {"idle", "trying", "prepared", "marked", "asleep", "woken", "critical", "waking"}

Init ==
    /\ word = 0
    /\ pc = [t \in Threads |-> "idle"]
    /\ fresh = [t \in Threads |-> FALSE]

Arrive(t) ==
    /\ pc[t] = "idle"
    /\ pc' = [pc EXCEPT ![t] = "trying"]
    /\ UNCHANGED <<word, fresh>>

Fast(t) ==
    /\ pc[t] = "trying"
    /\ word = 0
    /\ word' = 1
    /\ pc' = [pc EXCEPT ![t] = "critical"]
    /\ UNCHANGED fresh

Prepare(t) ==
    /\ pc[t] = "trying"
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED word

Take(t) ==
    /\ pc[t] = "prepared"
    /\ word = 0
    /\ word' = 2
    /\ pc' = [pc EXCEPT ![t] = "critical"]
    /\ UNCHANGED fresh

Mark(t) ==
    /\ pc[t] = "prepared"
    /\ word # 0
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

UnlockQuiet(t) ==
    /\ pc[t] = "critical"
    /\ word = 1
    /\ word' = 0
    /\ pc' = [pc EXCEPT ![t] = "idle"]
    /\ UNCHANGED fresh

UnlockWake(t) ==
    /\ pc[t] = "critical"
    /\ word = 2
    /\ word' = 0
    /\ pc' = [pc EXCEPT ![t] = "waking"]
    /\ UNCHANGED fresh

WakeOne(t, u) ==
    /\ pc[t] = "waking"
    /\ pc[u] = "asleep"
    /\ pc' = [pc EXCEPT ![t] = "idle", ![u] = "woken"]
    /\ fresh' = [x \in Threads |-> FALSE]
    /\ UNCHANGED word

WakeNone(t) ==
    /\ pc[t] = "waking"
    /\ \A u \in Threads : pc[u] # "asleep"
    /\ pc' = [pc EXCEPT ![t] = "idle"]
    /\ fresh' = [x \in Threads |-> FALSE]
    /\ UNCHANGED word

Spurious(t) ==
    /\ pc[t] = "asleep"
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<word, fresh>>

(* The steps a thread takes once it has called lock or holds the lock:
   everything but the decision to call lock and a spurious return. *)
Run(t) ==
    \/ Fast(t) \/ Prepare(t) \/ Take(t) \/ Mark(t) \/ Sleep(t) \/ Decline(t)
    \/ Reprepare(t) \/ UnlockQuiet(t) \/ UnlockWake(t) \/ WakeNone(t)
    \/ \E u \in Threads : WakeOne(t, u)

Next == \E t \in Threads : Arrive(t) \/ Run(t) \/ Spurious(t)

(* Weak fairness of each thread's own steps: a thread that can keep moving
   does. Holders therefore release. Nothing obliges an idle thread to call
   lock, and nothing obliges a spurious return. *)
Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Run(t))

---------------------------------------------------------------------------
(* Safety *)

TypeOK ==
    /\ word \in 0..2
    /\ pc \in [Threads -> PcValues]
    /\ fresh \in [Threads -> BOOLEAN]

MutualExclusion ==
    \A t, u \in Threads : pc[t] = "critical" /\ pc[u] = "critical" => t = u

(* A thread that is awake and whose next steps mark the word contended
   again or deliver a wake. *)
Rescuer(u) ==
    \/ pc[u] \in {"waking", "woken", "prepared"}
    \/ pc[u] = "marked" /\ ~fresh[u]

(* No lost wakeup: while a thread sleeps, the word says contended (so the
   holder's unlock owes a wake), or a rescuer exists. *)
NoLostWakeup ==
    (\E t \in Threads : pc[t] = "asleep") =>
        (word = 2 \/ \E u \in Threads : Rescuer(u))

(* The inductive invariant (Oak.Sync.Mutex.Inv, per thread): the word is
   nonzero exactly while a thread holds the lock, and every thread that
   sleeps or is about to is covered. *)
IndInv ==
    /\ TypeOK
    /\ MutualExclusion
    /\ (word # 0) <=> (\E t \in Threads : pc[t] = "critical")
    /\ (\E t \in Threads : pc[t] = "asleep" \/ (pc[t] = "marked" /\ fresh[t])) =>
           (word = 2 \/ \E u \in Threads : Rescuer(u))

Safety == MutualExclusion /\ NoLostWakeup

---------------------------------------------------------------------------
(* Liveness, under Spec's weak fairness *)

Wants(t) == pc[t] \in {"trying", "prepared", "marked", "asleep", "woken"}

(* Deadlock freedom: whenever some thread wants the lock, some thread
   eventually holds it. Holds. *)
DeadlockFree ==
    (\E t \in Threads : Wants(t)) ~> (\E t \in Threads : pc[t] = "critical")

(* Starvation freedom: every thread that wants the lock eventually holds
   it. DOES NOT HOLD for N >= 2: the lock is not fair. A thread that
   releases may take the lock again by the fast path before the waiter it
   woke has run, forever. SyncMutexStarvation.cfg has TLC print the lasso. *)
StarvationFree ==
    \A t \in Threads : Wants(t) ~> (pc[t] = "critical")

=============================================================================
