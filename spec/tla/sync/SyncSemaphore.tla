---------------------------- MODULE SyncSemaphore ----------------------------
(* The counting semaphore of stdlib/sync.oak over the parking port, with N
   threads that acquire and release forever. Thread 1 takes two permits at
   a time (a "wide" waiter), the others one; there are two permits.

   A hand-written model of the algorithm, not of the compiled code.

     Arrive      a thread calls syncnative.sem_acquire(want)
     TryTake     sem_try_acquire / sem_acquire_step pc 0: the compare-exchange
                 that takes the permits when they are there
     Prepare     pc 0 answers Prepare (SEM_SPINS is 0): read the wake epoch
     CheckTake   pc 1: the permits are there; take them, deregistering
     Register    pc 1: they are not; register as a waiter in the same word
                 (already registered: no change), about to commit
     Sleep       the port's commit with a fresh ticket
     Decline     the port's commit with a stale ticket
     Reprepare   pc 2 answers Prepare again
     Release     sem_release: one compare-exchange returns the permits and
                 reads, from the word it replaces, whether any waiter is
                 registered;
                 if so a wake of every waiter is owed
     Wake        the port's wake(key, all): the epoch advances and every
                 sleeper wakes

   Why every sleeper: an earlier form of the code woke only as many
   sleepers as the permits returned unless a wide waiter was registered at
   the release. TLC refuted it at four threads (the wake-n mutation of
   check_mutations.sh restores it): a wide waiter registers and falls
   asleep between the release and its wake, takes the single wake, and a
   unit waiter stays asleep beside a permit it could take.
     Spurious    a commit returns without a wake

   permits, registered and the wide count are one 64-bit word in the code;
   here `permits` and `reg` change together in the same action wherever the
   code changes them with one compare-exchange or fetch-add. *)
EXTENDS Integers, FiniteSets

CONSTANT
    \* @type: Int;
    N

VARIABLES
    \* @type: Int;
    permits,
    \* @type: Int -> Bool;
    reg,
    \* @type: Int -> Str;
    pc,
    \* @type: Int -> Bool;
    fresh,
    \* @type: Int -> Int;
    owe

vars == <<permits, reg, pc, fresh, owe>>

CInit2 == N = 2
CInit3 == N = 3
CInit4 == N = 4

Threads == 1..N
Permits == 2
Want(t) == IF t = 1 THEN 2 ELSE 1
All == N + 1

PcValues == {"idle", "trying", "prepared", "marked", "asleep", "woken", "holding", "waking"}

Init ==
    /\ permits = Permits
    /\ reg = [t \in Threads |-> FALSE]
    /\ pc = [t \in Threads |-> "idle"]
    /\ fresh = [t \in Threads |-> FALSE]
    /\ owe = [t \in Threads |-> 0]

Arrive(t) ==
    /\ pc[t] = "idle"
    /\ pc' = [pc EXCEPT ![t] = "trying"]
    /\ UNCHANGED <<permits, reg, fresh, owe>>

TryTake(t) ==
    /\ pc[t] = "trying"
    /\ permits >= Want(t)
    /\ permits' = permits - Want(t)
    /\ pc' = [pc EXCEPT ![t] = "holding"]
    /\ UNCHANGED <<reg, fresh, owe>>

Prepare(t) ==
    /\ pc[t] = "trying"
    /\ permits < Want(t)
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<permits, reg, owe>>

CheckTake(t) ==
    /\ pc[t] = "prepared"
    /\ permits >= Want(t)
    /\ permits' = permits - Want(t)
    /\ reg' = [reg EXCEPT ![t] = FALSE]
    /\ pc' = [pc EXCEPT ![t] = "holding"]
    /\ UNCHANGED <<fresh, owe>>

Register(t) ==
    /\ pc[t] = "prepared"
    /\ permits < Want(t)
    /\ reg' = [reg EXCEPT ![t] = TRUE]
    /\ pc' = [pc EXCEPT ![t] = "marked"]
    /\ UNCHANGED <<permits, fresh, owe>>

Sleep(t) ==
    /\ pc[t] = "marked"
    /\ fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "asleep"]
    /\ UNCHANGED <<permits, reg, fresh, owe>>

Decline(t) ==
    /\ pc[t] = "marked"
    /\ ~fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<permits, reg, fresh, owe>>

Reprepare(t) ==
    /\ pc[t] = "woken"
    /\ pc' = [pc EXCEPT ![t] = "prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<permits, reg, owe>>

(* The wake a release owes, read from the word its compare-exchange replaces. *)
Owed(t) ==
    IF \E u \in Threads : reg[u] THEN All ELSE 0

Release(t) ==
    /\ pc[t] = "holding"
    /\ permits' = permits + Want(t)
    /\ owe' = [owe EXCEPT ![t] = Owed(t)]
    /\ pc' = [pc EXCEPT ![t] = IF Owed(t) = 0 THEN "idle" ELSE "waking"]
    /\ UNCHANGED <<reg, fresh>>

Asleep == {u \in Threads : pc[u] = "asleep"}

(* One call of the port's wake: any set of sleepers of the owed size, or
   every sleeper when fewer are asleep. *)
Wake(t) ==
    /\ pc[t] = "waking"
    /\ \E S \in SUBSET Asleep :
        /\ \/ S = Asleep
           \/ Cardinality(S) = owe[t]
        /\ Cardinality(S) <= owe[t]
        /\ pc' = [u \in Threads |-> IF u = t THEN "idle" ELSE IF u \in S THEN "woken" ELSE pc[u]]
    /\ fresh' = [u \in Threads |-> FALSE]
    /\ owe' = [owe EXCEPT ![t] = 0]
    /\ UNCHANGED <<permits, reg>>

Spurious(t) ==
    /\ pc[t] = "asleep"
    /\ pc' = [pc EXCEPT ![t] = "woken"]
    /\ UNCHANGED <<permits, reg, fresh, owe>>

Run(t) ==
    \/ TryTake(t) \/ Prepare(t) \/ CheckTake(t) \/ Register(t) \/ Sleep(t)
    \/ Decline(t) \/ Reprepare(t) \/ Release(t) \/ Wake(t)

Next == \E t \in Threads : Arrive(t) \/ Run(t) \/ Spurious(t)

Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Run(t))

---------------------------------------------------------------------------
(* Safety *)

TypeOK ==
    /\ permits \in 0..Permits
    /\ reg \in [Threads -> BOOLEAN]
    /\ pc \in [Threads -> PcValues]
    /\ fresh \in [Threads -> BOOLEAN]
    /\ owe \in [Threads -> 0..All]

HeldBy(t) == IF pc[t] = "holding" THEN Want(t) ELSE 0

(* The permits out, summed over at most four threads (Apalache has no
   recursive sum; the module is checked for N up to 4). *)
Held ==
    HeldBy(1) + (IF N >= 2 THEN HeldBy(2) ELSE 0) + (IF N >= 3 THEN HeldBy(3) ELSE 0)
        + (IF N >= 4 THEN HeldBy(4) ELSE 0)

(* Permits held plus permits available is the initial count, and the
   available count is never negative. *)
Conservation == Held + permits = Permits /\ permits >= 0

(* A waiter sleeps or is about to only while registered: the releaser that
   reads the word sees it. *)
SleepersRegistered ==
    \A t \in Threads : pc[t] \in {"marked", "asleep"} => reg[t]

(* A waiter is woken when a permit it could take is released: no thread
   sleeps beside permits it could take unless a wake is owed or a waiter
   that is awake is about to look at the word again. *)
NoLostWakeup ==
    \A t \in Threads :
        (pc[t] = "asleep" /\ permits >= Want(t)) =>
            \E u \in Threads :
                \/ pc[u] \in {"waking", "woken", "prepared"}
                \/ pc[u] = "marked" /\ ~fresh[u]

(* Inductive for the counting properties. *)
IndInv == TypeOK /\ Conservation /\ SleepersRegistered

Safety == Conservation /\ SleepersRegistered

---------------------------------------------------------------------------
(* Liveness, under Spec's weak fairness *)

Wants(t) == pc[t] \in {"trying", "prepared", "marked", "asleep", "woken"}

(* Deadlock freedom: whenever some thread wants permits, some thread
   eventually holds some. *)
DeadlockFree ==
    (\E t \in Threads : Wants(t)) ~> (\E t \in Threads : pc[t] = "holding")

(* Starvation freedom does not hold: the semaphore is not fair, and a wide
   waiter in particular can be passed by unit acquirers forever. *)
StarvationFree ==
    \A t \in Threads : Wants(t) ~> (pc[t] = "holding")

=============================================================================
