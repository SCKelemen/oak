----------------------------- MODULE SyncRwMutex -----------------------------
(* The reader-writer mutex of stdlib/sync.oak over the parking port. Threads
   1..W are writers, the rest readers; each locks and unlocks forever.

   A hand-written model of the algorithm, not of the compiled code. The
   state word is `writer` (bit 0), `ww` (a writer waits), `rw` (a reader
   waits) and `count` (the reader count, phantoms included). Readers park
   on the key, writers on key + 1: a wake of one lane leaves the other
   lane's tickets fresh.

   Reader (rw_read_lock_step, rw_read_unlock):
     REnter       pc 0, rw_read_enter: fetch-add; entered if no writer held
                  or waited, otherwise a phantom
     RUndo        pc 1: the phantom undoes its count; owes a writer wake
                  when it was the last reader counted and a writer waits
     RJoin        pc 2 / pc 3: compare-exchange join when no writer holds
                  or waits
     RPrepare     pc 2 answers Prepare (RW_SPINS is 0)
     RMark        pc 3: set the reader-waiting flag (or find it set)
     RSleep, RDecline, RReprepare   the port and pc 4
     RUnlock      rw_read_unlock: fetch-add down; owes a writer wake when
                  it was the last reader counted and a writer waits
   Writer (rw_write_lock_step, rw_write_unlock):
     WTake        pc 0 / pc 1: take the lock when no writer holds and no
                  reader is counted, keeping the flags
     WPrepare     pc 1 answers Prepare
     WTakeMarked  pc 2: take the lock, setting the writer-waiting flag
     WMark        pc 2: set the writer-waiting flag (or find it set)
     WSleep, WDecline, WReprepare   the port and pc 3
     WUnlock      rw_write_unlock: clear the bit and both flags; owes one
                  writer wake if ww was set and a wake of every reader if
                  rw was
   Port:
     WakeWriter   wake(key + 1, 1)
     WakeReaders  wake(key, all)
     Spurious     a commit returns without a wake *)
EXTENDS Integers, FiniteSets

CONSTANTS
    \* @type: Int;
    N,
    \* @type: Int;
    W

VARIABLES
    \* @type: Int;
    writer,
    \* @type: Bool;
    ww,
    \* @type: Bool;
    rw,
    \* @type: Int;
    count,
    \* @type: Int -> Str;
    pc,
    \* @type: Int -> Bool;
    fresh,
    \* @type: Int -> Bool;
    owesReaders

vars == <<writer, ww, rw, count, pc, fresh, owesReaders>>

CInit21 == N = 2 /\ W = 1
CInit31 == N = 3 /\ W = 1
CInit32 == N = 3 /\ W = 2
CInit42 == N = 4 /\ W = 2

Threads == 1..N
IsWriter(t) == t <= W

ReaderPcs == {"idle", "r_enter", "r_phantom", "r_pwake", "r_spin", "r_prepared", "r_marked",
              "r_asleep", "r_woken", "reading", "r_uwake"}
WriterPcs == {"idle", "w_try", "w_prepared", "w_marked", "w_asleep", "w_woken", "writing",
              "w_uwake", "w_urwake"}

Init ==
    /\ writer = 0
    /\ ww = FALSE
    /\ rw = FALSE
    /\ count = 0
    /\ pc = [t \in Threads |-> "idle"]
    /\ fresh = [t \in Threads |-> FALSE]
    /\ owesReaders = [t \in Threads |-> FALSE]

Arrive(t) ==
    /\ pc[t] = "idle"
    /\ pc' = [pc EXCEPT ![t] = IF IsWriter(t) THEN "w_try" ELSE "r_enter"]
    /\ UNCHANGED <<writer, ww, rw, count, fresh, owesReaders>>

Blocked == writer = 1 \/ ww

REnter(t) ==
    /\ pc[t] = "r_enter"
    /\ count' = count + 1
    /\ pc' = [pc EXCEPT ![t] = IF Blocked THEN "r_phantom" ELSE "reading"]
    /\ UNCHANGED <<writer, ww, rw, fresh, owesReaders>>

RUndo(t) ==
    /\ pc[t] = "r_phantom"
    /\ count' = count - 1
    /\ pc' = [pc EXCEPT ![t] = IF count = 1 /\ ww THEN "r_pwake" ELSE "r_spin"]
    /\ UNCHANGED <<writer, ww, rw, fresh, owesReaders>>

RJoin(t) ==
    /\ pc[t] \in {"r_spin", "r_prepared"}
    /\ ~Blocked
    /\ count' = count + 1
    /\ pc' = [pc EXCEPT ![t] = "reading"]
    /\ UNCHANGED <<writer, ww, rw, fresh, owesReaders>>

RPrepare(t) ==
    /\ pc[t] = "r_spin"
    /\ Blocked
    /\ pc' = [pc EXCEPT ![t] = "r_prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

RMark(t) ==
    /\ pc[t] = "r_prepared"
    /\ Blocked
    /\ rw' = TRUE
    /\ pc' = [pc EXCEPT ![t] = "r_marked"]
    /\ UNCHANGED <<writer, ww, count, fresh, owesReaders>>

RSleep(t) ==
    /\ pc[t] = "r_marked"
    /\ fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "r_asleep"]
    /\ UNCHANGED <<writer, ww, rw, count, fresh, owesReaders>>

RDecline(t) ==
    /\ pc[t] = "r_marked"
    /\ ~fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "r_woken"]
    /\ UNCHANGED <<writer, ww, rw, count, fresh, owesReaders>>

RReprepare(t) ==
    /\ pc[t] = "r_woken"
    /\ pc' = [pc EXCEPT ![t] = "r_prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

RUnlock(t) ==
    /\ pc[t] = "reading"
    /\ count' = count - 1
    /\ pc' = [pc EXCEPT ![t] = IF count = 1 /\ ww THEN "r_uwake" ELSE "idle"]
    /\ UNCHANGED <<writer, ww, rw, fresh, owesReaders>>

Free == writer = 0 /\ count = 0

WTake(t) ==
    /\ pc[t] = "w_try"
    /\ Free
    /\ writer' = 1
    /\ pc' = [pc EXCEPT ![t] = "writing"]
    /\ UNCHANGED <<ww, rw, count, fresh, owesReaders>>

WPrepare(t) ==
    /\ pc[t] = "w_try"
    /\ ~Free
    /\ pc' = [pc EXCEPT ![t] = "w_prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

WTakeMarked(t) ==
    /\ pc[t] = "w_prepared"
    /\ Free
    /\ writer' = 1
    /\ ww' = TRUE
    /\ pc' = [pc EXCEPT ![t] = "writing"]
    /\ UNCHANGED <<rw, count, fresh, owesReaders>>

WMark(t) ==
    /\ pc[t] = "w_prepared"
    /\ ~Free
    /\ ww' = TRUE
    /\ pc' = [pc EXCEPT ![t] = "w_marked"]
    /\ UNCHANGED <<writer, rw, count, fresh, owesReaders>>

WSleep(t) ==
    /\ pc[t] = "w_marked"
    /\ fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "w_asleep"]
    /\ UNCHANGED <<writer, ww, rw, count, fresh, owesReaders>>

WDecline(t) ==
    /\ pc[t] = "w_marked"
    /\ ~fresh[t]
    /\ pc' = [pc EXCEPT ![t] = "w_woken"]
    /\ UNCHANGED <<writer, ww, rw, count, fresh, owesReaders>>

WReprepare(t) ==
    /\ pc[t] = "w_woken"
    /\ pc' = [pc EXCEPT ![t] = "w_prepared"]
    /\ fresh' = [fresh EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

WUnlock(t) ==
    /\ pc[t] = "writing"
    /\ writer' = 0
    /\ ww' = FALSE
    /\ rw' = FALSE
    /\ owesReaders' = [owesReaders EXCEPT ![t] = rw]
    /\ pc' = [pc EXCEPT ![t] = IF ww THEN "w_uwake" ELSE IF rw THEN "w_urwake" ELSE "idle"]
    /\ UNCHANGED <<count, fresh>>

(* Where a thread goes once it has delivered the writer wake it owed. *)
AfterWriterWake(t) ==
    IF pc[t] = "r_pwake" THEN "r_spin"
    ELSE IF pc[t] = "w_uwake" /\ owesReaders[t] THEN "w_urwake"
    ELSE "idle"

WriterLane(u) == pc[u] \in {"w_prepared", "w_marked"}
ReaderLane(u) == pc[u] \in {"r_prepared", "r_marked"}

WakeWriterOne(t, u) ==
    /\ pc[t] \in {"r_pwake", "r_uwake", "w_uwake"}
    /\ pc[u] = "w_asleep"
    /\ pc' = [pc EXCEPT ![t] = AfterWriterWake(t), ![u] = "w_woken"]
    /\ fresh' = [x \in Threads |-> IF WriterLane(x) THEN FALSE ELSE fresh[x]]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

WakeWriterNone(t) ==
    /\ pc[t] \in {"r_pwake", "r_uwake", "w_uwake"}
    /\ \A u \in Threads : pc[u] # "w_asleep"
    /\ pc' = [pc EXCEPT ![t] = AfterWriterWake(t)]
    /\ fresh' = [x \in Threads |-> IF WriterLane(x) THEN FALSE ELSE fresh[x]]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

WakeReaders(t) ==
    /\ pc[t] = "w_urwake"
    /\ pc' = [u \in Threads |->
                IF u = t THEN "idle" ELSE IF pc[u] = "r_asleep" THEN "r_woken" ELSE pc[u]]
    /\ fresh' = [x \in Threads |-> IF ReaderLane(x) THEN FALSE ELSE fresh[x]]
    /\ UNCHANGED <<writer, ww, rw, count, owesReaders>>

Spurious(t) ==
    /\ pc[t] \in {"r_asleep", "w_asleep"}
    /\ pc' = [pc EXCEPT ![t] = IF pc[t] = "r_asleep" THEN "r_woken" ELSE "w_woken"]
    /\ UNCHANGED <<writer, ww, rw, count, fresh, owesReaders>>

Run(t) ==
    \/ REnter(t) \/ RUndo(t) \/ RJoin(t) \/ RPrepare(t) \/ RMark(t) \/ RSleep(t)
    \/ RDecline(t) \/ RReprepare(t) \/ RUnlock(t)
    \/ WTake(t) \/ WPrepare(t) \/ WTakeMarked(t) \/ WMark(t) \/ WSleep(t)
    \/ WDecline(t) \/ WReprepare(t) \/ WUnlock(t)
    \/ WakeWriterNone(t) \/ WakeReaders(t)
    \/ \E u \in Threads : WakeWriterOne(t, u)

Next == \E t \in Threads : Arrive(t) \/ Run(t) \/ Spurious(t)

Spec == Init /\ [][Next]_vars /\ \A t \in Threads : WF_vars(Run(t))

---------------------------------------------------------------------------
(* Safety *)

TypeOK ==
    /\ writer \in 0..1
    /\ ww \in BOOLEAN
    /\ rw \in BOOLEAN
    /\ count \in 0..N
    /\ pc \in [Threads -> ReaderPcs \union WriterPcs]
    /\ \A t \in Threads : pc[t] \in (IF IsWriter(t) THEN WriterPcs ELSE ReaderPcs)
    /\ fresh \in [Threads -> BOOLEAN]
    /\ owesReaders \in [Threads -> BOOLEAN]

Reading == {t \in Threads : pc[t] = "reading"}
Writing == {t \in Threads : pc[t] = "writing"}
Phantoms == {t \in Threads : pc[t] = "r_phantom"}

(* A writer excludes everyone. *)
WriterExcludesAll ==
    /\ Cardinality(Writing) <= 1
    /\ Writing # {} => Reading = {}

(* Readers exclude writers. *)
ReadersExcludeWriters == Reading # {} => Writing = {}

(* The count is the readers inside plus the phantoms. *)
CountAccounts == count = Cardinality(Reading) + Cardinality(Phantoms)

IndInv ==
    /\ TypeOK
    /\ CountAccounts
    /\ (writer = 1) <=> (Writing # {})
    /\ WriterExcludesAll

Safety == WriterExcludesAll /\ ReadersExcludeWriters /\ CountAccounts

(* No lost wakeup, writers: a writer sleeps only while the flag that makes
   an unlock wake it is set and someone is counted or holding who will
   unlock, or a wake of the writer lane is owed, or a writer that is awake
   is about to set the flag again. *)
NoLostWriterWakeup ==
    (\E t \in Threads : pc[t] = "w_asleep") =>
        \/ ww /\ (writer = 1 \/ count > 0)
        \/ \E u \in Threads :
              \/ pc[u] \in {"r_pwake", "r_uwake", "w_uwake", "w_woken", "w_prepared"}
              \/ pc[u] = "w_marked" /\ ~fresh[u]

(* No lost wakeup, readers: a reader sleeps only while the flag that makes
   a writer's unlock wake it is set, or that wake is owed, or a reader
   that is awake is about to set the flag again. *)
NoLostReaderWakeup ==
    (\E t \in Threads : pc[t] = "r_asleep") =>
        \/ rw /\ (writer = 1 \/ \E u \in Threads : pc[u] \in {"w_prepared", "w_marked", "w_asleep", "w_woken"})
        \/ \E u \in Threads :
              \/ pc[u] \in {"w_urwake", "r_woken", "r_prepared"}
              \/ pc[u] = "w_uwake" /\ owesReaders[u]
              \/ pc[u] = "r_marked" /\ ~fresh[u]

(* The policy, as a property of every step: no reader enters while a
   writer holds or waits. *)
WriterPreference ==
    [][\A t \in Threads : (pc[t] # "reading" /\ pc'[t] = "reading") => ~ww /\ writer = 0]_vars

---------------------------------------------------------------------------
(* Liveness, under Spec's weak fairness *)

Wants(t) == pc[t] \notin {"idle", "reading", "writing", "r_uwake", "w_uwake", "w_urwake"}

(* Deadlock freedom: whenever some thread wants the lock, some thread
   eventually holds it. *)
DeadlockFree ==
    (\E t \in Threads : Wants(t)) ~> (Reading # {} \/ Writing # {})

(* With one writer, readers cannot starve it: once it waits, arriving
   readers queue behind it. Holds for W = 1. *)
WriterNotStarved ==
    \A t \in Threads : (IsWriter(t) /\ Wants(t)) ~> (pc[t] = "writing")

(* What the preference costs: a reader can wait forever while writers keep
   arriving. DOES NOT HOLD; SyncRwMutex.readers.cfg prints the lasso. *)
ReaderNotStarved ==
    \A t \in Threads : (~IsWriter(t) /\ Wants(t)) ~> (pc[t] = "reading")

=============================================================================
