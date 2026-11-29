--------------------------- MODULE UDPDeadlines ---------------------------
EXTENDS Naturals
CONSTANTS Readers, Writers, Idle
Callers == Readers \cup Writers
ASSUME Readers \cap Writers = {} /\ Idle \notin Callers
Directions == {"read", "write"}
Dir(i) == IF i \in Readers THEN "read" ELSE "write"

\* One request per caller. A deadline is represented by its caller's identity.
\* An expiry event may occur at any time, including while waiting for a gate.
VARIABLES phase, owner, deadline
vars == <<phase, owner, deadline>>
Init == /\ phase = [i \in Callers |-> "waiting"]
        /\ owner = [d \in Directions |-> Idle]
        /\ deadline = owner

Acquire(i) == /\ phase[i] = "waiting" /\ owner[Dir(i)] = Idle
              /\ phase' = [phase EXCEPT ![i] = "acquired"]
              /\ owner' = [owner EXCEPT ![Dir(i)] = i] /\ UNCHANGED deadline

Arm(i) == /\ phase[i] = "acquired"
          /\ deadline' = [deadline EXCEPT ![Dir(i)] = i]
          /\ phase' = [phase EXCEPT ![i] = "running"] /\ UNCHANGED owner

\* The stored OS deadline persists after releasing a gate. The next owner
\* installs its own absolute deadline before starting I/O.
Finish(i) == /\ phase[i] \in {"acquired", "running"}
             /\ phase' = [phase EXCEPT ![i] = "done"]
             /\ owner' = [owner EXCEPT ![Dir(i)] = Idle] /\ UNCHANGED deadline
ExpireWaiting(i) == /\ phase[i] = "waiting"
                    /\ phase' = [phase EXCEPT ![i] = "expired"]
                    /\ UNCHANGED <<owner, deadline>>

Next == \E i \in Callers : Acquire(i) \/ Arm(i) \/ Finish(i) \/ ExpireWaiting(i)
Spec == Init /\ [][Next]_vars
Exclusive == \A i \in Callers : phase[i] \in {"acquired","running"} => owner[Dir(i)] = i
DeadlineIsolation == \A i \in Callers : phase[i] = "running" => deadline[Dir(i)] = i
=============================================================================
