---------------------------- MODULE Dispatch ----------------------------
EXTENDS Naturals, FiniteSets

\* One request. Each caller issues one operation. An unbuffered send of
\* r.ops pairs with dispatch, and the same caller then waits only on r.ack.
CONSTANTS Callers, Terminal, Idle
ASSUME /\ Terminal \subseteq Callers /\ Idle \notin Callers
VARIABLES phase, caller, owner, cancelled, stopped
vars == <<phase, caller, owner, cancelled, stopped>>

Init == /\ phase = "queued" /\ owner = Idle
        /\ caller = [i \in Callers |-> "ready"]
        /\ cancelled = FALSE /\ stopped = FALSE

Accept == /\ phase = "queued" /\ phase' = "open"
          /\ UNCHANGED <<caller, owner, cancelled, stopped>>
Cancel == /\ ~cancelled /\ cancelled' = TRUE
          /\ UNCHANGED <<phase, caller, owner, stopped>>
Stop == /\ ~stopped /\ stopped' = TRUE
        /\ UNCHANGED <<phase, caller, owner, cancelled>>
ObserveStop == /\ phase \in {"queued", "open"} /\ (cancelled \/ stopped)
               /\ phase' = "closed" /\ UNCHANGED <<caller, owner, cancelled, stopped>>
Submit(i) == /\ phase = "open" /\ caller[i] = "ready"
             /\ phase' = "running" /\ owner' = i
             /\ caller' = [caller EXCEPT ![i] = "waiting"]
             /\ UNCHANGED <<cancelled, stopped>>
Execute == /\ phase = "running" /\ phase' = "ack"
           /\ UNCHANGED <<caller, owner, cancelled, stopped>>
Ack(i) == /\ phase = "ack" /\ caller[i] = "waiting"
          /\ caller' = [caller EXCEPT ![i] = "returned"]
          /\ phase' = IF owner \in Terminal THEN "closing" ELSE "open"
          /\ owner' = Idle /\ UNCHANGED <<cancelled, stopped>>
Close == /\ phase = "closing" /\ phase' = "closed"
         /\ UNCHANGED <<caller, owner, cancelled, stopped>>
Refuse(i) == /\ caller[i] = "ready" /\ (phase = "closed" \/ cancelled)
             /\ caller' = [caller EXCEPT ![i] = "refused"]
             /\ UNCHANGED <<phase, owner, cancelled, stopped>>

Handoff == \E i \in Callers : Submit(i)
ReceiveAck == \E i \in Callers : Ack(i)
Refusals == \E i \in Callers : Refuse(i)
Next == Accept \/ Cancel \/ Stop \/ ObserveStop \/ Handoff \/ Execute \/ ReceiveAck \/ Close \/ Refusals
\* Stuttering is permitted, including quiescence after the last operation.
\* Progress assumes accepted operations finish and enabled goroutines run.
Spec == Init /\ [][Next]_vars
        /\ WF_vars(Execute) /\ WF_vars(ReceiveAck) /\ WF_vars(Close)
        /\ WF_vars(ObserveStop) /\ WF_vars(Refusals)

TypeOK == /\ phase \in {"queued","open","running","ack","closing","closed"}
          /\ caller \in [Callers -> {"ready","waiting","returned","refused"}]
          /\ owner \in Callers \cup {Idle} /\ cancelled \in BOOLEAN /\ stopped \in BOOLEAN
Waiting == {i \in Callers : caller[i] = "waiting"}
BorrowLifetime == IF phase \in {"running","ack"} THEN owner \in Callers /\ Waiting = {owner}
                  ELSE owner = Idle /\ Waiting = {}
TerminalsReturned == {i \in Terminal : caller[i] = "returned"}
TerminalOnce == /\ Cardinality(TerminalsReturned) <= 1
                /\ (TerminalsReturned # {} => phase \in {"closing","closed"})
AckProgress == \A i \in Callers : (caller[i] = "waiting") ~> (caller[i] = "returned")
ShutdownProgress == (cancelled \/ stopped) ~> (phase = "closed" /\ \A i \in Callers : caller[i] \in {"returned","refused"})
=============================================================================
