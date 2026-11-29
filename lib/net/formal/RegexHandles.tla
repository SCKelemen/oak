-------------------------- MODULE RegexHandles --------------------------
EXTENDS FiniteSets
CONSTANTS Readers, Old, New, Empty
ASSUME Cardinality({Old, New, Empty}) = 3
Handles == {Old, New}
VARIABLES created, closed, table, phase, requested, retained, expected, result
vars == <<created, closed, table, phase, requested, retained, expected, result>>

Init == /\ created = {Old} /\ closed = {}
        /\ table = [h \in Handles |-> IF h = Old THEN Old ELSE Empty]
        /\ phase = [r \in Readers |-> "ready"]
        /\ requested = [r \in Readers |-> Empty]
        /\ retained = requested /\ expected = requested /\ result = requested

\* table is the native registry. A compiled expression gets a fresh identity.
Compile == /\ New \notin created /\ created' = created \cup {New}
           /\ table' = [table EXCEPT ![New] = New]
           /\ UNCHANGED <<closed, phase, requested, retained, expected, result>>
Close(h) == /\ h \in created /\ closed' = closed \cup {h}
            /\ table' = [table EXCEPT ![h] = Empty]
            /\ UNCHANGED <<created, phase, requested, retained, expected, result>>

\* A lookup retains a Go reference even if close subsequently deletes the key.
Lookup(r,h) == /\ phase[r] = "ready" /\ h \in created
               /\ phase' = [phase EXCEPT ![r] = "running"]
               /\ requested' = [requested EXCEPT ![r] = h]
               /\ retained' = [retained EXCEPT ![r] = table[h]]
               /\ expected' = [expected EXCEPT ![r] = IF h \in closed THEN Empty ELSE h]
               /\ UNCHANGED <<created, closed, table, result>>
Finish(r) == /\ phase[r] = "running"
             /\ phase' = [phase EXCEPT ![r] = "done"]
             /\ result' = [result EXCEPT ![r] = retained[r]]
             /\ UNCHANGED <<created, closed, table, requested, retained, expected>>

Next == Compile \/ (\E h \in Handles : Close(h)) \/
        (\E r \in Readers, h \in Handles : Lookup(r,h)) \/ (\E r \in Readers : Finish(r))
Spec == Init /\ [][Next]_vars /\ (\A r \in Readers : WF_vars(Finish(r)))
RegistryIdentity == \A h \in Handles : table[h] = IF h \in created \ closed THEN h ELSE Empty
LookupOutcome == \A r \in Readers : phase[r] = "done" => result[r] = expected[r]
ReaderProgress == \A r \in Readers : (phase[r] = "running") ~> (phase[r] = "done")
=============================================================================
