----------------------------- MODULE CSGCounter -----------------------------
(* The causal delta anti-entropy protocol over a G-Counter: the smallest     *)
(* join, used for the liveness runs. The Oak layer itself is for dot stores  *)
(* (CSOrSet); the protocol does not depend on the type.                      *)
EXTENDS TGCounter
CONSTANTS Writers, SeenDurable, Loss, MaxFaults, Echo
VARIABLES X, c, base, D, A, S, E, net, seen, log, Hist, causal, faults
INSTANCE CausalSync
=============================================================================
