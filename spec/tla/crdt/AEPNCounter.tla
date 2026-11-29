---------------------------- MODULE AEPNCounter ----------------------------
(* PN-Counter (Shapiro et al. 2011, specification 7): a pair of G-Counters   *)
(* joined componentwise; Oak `pncounter_merge`, Lean `pnLattice`.            *)
EXTENDS Naturals, FiniteSets
CONSTANTS Replicas, MaxOps
VARIABLES state, net, seen, log

Zero == [r \in Replicas |-> 0]
Max(a, b) == [r \in Replicas |-> IF a[r] < b[r] THEN b[r] ELSE a[r]]
Bottom == [p |-> Zero, n |-> Zero]
Join(a, b) == [p |-> Max(a.p, b.p), n |-> Max(a.n, b.n)]
Bump(r, f) == [x \in Replicas |-> IF x = r THEN f[r] + 1 ELSE 0]
Deltas(r, s, id) ==
  {[delta |-> [p |-> Bump(r, s.p), n |-> Zero], meta |-> "inc"],
   [delta |-> [p |-> Zero, n |-> Bump(r, s.n)], meta |-> "dec"]}

RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
             ELSE LET x == CHOOSE x \in S : TRUE IN f[x] + Sum(f, S \ {x})

\* The value P - N is increments minus decrements delivered.
Agrees(s, events) ==
  Sum(s.p, Replicas) + Cardinality({e \in events : e.meta = "dec"}) =
    Sum(s.n, Replicas) + Cardinality({e \in events : e.meta = "inc"})

INSTANCE AntiEntropy
=============================================================================
