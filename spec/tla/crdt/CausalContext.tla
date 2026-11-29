--------------------------- MODULE CausalContext ---------------------------
(* The compact causal context of stdlib/crdt_dots.oak: a version vector for  *)
(* the contiguous prefix per actor plus a cloud of further dots (Almeida et  *)
(* al. 2018, section 7.2). Observe is Oak `ctx_add` without its compaction;  *)
(* Compact is one step of `ctx_compact` / the absorbing loop of `ctx_add`.   *)
(* The Lean counterpart is `Context` and `Context.compact_ext`               *)
(* (CrdtSetLaws.lean). Compacting never changes which dots are covered.      *)
EXTENDS Integers, FiniteSets

CONSTANTS
  \* @type: Set(Int);
  Actors,
  \* @type: Int;
  MaxSeq

VARIABLES
  \* @type: Int -> Int;
  vv,
  \* @type: Set(<<Int, Int>>);
  cloud,
  \* @type: Set(<<Int, Int>>);
  seen

Dots == Actors \X (1..MaxSeq)

\* The dots the representation covers.
Covered == {d \in Dots : d[2] <= vv[d[1]]} \cup cloud

Init ==
  /\ vv = [a \in Actors |-> 0]
  /\ cloud = {}
  /\ seen = {}

Observe(d) ==
  /\ seen' = seen \cup {d}
  /\ cloud' = IF d[2] <= vv[d[1]] THEN cloud ELSE cloud \cup {d}
  /\ UNCHANGED vv

Compact(a) ==
  /\ <<a, vv[a] + 1>> \in cloud
  /\ vv' = [vv EXCEPT ![a] = @ + 1]
  /\ cloud' = cloud \ {<<a, vv[a] + 1>>}
  /\ UNCHANGED seen

Next == (\E d \in Dots : Observe(d)) \/ (\E a \in Actors : Compact(a))

Spec == Init /\ [][Next]_<<vv, cloud, seen>>

TypeOK ==
  /\ vv \in [Actors -> 0..MaxSeq]
  /\ cloud \in SUBSET Dots
  /\ seen \in SUBSET Dots

\* Safety: the representation covers exactly the dots observed.
Exact == Covered = seen

\* No cloud dot is already covered by the vector.
Disjoint == \A d \in cloud : vv[d[1]] < d[2]

\* Inductive invariant (checked with Apalache).
IndInv == TypeOK /\ Exact /\ Disjoint

\* Constant initializers for Apalache (--cinit).
CInit2 == Actors = {1, 2} /\ MaxSeq = 4
CInit3 == Actors = {1, 2, 3} /\ MaxSeq = 3

\* Compaction alone never changes the covered set.
CompactPreserves ==
  [][(\E a \in Actors : Compact(a)) =>
       ({d \in Dots : d[2] <= vv[d[1]]} \cup cloud) = ({d \in Dots : d[2] <= vv'[d[1]]} \cup cloud')]_<<vv, cloud, seen>>
=============================================================================
