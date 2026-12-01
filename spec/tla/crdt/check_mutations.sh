#!/usr/bin/env bash
# Mutation test of the crdt specifications: each seeded bug is applied to a
# copy of the modules and TLC must report a violation. A specification that
# cannot tell these bugs from the real protocol proves nothing. One seeded
# bug is expected to survive, and says something about Algorithm 2: garbage
# collecting an unacknowledged delta is masked by the full-state fallback
# (it costs a full-state send, not correctness); it is caught as soon as the
# fallback is weakened as well. In CausalSync, where the log's base is kept
# explicitly as the Oak code keeps it, the same bug is caught on its own.
#
#   spec/tla/crdt/check_mutations.sh
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
require_tlc
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
failures=0

# mutate NAME FILE PYTHON-REPLACEMENT MODULE CONSTANTS INVARIANTS EXPECT
mutate() {
  local name=$1 file=$2 old=$3 new=$4 module=$5 constants=$6 invariants=$7 expect=$8 dir result status
  dir="$work/$(printf '%s' "$name" | tr -c 'A-Za-z0-9' '_')"
  mkdir -p "$dir"
  cp "$here"/*.tla "$dir"/
  OLD="$old" NEW="$new" python3 -c '
import os, sys
p = sys.argv[1]
s = open(p).read()
old, new = os.environ["OLD"], os.environ["NEW"]
if s.count(old) != 1:
    sys.exit("mutation site not found exactly once: " + old)
open(p, "w").write(s.replace(old, new))
' "$dir/$file"
  result=$(run_tlc "$dir" "$module" "$constants" "$invariants" "")
  status=${result%% *}
  if [ "$status" = "$expect" ]; then verdict="as expected"; else verdict="UNEXPECTED"; failures=$((failures + 1)); fi
  printf '| %s | %s | %s | %s | %s |\n' "$name" "$module" "$expect" "$status" "$verdict"
}

echo "| Seeded bug | Checked with | Expected | TLC | Verdict |"
echo "| --- | --- | --- | --- | --- |"
mutate "counter merge by sum instead of max" TGCounter.tla \
  'IF a[r] < b[r] THEN b[r] ELSE a[r]' 'a[r] + b[r]' \
  AEGCounter "Replicas = {1, 2};MaxOps = 3" "NoInvention SEC TypeProperty" violated
mutate "decrement without checking local rights" AEBCounter.tla \
  'IF Local(s, r) >= 1 THEN DecDeltas(r, s) ELSE {}' 'DecDeltas(r, s)' \
  AEBCounter "Replicas = {1, 2};MaxOps = 3" "NoInvention SEC TypeProperty" violated
mutate "remove-wins tombstone in the add-wins set" TOrSet.tla \
  '[delta |-> [e |-> {}, c |-> DotsOf(s, x)],' '[delta |-> [e |-> {}, c |-> Replicas \X (1..MaxOps)],' \
  AEOrSet "Replicas = {1, 2};MaxOps = 3;Elems = {1}" "NoInvention SEC TypeProperty" violated
mutate "causal context dropped from an OR-Set delta" TOrSet.tla \
  '[delta |-> [e |-> {}, c |-> DotsOf(s, x)],' '[delta |-> [e |-> {}, c |-> {}],' \
  AEOrSet "Replicas = {1, 2};MaxOps = 3;Elems = {1}" "NoInvention SEC TypeProperty" violated
mutate "remove-wins add that does not cover the removes it observed" AERwSet.tla \
  '[delta |-> [e |-> {<<x, TRUE, NextDot(r, s)>>}, c |-> {NextDot(r, s)} \cup DotsOf(s, x)],' '[delta |-> [e |-> {<<x, TRUE, NextDot(r, s)>>}, c |-> {NextDot(r, s)}],' \
  AERwSet "Replicas = {1, 2};MaxOps = 3;Elems = {1}" "NoInvention SEC TypeProperty" violated
mutate "remove-wins membership that ignores remove entries" AERwSet.tla \
  '(\E p \in s.e : p[1] = x /\ p[2]) /\ ~(\E p \in s.e : p[1] = x /\ ~p[2])' '(\E p \in s.e : p[1] = x /\ p[2])' \
  AERwSet "Replicas = {1, 2};MaxOps = 3;Elems = {1}" "NoInvention SEC TypeProperty" violated
mutate "map key removal that covers unobserved updates (remove-wins on keys)" AEOrMap.tla \
  '[delta |-> [e |-> {}, c |-> DotsOf(s, k)],' '[delta |-> [e |-> {}, c |-> Replicas \X (1..MaxOps)],' \
  AEOrMap "Replicas = {1, 2};MaxOps = 3;Keys = {1};Values = {1, 2}" "NoInvention SEC TypeProperty" violated
mutate "LWW without the actor tie-break" AELww.tla \
  'Join(a, b) == IF Less(a, b) THEN b ELSE a' 'Join(a, b) == IF a.ts < b.ts THEN b ELSE a' \
  AELww "Replicas = {1, 2};MaxOps = 3;Values = {1, 2}" "NoInvention SEC TypeProperty" violated
mutate "MV-Register write that forgets what it observed" AEMvReg.tla \
  'c |-> {NextDot(r, s)} \cup Dots(s)],' 'c |-> {NextDot(r, s)}],' \
  AEMvReg "Replicas = {1, 2};MaxOps = 3;Values = {1, 2}" "NoInvention SEC TypeProperty" violated
mutate "sequence insert always a right child of its left neighbor (naive RGA-style rule)" AESeq.tla \
  'IF Kids(s, left, "R") = <<>> THEN' 'IF TRUE THEN' \
  AESeq "Replicas = {1, 2};MaxOps = 3" "NoInvention SEC TypeProperty" violated
mutate "sequence ordered by dense identifiers, sequence number before actor, without the tree (interleaving)" AESeq.tla \
  'Order(s) == Walk(s, Root)' 'RECURSIVE ByCounter(_)
ByCounter(I) ==
  IF I = {} THEN <<>>
  ELSE LET m == CHOOSE x \in I : \A y \in I : y = x \/ x[2] < y[2] \/ (x[2] = y[2] /\ x[1] < y[1])
       IN <<m>> \o ByCounter(I \ {m})
Order(s) == ByCounter({n.id : n \in s.nodes})' \
  AESeq "Replicas = {1, 2};MaxOps = 3" "NonInterleaving" violated
mutate "non-contiguous delta interval applied" DeltaReplication.tla \
  'Contiguous(i, j) == D[i] # {} /\ Min({e.n : e \in D[i]}) <= A[i][j]' 'Contiguous(i, j) == TRUE' \
  DRGCounter "Replicas = {1, 2};MaxOps = 2" "NoInvention SEC TypeProperty AckSound" violated
mutate "full-state fallback only on an empty buffer" DeltaReplication.tla \
  'Contiguous(i, j) == D[i] # {} /\ Min({e.n : e \in D[i]}) <= A[i][j]' 'Contiguous(i, j) == D[i] # {}' \
  DRGCounter "Replicas = {1, 2};MaxOps = 2" "NoInvention SEC TypeProperty AckSound" violated
mutate "unacknowledged delta collected (masked by the fallback)" DeltaReplication.tla \
  'D'"'"' = [D EXCEPT ![i] = {e \in @ : e.n >= low}]' 'D'"'"' = [D EXCEPT ![i] = {e \in @ : e.n > low}]' \
  DRGCounter "Replicas = {1, 2};MaxOps = 2" "NoInvention SEC TypeProperty AckSound" ok
# The causal delta anti-entropy layer (CausalSync.tla). Each bug is checked
# against the statement it breaks, not against the whole list, so the table
# says what the bug costs.
cs_set="Replicas = {1, 2};Writers = {1};MaxOps = 3;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = FALSE"
cs_two="Replicas = {1, 2};Writers = {1};MaxOps = 2;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = FALSE"
cs_three="Replicas = {1, 2, 3};Writers = {1};MaxOps = 1;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = FALSE"
# Echoes (section 15.12): two writers, so that a replica numbers a change of
# its own between two receives from its neighbor.
cs_echo="Replicas = {1, 2};Writers = {1, 2};MaxOps = 3;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = TRUE"
mutate "receiver applies an interval wherever it starts (no causal delta-merging check)" CausalSync.tla \
  'Refuses(j, m) == m.lo > S[j][m.from]' 'Refuses(j, m) == FALSE' \
  CSOrSet "$cs_set" "Bound" violated
mutate "receiver applies an interval wherever it starts: the condition itself" CausalSync.tla \
  'Refuses(j, m) == m.lo > S[j][m.from]' 'Refuses(j, m) == FALSE' \
  CSOrSet "$cs_two" "CausalMerging" violated
mutate "interval sent although the log starts after the acknowledged counter (no full-state fallback)" CausalSync.tla \
  'Covers(i, lo) == base[i] <= lo' 'Covers(i, lo) == TRUE' \
  CSOrSet "$cs_two" "SeenSound QuiescentEqual" violated
mutate "log collected before the acknowledgement (one record too many)" CausalSync.tla \
  'D'"'"' = [D EXCEPT ![i] = {e \in @ : e.n >= low}]' 'D'"'"' = [D EXCEPT ![i] = {e \in @ : e.n > low}]' \
  CSOrSet "$cs_two" "SeenSound QuiescentEqual" violated
mutate "interval acknowledged without being applied" CausalSync.tla \
  'ELSE LET x == Join(X[j], m.d) IN' 'ELSE LET x == X[j] IN' \
  CSOrSet "$cs_two" "SeenSound QuiescentEqual" violated
mutate "a full state that changes the receiver does not cut its log" CausalSync.tla \
  '/\ D'"'"' = [D EXCEPT ![j] = {}]
                  /\ base'"'"' = [base EXCEPT ![j] = c[j] + 1]' '/\ UNCHANGED <<D, base>>' \
  CSOrSet "$cs_three" "SeenSound QuiescentEqual" violated
mutate "a crash loses the sequence number (the counter is not durable)" CausalSync.tla \
  '/\ base'"'"' = [base EXCEPT ![i] = c[i]]
  /\ A'"'"' = [A EXCEPT ![i] = [j \in Replicas |-> 0]]
  /\ \/ UNCHANGED S
     \/ ~SeenDurable /\ S'"'"' = [S EXCEPT ![i] = [j \in Replicas |-> 0]]
  /\ UNCHANGED <<X, c, net, seen, log, Hist, causal>>' '/\ base'"'"' = [base EXCEPT ![i] = 0]
  /\ c'"'"' = [c EXCEPT ![i] = 0]
  /\ Hist'"'"' = [Hist EXCEPT ![i] = <<X[i]>>]
  /\ A'"'"' = [A EXCEPT ![i] = [j \in Replicas |-> 0]]
  /\ UNCHANGED <<X, S, net, seen, log, causal>>' \
  CSOrSet "$cs_two" "QuiescentEqual" violated
mutate "an echo extended over changes numbered in between (no test that the runs are adjacent)" CausalSync.tla \
  'ELSE IF e.lo < e.hi /\ e.hi = before THEN [lo |-> e.lo, hi |-> after]' 'ELSE IF e.lo < e.hi THEN [lo |-> e.lo, hi |-> after]' \
  CSOrSet "$cs_echo" "EchoSound" violated
mutate "an echo message taken although it starts after what the receiver has applied" CausalSync.tla \
  '  /\ IF m.lo > S[j][i]
     THEN /\ net'"'"' = net \cup {Ack(j, i, S[j][i], TRUE)}
          /\ UNCHANGED S' '  /\ IF FALSE
     THEN /\ net'"'"' = net \cup {Ack(j, i, S[j][i], TRUE)}
          /\ UNCHANGED S' \
  CSOrSet "$cs_echo" "SeenSound QuiescentEqual" violated
[ "$failures" -eq 0 ] || { echo "$failures mutations behaved unexpectedly" >&2; exit 1; }
