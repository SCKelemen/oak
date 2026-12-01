#!/usr/bin/env bash
# TLC checks of the crdt replication protocols (docs/spec/106-crdt.md
# section 10). Prints one table row per run: module, constants, what was
# checked, result, distinct states, seconds.
#
#   spec/tla/crdt/check.sh           every run
#   spec/tla/crdt/check.sh quick     the two-replica runs only (CI)
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
require_tlc
mode=${1:-all}
failures=0

run() {
  local module=$1 constants=$2 invariants=$3 properties=$4 result status
  result=$(run_tlc "$here" "$module" "$constants" "$invariants" "$properties")
  status=${result%% *}
  printf '| %s | %s | %s %s | %s |\n' "$module" "$(printf '%s' "$constants" | tr ';' ',')" "$invariants" "$properties" "$(printf '%s' "$result" | awk '{print $1" | "$2" | "$3"s"}')"
  [ "$status" = ok ] || failures=$((failures + 1))
}

ae_safety="NoInvention SEC TypeProperty"
ae_live="Monotone Converges"
# The causal delta anti-entropy layer (CausalSync): the statements above,
# the causal delta-merging condition, what `seen` and the log mean, and for
# the set the per-actor bound and the vector context. Echo = TRUE adds
# section 15.12 (a neighbor is not sent what it sent) and what an echo
# means (EchoSound); Echo = FALSE is the layer without it, state for state.
cs_safety="NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound"
cs_set="$cs_safety Bound VectorContext"
echo "| Module | Constants | Checked | Result | Distinct states | Time |"
echo "| --- | --- | --- | --- | --- | --- |"
run AEGCounter "Replicas = {1, 2};MaxOps = 3" "$ae_safety" "$ae_live"
run AEPNCounter "Replicas = {1, 2};MaxOps = 3" "$ae_safety" "$ae_live"
run AEBCounter "Replicas = {1, 2};MaxOps = 3" "$ae_safety" "$ae_live"
run AELww "Replicas = {1, 2};MaxOps = 3;Values = {1, 2}" "$ae_safety" "$ae_live"
run AEOrSet "Replicas = {1, 2};MaxOps = 3;Elems = {1}" "$ae_safety" "$ae_live"
run AERwSet "Replicas = {1, 2};MaxOps = 3;Elems = {1}" "$ae_safety" "$ae_live"
run AEOrMap "Replicas = {1, 2};MaxOps = 3;Keys = {1};Values = {1, 2}" "$ae_safety" "$ae_live"
run AEMvReg "Replicas = {1, 2};MaxOps = 3;Values = {1, 2}" "$ae_safety" "$ae_live"
run AESeq "Replicas = {1, 2};MaxOps = 3" "$ae_safety NonInterleaving" "$ae_live"
run CausalContext "Actors = {1, 2};MaxSeq = 4" "TypeOK Exact Disjoint" "CompactPreserves"
run Hlc "Nodes = {1, 2};MaxPt = 3;Skew = 1;MaxEvents = 5" "TypeOK Bounded BoundedDrift CounterBounded Dominates LastSane" "Increases"
run DRGCounter "Replicas = {1, 2};MaxOps = 1" "NoInvention SEC TypeProperty AckSound" "Monotone Converges"
for echo in FALSE TRUE; do
  run CSOrSet "Replicas = {1, 2};Writers = {1, 2};MaxOps = 2;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = $echo" "$cs_set" ""
  run CSGCounter "Replicas = {1, 2};Writers = {1, 2};MaxOps = 1;SeenDurable = FALSE;Loss = TRUE;MaxFaults = 0;Echo = $echo" "$cs_safety" "Monotone Converges"
done
if [ "$mode" != quick ]; then
  run AEGCounter "Replicas = {1, 2, 3};MaxOps = 3" "$ae_safety" "$ae_live"
  run AEPNCounter "Replicas = {1, 2, 3};MaxOps = 2" "$ae_safety" "$ae_live"
  run AEBCounter "Replicas = {1, 2, 3};MaxOps = 2" "$ae_safety" "$ae_live"
  run AEBCounter "Replicas = {1, 2, 3};MaxOps = 3" "$ae_safety" "Monotone"
  run AELww "Replicas = {1, 2, 3};MaxOps = 2;Values = {1, 2}" "$ae_safety" "$ae_live"
  run AEOrSet "Replicas = {1, 2, 3};MaxOps = 3;Elems = {1}" "$ae_safety" "$ae_live"
  run AEOrSet "Replicas = {1, 2};MaxOps = 3;Elems = {1, 2}" "$ae_safety" "$ae_live"
  run AERwSet "Replicas = {1, 2, 3};MaxOps = 2;Elems = {1}" "$ae_safety" "$ae_live"
  run AERwSet "Replicas = {1, 2, 3};MaxOps = 3;Elems = {1}" "$ae_safety" "Monotone"
  run AEOrMap "Replicas = {1, 2};MaxOps = 3;Keys = {1, 2};Values = {1}" "$ae_safety" "$ae_live"
  run AEOrMap "Replicas = {1, 2, 3};MaxOps = 2;Keys = {1, 2};Values = {1}" "$ae_safety" "$ae_live"
  run AEOrMap "Replicas = {1, 2, 3};MaxOps = 3;Keys = {1};Values = {1}" "$ae_safety" "Monotone"
  run AEMvReg "Replicas = {1, 2, 3};MaxOps = 2;Values = {1, 2}" "$ae_safety" "$ae_live"
  run AESeq "Replicas = {1, 2};MaxOps = 4" "$ae_safety NonInterleaving" "Monotone"
  run AESeq "Replicas = {1, 2, 3};MaxOps = 2" "$ae_safety NonInterleaving" "$ae_live"
  run AESeq "Replicas = {1, 2, 3};MaxOps = 3" "$ae_safety NonInterleaving" "Monotone"
  run Hlc "Nodes = {1, 2, 3};MaxPt = 2;Skew = 1;MaxEvents = 4" "TypeOK Bounded BoundedDrift CounterBounded Dominates LastSane" "Increases"
  run DRGCounter "Replicas = {1, 2};MaxOps = 2" "NoInvention SEC TypeProperty AckSound" "Monotone"
  run DROrSet "Replicas = {1, 2};MaxOps = 2;Elems = {1}" "NoInvention SEC TypeProperty AckSound" "Monotone"
  run CSOrSet "Replicas = {1, 2};Writers = {1};MaxOps = 3;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = FALSE" "$cs_set" "Monotone"
  for echo in FALSE TRUE; do
    run CSOrSet "Replicas = {1, 2};Writers = {1, 2};MaxOps = 2;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 0;Echo = $echo" "$cs_set" "Monotone"
    run CSOrSet "Replicas = {1, 2, 3};Writers = {1};MaxOps = 1;Elems = {1};SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = $echo" "$cs_set" "Monotone"
    run CSGCounter "Replicas = {1, 2};Writers = {1};MaxOps = 2;SeenDurable = FALSE;Loss = FALSE;MaxFaults = 1;Echo = $echo" "$cs_safety" "Monotone Converges"
  done
fi
[ "$failures" -eq 0 ] || { echo "$failures TLC runs failed" >&2; exit 1; }
