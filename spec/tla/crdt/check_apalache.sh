#!/usr/bin/env bash
# Apalache checks of the typed modules: for each module and constant
# initializer, that the inductive invariant holds initially, is preserved by
# every step from any state satisfying it (so it covers all reachable states
# of that instance, not a bounded prefix), and implies the safety property.
#
#   spec/tla/crdt/check_apalache.sh
#
# Fetches the pinned Apalache release into .cache/ on first use.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/lib.sh"
fetch_apalache
if [ -x /opt/homebrew/opt/openjdk/bin/java ] && [ -z "${JAVA_HOME:-}" ]; then
  export JAVA_HOME=/opt/homebrew/opt/openjdk
  export PATH="$JAVA_HOME/bin:$PATH"
fi
apalache="$cache/apalache/bin/apalache-mc"
failures=0

# step MODULE CINIT INIT INV LENGTH LABEL
step() {
  local module=$1 cinit=$2 init=$3 inv=$4 length=$5 label=$6 log start end
  log="$here/$module.$cinit.$(printf '%s' "$label" | tr -c 'A-Za-z0-9' '_').out"
  start=$(date +%s)
  if (cd "$here" && "$apalache" check --out-dir="$here/_apalache-out" --cinit="$cinit" \
        --init="$init" --inv="$inv" --length="$length" "$module.tla" > "$log" 2>&1) \
      && grep -q "The outcome is: NoError" "$log"; then
    end=$(date +%s)
    printf '| %s | %s | %s | holds | %ss |\n' "$module" "$cinit" "$label" "$((end - start))"
  else
    end=$(date +%s)
    printf '| %s | %s | %s | FAILED | %ss |\n' "$module" "$cinit" "$label" "$((end - start))"
    failures=$((failures + 1))
  fi
}

echo "| Module | Constants | Obligation | Result | Time |"
echo "| --- | --- | --- | --- | --- |"
for cinit in CInit2 CInit3; do
  step CausalContext "$cinit" Init IndInv 0 "Init => IndInv"
  step CausalContext "$cinit" IndInv IndInv 1 "IndInv /\\ Next => IndInv'"
  step CausalContext "$cinit" IndInv Exact 0 "IndInv => Exact"
  step Hlc "$cinit" Init IndInv 0 "Init => IndInv"
  step Hlc "$cinit" IndInv IndInv 1 "IndInv /\\ Next => IndInv'"
  step Hlc "$cinit" IndInv Safety 0 "IndInv => Safety"
done
[ "$failures" -eq 0 ] || { echo "$failures Apalache obligations failed" >&2; exit 1; }
