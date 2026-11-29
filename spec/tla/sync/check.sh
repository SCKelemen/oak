#!/bin/sh
# Model-check the sync modules (spec/tla/sync/README.md).
#
#   sh spec/tla/sync/check.sh            TLC, then Apalache, then the mutations
#   sh spec/tla/sync/check.sh tlc        TLC only (safety and liveness)
#   sh spec/tla/sync/check.sh apalache   Apalache only (inductive invariants)
#   sh spec/tla/sync/check.sh mutations  the seeded defects only
#
# TLC is the jar vendored and pinned by experiments/verification-poc
# (tools.lock.json: v1.8.0, the sha256 below). Apalache is fetched once
# into .cache/ (ignored by git) from the official release and verified
# against the sha256 below. Nothing is installed system-wide. Requires a
# Java runtime: OAK_JAVA, else Homebrew's keg-only openjdk, else `java`.
set -eu
cd "$(dirname "$0")"

TLC_JAR=${OAK_TLA2TOOLS_JAR:-../../../experiments/verification-poc/tools/tla2tools.jar}
TLC_SHA=1a2d48d60fe1417e0d50f045da927221d83eb7be935fbd36eee11ac80f053621
APALACHE_VERSION=0.63.0
APALACHE_SHA=a756e96af249bf33cd7629667a49472cb26ac8227c48583da139b414834d59df
APALACHE_URL=https://github.com/apalache-mc/apalache/releases/download/v$APALACHE_VERSION/apalache-$APALACHE_VERSION.tgz

if [ -n "${OAK_JAVA:-}" ]; then
    JAVA=$OAK_JAVA
elif [ -x /opt/homebrew/opt/openjdk/bin/java ]; then
    JAVA=/opt/homebrew/opt/openjdk/bin/java
elif java -version >/dev/null 2>&1; then
    JAVA=java
else
    echo "error: no Java runtime (set OAK_JAVA)" >&2
    exit 2
fi

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

mkdir -p .cache
if [ -z "${OAK_TLA2TOOLS_JAR:-}" ] && [ "$(sha256 "$TLC_JAR")" != "$TLC_SHA" ]; then
    echo "error: $TLC_JAR does not match the pinned sha256" >&2
    exit 2
fi

# run_tlc MODULE CONFIG -> prints TLC's output; never fails the script.
run_tlc() {
    "$JAVA" -XX:+UseParallelGC -cp "$TLC_JAR" tlc2.TLC -workers 4 -deadlock -noGenerateSpecTE \
        -metadir ".cache/tlc/$2" -config "$2.cfg" "$1.tla" 2>&1 || true
}

# tlc_pass MODULE CONFIG: every invariant and property of the config holds.
tlc_pass() {
    out=$(run_tlc "$1" "$2")
    if echo "$out" | grep -q "Model checking completed. No error has been found."; then
        states=$(echo "$out" | grep "distinct states found" | tail -1 | sed 's/.* generated, \([0-9,]*\) distinct.*/\1/')
        echo "TLC  $2: ok ($states distinct states)"
    else
        echo "TLC  $2: FAILED"
        echo "$out" | tail -40
        exit 1
    fi
}

# tlc_violates MODULE CONFIG PROPERTY: the config exists to show a behavior
# the property excludes (a starving thread, the documented misuse).
tlc_violates() {
    out=$(run_tlc "$1" "$2")
    if echo "$out" | grep -q "$3 .*violated\|$3 is violated"; then
        echo "TLC  $2: $3 violated, as documented"
    else
        echo "TLC  $2: expected a counterexample to $3 and found none"
        echo "$out" | tail -20
        exit 1
    fi
}

check_tlc() {
    tlc_pass SyncMutex SyncMutex.N2
    tlc_pass SyncMutex SyncMutex.N3
    tlc_violates SyncMutex SyncMutex.starvation StarvationFree
    tlc_pass SyncSemaphore SyncSemaphore.N2
    tlc_pass SyncSemaphore SyncSemaphore.N3
    tlc_pass SyncSemaphore SyncSemaphore.N4
    tlc_violates SyncSemaphore SyncSemaphore.starvation StarvationFree
    tlc_pass SyncRwMutex SyncRwMutex.N2W1
    tlc_pass SyncRwMutex SyncRwMutex.N3W1
    tlc_pass SyncRwMutex SyncRwMutex.N3W2
    tlc_violates SyncRwMutex SyncRwMutex.readers ReaderNotStarved
    tlc_pass SyncOnce SyncOnce.N2
    tlc_pass SyncOnce SyncOnce.N3
    tlc_pass SyncWaitGroup SyncWaitGroup.N2
    tlc_pass SyncWaitGroup SyncWaitGroup.N3
    tlc_violates SyncWaitGroup SyncWaitGroup.misuse ReturnsAfterAll
    tlc_pass SyncEvent SyncEvent.N2
    tlc_pass SyncEvent SyncEvent.N3
}

fetch_apalache() {
    APALACHE=.cache/apalache-$APALACHE_VERSION/bin/apalache-mc
    [ -x "$APALACHE" ] && return
    archive=.cache/apalache-$APALACHE_VERSION.tgz
    [ -f "$archive" ] || curl -fsSL -o "$archive" "$APALACHE_URL"
    if [ "$(sha256 "$archive")" != "$APALACHE_SHA" ]; then
        echo "error: $archive does not match the pinned sha256" >&2
        exit 2
    fi
    tar -xzf "$archive" -C .cache
}

# apalache MODULE CINIT INIT INV LENGTH
apalache() {
    out=$(JAVA_HOME=$(dirname "$(dirname "$JAVA")") PATH="$(dirname "$JAVA"):$PATH" \
        "$APALACHE" check --out-dir=.cache/apalache-out --cinit="$2" --init="$3" --inv="$4" --length="$5" "$1.tla" 2>&1 || true)
    if echo "$out" | grep -q "The outcome is: NoError"; then
        return 0
    fi
    echo "Apalache $1 $2: $3 => $4 (length $5) FAILED"
    echo "$out" | tail -30
    exit 1
}

# inductive MODULE CINIT...: for each constant initializer, the three
# obligations that make IndInv an invariant of every reachable state and
# Safety a consequence of it: Init => IndInv, IndInv /\ Next => IndInv',
# IndInv => Safety.
inductive() {
    module=$1
    shift
    for cinit in "$@"; do
        apalache "$module" "$cinit" Init IndInv 0
        apalache "$module" "$cinit" IndInv IndInv 1
        apalache "$module" "$cinit" IndInv Safety 0
        echo "Apalache $module $cinit: IndInv is inductive and implies Safety"
    done
}

check_apalache() {
    fetch_apalache
    inductive SyncMutex CInit2 CInit3 CInit4
    inductive SyncSemaphore CInit2 CInit3 CInit4
    inductive SyncRwMutex CInit21 CInit31 CInit32 CInit42
    inductive SyncOnce CInit2 CInit3 CInit4
    inductive SyncWaitGroup CInit2 CInit3 CInit4
    inductive SyncEvent CInit2 CInit3 CInit4
}

check_mutations() {
    JAVA=$JAVA TLC_JAR=$(cd "$(dirname "$TLC_JAR")" && pwd)/$(basename "$TLC_JAR") python3 check_mutations.py
}

case "${1:-all}" in
    tlc) check_tlc ;;
    apalache) check_apalache ;;
    mutations) check_mutations ;;
    all) check_tlc; check_apalache; check_mutations ;;
    *) echo "usage: check.sh [tlc|apalache|mutations]" >&2; exit 2 ;;
esac
