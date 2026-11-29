#!/bin/sh
# Model-check the concurrent Bloom filter (spec/tla/filters/README.md).
#
#   sh spec/tla/filters/check.sh
#
# TLC is the jar vendored and pinned by experiments/verification-poc
# (tools.lock.json: v1.8.0, the sha256 below), as spec/tla/sync/check.sh
# uses it. Requires a Java runtime: OAK_JAVA, else Homebrew's keg-only
# openjdk, else `java`.
set -eu
cd "$(dirname "$0")"

TLC_JAR=${OAK_TLA2TOOLS_JAR:-../../../experiments/verification-poc/tools/tla2tools.jar}
TLC_SHA=1a2d48d60fe1417e0d50f045da927221d83eb7be935fbd36eee11ac80f053621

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

# tlc_pass MODULE CONFIG: every invariant of the config holds.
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

# tlc_violates MODULE CONFIG INVARIANT: the config seeds the defect (an or
# that is not atomic) and TLC must refute the invariant.
tlc_violates() {
    out=$(run_tlc "$1" "$2")
    if echo "$out" | grep -q "$3 .*violated\|$3 is violated"; then
        echo "TLC  $2: $3 violated, as the seeded defect requires"
    else
        echo "TLC  $2: expected a counterexample to $3 and found none"
        echo "$out" | tail -20
        exit 1
    fi
}

tlc_pass ConcurrentBloom ConcurrentBloom.N2R1
tlc_pass ConcurrentBloom ConcurrentBloom.N3R2
tlc_violates ConcurrentBloom ConcurrentBloom.racy NoFalseNegative
tlc_violates ConcurrentBloom ConcurrentBloom.racy_complete Complete
