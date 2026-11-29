# Shared by check.sh and check_mutations.sh: tool discovery and one TLC run.
# Nothing is installed system-wide. TLC is the jar pinned in
# experiments/verification-poc/tools.lock.json (vendored in the tree);
# Apalache is fetched by fetch_apalache into .cache/ (gitignored).

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
root=$(cd "$here/../../.." && pwd)
cache="$here/.cache"

TLC_JAR=${OAK_TLA2TOOLS_JAR:-$root/experiments/verification-poc/tools/tla2tools.jar}
TLC_SHA256=1a2d48d60fe1417e0d50f045da927221d83eb7be935fbd36eee11ac80f053621
APALACHE_VERSION=0.47.2
APALACHE_SHA256=de2e8ae4cbb38d74bd329cb77e6433289f2a149d1e6d2cbc51055a8ca80b2fb4
APALACHE_URL=https://github.com/apalache-mc/apalache/releases/download/v$APALACHE_VERSION/apalache-$APALACHE_VERSION.tgz

if [ -n "${JAVA:-}" ]; then :
elif [ -x /opt/homebrew/opt/openjdk/bin/java ]; then JAVA=/opt/homebrew/opt/openjdk/bin/java
else JAVA=java; fi

sha256_of() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }

require_tlc() {
  [ -f "$TLC_JAR" ] || { echo "TLC jar not found at $TLC_JAR" >&2; exit 2; }
  if [ -z "${OAK_TLA2TOOLS_JAR:-}" ] && [ "$(sha256_of "$TLC_JAR")" != "$TLC_SHA256" ]; then
    echo "TLC jar checksum mismatch" >&2; exit 2
  fi
}

fetch_apalache() {
  mkdir -p "$cache"
  if [ ! -x "$cache/apalache/bin/apalache-mc" ]; then
    [ -f "$cache/apalache.tgz" ] || curl -fsSL --retry 3 -o "$cache/apalache.tgz" "$APALACHE_URL"
    [ "$(sha256_of "$cache/apalache.tgz")" = "$APALACHE_SHA256" ] || { echo "Apalache checksum mismatch" >&2; exit 2; }
    tar -xzf "$cache/apalache.tgz" -C "$cache"
    rm -rf "$cache/apalache"
    mv "$cache"/apalache-"$APALACHE_VERSION" "$cache/apalache" 2>/dev/null || mv "$cache"/apalache-* "$cache/apalache"
  fi
}

# run_tlc DIR MODULE CONSTANTS INVARIANTS PROPERTIES
# Writes DIR/MODULE.out; prints "<status> <distinct states> <seconds>".
# status: ok | violated | error.
run_tlc() {
  local dir=$1 module=$2 constants=$3 invariants=$4 properties=$5
  local cfg="$dir/$module.run.cfg" out="$dir/$module.out" start end status
  {
    echo "SPECIFICATION Spec"
    echo "CONSTANTS"
    printf '%s\n' "$constants" | tr ';' '\n' | sed 's/^/  /'
    [ -z "$invariants" ] || { echo "INVARIANTS"; for i in $invariants; do echo "  $i"; done; }
    [ -z "$properties" ] || { echo "PROPERTIES"; for p in $properties; do echo "  $p"; done; }
  } > "$cfg"
  start=$(date +%s)
  (cd "$dir" && "$JAVA" -XX:+UseParallelGC -cp "$TLC_JAR" tlc2.TLC -deadlock -workers auto \
      -metadir "$dir/states-$module" -config "$module.run.cfg" "$module.tla" > "$out" 2>&1) || true
  end=$(date +%s)
  if grep -q "Model checking completed. No error has been found" "$out"; then status=ok
  elif grep -qE "is violated|was violated|Temporal properties were violated" "$out"; then status=violated
  else status=error; fi
  local states
  states=$(grep -E "distinct states found" "$out" | tail -1 | sed -E 's/.* ([0-9,]+) distinct states found.*/\1/' | tr -d ',')
  echo "$status ${states:-?} $((end - start))"
}
