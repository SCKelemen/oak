#!/bin/sh
# Build, package, extract and qualify public artifacts on this ARM64 host.
set -eu
app=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$app/../.." && pwd)
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) platform=macos-arm64 ;;
    Linux-aarch64) platform=linux-arm64 ;;
    *) echo "run the release check on macOS or Linux ARM64" >&2; exit 2 ;;
esac
out=${1:-"$root/build/checkpoint/$platform"}
mkdir -p "$out"
out=$(CDPATH= cd -- "$out" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -z "${OAK:-}" ]; then
    (cd "$root" && go build -o "$work/oak" .)
    export OAK="$work/oak"
fi
oak_path=$(command -v "$OAK")
oak_digest=$(shasum -a 256 "$oak_path")
mkdir -p "$work/native" "$work/wasi" "$work/installed/native" "$work/installed/wasi"
sh "$app/build.sh" native "$work/native/checkpoint"
sh "$app/build.sh" wasi "$work/wasi/checkpoint.wasm"
sh "$app/build.sh" wasi-reactor "$work/wasi/checkpoint-reactor.wasm"
sh "$app/build.sh" native "$work/native-probe" --test-hooks
sh "$app/build.sh" wasi "$work/wasi-probe.wasm" --test-hooks
cp "$app/README.md" "$work/native/README.md"
cp "$app/README.md" "$app/run-wasi.mjs" "$app/run-wasmtime.py" \
    "$app/checkpoint.mjs" "$app/checkpoint_wasmtime.py" "$work/wasi/"
revision=${CHECKPOINT_SOURCE_REVISION:-${GITHUB_SHA:-$(git -C "$root" rev-parse HEAD 2>/dev/null || echo unrecorded)}}
{
    echo "source_revision=$revision"
    echo "build_host=$platform"
    echo "oak_sha256=${oak_digest%% *}"
    echo "cc=$("${CC:-cc}" --version | head -n 1)"
    echo "zig=$("${ZIG:-zig}" version)"
    echo "node=$(node --version)"
} > "$work/BUILD-INFO"
cp "$work/BUILD-INFO" "$work/native/"
cp "$work/BUILD-INFO" "$work/wasi/"

native_tar="checkpoint-$platform.tar.gz"
wasi_tar=checkpoint-wasi.tar.gz
COPYFILE_DISABLE=1 tar -czf "$work/$native_tar" -C "$work/native" checkpoint README.md BUILD-INFO
COPYFILE_DISABLE=1 tar -czf "$work/$wasi_tar" -C "$work/wasi" checkpoint.wasm run-wasi.mjs run-wasmtime.py \
    checkpoint-reactor.wasm checkpoint.mjs checkpoint_wasmtime.py README.md BUILD-INFO
tar -xzf "$work/$native_tar" -C "$work/installed/native"
tar -xzf "$work/$wasi_tar" -C "$work/installed/wasi"
native="$work/installed/native/checkpoint"
wasm="$work/installed/wasi/checkpoint.wasm"
set --
case "${CHECKPOINT_PREVIOUS:-}" in
    ''|*.wasm) ;;
    *) set -- --check-native-cpu ;;
esac
python3 "$app/qualify.py" "$native" "$work/native-probe" --previous "${CHECKPOINT_PREVIOUS:-$wasm}" \
    --samples 100 --report "$work/native-results.json" "$@"
python3 "$app/qualify.py" "$wasm" "$work/wasi-probe.wasm" --previous "$native" \
    --samples 100 --report "$work/wasi-results.json"
node --no-warnings "$app/qualify-reactor.mjs" "$work/installed/wasi" "$native" \
    "$work/reactor-node-results.json" "$work/wasi-results.json"
set -- "$native_tar" "$wasi_tar" native-results.json wasi-results.json reactor-node-results.json
if [ -n "${CHECKPOINT_WASMTIME_PYTHON:-}" ]; then
    "$CHECKPOINT_WASMTIME_PYTHON" "$app/qualify.py" "$wasm" "$work/wasi-probe.wasm" \
        --wasmtime --previous "$native" --report "$work/wasmtime-results.json"
    "$CHECKPOINT_WASMTIME_PYTHON" "$app/qualify_reactor.py" "$work/installed/wasi" "$native" \
        "$work/reactor-wasmtime-results.json"
    set -- "$@" wasmtime-results.json reactor-wasmtime-results.json
fi
(cd "$work" && shasum -a 256 "$@" > SHA256SUMS && shasum -a 256 -c SHA256SUMS && cp "$@" SHA256SUMS "$out/")
if [ -z "${CHECKPOINT_WASMTIME_PYTHON:-}" ]; then
    rm -f "$out/wasmtime-results.json" "$out/reactor-wasmtime-results.json"
fi
(cd "$out" && shasum -a 256 -c SHA256SUMS)
