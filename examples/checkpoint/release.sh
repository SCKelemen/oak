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
mkdir -p "$work/native" "$work/wasi" "$work/installed/native" "$work/installed/wasi"
sh "$app/build.sh" native "$work/native/checkpoint"
sh "$app/build.sh" wasi "$work/wasi/checkpoint.wasm"
sh "$app/build.sh" native "$work/native-probe" --test-hooks
sh "$app/build.sh" wasi "$work/wasi-probe.wasm" --test-hooks
cp "$app/README.md" "$work/native/README.md"
cp "$app/README.md" "$app/run-wasi.mjs" "$work/wasi/"

native_tar="checkpoint-$platform.tar.gz"
wasi_tar=checkpoint-wasi.tar.gz
COPYFILE_DISABLE=1 tar -czf "$work/$native_tar" -C "$work/native" checkpoint README.md
COPYFILE_DISABLE=1 tar -czf "$work/$wasi_tar" -C "$work/wasi" checkpoint.wasm run-wasi.mjs README.md
tar -xzf "$work/$native_tar" -C "$work/installed/native"
tar -xzf "$work/$wasi_tar" -C "$work/installed/wasi"
native="$work/installed/native/checkpoint"
wasm="$work/installed/wasi/checkpoint.wasm"
python3 "$app/qualify.py" "$native" "$work/native-probe" --previous "${CHECKPOINT_PREVIOUS:-$wasm}" \
    --samples 100 --report "$work/native-results.json"
python3 "$app/qualify.py" "$wasm" "$work/wasi-probe.wasm" --previous "$native" \
    --samples 100 --report "$work/wasi-results.json"
(cd "$work" && shasum -a 256 "$native_tar" "$wasi_tar" native-results.json wasi-results.json > SHA256SUMS && shasum -a 256 -c SHA256SUMS)
cp "$work/$native_tar" "$work/$wasi_tar" "$work/native-results.json" "$work/wasi-results.json" "$work/SHA256SUMS" "$out/"
