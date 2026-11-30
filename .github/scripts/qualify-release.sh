#!/bin/sh
# Exercise the archived compiler on the current ARM64 host outside the source tree.
set -eu
dist=$(CDPATH= cd -- "$1" && pwd)
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) host=darwin-arm64 ;;
    Linux-aarch64) host=linux-arm64 ;;
    *) echo "release qualification requires an ARM64 host" >&2; exit 1 ;;
esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$dist"
set -- oak-*-"$host".tar.gz
test "$#" -eq 1
test -f "$1"
name=${1%.tar.gz}
version=${name#oak-}
version=${version%-"$host"}
awk -v file="$1" '$2 == file { print; found++ } END { exit found != 1 }' SHA256SUMS > "$work/expected"
shasum -a 256 -c "$work/expected"
tar -C "$work" -xzf "$name.tar.gz"
oak="$work/$name/oak"
test "$("$oak" --version)" = "oak version $version"

# The archive carries the notices of the third-party code in its binaries.
# THIRD-PARTY-NOTICES.txt lists each binary, and names the Go that built the
# extracted compiler and every module it records, each with its license files.
notices="$work/$name/THIRD-PARTY-NOTICES.txt"
test -s "$notices"
test -s "$work/$name/UNICODE-LICENSE.txt"
cmp "$root/stdlib/notices/fdlibm.txt" "$work/$name/licenses/msun@14.3-RELEASE/fdlibm.txt"
cmp "$root/stdlib/notices/musl-math.txt" "$work/$name/licenses/musl@1.2.5/musl-math.txt"
for file in oak "oak-libs/${host%-*}/${host#*-}/liboaknet.a" solver.wasm; do
    test -f "$work/$name/$file"
    grep -Fqx "$file" "$notices"
done
toolchain=$(go version "$oak" | awk '{ print $NF }')
grep -Fqx "Go runtime and standard library $toolchain" "$notices"
test -s "$work/$name/licenses/go@$toolchain/LICENSE"
go version -m "$oak" | awk '$1 == "dep" { print $2, $3 }' > "$work/modules"
test -s "$work/modules"
while read -r module version; do
    if ! grep -Fqx "$module $version" "$notices" ||
        test -z "$(find "$work/$name/licenses/$module@$version" -type f -size +0)"; then
        echo "the archive lacks the notices of $module $version" >&2
        exit 1
    fi
done < "$work/modules"
echo "the archive carries the notices of $(wc -l < "$work/modules" | tr -d ' ') compiler modules and $toolchain"

mkdir "$work/app"
cd "$work/app"
cp "$root/examples/stdlib_ring.oak" "$root/examples/verification_quantum.oak" \
    "$root/compiler/testdata/syntax/control/break.exit42.oak" .
for mode in c native oak; do
    case $mode in
        c) set -- ;;
        native) set -- --native ;;
        oak) set -- --link oak ;;
    esac
    "$oak" build "$@" -o "ring-$mode" stdlib_ring.oak
    status=0
    "./ring-$mode" || status=$?
    echo "$mode exited $status"
    test "$status" -eq 42
done

"$oak" build --target wasip1/wasm32 -o ring.wasm stdlib_ring.oak
"$oak" build --target core/wasm32 -o loop.wasm break.exit42.oak
for module in ring.wasm loop.wasm; do
    status=$(node "$root/tools/lanes/run.mjs" "$module")
    echo "$module returned $status"
    test "$status" = 42
done

# The SDK path resolves beside this extracted binary. Use the same independent
# HTTP clients and loopback servers as the networking library integration test.
cp -R "$root/cmd/oakcurl" .
"$oak" build -o "$work/oakcurl" oakcurl
(cd "$root/lib/net/native" && OAKCURL="$work/oakcurl" go test -tags=integration -run '^TestOakCurl$' -count=1 .)

"$oak" prove --solver oak verification_quantum.oak > proof.log
cat proof.log
grep -Fx 'oak prove: 9 decided' proof.log

cp "$root/prove/testdata/solver-backends.oak" .
"$oak" prove --solver wasm --cross go solver-backends.oak > wasi-proof.log
cat wasi-proof.log
grep -E '^decided +advance_step:' wasi-proof.log
grep -E '^decided +advance_mask_bound: .*the Go lowering and decider agree' wasi-proof.log
grep -Fx 'oak prove: 2 decided' wasi-proof.log

# Exchange a real Checkpoint record across the native executable and WASI
# reactor built by this archive. The application workflow covers the complete
# failure-injection, upgrade and performance suite.
mkdir -p "$work/checkpoint/store"
cd "$work/checkpoint"
OAK="$oak" sh "$root/examples/checkpoint/build.sh" native "$PWD/checkpoint"
OAK="$oak" sh "$root/examples/checkpoint/build.sh" wasi-reactor "$PWD/checkpoint-reactor.wasm"
cp "$root/examples/checkpoint/checkpoint.mjs" .
printf 'offset=417\000verified\n' > input
(cd store && ../checkpoint put < ../input)
node --no-warnings --input-type=module <<'JS'
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { openCheckpoint } from "./checkpoint.mjs";

const store = openCheckpoint("store");
try {
  assert.deepEqual(Buffer.from(store.get()), readFileSync("input"));
  const updated = Buffer.from([0xff, 0, 42, 10]);
  store.put(updated);
  writeFileSync("expected", updated);
} finally {
  store.close();
}
JS
(cd store && ../checkpoint get) > actual
cmp expected actual
echo "Checkpoint exchanged binary records between native ARM64 and the WASI reactor"
