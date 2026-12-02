#!/bin/sh
# Exercise the archived compiler on the current ARM64 host outside the source tree.
set -eu

sha256() {
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$@"
    else
        sha256sum "$@"
    fi
}

dist=$(CDPATH='' cd -- "$1" && pwd)
root=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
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
sha256 -c "$work/expected"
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
while read -r module mod_version; do
    if ! grep -Fqx "$module $mod_version" "$notices" ||
        test ! -d "$work/$name/licenses/$module@$mod_version" ||
        test -z "$(find "$work/$name/licenses/$module@$mod_version" -type f -size +0)"; then
        echo "the archive lacks the notices of $module $mod_version" >&2
        exit 1
    fi
done < "$work/modules"
echo "the archive carries the notices of $(wc -l < "$work/modules" | tr -d ' ') compiler modules and $toolchain"

# Offline v1.0 CLI surface qualification outside the source tree.
mkdir "$work/cli"
cd "$work/cli"
"$oak" version > version.txt
grep -Fqx "version = $version" version.txt
grep -Fqx "go.version = $toolchain" version.txt

"$oak" list std > list-std.txt
for pkg in bytes utf8 time host; do
    grep -Fqx "$pkg" list-std.txt
done

"$oak" doc bytes > doc-bytes.txt
grep -Fqx "package bytes" doc-bytes.txt
grep -Fq "pub equal:" doc-bytes.txt

"$oak" lsp --help > lsp-help.txt
grep -Fq -- "--stdio" lsp-help.txt

"$oak" help environment > help-env.txt
grep -Fq "OAKCACHE" help-env.txt
grep -Fq "OAKPROOFCACHE" help-env.txt

"$oak" help exit-codes > help-exit-codes.txt
grep -Fq "124" help-exit-codes.txt

# Verify --verified refuses an unproven body even when a tampered .verdict
# file in the proof cache claims it was proven.
cat > held.oak <<'OAK'
pub held: (n: u32): u32 {
  zero: u32 = u32(0)
  n / zero
}

main: (): i32 {
  u32(6) == u32(6) ? i32_bits_u32(u32(6) - u32(6)) | i32_bits_u32(held(u32(1)))
}
OAK
mkdir -p cache
chmod 700 cache
OAKCACHE="$PWD/cache" OAKPROOFCACHE="$PWD/cache/proof" \
    OAK_VERIFY_CACHE=1 OAK_VERIFY_ONLY='' OAK_VERIFY_OFF='' \
    "$oak" build --link oak -o held-plain held.oak
node --no-warnings --input-type=module <<'JS'
import assert from "node:assert/strict";
import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const dir = "cache/proof/verdict";
let flipped = 0;
for (const entry of readdirSync(dir)) {
  if (!entry.endsWith(".verdict")) continue;
  const full = join(dir, entry);
  const raw = readFileSync(full, "utf8");
  if (raw.includes('"kind":0')) {
    writeFileSync(full, raw.replaceAll('"kind":0', '"kind":1'), { mode: 0o600 });
    flipped++;
  }
}
assert.ok(flipped > 0, `expected at least one trusted verdict entry in ${dir}`);
JS
status=0
OAKCACHE="$PWD/cache" OAKPROOFCACHE="$PWD/cache/proof" \
    OAK_VERIFY_CACHE=1 OAK_VERIFY_ONLY='' OAK_VERIFY_OFF='' \
    "$oak" build --verified -o held-verified held.oak > verified.log 2>&1 || status=$?
test "$status" -ne 0
test ! -e held-verified
grep -Fq "verified profile:" verified.log
grep -Fq "held" verified.log
echo "CLI surfaces and --verified tamper refusal passed"

mkdir "$work/app"
cd "$work/app"
cp "$root/examples/stdlib_ring.oak" "$root/examples/verification_quantum.oak" \
    "$root/compiler/testdata/syntax/control/break.exit42.oak" .
for mode in c native oak; do
    case "$mode" in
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

cat > law.oak <<'OAK'
package main

add_zero: theorem (x: u8) { x + u8(0) == x }
main: (): i32 = 0
OAK
"$oak" prove --json law.oak > prove.json
node --no-warnings --input-type=module <<'JS'
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const report = JSON.parse(readFileSync("prove.json", "utf8"));
assert.equal(report.schema_version, 1);
assert.equal(report.summary.total, 1);
assert.equal(report.summary.decided, 1);
assert.equal(report.summary.refuted, 0);
assert.equal(report.summary.open, 0);
assert.equal(report.verdicts.length, 1);
assert.equal(report.verdicts[0].name, "add_zero");
assert.equal(report.verdicts[0].status, "decided");
JS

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
