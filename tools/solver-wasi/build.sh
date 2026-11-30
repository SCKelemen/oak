#!/bin/sh
# Build the Oak theorem, SAT and LRAT engines as a WASI Preview 1 command.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
output=${1:-"$root/build/solver.wasm"}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -z "${OAK:-}" ]; then
  (cd "$root" && go build -o "$work/oak" .)
  OAK="$work/oak"
fi
# Use the portable Oak definitions on every build host. ISA companions change
# which function bodies the C backend can inline, even for a WASI link.
mkdir "$work/source"
cp "$root"/prove/solver/*.oak "$work/source/"
cp "$root/prove/solver/hosted/main.oak" "$work/source/main.oak"
"$OAK" build --emit-c -o "$work/solver.c" "$work/source"
# Keep the framed entry points reachable from the WASI command.
# LTO drops the host-only proof shell and its POSIX dependencies.
# main.c calls the entry points by name, and they are private functions of
# the package: -DOAK_ALL_SYMBOLS keeps every function a symbol of the object
# (docs/spec/90-backend.md section 9a).
"${ZIG:-zig}" cc -target wasm32-wasi -O2 -flto -DOAK_PORTABLE_INTRINSICS -DOAK_ALL_SYMBOLS \
  -Dmain=oak_solver_host_main -Dread=oak_solver_read -Dpread=oak_solver_pread -c "$work/solver.c" -o "$work/solver.o"
"${ZIG:-zig}" cc -target wasm32-wasi -O2 -flto -s \
  "$root/tools/solver-wasi/main.c" "$work/solver.o" -o "$work/solver.wasm"
mkdir -p "$(dirname -- "$output")"
cp "$work/solver.wasm" "$output"
