#!/bin/sh
set -eu
app=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$app/../.." && pwd)
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: build.sh native|wasi|wasi-reactor output [--test-hooks]" >&2
    exit 2
fi
target=$1
output=$2
shift 2
if [ "$#" -gt 0 ]; then
    [ "$1" = "--test-hooks" ] || exit 2
    set -- -DCHECKPOINT_TESTING
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -z "${OAK:-}" ]; then
    (cd "$root" && go build -o "$work/oak" .)
    OAK="$work/oak"
fi
case "$target" in
    native)
        "$OAK" build -o "$work/record.o" "$app"
        "${CC:-cc}" -O2 -std=c11 "$@" "$app/host.c" "$work/record.o" -lm -o "$work/application"
        ;;
    wasi|wasi-reactor)
        "$OAK" build --emit-c -o "$work/record.c" "$app"
        if [ "$target" = wasi-reactor ]; then
            set -- "$@" -mexec-model=reactor -DCHECKPOINT_REACTOR \
                -Wl,--export=checkpoint_buffer,--export=checkpoint_capacity \
                -Wl,--export=checkpoint_put_bytes,--export=checkpoint_get_bytes
        fi
        "${ZIG:-zig}" cc -target wasm32-wasi -O2 -flto -s -DOAK_PORTABLE_INTRINSICS \
            "$@" "$app/host.c" "$work/record.c" -o "$work/application"
        ;;
    *) echo "unknown build target: $target" >&2; exit 2 ;;
esac
mkdir -p "$(dirname -- "$output")"
cp "$work/application" "$output"
