#!/bin/sh
# Thread-scaling benchmark of the shared version 7 UUID generator.
#
#   sh benchmarks/stdlib/uuid_shared/run.sh [workload] > results.jsonl
#
# Builds the Oak worker loops to C, appends harness.c, compiles with -O2,
# runs it, then runs the Go twin. One JSON line per workload and thread
# count: the best of five samples, in values per second over all threads.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
(cd "$root" && go run . build -o "$build/oak.c" "$here/oak" >/dev/null)
sed 's/^int main(void) {/int oak_unused_main(void) {/' "$build/oak.c" > "$build/bench.c"
cat "$here/harness.c" >> "$build/bench.c"
cc -std=c11 -O2 -pthread -Wno-parentheses-equality -o "$build/bench" "$build/bench.c"
"$build/bench" "$@"
(cd "$root" && go run ./benchmarks/stdlib/uuid_shared/goref "$@")
