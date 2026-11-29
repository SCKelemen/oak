#!/bin/sh
# Thread-scaling benchmark of the concurrent Bloom filters.
#
#   sh benchmarks/stdlib/concurrent_filters/run.sh [workload] > results.jsonl
#
# Builds the Oak worker loops to C, appends harness.c, compiles with -O2,
# runs it, then runs the Go twin. One JSON line per workload and thread
# count: the best of five samples, in keys per second over all threads,
# and the number of set bits in the filter afterwards (equal between the
# two backends for the same workload and thread count).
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
(cd "$root" && go run ./benchmarks/stdlib/concurrent_filters/goref "$@")
