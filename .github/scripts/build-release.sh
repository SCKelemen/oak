#!/bin/sh
# Build the archive and networking SDK on the ARM64 host that will qualify them.
set -eu

sha256() {
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$@"
    else
        sha256sum "$@"
    fi
}

mkdir -p "$1"
dist=$(CDPATH='' cd -- "$1" && pwd)
tag=${2:-}
root=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
cd "$root"
host=$(go env GOOS)-$(go env GOARCH)
case "$host" in darwin-arm64|linux-arm64) ;; *) echo "unsupported host $host" >&2; exit 1 ;; esac
test "$host" = "$(go env GOHOSTOS)-$(go env GOHOSTARCH)"

commit=$(git rev-parse HEAD)
if [ -n "$tag" ]; then
    printf '%s\n' "$tag" | grep -Eq '^v[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'
    test "$commit" = "$(git rev-parse "refs/tags/$tag^{commit}")"
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
CGO_ENABLED=0 go build -buildvcs=true -trimpath -o "$work/oak" .
info=$(go version -m "$work/oak")
version=$(printf '%s\n' "$info" | awk '$1 == "mod" && $2 == "github.com/SCKelemen/oak" {print $3}')
case "$version" in v*+dirty) echo "dirty compiler build" >&2; git status --short >&2; exit 1 ;; v*) ;; *) exit 1 ;; esac
test -z "$tag" || test "$version" = "$tag"
revision=$(printf '%s\n' "$info" | awk -F'vcs.revision=' 'NF == 2 {print $2}')
test "$revision" = "$commit"
test "$("$work/oak" --version)" = "oak version $version"
printf '%s\n' "$("$work/oak" version)" | grep -Fqx "version = $version"
name="oak-$version-$host"
mkdir "$work/$name"
mv "$work/oak" "$work/$name/oak"
CGO_ENABLED=1 make -C lib/net native OAK="$work/$name/oak"
OAK="$work/$name/oak" sh tools/solver-wasi/build.sh "$work/$name/solver.wasm"
cp README.md stdlib/UNICODE-LICENSE.txt "$work/$name/"
# The binaries above redistribute third-party code. Ship its notices with them.
# Run the built command, not `go run`, which puts its own toolchain first on
# PATH: the command must find the go that built each binary.
go build -o "$work/notices" ./tools/notices
"$work/notices" "$work/$name"
COPYFILE_DISABLE=1 tar -C "$work" -czf "$dist/$name.tar.gz" "$name"
(cd "$dist" && sha256 "$name.tar.gz" > SHA256SUMS)
