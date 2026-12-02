# Releasing Oak

Releases are cut from `specification` by pushing a version tag. The
[Release workflow](../.github/workflows/release.yml) builds and qualifies the
binaries and opens a draft GitHub release; a person reviews and publishes it.
This is gate G4 of the [production plan](notes/production-arm64-wasm-2026-11.md).

## Versions

Oak uses [semantic versioning](https://semver.org/spec/v2.0.0.html). Before 1.0:

- A minor release (`v0.Y.0`) may change a frozen or stabilizing surface only
  with the migration note [STABILITY](spec/STABILITY.md) requires, and its
  release notes list every such change.
- A patch release (`v0.Y.Z`) fixes defects and changes no surface.
- The command line (commands, flags, exit codes) and the standard library's
  public API are surfaces, alongside the language.

`oak version` and `oak --version` report the tag. Go stamps it into the
binary from a clean tagged checkout (Go 1.24 and later), and
`go install github.com/SCKelemen/oak@vX.Y.Z` stamps it from the module version.

## Before tagging

- CI on the release commit is green, including
  [ARM64 hosts](../.github/workflows/arm64-hosts.yml) and
  [Checkpoint application](../.github/workflows/checkpoint.yml).
- The excluded and known-failure lists in `tools/hosttests` are empty, or the
  release notes name each entry.
- The owner chose to omit a repository license and a project copyright notice
  from the first release. Include the existing Unicode data license in each
  compiler archive.
- Each archive passes the [third-party notice checks](#third-party-notices).
- The release notes record stability promotions (stabilizing to frozen) and
  every breaking change with its migration.

## Rehearsing a release candidate

Run the Release workflow against the candidate commit's branch before tagging.

```sh
gh workflow run release.yml --ref specification
```

Leave the tag input empty. The run uploads both archives and their checksums
as workflow artifacts. Each ARM64 host extracts its archive into a temporary
directory, checks the CLI surfaces (`oak version`, `oak list std`,
`oak doc bytes`, `oak prove --json`, `oak lsp --help`, `oak help environment`,
`oak help exit-codes`, and that `oak build --verified` refuses an unproven body
even when a tampered `.verdict` cache entry claims it was proven), and uses that
compiler to build and run the standard-library ring
example with the C backend, native backend, Oak linker, and WASI target. It
also executes a Core Wasm loop and runs Oak's own solver on all nine rows of
the Quantum example. Each host uses the extracted compiler to prove a theorem with the bundled
WASI solver and replay the decision in Go. It builds `oakcurl` against the
packaged networking SDK and exercises HTTP/1.1, HTTP/2 and HTTP/3 against
local servers. It also builds Checkpoint as a native executable and a WASI
reactor. Each reads a binary record written by the other. Each host also
checks that the extracted archive carries its
[third-party notices](#third-party-notices). The assembly job
requires both hosts to produce identical solver bytes and includes the
standalone module in `SHA256SUMS`. The archive
names carry Go's embedded module version. The build checks the revision in
each compiler against the source commit.

## Cutting a release

```sh
git fetch origin
git tag -a v0.1.0 -m "Oak v0.1.0" origin/specification
git push origin v0.1.0
```

For the tag, the workflow:

1. builds `oak` with cgo disabled and `-trimpath` on darwin/arm64 and
   linux/arm64, checks its version against the tag, builds the host's
   networking SDK with cgo enabled into `oak-libs/<os>/arm64` beside it, and
   writes the third-party notices of what it built;
2. verifies the checksum and runs the same native, Wasm and solver checks
   on `macos-15` and `ubuntu-24.04-arm`;
3. creates a draft release with the archives and `SHA256SUMS`, with
   generated notes.

Review the notes, add the migration notes, and publish the draft. To rebuild
an existing draft, run the workflow by hand with the tag's name to replace
the draft's assets.

## Third-party notices

The binaries in an archive contain code from other projects, whose licenses
ask that their notices accompany every copy. `build-release.sh` builds
`tools/notices` and runs it on the staged archive, which adds:

- `THIRD-PARTY-NOTICES.txt`: which file contains which project, then each
  project's license and notice files in full;
- `licenses/<project>@<version>/`: the same files, byte for byte.

The generator copies the license and notice files from the sources below.

| In | Projects | Texts copied from |
| --- | --- | --- |
| `oak` | the Go modules the binary records (`go version -m oak`) | the module cache |
| `oak-libs/<os>/<arch>/liboaknet.a` | the Go modules that provide a package to the archive's build in `lib/net/native` | the module cache |
| both | the Go runtime and standard library | `$(go env GOROOT)` of the toolchain that builds each |
| `oak` | the Unicode data behind the standard library's tables | `stdlib/UNICODE-LICENSE.txt`, which also stays at the top of the archive |
| `oak` | fdlibm and musl routines in the embedded math package | `stdlib/notices/fdlibm.txt` and `stdlib/notices/musl-math.txt` |
| `solver.wasm` | the compiler runtime and WASI C library that Zig links in | the installation of the Zig that built it |

The command fails, and no archive is written, when:

- a project ships no license file;
- the modules `go list` reports for the compiler are not exactly the ones the
  built `oak` records;
- the staged archive holds a file the command has no rule for. Add the rule,
  and the notices the file needs, to `tools/notices` in the change that adds
  the file to the archive.

`qualify-release.sh` compares both math notices with the extracted copies.
It also checks the list of binaries, the Go version, and the license files
for every module in the compiler.

## Verifying a download

```sh
# Download SHA256SUMS and the archive for your host to the same directory.
archive=oak-v0.1.0-darwin-arm64.tar.gz
awk -v file="$archive" '$2 == file { print; found++ } END { exit found != 1 }' SHA256SUMS > expected
shasum -a 256 -c expected
```
