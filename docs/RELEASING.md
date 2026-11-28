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
- The repository has a license. It has none yet; the first public release
  needs one.
- The release notes record stability promotions (stabilizing to frozen) and
  every breaking change with its migration.

## Cutting a release

```sh
git fetch origin
git tag -a v0.1.0 -m "Oak v0.1.0" origin/specification
git push origin v0.1.0
```

For the tag, the workflow:

1. builds `oak` for darwin/arm64 and linux/arm64 with cgo disabled and
   `-trimpath`, outside the checkout so the version is not stamped `+dirty`,
   and fails unless each binary reports exactly the tag;
2. qualifies each archive on its own hardware (`macos-15`,
   `ubuntu-24.04-arm`), outside any checkout: the checksum verifies, and the C,
   native and Oak-linked builds of `examples/stdlib_ring.oak` each exit 42;
3. creates a draft release with the archives and `SHA256SUMS`, with
   generated notes.

Review the notes, add the migration notes, and publish the draft. To rebuild
an existing tag, run the workflow by hand with the tag's name; it replaces the
draft's assets.

## Verifying a download

```sh
shasum -a 256 -c SHA256SUMS --ignore-missing
```
