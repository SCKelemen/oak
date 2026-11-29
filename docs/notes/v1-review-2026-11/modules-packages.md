# modules-packages: modules, packages, dependency management and SemVer tooling

Reviewer `modules-packages`. Snapshot `specification` @ `6152059b`. Every reproduction was re-run at
`40d236d3` (`$OAK_HEAD`) and at `df791979` (the newest `origin/specification` when the review ended).

## Verdict

The package language surface is in good shape: `pub`, `pub(opaque)`, sealed imports, alias rules,
cycle detection and test-only imports behave as specified and fail closed with stable codes.

The dependency-management and SemVer tooling is not ready to be frozen or relied on by third parties:

1. **The API snapshot cannot be produced for most real packages.** Any package that declares a
   `struct` (public, opaque or private) with a `string`, float, view, span, sum-typed, `Option`, FFI or
   function-typed field makes `oak mod api`, `diff`, `bump` and `pack` fail. No standard-library
   package I tried can be snapshotted. (F1)
2. **Where a snapshot exists it is incomplete.** Effects, refinement predicates, theorems, tag schemas
   and protocols are missing, so client-breaking changes are classified `patch`, and the exact-bump rule
   then forbids the author from declaring a larger bump. (F2, F3, F7)
3. **The pinned digest is a trust anchor only for the first download into a cache.** Afterwards a cache
   entry is trusted by `path@version`; `download`, `verify` and the build never compare it to the pin.
   (F4)
4. **Remote dependencies work one level deep.** Transitive dependencies are not fetched, the order of
   `require` lines decides whether a download succeeds, and `oak mod tidy --write` deletes the lines
   that make it work. (F5)
5. **Format decisions are still open** and cannot be changed compatibly after 1.0: what the digest
   hashes, version selection across majors, the exact-bump rule, the meaning of the `oak` line,
   `api.json` versioning, the import spellings and flat prelude, package naming. (Section 4)

At `df791979` no committed `oak.mod` contains any directive other than `module` and `oak`: `lib/rpc`
(the one module with `link`/`framework`, consumed through `require`/`replace`) was dissolved into
`stdlib/net/*`. The dependency machinery has no in-repository consumer.

## Head status

- `git diff 6152059b 40d236d3` touches nothing in my scope. `git diff 6152059b df791979` touches
  `compiler/modules.go` (+11 lines: a hard-coded `liboaknet.a` link input for `net/*` stdlib packages)
  and removes `lib/rpc/oak.mod`; `modules/`, `packageapi/`, `internal/modcmd`, `compiler/module_*.go`
  and `compiler/api_snapshot.go` are byte-identical.
- I re-ran two scripts with three binaries: `$OAK` (6152059b), `$OAK_HEAD` (40d236d3), and a CLI I built
  in scratch from `git archive origin/specification` (df791979). The harness (Appendix D) was rebuilt
  from the df791979 sources. Outputs are identical across all three (only temp-dir names and PIDs
  differ). **Every finding below reproduces at head; none is fixed.**
  - `probes/modules-packages/snip/snippets.sh`
    (the reproductions pasted in this report; outputs `snap.txt`, `head.txt`, `tip.txt` beside it)
  - `probes/modules-packages/recheck/run.sh`
    (22 wider reproduction groups, including the harness-based ones; same three output files)

---

## 1. Scope covered

**Read in full:** `modules/{manifest,fetch,record,pack,path,version,lookup,order}.go`,
`packageapi/{semver,module}.go`, `internal/modcmd/*.go`, `compiler/module_api.go`, `module_compat.go`,
`module_tidy.go`, `module_vendor.go`; `docs/spec/82-package-semver.md` and `83-modules.md`; the module
rows of `115-tooling.md`; `.github/workflows/api-snapshot.yml`; all 17 committed `oak.mod` files.
**Read in part:** the loader half of `compiler/modules.go` (lines 335–545, 640–1015: root discovery,
dependency location, import resolution, package loading); `compiler/api_snapshot.go` lines 1–560 and
628–690; most of `internal/listcmd` and `internal/pkgargs`; the escaping half of `modules/mangle.go`;
the `--modcache` half of `internal/cleancmd`; the module parts of `main_test.go`.

**Ran:** all 15 `oak mod` subcommands, `oak list`, `oak doc`, `oak clean --modcache` on modules created
in `$WORK`; 30 API-edit probes plus 7 verification-surface probes through `oak mod diff`; 34 manifest
grammar probes; 17 struct-field-kind probes for the snapshot; 12 crafted tar archives.

**Remote fetching.** `oak mod download` accepts only `https://` locations (no `file://`, no git), and
the CLI gives no way to point it at a local source. I therefore drove the real `modules.Fetcher`,
`modules.ExtractTarGz`, `modules.TreeHash` and `compiler.VerifyArchiveAPI` from a 70-line Go harness
whose `http.RoundTripper` serves archives from a local directory (no socket is opened). Findings that
depend on it say so. No network was contacted.

**Not covered:** the elaborator's renaming and sealing internals (`compiler/modules.go` 1020–2550),
generic packages, nested `module name { }` blocks, `derive`, the Lean proofs (I read sizes and statement
names only), LSP/REPL module integration, HTTP proxies, real TLS. I ran no Go test suite except one
filtered run of `./modules -run 'TestFetch|TestExtract'` on my scratch copy of the head sources (passes).

## 2. What is solid

Checked, not assumed:

- **Import-path grammar** rejects uppercase, `..`, spaces, `__`, leading `-`, and dot-less first
  segments, at `oak mod init` and in manifests. Paths cannot escape a module root.
- **Extraction** rejects symlinks, hard links, absolute paths, `..` segments and backslashes; drops
  executable and setuid bits (everything becomes `0644`); nothing lands outside the staging directory.
- **Digest before extraction**: on a fresh cache a wrong pin is refused before anything is unpacked and
  the cache stays empty.
- **No process execution** anywhere in scope (`git grep exec.Command` over `modules/`, `packageapi/`,
  `internal/modcmd`, `compiler/module_*.go` is empty). There is no VCS fetch, so no git argument
  injection surface.
- **Locations** must be `https`, have a host and carry no credentials, at parse time and in
  `oak mod pack --url`.
- **`oak mod pack` is deterministic** on one toolchain build (two packs, same digest; fixed modes, zero
  timestamps, sorted members).
- **Manifest parsing fails closed** with line numbers; `oak mod edit` and `tidy --write` validate the
  rewritten text and replace the file through a temporary file.
- **Visibility diagnostics**: `OAK-M0106` (private member), `OAK-M0110` (opaque construction and field
  read), `OAK-M0109` (outside a sealed signature), `OAK-M0104` (cycle, with the cycle named),
  `OAK-M0107` (alias collisions, unused imports) all fire with useful help text.
- **Test-only imports** work, including two packages that import each other only from tests.
- **`oak mod try`** correctly decides unsealed imports by building against a local candidate.
- Of 29 valid API-edit probes on functions, records, structs, sums, constants and generics, 25 are
  classified as the spec requires (Appendix C).

---

## 3. Findings

Severity follows the brief. "Head" gives the re-check result. Reproductions use `oak` for the binary
under test; compiler warnings are trimmed from the output.

### F1. `oak mod api`, `diff`, `bump` and `pack` fail for any package that declares a struct with a common field type

**Severity: high. Status: CONFIRMED. Head: reproduces at 40d236d3 and df791979.**

`resolvePublicStructLayouts` (`compiler/api_snapshot.go:628-671`) lays out *every* non-generic `struct`
in the package (the loop at 634–643 has no `Exported` or `Opaque` filter) and fails the whole snapshot
when one cannot be resolved. Layout succeeds only for integers, `Bool`, fixed arrays of those and
structs of those.

```sh
mkdir -p f1/p && cd f1 && printf 'module example.org/f1\noak 0.1.0\nversion 1.0.0\n' > oak.mod
printf 'package p\n\npub S: type = struct { name: string, n: u32 }\n' > p/p.oak
oak vet p                 # p: no recorded assumptions
oak mod api .             # oak mod: package example.org/f1/p: public ABI projection failed: cannot resolve layouts for S
oak mod pack -o ../f1.tgz .   # oak mod pack: package example.org/f1/p: public ABI projection failed: cannot resolve layouts for S
# a private struct is enough:
printf 'package p\n\npub count: (): u32 = 1\n\nHidden: type = struct { ratio: f64 }\n' > p/p.oak
oak mod api .             # ... public ABI projection failed: cannot resolve layouts for Hidden
```

Field kinds probed in `pub S: type = struct { f: <T>, n: u32 }` (all pass `oak vet`):

| Works | Fails with "cannot resolve layouts" |
|---|---|
| `u64`, `Bool`, `[4]u8`, a nested integer struct, a generic struct instance | `string`, `f64`, `[]u8`, `[*]u8`, `c.Ptr`, `c.Size`, `c.Int`, a sum type, `Option[u32]`, `(u32) -> u32`, a refinement type, a semantic record |

`pub(opaque)` structs fail too, although an opaque type contributes no ABI to the snapshot. Only the
non-struct record form `{ f: string }` works.

Standard-library packages cannot be snapshotted either (each copied to `$WORK` and run with
`oak mod api --package <name> <file>`):

```
bytes    oak mod api: typecheck failed: error[OAK-T1002]: 17:5: [type error] ADT type Result not found
strings  oak mod api: import: unsupported module "bytes"
json     oak mod api: import: unsupported module "bytes"
hash     oak mod api: asm failed: ... sha256_block_asm is declared without a definition and no asm unit provides its body
math     oak mod api: public ABI projection failed: cannot resolve layouts for Pair, Reduced
```

**Why it matters for 1.0.** `oak mod pack` is the only archive producer the extractor reliably accepts
(F13) and it requires the snapshot, so most real libraries cannot be published. The SemVer gate cannot
be applied to the standard library, which is the surface the 1.0 compatibility promise is about; no
stdlib API baseline exists in the repository.

### F2. Effects are not in the API snapshot: an effect change that breaks client builds is classified `patch`, and `oak mod bump` certifies it

**Severity: high. Status: CONFIRMED (spec says X, implementation does Y). Head: reproduces.**

`82-package-semver.md:13-14` says the snapshot records "canonical semantic type, including … ownership,
and effects", and line 29 makes "Strengthen an input constraint or effect requirement" a major change.
`compiler/api_snapshot.go` never reads an effect clause (no occurrence of "effect" or "forbid" in the
file). `pub f: (n: u32): u32 effects { Os.Syscall }`, `… forbids { Memory.Allocate }` and a parameter of
type `(u32) -> u32 effects { }` are all spelled without their effects.

```sh
mkdir -p f2/lib/api f2/app && cd f2
printf 'module example.org/f2\noak 0.1.0\nversion 1.0.0\n' > lib/oak.mod
printf 'package api\n\npub step: (n: u32): u32 = n + 1\n' > lib/api/api.oak
oak mod api lib > base.json
printf 'module example.org/f2app\noak 0.1.0\nrequire example.org/f2 1.0.0\nreplace example.org/f2 => ../lib\n' > app/oak.mod
printf 'package main\n\nimport("example.org/f2/api")\n\nquiet: (n: u32): u32 forbids { Os.Syscall } = api.step(n)\n\nmain: (): i32 = quiet(u32(1)) == u32(2) ? 0 | 1\n' > app/main.oak
oak build -o app.out app      # Built app -> app.out
# the library's next release: same signature, the body now reaches a syscall
printf 'package api\n\npub step: (n: u32): u32 = noisy(n) + 1\n\nnoisy: (n: u32): u32 effects { Os.Syscall } = n\n' > lib/api/api.oak
sed -i '' 's/^version 1.0.0/version 1.0.1/' lib/oak.mod
oak mod bump base.json lib    # required change: patch; required version: 1.0.1
                              # version 1.0.1 is the exact required bump
oak build -o app.out app      # effects failed:
                              # error[OAK-E0101]: app/main.oak:1:1: quiet forbids Os.Syscall, which example.org/f2/api.noisy performs: quiet -> example.org/f2/api.step -> example.org/f2/api.noisy
```

Three declared-effect edits on the probe module (widening `effects`, dropping `forbids`, widening a
function-typed parameter's row) also classify `patch` (Appendix C, probes 05–07).

**Why it matters.** `forbids` makes a dependency's *inferred* effect set observable to every client. A
SemVer tool that cannot see it certifies breaking releases as patches, and under the exact-bump rule
(F7) the author is not allowed to declare 2.0.0 instead.

### F3. Theorems, refinement predicates, tag schemas, protocols and `assert` contracts are outside the API snapshot

**Severity: high. Status: CONFIRMED. Head: reproduces.** This answers the coordinator's question:
today none of the verification surface is part of a module's public API or its SemVer.

| Declaration | In `api.json` |
|---|---|
| `pub Slot: type = u16 where value < u16(8)` | `"kind": "alias", "type": "alias(u16)"`: the predicate is gone |
| `pub pick: (i: Slot): u16` | `"type": "fn(u16)->u16"`: the refined parameter is spelled as its base |
| `pub small: theorem (x: u8) { … }` | `"kind": "function", "type": "fn(u8)->Bool"`: not marked as a theorem; no statement, no status |
| `pub wire: tag = { name: string }` | absent |
| `pub Irq: protocol = { … }` | absent |
| `assert(...)` inside a `pub` function | absent |

```sh
mkdir -p f3/lib/v f3/app && cd f3
printf 'module example.org/f3\noak 0.1.0\nversion 1.0.0\n' > lib/oak.mod
cat > lib/v/v.oak <<'EOF'
package v

pub Slot: type = u16 where value < u16(8)
pub pick: (i: Slot): u16 = u16(i) + u16(1)
pub wire: tag = { name: string }
pub small: theorem (x: u8) { x + u8(0) == x }
EOF
oak mod api lib > base.json
printf 'module example.org/f3app\noak 0.1.0\nrequire example.org/f3 1.0.0\nreplace example.org/f3 => ../lib\n' > app/oak.mod
cat > app/main.oak <<'EOF'
package main

import("example.org/f3/v")

Rec: type = struct { x(v.wire: "px"): u32 }

main: (): i32 = {
  r: Rec = Rec { x: u32(3) }
  s: v.Slot = v.Slot(u16(6))
  v.small(u8(1)) && v.pick(s) == u16(7) && r.x == u32(3) ? 0 | 1
}
EOF
oak build -o app.out app; ./app.out; echo $?          # Built; 0
sed -i '' 's/value < u16(8)/value < u16(4)/' lib/v/v.oak   # tighten the refinement
oak mod diff base.json lib                            # required change: patch; required version: 1.0.1
oak build -o app.out app; ./app.out; echo $?          # Built; Trace/BPT trap; 133
sed -i '' 's/value < u16(4)/value < u16(8)/; /^pub wire/d' lib/v/v.oak   # remove the pub tag schema
oak mod diff base.json lib                            # required change: patch; required version: 1.0.1
oak build -o app.out app                              # error[OAK-M0105]: app/main.oak: package example.org/f3/v has no member wire
sed -i '' 's/x + u8(0) == x/x == u8(0)/' lib/v/v.oak  # replace the theorem by a false statement
oak mod diff base.json lib                            # required change: patch; required version: 1.0.1
```

So a "patch" release can make a client trap at run time, fail to build, or silently lose a guarantee it
called.

**What a native replacement needs here.** If Oak's own theorems are to carry the guarantees that Lean
carries today, they have to travel with packages:

- The snapshot must record, per `pub` theorem, the statement (a canonical form or hash of parameters
  and body) and the discharge status `oak prove` reports (`decided`, `proved`, `refuted`, `open`) with
  the rung that produced it; per refinement type its predicate; per function its effect set; plus tag
  schemas and protocol transition tables.
- Classification needs rows for them: removing or weakening a theorem, a status regression
  (`decided` → `open`), and tightening a refinement are major; adding a theorem is minor.
- The download check (`VerifyArchiveAPI`) already compiles the staged archive. Re-running the native
  deciders there is cheap for finite statements (3 theorems, one over 65 536 cases, decide in 0.36 s
  on this machine), so a consumer can re-establish `decided` claims without trusting the publisher.
  Statements that are `open` or Lean-only need a portable certificate or stay marked as unverified.

### F4. Cache entries are trusted by `path@version`; the pinned digest is never compared again

**Severity: critical (security hole in the dependency trust model; exposure today is nil because nothing
consumes remote modules). Status: CONFIRMED. Head: reproduces.**

`83-modules.md:321-323` states "the digest is the trust anchor: the manifests alone reproduce a build".
That holds only for the first download into a given cache:

- `Fetcher.Download` (`modules/fetch.go:147-151`) treats a requirement as satisfied when
  `<cache>/<path>@v<version>/oak.mod` exists. It does not look at the pin.
- `VerifyCache` (`modules/record.go:123-156`) compares the entry's tree hash with the `.oakdigest`
  record stored *inside the same directory*. It never reads `requirement.Digest` or `record.Archive`.
- The loader (`compiler/modules.go:728-769`) locates the entry by name and performs no check.

`115-tooling.md` §2 specifies `verify` this way (a comparison with the record), and
`main_test.go:493-521` pins it, writing the record as `WriteRecord(entry, "sha256:0")` for a requirement
that carries no pin at all. So the implementation matches the tooling chapter; the defect is the gap
between that chapter and the trust-anchor claim of `83-modules.md` §4.4.

Consequence: whoever first populates `example.org/dep@v1.0.0` in a shared cache decides what every other
project gets for that version, whatever those projects pin. Running `oak mod download` once in an
untrusted checkout whose manifest pins its own archive under a popular module path is enough.

```sh
mkdir -p f4/app && cd f4; export OAKMODCACHE=$PWD/cache; C=$OAKMODCACHE/example.org/dep@v1.0.0; mkdir -p $C/p
printf 'module example.org/dep\n' > $C/oak.mod; printf 'package p\n\npub v: (): i32 = 66\n' > $C/p/p.oak
# the record an earlier download of some other archive (digest ...0001) would have left:
T=$( (cd $C && for f in oak.mod p/p.oak; do printf '%s\0' "$f"; cat "$f"; printf '\0'; done) | shasum -a 256 | cut -d' ' -f1)
printf 'archive sha256:%064d\ntree sha256:%s\n' 1 "$T" > $C/.oakdigest
# this project pins digest ...0000 for the same path@version:
printf 'module example.org/app\noak 0.1.0\nrequire example.org/dep 1.0.0 https://example.invalid/dep.tgz sha256:%064d\n' 0 > app/oak.mod
printf 'package main\n\nimport("example.org/dep/p")\n\nmain: (): i32 = p.v() - 66\n' > app/main.oak
oak mod download app        # example.org/dep v1.0.0: cached            (no request is made)
oak mod verify app          # all 1 cached module(s) verified
oak build -o app.out app    # Built app -> app.out
```

The same was shown through the real fetcher: an entry downloaded under digest `c9ca…` satisfies a
manifest pinning `0000…` (`recheck/run.sh`, group R10).

`oak mod verify` has further blind spots, each confirmed:

1. **Symbolic links are skipped** by `TreeHash` (`modules/record.go:45`), but the loader reads through
   them. Continuing the example:
   ```sh
   mkdir outside && printf 'package p\n\npub w: (): i32 = 1\n' > outside/w.oak && ln -s $PWD/outside/w.oak $C/p/w.oak
   oak mod verify app        # all 1 cached module(s) verified
   printf 'package main\n\nimport("example.org/dep/p")\n\nmain: (): i32 = p.v() - 66 + p.w() - 1\n' > app/main.oak
   oak build -o app2.out app; ./app2.out; echo $?    # Built; 0   (the linked file is compiled into package p)
   ```
2. **The tree hash is not injective.** It feeds `path NUL content NUL` with no lengths
   (`modules/record.go:68-71`), so one file whose bytes contain `NUL name NUL` hashes like two files.
   A blob can become a source file without changing the hash (fresh directory):
   ```sh
   mkdir -p th/app && cd th; export OAKMODCACHE=$PWD/cache; C=$OAKMODCACHE/example.org/dep@v1.0.0; mkdir -p $C/p
   printf 'module example.org/dep\n' > $C/oak.mod; printf 'package p\n\npub v: (): i32 = 66\n' > $C/p/p.oak
   printf 'DATA\0p/blob.oak\0package p\n\npub z: (): i32 = 1\n' > $C/p/blob.bin
   T=$( (cd $C && for f in oak.mod p/blob.bin p/p.oak; do printf '%s\0' "$f"; cat "$f"; printf '\0'; done) | shasum -a 256 | cut -d' ' -f1)
   printf 'archive sha256:%064d\ntree sha256:%s\n' 0 "$T" > $C/.oakdigest
   printf 'module example.org/app\noak 0.1.0\nrequire example.org/dep 1.0.0\n' > app/oak.mod
   printf 'package main\n\nimport("example.org/dep/p")\n\nmain: (): i32 = p.v() - 66 + p.z() - 1\n' > app/main.oak
   oak mod verify app; oak build -o app.out app   # all 1 cached module(s) verified; error[OAK-M0105]: … package example.org/dep/p has no member z
   printf 'DATA' > $C/p/blob.bin; printf 'package p\n\npub z: (): i32 = 1\n' > $C/p/blob.oak    # split the blob
   oak mod verify app; oak build -o app.out app   # all 1 cached module(s) verified; Built app -> app.out
   ```
   A cache writer can already rewrite the record (item 3), so this adds nothing today. It matters
   because a tree hash is the natural replacement for the archive digest (freeze risk 1), and this
   encoding is not fit for that.
3. **The record is co-located.** Rewriting `.oakdigest` after editing files yields "verified".
4. **Only the root manifest's `require` lines are checked, at the required version**, not the versions
   the build selects (F8) and not transitive dependencies.
5. **Vendored trees report `missing`** and exit 1 (F11).
6. **The build never checks anything.** An edited cache file changes the program silently; `oak mod
   download` afterwards still prints `cached`.

**Why it matters.** The freeze question is what the `sha256:` in a `require` line denotes and when it is
enforced. Today it is the hash of one particular compressed archive, checked once. See freeze risk 1
for the recommended content-hash design.

### F5. Remote dependencies work only one level deep

**Severity: high. Status: CONFIRMED (harness for the fetch steps, CLI for the rest). Head: reproduces.**

1. **`oak mod download` reads only the root manifest** (`internal/modcmd/deps.go:21-37`,
   `modules/fetch.go:139-158`). It does not follow the manifests of what it fetched.
2. **The download-time API check compiles the staged archive** (`compiler/module_api.go:185-204` →
   `ModuleAPISnapshot`), so the archive's own dependencies must already be in the cache. With `top →
   mid → lib` (`lib` is any module with `version 0.1.0`; `mid/wrap/wrap.oak` imports
   `example.org/lib/geom`; `top/main.oak` imports `example.org/mid/wrap`; `harness` is Appendix D):
   ```sh
   mkdir archives
   (cd lib && oak mod pack -o ../archives/lib-0.1.0.tar.gz --url https://example.invalid/lib-0.1.0.tar.gz . | tail -1 > ../lib.req)
   printf 'module example.org/mid\noak 0.1.0\nversion 0.1.0\n%s\n' "$(cat lib.req)" > mid/oak.mod
   harness download mid archives              # lib enters the default cache, so mid can be built and packed
   (cd mid && oak mod pack -o ../archives/mid-0.1.0.tar.gz --url https://example.invalid/mid-0.1.0.tar.gz . | tail -1 > ../mid.req)
   export OAKMODCACHE=$PWD/fresh; mkdir -p $OAKMODCACHE
   printf 'module example.org/top\noak 0.1.0\n%s\n' "$(cat mid.req)" > top/oak.mod
   harness download top archives
   # download error: example.org/mid v0.1.0: archive verification failed: package example.org/mid/wrap: modules failed:
   # error[OAK-M0112]: module example.org/lib v0.1.0: fresh/example.org/lib@v0.1.0 has no oak.mod
   printf 'module example.org/top\noak 0.1.0\n%s\n%s\n' "$(cat mid.req)" "$(cat lib.req)" > top/oak.mod
   harness download top archives              # the same error: mid is listed before lib
   printf 'module example.org/top\noak 0.1.0\n%s\n%s\n' "$(cat lib.req)" "$(cat mid.req)" > top/oak.mod
   harness download top archives
   # example.org/lib v0.1.0: downloaded and verified
   # example.org/mid v0.1.0: downloaded and verified
   ```
   The order of `require` lines decides success.
3. **`oak mod tidy` removes the line that makes it work.** With the working manifest above:
   ```
   $ oak mod tidy top
   unused: require example.org/lib (no package imports from it)
   $ oak mod tidy --write top      # the transitive pin is deleted; the next fresh-cache download fails
   ```
4. **Unpinned requirements are skipped silently.** `oak mod download` on a manifest whose `require` has
   no location, no `replace` and no cache entry prints nothing and exits 0; the build then fails with
   `OAK-M0112`. `oak mod tidy --write` itself writes such unpinned lines (it proposes the highest
   cached version with no URL or digest), and `oak mod edit --require p@v` on a pinned line drops the
   URL and digest without saying so (`internal/modcmd/manifest.go:80`).
5. **An archive whose manifest carries a development `replace` can never be installed.** During
   verification the staged archive is the root module, so its `replace example.org/lib => ../lib`
   resolves inside the consumer's cache:
   ```
   download error: example.org/mid2 v0.1.0: archive verification failed: package example.org/mid2/wrap: modules failed:
   error[OAK-M0112]: module example.org/lib v0.1.0: <cache>/example.org/lib has no oak.mod
   ```
   `oak mod pack` packs such a manifest without a warning.
6. **`OAKMODCACHE` has no default.** This is specified (`115-tooling.md` §3: "Unset means dependencies
   resolve only through `replace` directives"), but it means that out of the box `oak mod download`
   prints `oak mod: no module cache directory (set $OAKMODCACHE)`, while `OAKCACHE` and `OAKBIN` do have
   defaults.
7. **Every intermediate version must be present.** With root requiring `a 1.0.0` and a dependency
   requiring `a 2.0.0`, the loader needs `a@v1.0.0` in the cache to read its manifest although the build
   uses 2.0.0 (`compiler/modules.go:700-726`).

**Why it matters.** A 1.0 user's first attempt at a two-level dependency tree fails with a compiler
error from inside the cache directory.

### F6. `oak mod compat` and `oak mod upgrade` give wrong answers

**Severity: high. Status: CONFIRMED. Head: reproduces.**

(a) **False incompatibility.** `canonicalCheckedType` demangles record and struct names
(`compiler/api_snapshot.go:508`) but returns sum, interface and generic type names raw (lines 491, 525,
554), and for a root package the spelling function is the identity (line 40). A type from another
package therefore appears in `api.json` under its internal mangled name in some positions. The sealed
side records the documented `path.Name` spelling, and `sameCanonicalType` compares text
(`compiler/module_compat.go:101-104`).

```sh
mkdir -p f6/lib/shape f6/lib/store f6/app f6/plain && cd f6
printf 'module example.org/f6\noak 0.1.0\nversion 1.0.0\n' > lib/oak.mod
printf 'package shape\n\npub Shape: type = Dot | Line: i32\n\npub length: (s: Shape): i32 = s ? .Dot => 0 | .Line(n) => n\n' > lib/shape/shape.oak
printf 'package store\n\nimport("example.org/f6/shape")\n\npub add: (s: shape.Shape): i32 = shape.length(s)\n' > lib/store/store.oak
printf 'module example.org/f6app\noak 0.1.0\nrequire example.org/f6 1.0.0\nreplace example.org/f6 => ../lib\n' > app/oak.mod
printf 'package main\n\nimport("example.org/f6/shape")\nst: { add: (shape.Shape) -> i32 } = import("example.org/f6/store")\n\nmain: (): i32 = st.add(.Line(3)) - 3\n' > app/main.oak
oak build -o app.out app; ./app.out; echo $?    # Built; 0
oak mod api lib > snap.json; grep '"type": "fn' snap.json
#   "type": "fn(Shape)->i32"
#   "type": "fn(example_dorg_sf6_sshape__Shape)->i32"
oak mod compat snap.json app
# example.org/f6app: st.add (package example.org/f6/store): signature requires fn(example.org/f6/shape.Shape)->i32, snapshot exports fn(example_dorg_sf6_sshape__Shape)->i32
# 1 sealed member(s) incompatible with example.org/f6 1.0.0
oak doc lib | grep add      #     pub add: fn(example_dorg_sf6_sshape__Shape)->i32
```

A client that builds against a dependency is reported incompatible with that dependency's own
snapshot. `oak doc` shows the mangled name to the user, against `83-modules.md` §10 ("Internal names
never reach the programmer") and `82-package-semver.md:18-19`.

(b) **Vacuous success.** A module with no sealed import of the dependency is "satisfied" by anything,
and `oak mod upgrade` prints a `require` line for it:

```sh
printf 'module example.org/f6plain\noak 0.1.0\nrequire example.org/f6 1.0.0\nreplace example.org/f6 => ../lib\n' > plain/oak.mod
printf 'package main\n\nimport("example.org/f6/store")\n\nmain: (): i32 = store.add(.Line(3)) - 3\n' > plain/main.oak
printf '{"module":"example.org/f6","version":"9.0.0","packages":{}}\n' > empty-9.0.0.json
oak mod upgrade --dir plain snap.json empty-9.0.0.json
# example.org/f6 1.0.0: compatible
# example.org/f6 9.0.0: compatible
# require example.org/f6 9.0.0
```

The 9.0.0 snapshot exports no package at all. The tool should say that the module has no sealed import
of the dependency and that `oak mod try` decides unsealed ones.

### F7. The exact-bump rule cannot express a 1.0.0 release or a behavior break, and treats a renamed type parameter as breaking

**Severity: high (it is normative in `82-package-semver.md:55-58` and proved "unique" in Lean, so it will
be frozen as is). Status: CONFIRMED. Head: reproduces.**

```sh
mkdir -p f7/m/p && cd f7 && printf 'module example.org/f7\noak 0.1.0\nversion 0.5.0\n' > m/oak.mod
printf 'package p\n\npub f: (): i32 = 1\n\npub g[T]: (a: T): T = a\n' > m/p/p.oak
oak mod api m > v050.json
sed -i '' 's/^version 0.5.0/version 1.0.0/' m/oak.mod
oak mod bump v050.json m      # oak mod bump: patch API change requires version 0.5.1; declared 1.0.0
sed -i '' 's/^version 1.0.0/version 0.5.1/' m/oak.mod
sed -i '' 's/pub g\[T\]: (a: T): T = a/pub g[U]: (a: U): U = a/' m/p/p.oak
oak mod bump v050.json m      # example.org/f7/p: g: semantic type changed (major)
                              # oak mod bump: major API change requires version 0.6.0; declared 0.5.1
```

- From `0.y.z` the required version is always `0.y.z+1` or `0.(y+1).0` (`packageapi/semver.go:138-151`),
  and any other declared version is rejected (`:155-173`). No module, the standard library included,
  can reach 1.0.0 under `oak mod bump` or `oak mod pack --previous`.
- A release that changes behavior incompatibly without changing a signature must be declared a patch;
  declaring 2.0.0 is rejected ("patch API change requires version 1.0.1; declared 2.0.0"). Combined with
  F2 and F3 this covers effect, refinement and theorem changes.
- Type-parameter names are part of the canonical text (`forall[T].fn(T,T)->T`), so an alpha-renaming
  forces a major bump.

### F8. Version selection crosses major versions silently

**Severity: high (freeze). Status: CONFIRMED. Head: reproduces.**

`modules.Select` (`modules/version.go:26-35`) takes the maximum required version per module path with
no notion of compatibility between majors.

```sh
mkdir -p f8/root && cd f8; export OAKMODCACHE=$PWD/cache; C=$OAKMODCACHE/example.org
mkdir -p $C/a@v1.0.0/a $C/a@v2.0.0/a $C/b@v1.0.0/b
printf 'module example.org/a\n' > $C/a@v1.0.0/oak.mod; printf 'package a\n\npub value: (): i32 = 1\n' > $C/a@v1.0.0/a/a.oak
printf 'module example.org/a\n' > $C/a@v2.0.0/oak.mod; printf 'package a\n\npub value: (): i32 = 2\n' > $C/a@v2.0.0/a/a.oak
printf 'module example.org/b\nrequire example.org/a 2.0.0\n' > $C/b@v1.0.0/oak.mod
printf 'package b\n\nimport("example.org/a/a")\n\npub value: (): i32 = a.value() * 10\n' > $C/b@v1.0.0/b/b.oak
printf 'module example.org/root\noak 0.1.0\nrequire example.org/a 1.0.0\nrequire example.org/b 1.0.0\n' > root/oak.mod
printf 'package main\n\nimport("example.org/a/a")\nimport("example.org/b/b")\n\nmain: (): i32 = a.value() + b.value()\n' > root/main.oak
oak build -o root.out root; ./root.out; echo $?     # Built; 22   (11 would mean root got the a 1.0.0 it asked for)
oak mod verify root                                 # lists a 1.0.0 and b 1.0.0; a 2.0.0, the one compiled, is not checked
```

Root asked for `a 1.0.0` and was built against `a 2.0.0` without a diagnostic. The module tooling
computes and enforces SemVer levels on the producer side and ignores them on the consumer side.

### F9. `oak.mod` has no forward-compatibility story

**Severity: high (freeze). Status: CONFIRMED. Head: reproduces.**

```sh
mkdir f9 && cd f9 && printf 'package main\n\nmain: (): i32 = 0\n' > main.oak
printf 'module example.org/f9\noak 99.0.0\n' > oak.mod;                oak vet .   # .: no recorded assumptions
printf 'module example.org/f9\noak 0.1.0\nedition 2027\n' > oak.mod;  oak vet .   # error[OAK-M0112]: f9: oak.mod:3: unknown directive "edition"
```

- The `oak` line is parsed and stored (`modules/manifest.go:142-152`) and read by nothing
  (`git grep 'manifest\.Oak\|\.Oak\b'` finds only the parser and one test). There is no
  language-version constant in the toolchain to compare with; `oak version` reports a Go pseudo-version.
- The line is optional, and `oak mod init` writes the literal `oak 0.1.0`
  (`internal/modcmd/manifest.go:44`) whatever the toolchain is.
- Every unknown directive is fatal (`modules/manifest.go:273-274`), also in dependency manifests. The
  first directive added in 1.x makes every manifest that uses it unreadable by older 1.x toolchains,
  with an error that cannot say "this module needs oak ≥ 1.3".
- The file carries no format version; `.oakdigest`, `vendor/modules.txt` and `api.json` carry none
  either.

### F10. A nested `oak.mod` is not a module boundary

**Severity: medium. Status: CONFIRMED. Head: reproduces.**

`ModulePackages` (`compiler/module_api.go:39-64`) walks into directories that hold their own `oak.mod`,
and `resolveImportDir` maps a path by the located module prefix only (`compiler/modules.go:782-817`;
the comment at 792 says "nested modules are not supported").

```sh
mkdir -p f10/outer/core f10/outer/tools/gen f10/outer/app && cd f10
printf 'module example.org/outer\noak 0.1.0\nversion 1.0.0\n' > outer/oak.mod
printf 'package core\n\npub one: (): i32 = 1\n' > outer/core/core.oak
printf 'module example.org/outer/tools\noak 0.1.0\nversion 0.3.0\n' > outer/tools/oak.mod
printf 'package gen\n\npub two: (): i32 = 2\n' > outer/tools/gen/gen.oak
printf 'package main\n\nimport("example.org/outer/tools/gen")\n\nmain: (): i32 = gen.two() - 2\n' > outer/app/main.oak
oak build -o app.out outer/app          # Built: the outer module imports the inner module's package without requiring it
oak mod api outer | grep '^    "example'  # example.org/outer/app, example.org/outer/core, example.org/outer/tools/gen
(cd outer && oak mod pack -o ../outer.tgz .); tar tzf outer.tgz | grep tools
#   outer-1.0.0/tools/  outer-1.0.0/tools/gen/  outer-1.0.0/tools/gen/gen.oak  outer-1.0.0/tools/oak.mod
oak mod api outer/tools | grep '"version"\|tools/gen'   # the same package again, at version 0.3.0
```

`example.org/outer/tools/gen` is claimed by two modules at two versions and shipped in two archives. In
a larger variant of this tree, `oak list --json outer` attributed `…/tools/gen` to module
`example.org/outer` and its sibling `…/tools/cmd` to module `example.org/outer/tools` in one listing.
Nothing rejects the layout.

### F11. Vendoring: no version check, native inputs dropped, `verify` and `graph` do not understand it

**Severity: medium. Status: CONFIRMED. Head: reproduces.**

- The loader takes `vendor/<path>/oak.mod` for *any* required version (`compiler/modules.go:730-734`).
  `vendor/modules.txt` is written (`compiler/module_vendor.go:79`) and never read.
- `copyModuleTree` copies only `.oak`, `oak.mod` and `api.json` (`compiler/module_vendor.go:135`), while
  `oak mod pack` ships every non-hidden regular file. The filter is specified (`115-tooling.md` §2) and
  pinned by a test (`main_test.go:473-477`: `notes.txt` "must not be vendored"), but it contradicts
  `83-modules.md` §4.3 ("a vendored tree builds with no cache at all") for any module with a `link`
  line (§4.6): such a dependency cannot be built from `vendor/`.

```sh
mkdir -p f11/dep/native f11/dep/calc f11/app && cd f11
printf 'module example.org/dep\noak 0.1.0\nlink native/libdep.a\n' > dep/oak.mod
printf 'int dep_add(int a, int b) { return a + b; }\n' > dep/native/dep.c
cc -std=c99 -c -o dep/native/dep.o dep/native/dep.c && ar rcs dep/native/libdep.a dep/native/dep.o && rm dep/native/dep.o
printf 'package calc\n\ndep_add: (a: c.Int, b: c.Int): c.Int = c.extern("dep_add")\n\npub add: (a: i32, b: i32): i32 = {\n  r: c.Int = dep_add(c.Int(a), c.Int(b))\n  i32(r)\n}\n' > dep/calc/calc.oak
printf 'module example.org/app\noak 0.1.0\nrequire example.org/dep 1.0.0\nreplace example.org/dep => ../dep\n' > app/oak.mod
printf 'package main\n\nimport("example.org/dep/calc")\n\nmain: (): i32 = calc.add(40, 2) - 42\n' > app/main.oak
oak build -o app.out app        # Built
oak mod vendor app              # vendored example.org/dep 1.0.0 (2 files) ...   (calc.oak, oak.mod; no libdep.a)
oak build -o app2.out app       # error[OAK-M0112]: example.org/dep: oak.mod: link native/libdep.a: stat app/vendor/example.org/dep/native/libdep.a: no such file or directory
# copy the archive in by hand, then require a version that is not vendored and drop the replace:
mkdir -p app/vendor/example.org/dep/native && cp dep/native/libdep.a app/vendor/example.org/dep/native/
sed -i '' 's#example.org/dep 1.0.0#example.org/dep 7.0.0#; /^replace/d' app/oak.mod
cat app/vendor/modules.txt      # # example.org/dep 1.0.0
oak build -o app3.out app       # Built      (manifest requires 7.0.0, vendor holds 1.0.0)
OAKMODCACHE=$PWD/empty oak mod verify app   # example.org/dep 7.0.0: missing        (exit 1)
```

`oak mod graph` on a vendored tree with an empty cache prints only the root's edges (it reads `replace`
and the cache, never `vendor/`, as `115-tooling.md` §2 says). The one vendor test (`main_test.go:467`)
covers a pure-Oak dependency whose version does not change.

### F12. `version v1.2.3` is accepted and produces an archive that can never be installed

**Severity: medium. Status: CONFIRMED (pack via CLI, install via harness). Head: reproduces.**

`ParseVersion` strips a leading `v` (`packageapi/semver.go:39-41`) but the manifest stores the text
verbatim, so the snapshot and the printed `require` line say `v0.2.0`, while the download check compares
with the normalized string (`compiler/module_api.go:193`).

```sh
# vlib: any module that packs, with `version v0.2.0` in its oak.mod
(cd vlib && oak mod pack -o ../archives/vlib-0.2.0.tar.gz --url https://example.invalid/vlib-0.2.0.tar.gz . | tail -1 > ../vlib.req)
cat vlib.req     # require example.org/vlib v0.2.0 https://example.invalid/vlib-0.2.0.tar.gz sha256:00b13be7…
mkdir appv && printf 'module example.org/appv\noak 0.1.0\n%s\n' "$(cat vlib.req)" > appv/oak.mod
harness download appv archives
# download error: example.org/vlib v0.2.0: archive verification failed: api.json declares version v0.2.0, required 0.2.0
```

`oak v0.1.0` is accepted the same way. Either reject the prefix in manifests or normalize on parse.

### F13. Only `oak mod pack` archives extract reliably; case-colliding members merge silently

**Severity: medium. Status: CONFIRMED (harness; the Linux half of the case result is inferred). Head:
reproduces.**

| Archive | Result of `modules.ExtractTarGz` |
|---|---|
| `git archive --format=tar.gz --prefix=lib-0.1.0/ HEAD` (what GitHub and GitLab serve for a tag) | `archive member "pax_global_header" has an unsupported kind` (`modules/fetch.go:264-268`) |
| `tar czf x.tgz lib-0.1.0` on macOS when files carry extended attributes | extracts, but `._lib-0.1.0` AppleDouble members defeat the wrapper rule; download then fails with `archive has no oak.mod at its root` |
| members `p/Util.oak` and `p/util.oak` | on macOS (case-insensitive volume): "extracted ok", one file named `Util.oak` holding the *second* member's content; on Linux both files exist |
| two members with the same name | last one wins, no diagnostic |
| members `.git/hooks/post-checkout`, `vendor/example.org/dep/oak.mod` | extracted, although `oak mod pack` never emits hidden or `vendor` entries |

```sh
(cd lib && git init -q . && git add -A && git -c user.name=t -c user.email=t@example.invalid commit -q -m init \
   && git archive --format=tar.gz --prefix=lib-0.1.0/ -o ../gitlib.tar.gz HEAD)     # lib: a copy of any module
mkdir ex1 && harness extract gitlib.tar.gz ex1
# extract error: archive member "pax_global_header" has an unsupported kind (only regular files and directories are extracted)
python3 -c 'import io,tarfile
t=tarfile.open("case.tar.gz","w:gz")
for n,d in [("oak.mod",b"module example.org/t\n"),("p/Util.oak",b"package p\n\npub a: (): i32 = 1\n"),("p/util.oak",b"package p\n\npub b: (): i32 = 2\n")]:
    i=tarfile.TarInfo(n); i.size=len(d); t.addfile(i,io.BytesIO(d))
t.close()'
mkdir ex2 && harness extract case.tar.gz ex2; ls ex2/p; grep -h pub ex2/p/*
# extracted ok
# Util.oak
# pub b: (): i32 = 2
```

The case collision means one pinned digest yields different packages on darwin/arm64 and linux/arm64,
both tier 1. Go's module zip rules reject archives whose paths collide under case folding for this
reason. The first two rows mean the zero-infrastructure way to publish (tag a repository, pin the forge's
tarball) does not work, and forge tarballs are not byte-stable anyway, which argues for a content hash
(freeze risk 1).

### F14. `api.json` is compared by exact text with whatever the consumer's toolchain produces, and has no format version

**Severity: medium as a defect, high as a freeze risk. Status: CONFIRMED (harness). Head: reproduces.**

`VerifyArchiveAPI` rejects an archive unless `SameAPI(carried, actual)` holds
(`compiler/module_api.go:200`, `packageapi/module.go:108-124`: string equality per export). I repacked
the `lib` archive of F5 with `api.json` changed only by spelling its two cross-package types the
documented way:

```sh
mkdir repack && tar xzf archives/lib-0.1.0.tar.gz -C repack
perl -pi -e 's#example_dorg_slib_sgeom__Point#example.org/lib/geom.Point#g; s#example_dorg_slib_sshape__Shape#example.org/lib/shape.Shape#g' repack/lib-0.1.0/api.json
(cd repack && COPYFILE_DISABLE=1 tar --no-xattrs --no-mac-metadata -czf ../archives/lib2-0.1.0.tar.gz lib-0.1.0)
D=$(shasum -a 256 archives/lib2-0.1.0.tar.gz | cut -d' ' -f1)
mkdir appr && printf 'module example.org/appr\noak 0.1.0\nrequire example.org/lib 0.1.0 https://example.invalid/lib2-0.1.0.tar.gz sha256:%s\n' "$D" > appr/oak.mod
OAKMODCACHE=$PWD/cache-repack harness download appr archives
# download error: example.org/lib v0.1.0: archive verification failed: api.json does not match the API the module's source exposes
```

So fixing F6(a), adding effects (F2), or any other change to canonical spelling in a later toolchain
makes every archive published earlier uninstallable, and archives published later uninstallable by
earlier toolchains. The canonical type and ABI grammar is a wire format today without being specified,
versioned or frozen.

### F15. Package naming: non-identifier path segments are dead ends, and nothing is internal

**Severity: medium (freeze). Status: CONFIRMED. Head: reproduces; the stdlib case exists only at
df791979.**

```sh
mkdir -p f15/lib/internal/secret f15/lib/my-pkg f15/app && cd f15 && printf 'module example.org/oak-json\noak 0.1.0\n' > lib/oak.mod
printf 'package secret\n\npub token: (): i32 = 7\n' > lib/internal/secret/secret.oak
printf 'package my_pkg\n\npub v: (): i32 = 1\n' > lib/my-pkg/x.oak; printf 'package oak_json\n\npub v: (): i32 = 1\n' > lib/root.oak
printf 'module example.org/app\noak 0.1.0\nrequire example.org/oak-json 1.0.0\nreplace example.org/oak-json => ../lib\n' > app/oak.mod
printf 'package main\n\nimport("example.org/oak-json/internal/secret")\n\nmain: (): i32 = secret.token() - 7\n' > app/main.oak
oak build -o app.out app     # Built app -> app.out
printf 'package main\n\np := import("example.org/oak-json/my-pkg")\n\nmain: (): i32 = p.v() - 1\n' > app/main.oak
oak build -o app.out app     # error[OAK-M0103]: lib/my-pkg/x.oak: package "my_pkg" must be named after its import path segment "my-pkg" (import path example.org/oak-json/my-pkg)
printf 'package main\n\nj := import("example.org/oak-json")\n\nmain: (): i32 = j.v() - 1\n' > app/main.oak
oak build -o app.out app     # error[OAK-M0103]: lib/root.oak: package "oak_json" must be named after its import path segment "oak-json" (import path example.org/oak-json)
```

- The path grammar allows `-`, `.` and a leading digit in a segment; the package clause must equal the
  last segment and must be an identifier. A directory or module whose last segment is `oak-json`,
  `json.oak`, `2fa` can never be imported, and the diagnostic offers no way out. A Go-style `/v2`
  suffix would force `package v2`.
- There is no `internal` rule. At df791979 the standard library registers `net/internal/nettest`
  (`stdlib/source.go`), and a user program importing it and calling `nettest.run` passes `oak vet`.
  Left as is, that package is part of the frozen standard-library surface.
- There are no external test packages: `package calc_test` in `calc_test.oak` is rejected ("package
  clause "calc_test" disagrees with "calc""), so black-box tests of a package's public API must live in
  another directory.

### F16. Import forms: two spellings, two behaviors, and a flat prelude that reserves 76 names in every program

**Severity: medium as a defect, high as a freeze risk. Status: CONFIRMED. Head: reproduces.**

```sh
mkdir f16 && cd f16 && printf 'module example.org/f16\noak 0.1.0\n' > oak.mod
printf 'package main\n\nimport("bytes")\n\nOption: type = Nope | Yep: i32\n\nmain: (): i32 = {\n  a: [2]u8 = [u8(1), u8(2)]\n  bytes.equal(view(&a), view(&a)) ? 0 | 1\n}\n' > main.oak
oak build -o x.out .    # import: declaration "Option" conflicts with a standard library export
printf 'package main\n\nimport(std)\n\nmain: (): i32 = 0\n' > main.oak;      oak build -o x.out .   # Built . -> x.out
printf 'package main\n\nimport("bytes")\n\nmain: (): i32 = 0\n' > main.oak;  oak build -o x.out .   # error[OAK-M0107]: main.oak: import "bytes" is unused
printf 'package main\n\nimport(testing)\n\nmain: (): i32 = 0\n' > main.oak;  oak build -o x.out .   # Undefined symbols for architecture arm64: "_oak_test_host_classify", …
```

- Quoting is irrelevant: `import(bytes)` ≡ `import("bytes")` (qualified) and `import("std")` ≡
  `import(std)` (flat splice). What differs is the path: `std` and `testing` are magic.
- A qualified import still splices the core prelude unqualified. With only `import("bytes")`:
  ```
  Option: type = Nope | Yep: i32            → import: declaration "Option" conflicts with a standard library export
  deque_get: (a: i32): i32 = a              → import: declaration "deque_get" conflicts with a standard library export
  min_heap_push, Result, option_or          → same
  ```
  `stdlib/std.oak` has 76 `pub` declarations (`Option`, `Result`, `Overflow`, `deque_*`, `dlist_*`,
  `id_pool_*`, `min_heap_*`, `intrusive_*`, …). Because Oak has no shadowing, each of them is a name no
  user program may declare, and **adding one after 1.0 breaks every program that uses that name**. The
  message has no diagnostic code and no position.
- `import(std)` with nothing used is accepted; `import("bytes")` with nothing used is `OAK-M0107`.
- `import(testing)` in a normal build ends in a raw linker error (`Undefined symbols for architecture
  arm64: "_oak_test_host_classify" …`), also at df791979 after #826. In a non-test file of a library it
  passes `oak vet`.
- The `OAK-M0102` note still says "only the bootstrap standard library imports std and testing exist
  today" (`compiler/modules.go:1087`).

### F17. `oak clean --modcache` empties whatever directory `OAKMODCACHE` names

**Severity: medium (data loss on a misconfiguration the tool invites, since the variable has no default
and must be set by hand). Status: CONFIRMED. Head: reproduces.**

```sh
mkdir -p f17/projects/thesis && echo data > f17/projects/notes.txt
OAKMODCACHE=$PWD/f17/projects oak clean --modcache     # removed 2 entries from f17/projects
ls f17/projects | wc -l                                # 0
```

`internal/cleancmd/cleancmd.go:53-74` removes every entry with `os.RemoveAll` and checks only that the
path is a directory. That is the specified behavior (`115-tooling.md` §1: "Only an explicit
`$OAKMODCACHE` that is a directory is touched; the tool never guesses a location to delete"); the risk
is an explicit but wrong value. A marker file written by the first download (and required by `clean`)
costs nothing.

### F18. Smaller defects

**Severity: low. Status: CONFIRMED unless marked.**

- `83-modules.md:235-241`: the `replace` paragraph has a sentence spliced into the middle of another
  ("Only the / A target that is a bare standard library package name … / root module's replace
  directives apply."). Lines 255–257 list four admissible `admit` codes, then three.
- `83-modules.md` §4.1 omits the `version` directive (it is in `82-package-semver.md` §6 only).
- `82-package-semver.md:261-267` still says "Until Oak gains an explicit visibility modifier, every …
  declaration is public", contradicting §5 and `83-modules.md` §6.
- The `OAK-M0110` help reads "call a pub function of package … that read a field ofs the value for
  you".
- Importing the root module's own `main` package is reported as `import cycle: example.org/va ->
  example.org/va` rather than "package main cannot be imported" (`OAK-M0103`).
- `oak mod why` ignores test files while `oak mod tidy` counts them, so `why` answers "no package
  imports X" for a path `tidy` keeps.
- A UTF-8 byte-order mark makes the manifest fail with `unknown directive "﻿module"`.
- `link` has no target condition: one path per module regardless of `--target`, so a module cannot
  carry a native archive per architecture. (By reading `modules/manifest.go:247-259`.)
- SUSPECTED: `.oakasm` units are loaded for the root package (`compiler/modules.go:367-392`) and for
  standard-library packages (`:1000-1011`) only, so an imported third-party package cannot ship
  assembler units. A dependency package with a unit and a definition-less declaration would confirm it.
- SUSPECTED: two concurrent `oak mod download` runs for one module both stage and one loses the
  `os.Rename` onto a non-empty directory (`modules/fetch.go:220`). I could not hit the window.
- SUSPECTED: `oak mod pack` output depends on Go's `compress/flate` implementation, so "the same tree
  yields the same digest" holds per toolchain build, not across toolchain versions. Packing one tree
  with two Go releases would confirm it.
- By reading: extraction holds the whole archive in memory twice plus every member
  (`modules/fetch.go:245`, `:286`), up to about 1.5 GiB at the limits.

---

## 4. Freeze risks

Each is a surface that becomes permanent at 1.0. Decision, then recommendation.

1. **What the `sha256:` in a `require` line hashes, and when it is checked.** Today: the bytes of one
   gzip stream, checked once. That ties identity to a compressor, rules out forge tarballs and mirrors,
   and leaves nothing to check a cache or vendor tree against.
   *Recommend:* pin a **content hash of the module tree** with a versioned, length-prefixed,
   domain-separated encoding (for example `oak1:<hex>` over sorted `len(path) path len(content)
   content`), reject symlinks and case-fold collisions when computing it, and verify cache and vendor
   entries against the manifest's pin in `download`, `verify` and, through a cached record keyed by the
   pin, in the build. Keep the URL as a hint.
2. **Version selection across majors.** *Recommend:* at 1.0 fail closed when two requirements of one
   module path differ in major version (and, below 1.0.0, in minor). Coexistence of majors can be added
   later through distinct module paths; silently upgrading across a major cannot be taken back.
3. **The exact-bump rule.** *Recommend:* the computed level is a minimum. Any declared version that is
   the next patch, minor or major at or above the required level passes, and `0.y.z → 1.0.0` is always
   allowed. Compare type-parameter names up to renaming.
4. **`api.json` as a wire format.** *Recommend:* add `"format": 1` and the producing toolchain version;
   specify the canonical type grammar in `82-package-semver.md`; spell every name as `path.Name`; make
   the ABI part symbolic for target-width types; include effects, refinement predicates, tag schemas,
   protocols and theorem statements with status (F2, F3). The download check compares only snapshots of
   the same format and otherwise re-derives or reports "not checked".
5. **The `oak` line.** *Recommend:* required; it is the minimum language version; a toolchain refuses a
   manifest whose `oak` is newer than itself with a message that says so, and only then treats unknown
   directives as errors. Reserve `edition` and `toolchain` now. `oak mod init` writes the toolchain's
   version.
6. **Import spellings and the flat prelude.** *Recommend one form:* `import("path")` with a quoted
   string, plus `alias := import("path")`, sealed, selective and `open`. Remove the bare-identifier
   sugar. Make `testing` an ordinary package resolvable only in `_test.oak` files. For the prelude,
   either cut it to a short documented list (`Option`/`Optional`, `Result`, `Overflow`) and move the
   `deque_*`, `dlist_*`, `id_pool_*`, `min_heap_*`, `intrusive_*` helpers into packages before the
   freeze, or let a user declaration take precedence over a prelude name. Leave `import(std)` outside
   the compatibility promise or remove it.
7. **Package naming.** *Recommend:* keep "package name equals last segment", restrict the last segment
   of an importable path to the identifier grammar and say so in §3.1 and in the diagnostic; reserve the
   `internal` segment (importable only from the subtree rooted at its parent), for the standard library
   too; decide whether `x_test` external test packages exist.
8. **Module boundaries.** *Recommend:* a directory with its own `oak.mod` is not part of the enclosing
   module; `api`, `pack`, `list`, patterns and import resolution stop there (or reject the layout
   outright at 1.0).
9. **`profile` is per module, not transitive.** A `profile strict` root builds against a
   default-profile dependency with an unbounded loop without a diagnostic (confirmed; `oak vet` lists
   the assumption and exits 0). This follows the spec, but a user will read "strict" as a property of
   the program. *Recommend:* keep the semantics, add a root-only directive or flag that requires every
   reached module to be strict, and record profile and `admit` lines in the snapshot so weakening them
   is a visible change.
10. **Cache layout, `.oakdigest`, `vendor/modules.txt`.** Unversioned and, for `modules.txt`, unread.
    *Recommend:* a version line in each; a default cache location; a marker file in the cache root.
11. **Manifest lexical details.** Comments are `//` at line start or after whitespace only; no `#`, no
    quoting, so a `replace` target cannot contain a space; `v`-prefixed versions are accepted (F12); no
    pre-release versions. *Recommend:* write the lexical grammar into §4.1 as implemented, reject `v`,
    and decide on pre-releases before third parties need `1.0.0-rc.1`.
12. **Module path as identity.** With no registry, a path is whatever an archive's manifest claims, and
    the uppercase ban means `github.com/SCKelemen/…` must be written lowercase. That is fine while the
    URL is explicit; it constrains any later path-to-location rule. *Recommend:* state in the spec that
    the first segment is a DNS name controlled by the publisher, so a later index can rely on it.

## 5. Gaps against a 1.0 user's expectations

| Gap | Addable compatibly after 1.0? |
|---|---|
| Transitive, order-independent download with a pin chain (F5) | No: it decides what a `require` line must contain. Gate. |
| A command that adds a dependency: fetch, hash, write the pinned line (`oak mod get p@v url`). `115-tooling.md` §4 records `oak get` as deliberately not provided | Yes, but without it the workflow is copy-paste of a 64-digit hash. Should precede 1.0. |
| A locked mode: the build fails unless every selected module has a verified pin | Yes (new flag). |
| Default module cache directory | Yes, but it changes behavior for everyone; do it before. |
| Registry, proxy, index, checksum database | Yes, if freeze risks 1 and 12 are settled so an index can map path and version to a content hash. Not needed at 1.0. |
| Authentication for private archives (netrc, headers); only anonymous HTTPS today | Yes. |
| Workspaces (several local modules without `replace` in each manifest; only the root's `replace` applies). `115-tooling.md` §4 records `oak work` as "no counterpart yet" | Yes (new file). |
| Pre-release and build-metadata versions | Yes for newer toolchains; older ones reject such manifests. |
| Retraction, deprecation, "outdated" listing | Yes. |
| `oak install path@version`; running a remote tool | Yes. |
| Per-target `link` inputs; assembler units in dependencies | Yes (new directive forms), but modules like the former `lib/rpc` cannot be published without them. |
| External test packages | Yes. |
| A standard-library API baseline and a CI gate on it | Not a language change, but the compatibility promise is unenforceable without it. Gate (needs F1). |
| A "publishing a module" guide and an end-to-end test of pack → host → download → build | Documentation and CI. Should precede 1.0. |

**What has to exist at 1.0 for third parties to publish and consume:** a snapshot that works for every
valid package (F1); a complete and versioned snapshot format (F2, F3, F14); a content-hash pin that is
enforced beyond the first download (F4); transitive download (F5); a major-version rule (F8); a checked
`oak` line (F9); one documented publishing path that is exercised in CI. A registry is not required if
the `require` line keeps its URL.

## 6. Debt and maintainability

- **No in-repository consumer.** At df791979 no committed manifest uses `require`, `replace`,
  `version`, `link`, `framework`, `profile`, `steady` or `admit`. The loader instead special-cases
  standard-library package names to link `liboaknet.a` (`compiler/modules.go`, +11 lines in
  `b3da74ac`), bypassing the `link` directive.
- **Tests cover each command once, on the happy path.** `internal/modcmd`, `internal/listcmd` and
  `internal/pkgargs` have no test files of their own; `main_test.go` (`TestModCommandsEndToEnd`,
  `TestModAPIPackageAndSnapshotFileDiff`) runs every subcommand except `download` at least once. No
  test covers a dependency that has a dependency, a pin that disagrees with a cache entry, vendoring a
  module with `link` inputs, a vendored version that differs from the required one, a struct with a
  `string` field in a snapshot, or a sealed member whose type names another package's sum type.
- **`api-snapshot.yml` gates little.** It runs `go test ./compiler ./parser ./packageapi -run
  'TestAPISnapshot|TestParser_FunctionReceiver'`: seven compiler tests and the parser's receiver test.
  The pattern matches nothing in `./packageapi` and none of the module-level tests
  (`TestModuleAPISnapshot…`, `TestCheckSealedCompatibility`, `TestPackRoundTripsThroughDownload`); those
  run only in the sharded main workflow. It compares against no stored baseline.
- **Five tree walks with five filters.** `Pack` (all non-hidden files), `copyModuleTree` (`.oak`,
  `oak.mod`, `api.json`), `ModulePackages`, `pkgargs.packagesUnder`, `TreeHash` (all regular files
  including hidden). F11 and part of F13 are the disagreements. One shared "files of a module" function
  would remove them.
- **Manifest reading is repeated** in `modcmd.readManifest`, `ModulePackages`, `Vendor`,
  `RequirementGraph`, `TryReplacement` and the loader, with different size checks.
- **Duplicate version ordering:** `modules.Less` and `compiler.versionLess`.
- **`RequirementGraph` is not what the build does.** It follows the *required* version of each module,
  first seen wins, ignores `vendor/`; `Vendor` and `graph` are built on it.
- **`oak mod tidy` parses without the layout pass** (`parser.New(scanner.New(text))`,
  `compiler/module_tidy.go:176`), the loader with it (`compiler/modules.go:826`).
- **The Lean dependency.** The laws of `83-modules.md` §12 and `82-package-semver.md` §3 are proved in
  `spec/lean/Oak/Modules.lean` (964 lines, 59 theorems), `ModulesRefinement.lean` (8) and `Semver.lean`
  (27). The Go procedures are a hand-maintained transliteration checked by randomized Go tests; nothing
  mechanical ties them to the Lean definitions, and `spec/oak/` has no modules or semver file.
  *What a native replacement needs:* (a) the procedures in Oak (about 780 lines of Go: `mangle.go`,
  `order.go`, `version.go`, `lookup.go`, `semver.go`, `module.go`); (b) their laws as `theorem`s.
  Fixed-width instances already decide natively: a two-requirement version-selection law over records
  of three `u32` is "decided … at the bit level (611449 BDD nodes; the Oak solver)". The real laws
  quantify over strings, lists and graphs (escape injectivity, Kahn ordering, selection over any
  requirement list), and there `oak prove` answers "open …: parameter xs: []u8 is not a finite scalar,
  enum, or record type; stated for Lean". So the missing piece is an induction rung over views and
  lists, or bounded-length statements with a justified small-scope bound.

## 7. Recommended work items

| ID | Title | Why | Acceptance criterion | Size | Priority | Depends on |
|---|---|---|---|---|---|---|
| MP-01 | Make the API snapshot total over valid packages | F1 | `oak mod api` succeeds for every package that passes `oak vet`: new table test over the 17 field kinds of F1 (private and opaque structs included); a CI step snapshots every standard-library package | M | P0 | — |
| MP-02 | Put effects, refinements, tag schemas, protocols and theorems in the snapshot and classify them | F2, F3; question 5 | Probes 05–07 and the F3 edits classify `major`; `82-package-semver.md` §1–2 list the new rows; `semver_laws_test.go` covers them | L | P0 | MP-01 |
| MP-03 | Version and specify `api.json`; spell all names as `path.Name` | F6a, F14 | `"format"` field present; no `__` in any snapshot of `examples/modules` or the stdlib; `TestCheckSealedCompatibility` gains a cross-package sum parameter; a fixture archive with a pinned golden `api.json` fails CI on an unversioned spelling change | M | P0 | MP-01 |
| MP-04 | Content-hash pins enforced after the first download | F4, F13 | Tests: a cache entry whose record disagrees with the manifest pin makes `download` refetch or fail and `verify` exit 1; `verify` exits 1 for an added symlink, for the two-tree collision of F4, and covers selected transitive and vendored modules | M | P0 | question 1 |
| MP-05 | Transitive, order-independent `oak mod download` | F5 | A→B→C on a fresh cache succeeds for any `require` order, through `modcmd.download` with an injectable client and `httptest` TLS; exit 1 listing requirements with no source; `tidy --write` never breaks a later fresh-cache download; pack refuses or strips `replace` | M | P0 | MP-04 |
| MP-06 | Major-version rule in selection | F8 | `TestSelectRejectsMajorSkew`; the F8 reproduction fails with `OAK-M0112` naming both requirements | S | P0 | question 2 |
| MP-07 | Minimum-bump rule, 1.0.0 promotion, alpha-equivalence | F7 | `0.5.0 → 1.0.0` accepted; a declared major over a required patch accepted; probe 11 classifies `patch`; Lean or native laws updated | S | P0 | question 3 |
| MP-08 | Checked `oak` line and forward-compatible manifest errors | F9 | `oak 99.0.0` → `OAK-M0112` "requires oak ≥ 99.0.0, this is …"; `oak mod init` writes the toolchain's language version; `edition`, `toolchain` reserved | S | P0 | question 4 |
| MP-09 | One import form; prelude collision policy; `testing` only in tests | F16 | Spec §3.2 lists one path spelling; the five collision probes of F16 either build or report a coded diagnostic with a position; `import(testing)` in `oak build` gives an `OAK-M` diagnostic | M | P0 | question 6; stdlib package cut |
| MP-10 | `internal` rule and identifier-only package segments | F15 | Importing `…/internal/x` from outside its parent subtree is `OAK-M0102` (stdlib `net/internal/nettest` included); `oak mod init example.org/oak-json` warns or the loader explains the rule | S | P0 | question 7 |
| MP-11 | Nested `oak.mod` is a boundary | F10 | `api`, `pack`, `list` on the F10 tree exclude `tools/`; the outer import of `tools/gen` is `OAK-M0102` | S | P0 | question 8 |
| MP-12 | Vendor consistency and completeness | F11 | Loader reports "inconsistent vendoring" when `modules.txt` disagrees with the selected version; vendoring a module with `link` builds; `verify` and `graph` read `vendor/`; tests for a `link` dependency and for a changed version | M | P0 | MP-04 |
| MP-13 | Reject or normalize `v`-prefixed versions | F12 | `version v1.2.3` is a manifest error (or stored as `1.2.3`); pack → download round-trip test | S | P0 | — |
| MP-14 | Default cache directory and guarded `clean --modcache` | F5.6, F17 | `oak mod download` works with `OAKMODCACHE` unset; `clean --modcache` refuses a directory without the cache marker | S | P0 | — |
| MP-15 | Standard-library API baseline gate | F1 | Per-package snapshots for the v1 package cut are committed; `api-snapshot.yml` runs `oak mod diff` against them and fails on an unreviewed major | S | P0 | MP-01, MP-02 |
| MP-16 | Archive interoperability | F13 | `pax_global_header` and `._*` members are skipped; case-fold collisions and duplicate members are rejected; hidden and `vendor` members are not extracted; tests for each | S | P1 | — |
| MP-17 | `oak mod get <path>@<version> <url>` and pin-preserving `edit` | F5.4 | The command downloads, verifies and writes the five-field `require`; `edit --require` keeps or refuses to drop an existing pin | S | P1 | MP-05 |
| MP-18 | Dogfood a pinned dependency in CI | Debt | A two-module fixture is packed, served over local HTTPS, downloaded and built in a workflow | S | P1 | MP-05 |
| MP-19 | Honest `compat`/`upgrade`, `why` with tests, `graph` with selected versions | F6b, F18 | `upgrade` on a module without sealed imports prints "no sealed imports; run oak mod try" and no `require` line | S | P1 | — |
| MP-20 | Spec and message repairs | F18 | The listed paragraphs and messages are corrected; §4.1 documents the lexical grammar and `version` | S | P1 | — |
| MP-21 | State the module and SemVer laws in Oak | Direction | `spec/oak/modules.oak` holds the procedures and laws; finite laws are `decided`; list-quantified ones are tracked as `open` until an induction rung exists | L | P1 | prover work |
| MP-22 | Workspaces, pre-release versions, private-archive auth, per-target `link`, dependency `.oakasm`, registry or index | Gaps | Separate designs | XL | P2 | — |

## 8. Open questions for the maintainer

1. **Does the pin hash the archive bytes or the module's content?** Recommended: content (freeze risk
   1). It is the one change that fixes mirrors, forge tarballs, cache and vendor verification together.
2. **May a build contain two majors of one module, and if not, what happens on a conflict?**
   Recommended: no; fail closed at 1.0.
3. **Is the computed SemVer level an exact requirement or a minimum?** Recommended: a minimum, with
   `0.y.z → 1.0.0` always allowed.
4. **Is the `oak` line a minimum language version that toolchains enforce?** Recommended: yes, and
   required.
5. **Are theorems, refinements and effects part of a module's API and SemVer?** Recommended: yes
   (F3): weakening or removing is major, a status regression is major, adding is minor; consumers
   re-run the native deciders on download.
6. **Does `import(std)` survive 1.0?** Recommended: no, or outside the promise; qualified packages only,
   with a short, frozen core prelude.
7. **Is `internal` a reserved path segment, for the standard library as well?** Recommended: yes, before
   `net/internal/nettest` ships in a release.
8. **Is a nested `oak.mod` a boundary or an error?** Recommended: an error at 1.0 (simplest to relax
   later).
9. **Should `profile strict` be able to demand strict dependencies?** Recommended: add an opt-in
   root-only directive; keep the per-module default.
10. **Is a registry or index in scope for 1.0?** Recommended: no; URL-pinned content hashes, with the
    path's first segment specified as a publisher-controlled DNS name so an index can follow.
11. **Should `oak mod` keep both `compat`/`upgrade` (sealed, snapshot-based) and `try` (build-based)?**
    Recommended: yes, but `upgrade` must refuse to recommend when the module has unsealed imports of the
    dependency, and say to run `try`.

## Outside my scope

- A qualified constant cannot size an array: `buf: [api.LIMIT]u8` fails to parse ("unexpected ']':
  nothing is open here"). Syntax reviewer.
- `oak build` and `oak prove` print raw C compiler warnings for valid programs (for example
  `program.c:504:16: warning: self-comparison always evaluates to true` for a theorem `x + u8(0) == x`),
  at df791979 as well. Backend or CLI reviewer.
- Informational diagnostics from the testing prelude carry no file name (`info[OAK-T0701]: 169:37: …`).
- For the coordinator: an untracked zero-byte file `a.o` was present in the pinned worktree
  `$REPO` at 00:10 on Nov 29 and gone again by 00:37. I did not create or
  remove it (my commands in `$REPO` were `git`, `grep`, `sed`, `cat` only); some session writes into
  the snapshot from time to time.
- `origin/specification` moved twice during the review. `$OAK_HEAD` is 40d236d3; the three later
  commits (`b3da74ac`, `928f58cd`, `df791979`) are covered here only through the CLI I built in scratch.

---

## Appendix A. `oak mod` subcommands

None is a stub. "Caveat" lists behavior a user would not expect.

| Command | Works | Caveats |
|---|---|---|
| `init <path> [dir]` | yes | Writes `oak 0.1.0` literally (F9). Accepts a last segment that can never be a package name (F15). |
| `download [dir]` | first level only | No default cache; root manifest only; order-sensitive; silent on unpinned requirements; `cached` without checking the pin (F4, F5). HTTPS only, anonymous. |
| `tidy [-w] [dir]` | yes | Calls a transitive pin "unused" and removes it; writes unpinned lines from the cache (F5). Syntactic, includes test files. |
| `edit …` | yes | `--require` drops an existing URL and digest; no flag sets them; exit 2 with no flags. |
| `graph [dir]` | partly | Follows required, not selected, versions; ignores `vendor/` (F11). |
| `why <path> [dir]` | yes | Ignores test imports; exit 1 when nothing imports the path. |
| `vendor [dir]` | for pure-Oak dependencies | Drops everything but `.oak`, `oak.mod`, `api.json`; no version check on use (F11). |
| `verify [dir]` | weakly | Compares the cache to its own record, not to the manifest (F4); `missing` for vendored trees; `unrecorded` for hand-populated entries. |
| `api [dir]` / `--package` | for integer-only structs | F1; mangled names (F6); incomplete (F2, F3); includes nested modules' packages (F10). |
| `diff prev [dir\|file]` | where `api` works | Conservative: everything but an addition is major. |
| `bump prev [dir\|file]` | where `api` works | Exact rule (F7). |
| `compat snap [dir]` | sealed imports only | False incompatibility and vacuous success (F6). |
| `pack […] [dir]` | where `api` works | Packs `replace` lines (F5.5), nested modules (F10), every non-hidden file (no ignore list); default output goes to the working directory. |
| `upgrade snaps…` | sealed imports only | Recommends the highest version when nothing is sealed (F6). |
| `try path dir` | yes | — |

## Appendix B. `oak.mod` grammar as implemented (`modules/manifest.go:114-286`) against the spec

Lexical: at most 1 MiB; split on `\n` (a trailing `\r` is trimmed); a `//` at the start of the line or
after a space or tab starts a comment; fields are split on whitespace; no quoting, no continuation, no
block form; a byte-order mark is an error.

| Directive | Implemented | Spec (`83` §4.1 unless noted) | Difference |
|---|---|---|---|
| `module <path>` | once; path grammar; dotted first segment | same | — |
| `oak <version>` | at most once; optional; `MAJOR.MINOR.PATCH`, leading `v` accepted; never read | "informational in v1" | `v` prefix undocumented; no check (F9) |
| `version <version>` | at most once; same grammar; stored verbatim | `82` §6 only | missing from §4.1; `v` breaks install (F12) |
| `require <path> <version>` | unique per path; not a stdlib path | same | — |
| `require <path> <version> <https-url> sha256:<64 hex>` | URL needs scheme `https`, a host, no userinfo; hex case-insensitive | §4.4 | — |
| `replace <path> => <target>` | unique; one token; needs a matching `require` unless the target is a bare lowercase identifier | same, but the paragraph is garbled | spaces in paths impossible |
| `profile default\|strict` | at most once | same | — |
| `steady <package-path> <function>` | repeatable, duplicates fail | same | — |
| `admit <code>` | `OAK-B0110`, `OAK-B0122`, `OAK-D0102`, `OAK-D0103` | lists four, then three | spec inconsistent |
| `link <path>.a\|.o` | relative slash path, no `.`/`..`/empty segment, no `:` or `\` | §4.6 | no target condition |
| `framework <Name>` | identifier | §4.6 | — |
| anything else | `unknown directive` | "fail closed" | no forward compatibility (F9) |

Versions: digits only, no leading zeros, no pre-release or build metadata. Selection: maximum per path
over all reached manifests (`modules/version.go`). Location order: `vendor/` (any version), root
`replace`, `<cache>/<path>@v<version>`.

## Appendix C. API-edit probes (`oak mod diff` against a 1.0.0 baseline)

Baseline package: constant, struct, semantic record, opaque struct, sum, generic struct, interface,
method, generic function, functions with `effects`, `forbids` and an effect row. Script:
`probes/modules-packages/sv/probe.sh`.

| # | Edit | Expected | Actual | |
|---|---|---|---|---|
| 01 | remove a `pub` function | major | major | ok |
| 02 | change a parameter type | major | major | ok |
| 03 | add a field to a `pub` semantic record | major | major | ok |
| 04 | add a field to a `pub` struct | major | major | ok |
| 05 | widen a declared `effects` clause | major (spec) | **patch** | wrong |
| 06 | drop a `forbids` promise | major (spec) | **patch** | wrong |
| 07 | widen the effect row of a function-typed parameter | major (type change) | **patch** | wrong |
| 08 | make a `pub` struct opaque | major | major | ok |
| 09 | make an opaque type transparent | major (kind change; minor would be defensible) | major | ok |
| 10 | change the representation of an opaque type | patch | patch | ok |
| 11 | rename a type parameter (`T` → `U`) | patch | **major** | wrong |
| 12 | add a type parameter | major | major | ok |
| 13 | change a constant's value | patch (value is not API by spec) | patch | ok |
| 14 | change a constant's type | major | major | ok |
| 15 | add a variant to a `pub` sum | major | major | ok |
| 16 | reorder the variants of a `pub` sum | major | major | ok |
| 17 | reorder the fields of a `pub` struct | major (layout) | major | ok |
| 18 | reorder the fields of a `pub` semantic record | patch | patch | ok |
| 19 | rename a parameter | patch | patch | ok |
| 20 | add a `pub` function | minor | minor | ok |
| 21 | make a `pub` function private | major | major | ok |
| 22 | change a return type | major | major | ok |
| 23 | add a method to a `pub` interface | major | not probed (I did not find the multi-method syntax) | — |
| 24 | change only a body | patch | patch | ok |
| 25 | change a private signature | patch | patch | ok |
| 26 | parameter `[]u8` → `[*]u8` | major | major | ok |
| 27 | add a `pub` method | minor | minor | ok |
| 28 | remove a `pub` method | major | major | ok |
| 29 | change a struct field's type | major | major | ok |
| 30 | add an `export("sym")` marker | minor or major | major | ok (conservative) |
| V1 | body now reaches a syscall (inferred effect) | major: clients with `forbids` stop building | **patch** | wrong (F2) |
| V2 | tighten a refinement predicate | major | **patch**; client traps | wrong (F3) |
| V3 | remove a `pub` tag schema | major | **patch**; client fails to build | wrong (F3) |
| V4 | make a `pub` tag schema private | major | **patch** | wrong (F3) |
| V5 | replace a `pub` theorem by a false statement | unspecified; should be major | **patch** | gap (F3) |
| V6 | remove a `pub` protocol | major | **patch** | wrong (F3) |
| V7 | strengthen an `assert` in a `pub` function | unspecified ("a contract is an assert") | patch | gap |

## Appendix D. The harness

Source: `probes/modules-packages/harness/main.go`,
a separate Go module with `replace github.com/SCKelemen/oak => <source tree>` (nothing is written into
the repository). Its core:

```go
type fileTransport struct{ root string }

func (t fileTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	data, err := os.ReadFile(filepath.Join(t.root, filepath.Base(req.URL.Path)))
	if err != nil {
		return &http.Response{StatusCode: 404, Body: io.NopCloser(bytes.NewReader(nil)), Request: req}, nil
	}
	return &http.Response{StatusCode: 200, Body: io.NopCloser(bytes.NewReader(data)), Request: req}, nil
}

// harness download <module-dir> <archive-dir>
fetcher := &modules.Fetcher{
	Client: &http.Client{Transport: fileTransport{os.Args[3]}},
	Cache:  os.Getenv("OAKMODCACHE"),
	Log:    func(format string, args ...interface{}) { fmt.Printf(format+"\n", args...) },
	Verify: compiler.VerifyArchiveAPI,          // the same hook internal/modcmd/deps.go installs
}
err := fetcher.Download(context.Background(), manifest)

// harness extract <archive> <dir>   → modules.ExtractTarGz(data, dir)
// harness treehash <dir>            → modules.TreeHash(dir)
```

It differs from `oak mod download` only in the transport. Crafted archives were generated by
`probes/modules-packages/tarlab/mk.py`.
