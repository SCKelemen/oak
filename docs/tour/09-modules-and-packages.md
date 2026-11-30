# 9. Modules and Packages

Oak organizes code into **packages** (directories of `.oak` files sharing a
namespace) grouped inside **modules** (versioned trees rooted at `oak.mod`).
Visibility is explicit (`pub`), types can be exported opaquely (`pub(opaque)`),
and imports can be sealed to an explicit signature.

## The `oak.mod` manifest

A module root contains an `oak.mod` file declaring the module path, language
version, minimum dependency versions (minimal version selection, no lock file),
optional local `replace` paths, discipline profile, and steady-state entry
points:

```oak-mod
module example.com/hello
oak 0.1.0
require example.com/mathutil 1.2.0
replace example.com/mathutil => ../mathutil
profile strict
steady example.com/hello/server handle_request
```

Every subdirectory below `oak.mod` that holds `.oak` files is a package whose
import path is `<module-path>/<subdir>` and whose `package` clause matches the
final directory segment (`package server`).

## Imports, `pub`, and `pub(opaque)`

Declarations are private to their package unless marked `pub` — Oak never
infers visibility from capitalization. `pub(opaque)` on a type exports its
**name** while keeping its fields or variants private to its declaring package.

Imports sit at the top of a file and are qualified by default (`bytes.equal`).
You can also rename an import (`b := import("bytes")`), import specific names
(`{ equal } := import("bytes")`), or define an internal package inline with a
nested `module` block:

```oak
package main

module geometry {
  // Exported by name only: callers cannot read .x/.y or construct Point { ... }.
  pub(opaque) Point: type = struct {
    x: i32
    y: i32
  }

  // Private helper: unreachable outside geometry.
  abs_i32: (v: i32): i32 = v < 0 ? 0 - v | v

  pub make: (x: i32, y: i32): Point = Point { x: x, y: y }
  pub manhattan: (p: Point): i32 = abs_i32(p.x) + abs_i32(p.y)
}

main: (): i32 {
  p: geometry.Point = geometry.make(-20, 22)
  geometry.manhattan(p) == 42 ? 0 | 1
}
```

Attempting to read a field or construct a literal of a `pub(opaque)` type
outside its package fails with `OAK-M0110`:

```oak reject=OAK-M0110
package main

module geometry {
  pub(opaque) Point: type = struct { x: i32, y: i32 }
  pub make: (x: i32, y: i32): Point = Point { x: x, y: y }
}

leak_x: (): i32 {
  p: geometry.Point = geometry.make(1, 2)
  p.x
}
```

## Sealed imports

A **sealed import** constrains an imported package to an explicit record-shape
signature `alias: { ... } = import(...)`. Through the sealed alias:

1. Only members listed in the signature are visible.
2. Every listed member must be exported by the package with the exact declared
   type (no implicit widening or narrowing).
3. Abstract type members (`Key: type`) become fresh nominal opaque types at
   the import boundary.

```oak
package main

b: { equal: ([]u8, []u8) -> Bool, has_prefix: ([]u8, []u8) -> Bool } = import("bytes")

main: (): i32 {
  msg: []u8 = str_bytes("oak-modules")
  same: Bool = b.equal(str_bytes("oak"), str_bytes("oak"))
  pref: Bool = b.has_prefix(msg, str_bytes("oak-"))
  (same && pref) ? 0 | 1
}
```

Accessing an exported member that the signature omitted (`b.find` here) is
rejected with `OAK-M0109`:

```oak reject=OAK-M0109
package main

b: { equal: ([]u8, []u8) -> Bool } = import("bytes")

bad_call: (): Bool {
  b.find(str_bytes("oak"), u8(97)) ?
    | .Some(_) => true
    | .None => false
}
```

## Inspecting packages and managing API versions

Oak's module tooling tracks public APIs directly from `pub` declarations and
checked snapshots, enforcing exact semantic version bumps offline:

```sh
# Inspect packages and public documentation.
oak list ./...
oak list --deps .
oak list std
oak doc bytes
oak doc bytes.equal

# Create and maintain oak.mod.
oak mod init example.com/hello
oak mod tidy -w

# Snapshot public APIs, classify semver changes, and verify compatibility.
oak mod api -o api.json .
oak mod diff old-api.json api.json
oak mod bump old-api.json api.json
oak mod compat dep-api.json .

# Package a module archive with its verified api.json, and fetch pinned requires.
oak mod pack -o hello-0.1.0.tar.gz .
oak mod download .
```

The compiler itself never performs network access: `oak mod download` verifies
the pinned SHA-256 digest and embedded `api.json` into `$OAKMODCACHE` before
extracting, and `oak mod vendor` copies dependencies into `vendor/` for fully
self-contained offline builds.

---

Previous: [Chapter 8: Effects and Discipline](08-effects-and-discipline.md) ·
Next: [Chapter 10: Testing](10-testing.md)
