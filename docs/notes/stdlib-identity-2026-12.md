# Standard library identity: core prelude and compatibility aliases

Date: 2026-12-08

## Problem

`import(std)` spliced flattened copies of library packages into the program
while `import("strings")` loaded the same source as a qualified package with
mangled internal names. The two copies were distinct nominal types, so a
value built through one spelling did not type-check through the other
(`OAK-T1101`), and fluent lowering looked for a package that the flat import
had not loaded (`OAK-M0118`). The qualified loader also spliced all of
`std.oak` as the prelude, which reserved unrelated names such as `ring_push`
(`OAK-T1003`).

## Design

- `stdlib/core.oak` is the only unqualified prelude a qualified package
  loads: `Option`/`Optional`, `Result`, `Ordering`, and `Overflow`.
- `stdlib/std.oak` remains the legacy flat prelude of `import(std)`. It is
  no longer the core a qualified import sees.
- `stdlib.FlatAliases` derives, for every package with a flat view, the
  correspondence between each flat declaration and the qualified
  declaration it was derived from. The derivation pairs declaration lists
  in source order; `array_list` drops its `Error` declaration in the flat
  view and is special-cased. A stdlib test asserts the alias table covers
  every flat declaration. Aliases are derived per package, so importing
  one package does not flatten the whole library.
- `FlatAliasCompatible` gates which packages actually switch to aliases.
  `array_list` is excluded for now: its flat view retags the package's
  narrow `Error` as the legacy `CollectionError`, so a plain alias would
  change the result type of every operation. It keeps the old flat
  declarations until a compatibility wrapper or conversion exists.
- When the loader has a qualified package, `SplicedPackages` omits that
  package's part of the flat splice. The compiler then rewrites flat
  references in the remaining prelude and in the root package to the
  package's internal names (`flatCompatibilityAliases` /
  `rewriteFlatAliases`). This is a compiler-level binding alias, not a
  source-level nominal alias: the language's `Name: type = Other` form is
  itself a new nominal type and cannot express the required identity.
- `ModuleInfo.LibraryNames` includes every loaded package's flat aliases so
  generated sugar (fluent builder calls, derived codecs, text literals)
  resolves to the canonical declarations. With `import(std)` alone, names
  that no loaded package owns remain flat; with qualified imports alone,
  a name whose package was not imported still fails closed with the
  import-to-add diagnostic.
- Alias rewriting is deliberately conservative: a name the program
  declares or binds anywhere is left alone, matching the existing rule for
  generated library sugar. A local binder therefore keeps its local
  meaning, at the cost of not aliasing that spelling elsewhere in the same
  compilation.

### Core dependencies removed

Qualified packages used to rely on helpers in the old `std.oak` prelude.
Those helpers now live with their consumers so the core can stay small:

- `bytes.range_fits` carries the non-wrapping range predicate
  (`range_fits_impl`), used by `endian` and `slices` through their own
  private copies (foundation leaves must import nothing).
- `strings` carries a private `text_option_or` in place of the prelude's
  `option_or`.

## What is verified

The vertical slice covers `strings` (`TextBuilder`, `text_builder`,
`append_text`, `finish_text`, `text_result_value`), `bytes`
(`RangeError`, `range_fits`, `equal`, `compare`, and the flat
`ByteRangeError` / `bytes_*` spellings), and `host` (qualified-only names
under both import styles). The probes `mixedstd.oak`, `mixedstd2.oak`,
`mixedstd3.oak`, `mixedstd5.oak`, `mixedstd6.oak`, `mixedstd7.oak`,
`qualifiedbuilder.oak`, `stringsdoc.oak`, `prelude_conflict.oak`,
`prelude_conflict2.oak`, `prelude_conflict3.oak`, and `slicepkg.oak`
compile and run. Regression tests are in
`compiler/e2e_stdlib_identity_test.go`, with alias-coverage and core-content
tests in `stdlib/aliases_test.go`.

## Remaining migration inventory

The alias machinery is generic, but only the slice above has end-to-end
coverage. The following flat-prelude parts still need per-package
verification (compile/run under `import(std)`, qualified-only, and both
together), then removal of their duplicate flat implementations once the
compatibility path is trusted:

- `std.oak` legacy helpers (rings, intrusive lists, heaps, deques, ID pool,
  binary result helpers, `index_range_fits`, `option_or`) — no qualified
  package owns these yet; they remain flat-only and are not loaded by
  qualified imports.
- `array_list` needs a compatibility wrapper (or a deliberate signature
  migration) before it can alias: its flat operations return
  `CollectionError`, while the qualified operations return the narrower
  `array_list.Error`.
- `bitset`, `endian`, `utf8` (table + scalar), `strconv`, `buffer`,
  `causal_frontier`, `unicode`, `json`, `filters`, `hash_table`,
  `bitset_algebra`, `encoding`, `sort`, `varint`, `random`, `url`, `uuid`,
  `path`, `grapheme`, `float`, `normalize`.
- `bytes` and `strings` have the alias path in place; the remaining work is
  broadening the tests across their full exported surfaces and removing the
  flat copies once no consumer relies on the `import(std)`-only behavior.

Library-only packages (`host`, `math`, `time`, `crypto/*`, and the rest of
the qualified-only set) have no flat declarations, so they need no
identity aliasing. They still need their qualified names to stay out of
the unqualified namespace, which the core-only prelude now guarantees.