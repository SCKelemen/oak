# Local test runner

`go run ./tools/localtest` runs the repository's Go tests on one machine in
parallel, and with `--changed` runs only the tests a change affects.

The compiler and root packages hold most of the tests and run them one after
another inside a single test binary, so a plain `go test ./...` takes hours.
CI splits them into fixed shards across machines
(`.github/scripts/compiler_shards.py`, `package_shards.py`). This tool does
the same on one machine, with chunks sized from measured durations.

```sh
go run ./tools/localtest                          # every test, in parallel
go run ./tools/localtest --changed                # tests affected since origin/specification
go run ./tools/localtest --changed --list         # print the plan, run nothing
go run ./tools/localtest --changed --base HEAD~1  # measure the change from another revision
go run ./tools/localtest ./compiler --run 'TestE2EStdlibCrdt'
go run ./tools/localtest --jobs 12 --race --lean
```

## How a run works

1. Each selected package's test binary is built once (`go test -c`).
2. Each binary lists its tests, examples and fuzz seed targets.
3. The tests of a package are packed into chunks of about equal duration,
   using the durations of the previous run (a test never seen counts as two
   seconds). A test longer than the target runs alone.
4. Chunks run as separate processes, `--jobs` at a time (default: half the
   CPUs), longest first, each in its package's directory as `go test` does.
5. Every top-level test must report. A test that fails, or that started and
   never reported because the process panicked or hit `--timeout`, is listed
   with the chunk's log file. A test the binary never ran is an error too.

Binaries, logs and timings live under the user cache directory
(`oak-localtest/<hash of the checkout path>`), so a run leaves the tree
clean and worktrees do not share state.

Tests run in a different order and in different processes than under
`go test`. A test that passes here and fails there, or the reverse, depends
on another test's side effects; that is a bug in the test.

`--race` builds with the race detector, as CI does; it is off by default
because it is several times slower. `--lean` adds `lake build` in
`spec/lean` as one more job.

## What `--changed` selects

The change is every file that differs from the merge base with `--base`,
committed or not, plus untracked files. Rules, from sound to heuristic:

1. **Go source.** A non-test Go file, or a file a package embeds, changes
   that package. Every test of every package that depends on it runs, test
   imports included. A change to the compiler therefore runs everything.
2. **Go test files.** A changed test file selects the tests it declares and
   every test that reaches one of its declarations through the package's test
   files (a helper, a table, a fixture type). A changed `TestMain` or `init`
   selects the whole package.
3. **Library-only stdlib packages.** For a `stdlib/*.oak` file of a package
   that the flat prelude does not include (read from `stdlib/source.go`), the
   tests selected are those whose source holds `import("<package>")`, the
   package's name as a table entry, or the path of an example or benchmark
   directory that imports it. Packages that import the changed one count as
   changed too. Example directories that no Go test names are run with
   `oak test`, or with `oak vet` when they hold no Oak tests. A file of the flat prelude, or one a flat-prelude package
   imports, falls back to rule 1.
4. **Other files** (docs, examples, golden files). The tests selected are
   those whose source names the file's path or one of its parent
   directories (top-level directories excepted: too many tests name them). A file no test names is reported as such.
5. **Lean.** A changed `.lean` file adds `lake build`.

Rules 3 and 4 read test source, not what a test executes: a test that
reaches a package only through generated code or another program's import
is missed. `--changed` is the fast check while working; the full run is the
gate before landing.
