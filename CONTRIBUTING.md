# Contributing to Oak

Thank you for contributing to Oak. Oak prioritizes **correctness, performance,
and simplicity** ([docs/spec/00-constitution.md](docs/spec/00-constitution.md)):
every behavioral change pairs its normative specification, implementation,
automated tests, and — where applicable — formal verification evidence.

## 1. Prerequisites and local build

Oak's bootstrap compiler is written in Go. Check `go.mod` for the pinned
toolchain (currently **Go 1.27.1**) and ensure a host C compiler (`cc`) is
available.

```sh
git clone --branch specification https://github.com/SCKelemen/oak.git
cd oak
go build -o build/oak .
./build/oak version
```

Optional tools used by specific test suites:

- **Lean 4** (`elan` / `lake`) matching `spec/lean/lean-toolchain` — formal
  specification and extracted proof checks
- **Zig** and **Wasmtime** — `wasip1/wasm32` and `core/wasm32` tests
- **QEMU** (`qemu-aarch64`, `qemu-riscv64`) — foreign Linux execution sweeps
- **Java + TLC** — TLA+ protocol refinement checks

Tests that depend on optional external tools skip locally when absent unless
their `OAK_REQUIRE_*=1` CI environment variable is set.

## 2. Running tests

Run targeted package tests while iterating, then run the broader suites before
opening a pull request:

```sh
# Fast targeted test run for a single package
go test ./typechecker ./borrowchecker

# Race detector on LSP and concurrency-sensitive packages
go test -race ./lsp/...

# Short repository pass (skips expensive corpora and emulator sweeps)
go test -short -timeout 30m ./...

# Full local Go test suite (compiler package requires an explicit timeout)
go test -timeout 90m ./...

# Formal Lean 4 models and proofs
(cd spec/lean && lake build)
```

### Golden tests and Lean extractions

- **Golden C emission & checker corpus:** run `go run ./cmd/verify_golden` to
  verify golden fixtures; regenerate intentional golden changes with
  `go run ./cmd/generate_golden` (inspect every diff carefully).
- **Extracted Lean modules:** several Go tests compare compiler-extracted Lean
  output against checked-in files under `spec/lean/`. To regenerate after an
  intentional semantics or extraction change, run the relevant test with
  `OAK_LEAN_EXTRACT_UPDATE=1`, then verify with `(cd spec/lean && lake build)`.

## 3. Mechanical repository gates

The test suite enforces several cross-cutting invariants across code and
documentation. Expect CI to fail if any of these drift:

| Test | Location | What it enforces |
| --- | --- | --- |
| `TestStatusFeatureInventoryIsClosed` | `compiler/status_inventory_test.go` | Locks the 199-row inventory and columns 1–6 (`cells[:7]`) of `docs/spec/STATUS.md`. Update column 7 (evidence/notes) freely; change claimed status columns or add rows only with evidence review and a matching inventory update. |
| `TestCodeRegistry` | `diagnostic/registry_test.go` | Every `OAK-XNNNN` diagnostic code in Go code, `docs/spec/*.md`, `docs/*.md`, `book/`, `stdlib/*.md`, and diagnostic corpora must match the registry in `docs/spec/15-diagnostics.md` §2.1. |
| `TestSpecTablesAreRectangular` | `docs_tables_test.go` | Every Markdown table in `docs/spec/*.md` must have identical column counts on all rows (escape literal `\|` inside cells). |
| `TestDocsCLICoversAllRegisteredCommands` & `TestDocsREADMECommandsValid` | `docs_cli_test.go` | Every registered `oak` command, `oak mod` subcommand, and `oak env` variable must appear in `docs/cli/README.md`, and every `oak` command/flag shown in `README.md` must be valid. |
| `TestDocsTour*` & `TestDocsProving*` | `docs_tour_test.go`, `docs_proving_test.go` | Every Oak code block in `docs/tour/` compiles/runs/proves/rejects as tagged, and every theorem in `docs/proving/` matches its live `oak prove` verdict. |
| `TestVSCodeExtensionManifestAndGrammars` | `editors_config_test.go` | Validates `editors/vscode/package.json` and ensures TextMate grammars cover `token.Keywords()`. |
| `TestReadmeHelloWorld` | `run_file_cli_test.go` | Extracts and executes the `hello.oak` snippet directly from `README.md`. |

## 4. Fuzzing

Front-end fuzz targets mutate the repository's `.oak` files and fail on panics,
hangs, broken scanner/layout invariants, out-of-range diagnostics, or
nondeterministic checking:

```sh
go test ./scanner  -run '^$' -fuzz '^FuzzScan$'   -fuzztime 2m
go test ./layout   -run '^$' -fuzz '^FuzzLayout$' -fuzztime 2m
go test ./parser   -run '^$' -fuzz '^FuzzParse$'  -fuzztime 2m
go test ./compiler -run '^$' -fuzz '^FuzzCheck$'  -fuzztime 2m
```

When a fuzz run finds a failure, Go writes a minimized reproducer into that
package's `testdata/fuzz/`. Commit the minimized corpus entry alongside the fix
so `go test` replays it permanently.

## 5. Making changes

1. **Keep spec, code, and tests together.** When changing a language rule,
   diagnostic, CLI flag, or stdlib contract, update the owning chapter in
   `docs/spec/`, the implementation, and the corresponding tests in the same
   change.
2. **Respect stability commitments.** Check
   [docs/spec/STABILITY.md](docs/spec/STABILITY.md) before modifying a
   `stabilizing` or `frozen` surface. Any user-visible change requires an entry
   under `## [Unreleased]` in [CHANGELOG.md](CHANGELOG.md) (including a
   migration note for breaking changes).
3. **Never weaken soundness for speed.** Walk the extraction checklists in
   [docs/checklists/correctness.md](docs/checklists/correctness.md) and
   [docs/checklists/performance.md](docs/checklists/performance.md) for
   non-trivial compiler, prover, backend, or standard library changes.
4. **Distinguish evidence levels honestly.** Execution tests, finite model
   correspondence, Lean model theorems, and universal implementation refinement
   are different claims; never overstate coverage in docs, comments, or
   `STATUS.md`.
5. **Performance claims require measurements.** Include exact workload, target,
   flags, and before/after numbers (see [BENCHMARKS.md](BENCHMARKS.md) and
   `benchmarks/`).

## 6. Pull request checklist

- [ ] Targeted package tests and `go test -short ./...` pass cleanly
- [ ] Mechanical doc/registry/table/CLI/editor gates pass
- [ ] The three regression suites pass, the result differential among them,
  if the checker, lowering, the emitted C or the module loader changed
  ([regressions/README.md](regressions/README.md))
- [ ] Normative spec chapter(s) updated if behavior or diagnostics changed
- [ ] `CHANGELOG.md` updated for user-visible or breaking changes
- [ ] Minimized regression test added (including `testdata/fuzz/` for fuzzer
  findings)
- [ ] `(cd spec/lean && lake build)` passes if any Lean model or extraction
  changed
