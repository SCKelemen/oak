# `prove/explore` — Compiled Oak Protocol Explorer

`prove/explore` implements Oak's native compiled explicit-state protocol explorer (Stream D, Gates G16 & G18). Given a checked Oak `*compiler.SemanticModel` declaring a `protocol`, it synthesizes a self-contained **Oak explorer program**, compiles it via `compiler.New()...EmitC()` and the host C compiler (`-O2`), and executes the resulting native binary over the protocol's own compiled projection (`<prefix>_initial`, `<prefix>_initial_data`, `<prefix>_legal`, `<prefix>_next`, invariants, reachability targets, and liveness predicates).

## Architecture

- **`domains.go`** — Introspects the checked protocol AST and types, enumerates finite step domains in exact parity with `prove/domains.go` action-rank order (including refined scalar and record payloads), and derives a compact bit-packed `[W]u64` layout for `(control_state, data_record)`.
- **`emit_oak.go`** — Emits pure, borrow-checked Oak source implementing:
  - Fixed-width bit-packed state storage in dynamically grown `Buffer[u64]` / `Buffer[u32]` arenas.
  - Open-addressed 64-bit SplitMix64 hash table packing `(fp32 << 32) | (state_id + 1)` with exact full-word state equality checks (zero false hash collisions).
  - Per-control-state step dispatch loops passing compile-time-known state and step variant tags directly into the protocol's compiled `<prefix>_legal` and `<prefix>_next` projections.
  - Level-order BFS with `(parent, action_rank, depth)` arrays for O(depth) shortest counterexample and witness trace reconstruction.
  - Deterministic state-budget enforcement (`MaxStates`, separate from `prove.DefaultCases`) that fails closed (`Truncated=true`, unsettled properties `open`).
  - Safety invariant checking, deadlock detection (with `TerminalStates` / `TerminalPredicate` exemptions), reachability witnesses / unreachability proofs, and optional full transition graph export for liveness.
- **`liveness.go`** — Iterative (non-recursive) Tarjan SCC + Emerson–Lei fair-cycle search under weak and strong fairness (supporting both existential step-name fairness and per-payload fairness), plus verified **stem + cycle lasso reconstruction**.
- **`trace.go`** — Versioned JSON trace schema (`ExploreTrace`, `SchemaVersion: 1`) carrying action names, action ranks, payload arguments, `commands-v1-u32x3le` replay commands, resulting state summaries, and optional liveness cycle lassos, together with an independent replay verifier `VerifyTrace(model, trace)`.
- **`explore.go`** — `Compile`, `(*CompiledExplorer).Run`, `Explore`, and `ExploreSource` entry points, C toolchain driver, and binary report decoder.

## Running Tests & Benchmarks

```sh
go test -v -count=1 ./prove/explore/...
go test -race -count=1 ./prove/explore/...
go test -v -run '^$' -bench 'BenchmarkExplore' -benchtime=1x ./prove/explore/...
```
