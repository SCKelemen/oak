# Note: language requests from the library packages: assessment and dispositions

**Status: recorded 2026-11-29. Three defects have fixes in review; no request
has landed.** Source: the agents writing the `intrusive`, `sync`, `uuid`,
`crdt`, filter and view packages on unmerged branches, who listed what the
language made them work around. The `intrusive` list came with one minimal
program per request, and the two `sync` defects with programs and controls.
Those were re-run with a compiler built from `specification` @ `1086c07e`;
"confirmed" below means that run. The other packages' items are listed as
reported.

Where a request is already an item of the [v1 road map](v1-roadmap-2026-11.md),
the disposition names the row. The road map's row L11 points here.

## The `intrusive` package's ten

| # | Request | Determination | Disposition |
| --- | --- | --- | --- |
| R1 | Generic access to a field the caller chooses (a hook): `self_link[T, hook: field of T as Link]`, body `nodes[i].hook` | **Confirmed.** A generic body reaches a field only by a fixed name (`OAK-T1301 field link not found in Task`), so a record gets one membership per template. The package keeps hooks in parallel arrays, one per membership. Its own benchmark has that layout faster than embedded hooks (list traversal 24.5 against 80.6 ns per element at a 16-byte payload), so the cost is the extra array a caller declares. | **After 1.0.** A new kind of generic parameter is an addition. |
| R2 | A second instantiation of a `[*]T` template at another record type | **Did not reproduce.** Four shapes build and run. The reported message (`cannot reuse authority at incompatible type`) exists in `typechecker/genericfn.go`, on a path none of the programs reach. | None. Reopen with a program. |
| R3 | A span passed where a view is expected (`[*]T` to `[]T`), or an explicit `view(xs)` | **Confirmed** (`OAK-T1101 … expected []u32, got [*]u32`; `subslice` and `xs[0:n]` give the same error). Raised independently by three packages. Every read-only function of `intrusive` takes a span, so a caller that holds only a view cannot call a query. This is review finding `stdlib-core` F4. | **Before the library cut.** Road map S2 (SC-04). The review's recommendation stands: admit the reborrow. |
| R4 | A function parameter that reads the caller's storage, for a comparator over the caller's keys | **Confirmed.** A local function that reads a local array is rejected as an argument (`OAK-E0105 … the function value by_key cannot be followed`); a top-level function that captures nothing is accepted. Trees therefore order by a `u64` key stored in the hook, and callers with wider keys compute an order-preserving key themselves. | **Before the library cut**, because it decides the signatures of ordered containers. Road map S8 (callback contracts, NET-02), A7 (region contracts for function values, BO-2) and the comparator sort (SC-15). |
| R5 | A target constant for the cache-line size | **Confirmed missing** (`undefined variable: target`). `stdlib/rings.oak` and `40-records.md` write 64. An Apple M4 reports 128, so the padding in `rings` does not separate its cursors there. | **New: road map S10.** |
| R6 | A prefetch hint on a view or span | **Confirmed missing.** The package batches eight tree descents by level to overlap misses instead; by its own measurements that helps at 100,000 keys and more, and not at 1,000. | **After 1.0.** A hint does not change meaning. |
| R7 | `size_of` and `static_assert` under the interpreter | **Confirmed.** The compiled program builds. The interpreter refuses `size_of` ("compile-time layout introspection; unavailable in the interpreter", `evaluator/evaluator.go`), so a package with a layout assertion at top level stops every importer from being interpreted; the package's assertions moved to a compiled-only test. | Road map B6 (`static_assert` evaluated by Oak, TP-04) and A18 (the lanes agree). |
| R8 | A way to state that every index stored in a structure is below its length, so checks on stored links can go | **Not re-run**; it needs the unmerged package. Reported: 65 bounds checks in the C of `rb_insert_fixup` and 30 in `tree_unlink`, and 10 to 20% of tree time when every check is removed from the generated C. That experiment removed all checks, not only the redundant ones. | Road map A5 (a removed check is a discharged obligation) and C3 (record invariants). An index type bound to its array changes signatures, so decide it with S2. |
| R9 | A span type whose length is a const parameter (`[*; N]Link`) | **Confirmed missing** (parse error). Const parameters on functions do work for arrays by value; the sentence in `stdlib/README.md` that says they are not implemented is stale. | **After 1.0.** |
| R10 | A mutable borrow of one record (`q: *Queue`) | **Confirmed missing** (parse error). Headers are spans of length one, declared `[1]Queue` by the caller and indexed at 0, and nothing stops a caller from passing a longer span. | **Before the library cut.** Road map S2: the review asked whether mutable state is a one-element span or a parameter mode. |

## Defects found on the way

| # | Defect | Determination | Disposition |
| --- | --- | --- | --- |
| D1 | The interpreter's atomic cells have no carrier, so a read-modify-write does not wrap. After `atomic_fetch_add_relaxed(cells[0], u32(0) - u32(8))` on a cell holding 16, the interpreter's cell holds 2^32 + 8. | **Confirmed.** The compiled program exits 42. `oak prove` reports `refuted` for a theorem that states the same equality, so the prover refutes what the compiled program satisfies. The `sync` tests remove one check under the interpreter for this reason. | Fix on `sam/interp-atomic-width`. Road map A19. |
| D2 | A function that performs an atomic operation is charged with every global array. A global array of cells cannot be lent to it as a span (`OAK-B0102`), and the `rings` example in `stdlib/README.md` does not compile. This is review finding `stdlib-core` F5 (SC-20); the cause is that the `atomic_*` builtins are missing from the list of builtins without global effects in `borrowchecker/global_effects.go`. | **Confirmed**, with three controls that build: a local array, a global scalar cell, a global plain array lent to a callee without atomic operations. | Fix on `sam/atomic-global-effects`, which keeps rejecting a callee that names the lent global. Road map A19. |
| D3 | An unannotated integer binding (`x := 5`) fails on the C lane with `use of undeclared identifier 'oak_int'`. It is a regression from #835, which types inferred declarations from the checker (item CB-05): the checked type of the literal is `int`, and the C lane has no `int` (CB-07, decision Q4). | **Confirmed** at `1086c07e`; builds at `b0137e6d`. The native lane is not affected. | Fix on `sam/inferred-int-c-lane`: the C lane keeps its earlier type for this one case until Q4 is decided. Road map A19. |

## Reported by the other packages, not re-run

| Package | Request or defect |
| --- | --- |
| `sync` | The FFI cannot pass the address of an `Atomic[T]` cell (`92-ffi.md` §2.5.1), so a futex wait cannot be expressed. Atomics are rejected in generic arguments. A record cannot nest a record that holds cells. |
| testing | Atomics that the simulation scheduler can intercept: a `Sim` package rejects `Atomic` storage, and an atomic load is wanted as a yield point. A client's top-level names (`pick`, `rounds`, `sorted`) collided with library locals, the last inside the flattened extraction. A record of spans is rejected as a by-value context (`OAK-B0109`, issue #107). Re-exports. Float type arguments with bit equality. `u128` is outside the extraction subset. |
| filters | `Atomic[T]` is not addressable over a `[*]u64` span, which blocks a concurrent Bloom insert. `u128` and vectors are outside the Lean extraction subset. |
| view | Const-parameter arithmetic in type equations (N·K = P·Q) for a typed reshape. A type that carries strides or a permutation. `import("view")` shadows the builtin `view(&x)`. |
| `crdt` | A match expression used directly as a call argument emitted invalid C in one shape; no minimal program yet. |

These enter the road map when someone reproduces them. The name collisions
belong with L1 (reserved names) and A13 (namespaces).

## What this note did not do

- It did not measure R8. The check counts and the 10 to 20% are the package
  author's; the review's own position is that a check is removed only by a
  discharged obligation (A5).
- It did not decide R3, R4 or R10. They are owner decisions that the library
  cut waits on.
