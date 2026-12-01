# Standard test properties

Status: executable library and examples. `tested` is not `proved`: section 10
says, property by property, what is proved, what is tested, and what is only
argued. It builds on `testing/simulation` (histories and the linearizability
checker, `110-testing.md` "Linearizability") and takes the standard library's
replicated types (`105-causal-frontier.md`, `106-crdt.md`) as its worked
examples.

A test author should be able to say "this operation is idempotent", "this
merge is a join semilattice", "these guards partition the input", "this
history is serializable", "these replicas converge" in one line, instead of
writing the checker each time. Two library packages provide that:

- `import("testing/laws")` (`stdlib/testing/laws.oak`): laws of functions,
  relations, lattices, case families, recognizers, and state-changing
  operations (sections 3 and 4);
- `import("testing/consistency")` (`stdlib/testing/consistency.oak`):
  consistency models and isolation levels over a recorded history (sections 5
  to 8).

Both sit beside `import(testing)` and `testing/property`, run under the
ordinary `Property`, `Sim`, `Test` and `Table` targets, and add nothing to the
runner: shrinking, replay, campaigns and failure classes are those of
`110-testing.md`.

## 1. Taxonomy

The everyday vocabulary mixes five different kinds of property. They differ in
what they are properties *of*, and so in what a test must supply.

| Kind | A property of | The test supplies | Section |
| --- | --- | --- | --- |
| Algebraic law | a function, operation or relation | generated operands | 3.1 to 3.3 |
| Case analysis | a family of predicates, a classifier, a machine's guards | generated or enumerated inputs | 3.4 |
| Recognizer against a reference | a predicate and its specification | generated inputs | 3.5 |
| Operation law | a state-changing operation of a system under test | a state, commands, a `step` function | 4 |
| Consistency model | a recorded concurrent history of single operations | a history and a sequential model | 6, 7 |
| Isolation level | a recorded history of transactions | a history and a sequential model | 8 |

Three words need disambiguating.

**Consistency** means two unrelated things. The C of ACID is *invariant
preservation*: an application invariant holds after every committed operation
(`law_preserves`, section 4.1). A *consistency model* constrains the orders in
which an observer may see the effects of concurrent operations (sections 6
and 7). Neither implies the other.

**Serializable and linearizable** belong to different rows. Linearizability
(Herlihy and Wing 1990) is a consistency model for single operations and
respects real time. Serializability (Papadimitriou 1979) is an isolation level
for transactions and does not. *Strict* serializability is their meeting
point: serializable in an order that respects real time, which is
linearizability with transactions for operations.

**Completeness** has four readings; three are checkable and each has its own
name here:

1. *totality* — a case family or machine is defined on every input:
   `law_exhaustive`, `law_machine_total` (section 3.4);
2. *completeness of a relation* (connexity) — any two elements are comparable:
   `law_connex`, and the `total` clause of `law_total_order` (section 3.2);
3. *completeness of a recognizer relative to a specification*, the dual of
   soundness — everything valid is accepted: `law_complete`, with `law_sound`
   and `law_decides` (section 3.5). A codec round trip is the special case
   "`decode` is complete over the image of `encode`";
4. *lattice completeness* — every subset has a join and a meet — is true of
   every finite lattice, and every carrier a test enumerates is finite. It is
   not built.

## 2. Conventions

**Shape.** Every law is one generic function named `law_*`, taking the
operands first, then the functions, then the invariant id, as the law helpers
of `testing/property` do. Function values are pure (`effects { }`), except the
`step` of a system under test.

**Equality and order are arguments.** `testing/property`'s `law_idempotent`,
`law_commutative`, `law_associative`, `law_round_trip` and `law_monotone`
compare with `==` and `<=`, which is right for scalars. A record has no
implicit equality, and a quotient (a set kept as an unsorted list) needs the
caller's notion of "same"; the laws here therefore take `eq` (and `le`), and
the five laws `testing/property` already has are offered as `law_*_by`.

**Identity of a failure.** The failure signature is `invariant:<id>` with the
caller's id and nothing else, as `110-testing.md` recommends for stateful
properties: one id names one law at one call site, is stable across edits,
and is what shrinking and replay compare. A law with two failure modes worth
telling apart in the signature takes two ids (`law_partition`, `law_decides`,
`law_classifies_all`).

**What a failure says.** Before failing, a law records one trace event with id
`laws.TRACE` (1279350611, the bytes `LAWS`): payload `a` is the law's code and
payload `b` the clause that failed in its low byte, with the two case indices
of a case-analysis failure or the operand positions of a comparator failure
in bits 8..31 and 32..55. The whole-domain forms,
equal-range row failures and missing or incorrect run representatives first
record `laws.TRACE_INPUT` with the offending element's index in payload `a`.
A consistency verdict records `consistency.TRACE`
(1129270867, `CONS`): the result and reason in `a`, the two witness
operations in `b`. `examples/testing/laws/oak-trace.json` and
`examples/testing/consistency/oak-trace.json` are the trace schemas
(`110-testing.md`, "Trace schema") that print these by name:

```
correctness: invariant:7110
  law law=join_semilattice clause=idempotent first=0 second=0
```

The operands of a generic law cannot be printed by the library — it has no
way to render a `T` — so they are recovered as every other input is: the
minimized tape or command history in the artifact reproduces them, and a test
that wants them in the trace records them with `testing_trace` itself.
Shrinking may move between clauses of one law; it cannot leave the law.

**Storage.** Nothing allocates. Laws copy states by value; `law_converges`
handles at most 64 commands; the order search's memo table is a caller-owned
`[*]u64`.

## 3. Algebraic laws

In each signature `x`, `a`, `b`, `c` are operands, `eq` the equality and `id`
the invariant id. A law is checked on the operands given; a `Property` target
supplies generated ones.

### 3.1 Functions and operations

| Law | Statement |
| --- | --- |
| `law_idempotent_by(x, f, eq, id)` | `f(f(x)) = f(x)` |
| `law_involution(x, f, eq, id)` | `f(f(x)) = x` |
| `law_round_trip_by(x, encode, decode, eq, id)` | `decode(encode(x)) = x` |
| `law_commutative_by(a, b, op, eq, id)` | `op(a, b) = op(b, a)` |
| `law_associative_by(a, b, c, op, eq, id)` | `op(op(a, b), c) = op(a, op(b, c))` |
| `law_identity(e, x, op, eq, id)` | `op(e, x) = x` and `op(x, e) = x` |
| `law_absorbing(z, x, op, eq, id)` | `op(z, x) = z` and `op(x, z) = z` |
| `law_distributive(a, b, c, mul, add, eq, id)` | `mul` distributes over `add` on both sides |
| `law_monotone_by(a, b, f, le_a, le_b, id)` | `a <= b` implies `f(a) <= f(b)`; the pair is tried both ways, and an unordered pair holds vacuously |
| `law_deterministic(x, f, eq, id)` | two evaluations of `f(x)` agree (`f` need not be declared pure) |

An operator declaration's `laws { associative, commutative }` clause
(`10-syntax.md`) is a *claim* the compiler records and relies on for
reassociation; these functions are the executable check of such a claim.

### 3.2 Relations and orders

| Law | Clauses |
| --- | --- |
| `law_equivalence(a, b, c, rel, id)` | reflexive, symmetric, transitive |
| `law_partial_order(a, b, c, le, eq, id)` | reflexive, antisymmetric up to `eq`, transitive |
| `law_total_order(a, b, c, le, eq, id)` | total (connex), antisymmetric, transitive |
| `law_total_order_views(a, b, c, le, eq, id)` | the same three clauses on borrowed views of the same element type |
| `law_comparator(a, b, c, compare, id)` | all nine results agree with a single ranking of the three operands, allowing ties |
| `law_comparator_views(a, b, c, compare, id)` | the same law for a comparator on borrowed `[]T` views |
| `law_first_true(n, at, predicate, id)` | `at ≤ n`, and the predicate is false before `at` and true from `at` through `n-1` |
| `checked_first_true(n, predicate, id)` | runs `sort.sort_first_true`, checks that law, and returns the verified index |
| `law_equal_range_by(items, key, bounds, compare, id)` | ordered, in-bounds endpoints and the expected ordering before, within and after the half-open range |
| `law_dedup_by(before, prefix, same_run, same_value, id)` | the prefix contains exactly the first original value from each adjacent run |
| `law_stable_sort_by(before, after, compare, same_value, id)` | every original record occurs at its stable rank in the output |
| `law_connex(a, b, rel, id)` | `rel(a, b)` or `rel(b, a)` |

For `law_total_order_views[T]`, both callbacks receive two complete
`[]T` views. Empty views, proper prefixes, and overlapping windows are
valid inputs. `TestViewOrder` in `examples/testing/laws/algebra_test.oak`
uses three prefixes of one word array. Failures report the same total-order
law and clause IDs as the value form.

For a three-way sort comparator, pass the callback directly, for example
`laws.law_comparator(a, b, c, account_order, u32(129))`. The law makes
nine calls, one per ordered pair of input positions, and uses constant
space. Distinct records may compare `.Equal` when their keys tie.
Generate triples with repeated keys and different payloads to exercise ties.
The view form takes the same arguments and borrows each view for the call.
[String and byte-view examples](../../examples/text/string_order_test.oak)

A failure records `COMPARATOR` (34). `CLAUSE_REFLEXIVE` identifies an
operand that fails to tie with itself. `CLAUSE_REVERSE` identifies a pair
whose outcomes disagree on reversal. Both clauses report zero-based input
positions in the trace fields `first` and `second`. `CLAUSE_TRANSITIVE`
uses all three inputs and includes cycles and inconsistent ties. Lean
proves that the checker accepts exactly the tables obtained by assigning
each operand a rank from 0 to 2 and comparing the ranks pairwise. [Comparator proof](../../spec/lean/Oak/Stdlib/ComparatorCheckLaws.lean)

Use `law_first_true` to validate a proposed boundary from your own index.
A boundary of zero means every item matches, and `n` means none do.
For a runnable check of Oak's binary search, pass the predicate once
to `checked_first_true`. Use a domain small enough to scan in full and a
predicate that gives the same answer each time it sees an index.

```oak
at: u32 = laws.checked_first_true(len(times), fn(i: u32): Bool = times[i] >= cutoff, u32(7019))
```

The check allocates nothing and visits indices in ascending order, once
each through the first contradiction. A boundary greater than `n` makes zero
predicate calls and records `FIRST_TRUE` (35) with `CLAUSE_RANGE`. A
true value before the boundary records `CLAUSE_BEFORE`. A false value at
or above it records `CLAUSE_AFTER`. Both report the first contradictory
index via `TRACE_INPUT`. The convenience function adds this O(n) check
to the binary search. [Borrowed schedule example](../../examples/testing/laws/algebra_test.oak)

`law_equal_range_by[T, K]` checks a proposed `sort.SortRange` for one lookup
key. Reversed endpoints or an end past `len(items)` fail with `CLAUSE_RANGE`
before any comparison. Otherwise it calls `compare(items[i], key)` once per
visited row, expecting `.Less` before `start`, `.Equal` from `start` up to
`end`, and `.Greater` thereafter. This also checks the insertion position
when the range is empty. The first mismatch records its view-relative index
and the corresponding `CLAUSE_BEFORE`, `CLAUSE_WITHIN` or `CLAUSE_AFTER`.
The check takes O(n) time and O(1) auxiliary space.

`law_dedup_by[T]` takes a snapshot from before compaction and a view of
the compacted prefix. Use `same_run` to compare adjacent input keys and
`same_value` to compare whole records, including payloads. A missing or
wrong representative reports `CLAUSE_RESULT` and the input index where the
run began. Extra output reports `CLAUSE_BOUND`. The checker makes one
forward pass and uses constant space. [Record and batch examples](../../examples/sort/dedup_test.oak)

For `law_stable_sort_by`, take a snapshot before sorting. The checker
counts the records that precede each input record, including equal-key
records at earlier input positions. It checks full-record equality at that
rank. An incorrect output length reports `CLAUSE_BOUND`. An incorrect
record reports `CLAUSE_RESULT` and its original input index. The checker
uses constant space and O(n²) comparisons, so use it on small generated
batches. [Stable sort example](../../examples/sort/stable_test.oak)

### 3.3 Semilattices and lattices

A *join semilattice* is an operation `⊔` that is associative, commutative and
idempotent; it induces the partial order `a <= b` iff `a ⊔ b = b`, in which
`a ⊔ b` is the least upper bound. A *meet semilattice* is the same three laws
read downward: `a <= b` iff `a ⊓ b = a`, and `a ⊓ b` is the greatest lower
bound. A *lattice* has both, tied by absorption.

| Law | Clauses |
| --- | --- |
| `law_semilattice(a, b, c, op, eq, id)` | associative, commutative, idempotent |
| `law_join_semilattice(a, b, c, join, eq, id)` | the same, reported as a join |
| `law_meet_semilattice(a, b, c, meet, eq, id)` | the same, reported as a meet |
| `law_join_order(a, b, c, join, le, eq, id)` | `le` is the induced order (`a <= b` iff `join(a, b) = b`); `a, b <= join(a, b)`; `a <= c` and `b <= c` imply `join(a, b) <= c`; `a <= b` implies `join(a, c) <= join(b, c)` |
| `law_meet_order(a, b, c, meet, le, eq, id)` | dually: induced (`a <= b` iff `meet(a, b) = a`), lower bound, greatest, monotone |
| `law_bounded_join(bottom, x, join, eq, id)` | `bottom` is the identity of `join` |
| `law_bounded_meet(top, x, meet, eq, id)` | `top` is the identity of `meet` |
| `law_bounded_lattice(bottom, top, x, join, meet, eq, id)` | `bottom`: identity of `join`, absorbing for `meet`; `top`: identity of `meet`, absorbing for `join` |
| `law_lattice(a, b, c, join, meet, eq, id)` | both semilattices; `a ⊔ (a ⊓ b) = a`; `a ⊓ (a ⊔ b) = a`; the two induced orders agree |
| `law_distributive_lattice(a, b, c, join, meet, eq, id)` | each operation distributes over the other |

`law_join_order` is the executable form of the "Required laws" of
`105-causal-frontier.md` (upper bound, least, monotone), and
`law_join_semilattice` with `law_bounded_join` of the rest. Monotonicity in
the second argument follows from the first and commutativity.

### 3.4 Case analysis

A *case family* is `cases` predicates over a domain, passed as one function
`holds(k, x)` for `k` in `0 .. cases`. Oak's `match` already proves pattern
exhaustiveness at compile time; these laws are for guards, ranges and
predicates the type checker cannot see.

| Law | Statement |
| --- | --- |
| `law_exhaustive(x, holds, cases, id)` | at least one case holds for `x` |
| `law_exclusive(x, holds, cases, id)` | at most one case holds for `x`; the trace names the two that overlap |
| `law_partition(x, holds, cases, none_id, overlap_id)` | exactly one case holds (mutually exclusive, collectively exhaustive); one id for "none matched", one for "two matched" |
| `law_classifies(x, classify, classes, cover_base, id)` | `classify(x) < classes`; the class is also reported as coverage class `cover_base + k` |
| `law_machine_total(state, event, enabled, transitions, id)` | some transition `t` has `enabled(state, event, t)`: the machine is input-enabled here |
| `law_machine_deterministic(state, event, enabled, transitions, id)` | at most one does: the guards do not overlap |

**Sampled or enumerated.** The laws above check the one input they are given;
under a `Property` target the claim is *sampled*. When the domain is small and
finite — a `u8`, an enum, a refined scalar, a product of a few of those — the
`_all` forms *enumerate* it, through a function `at(i)` for `i` in
`0 .. domain`, and the claim is established for the whole domain:

| Law | Statement |
| --- | --- |
| `law_exhaustive_all(at, domain, holds, cases, id)` | every element satisfies some case |
| `law_exclusive_all(at, domain, holds, cases, id)` | no element satisfies two |
| `law_partition_all(at, domain, holds, cases, none_id, overlap_id)` | every element satisfies exactly one |
| `law_classifies_all(at, domain, classify, classes, range_id, reach_id)` | every result is in range, and every class is the result of some element (at most 64 classes) |

Which was done is visible in the name of the law called and in the target
kind (an enumeration is a `Test`, one case; a sample is a `Property`).
Reachability of a class under sampling is a coverage requirement, not a
failure of one case: `law_classifies` reports the class through
`testing_classify`, and `oak test --cover <cover_base + k>:1` demands that
class `k` be reached. A case that can never fire is usually a bug too.

For a state machine, pass only events that are legal in the state — the
legality predicate is the specification of which events must be handled. A
protocol declaration's projected `name_legal` and `name_next`
(`112-protocols.md`) fit: `name_next` is a function and so deterministic by
construction; totality is `law_machine_total` with `name_legal` as the
filter. No adapter is derived for protocol declarations in this version.

### 3.5 A recognizer against its reference

| Law | Statement |
| --- | --- |
| `law_sound(x, accepts, valid, id)` | `accepts(x)` implies `valid(x)` |
| `law_complete(x, accepts, valid, id)` | `valid(x)` implies `accepts(x)` |
| `law_decides(x, accepts, valid, sound_id, complete_id)` | both, one id each |

`valid` may be an oracle (a slow reference implementation) or, when the test
has a generator of known-valid values, the constant `true` with
`law_complete`; dually a generator of known-invalid values with `law_sound`
and the constant `false`.

## 4. Laws of state-changing operations

The system under test is one value of type `S` behind a span of length one.
`step(state, command)` applies one command of type `C` — a `TestCommand`, or a
typed command (`110-testing.md`, "Typed commands") — and returns the
operation's observable result as a `u64`. A system whose state is not one
copyable value (a device spread over several spans) uses the observation
forms `law_atomic` and `law_durable`, which compare what was observed.

### 4.1 Idempotency, commutation, invariants

| Law | Statement |
| --- | --- |
| `law_op_idempotent(state, command, step, eq, id)` | applying `command` a second time changes neither the state nor the result (retry safety) |
| `law_op_commute(state, a, b, step, eq, id)` | `a; b` and `b; a` from the same state give equal states, and each command the same result in both orders |
| `law_preserves(state, command, step, invariant, id)` | the invariant holds before `command` and after it (the C of ACID); returns the result of `step` |

Under a command-history property the laws are called once per command, so the
reducer deletes commands and lowers their fields as usual and the minimized
history is the smallest that still breaks the law.

### 4.2 Atomicity and durability

| Law | Statement |
| --- | --- |
| `law_atomic(before, after, observed, eq, id)` | `observed` is `before` or `after`: after a failed or crashed operation the system shows the pre-state or the post-state, nothing else (the A of ACID) |
| `law_durable(acknowledged, observed, eq, id)` | `observed` is `acknowledged`: an acknowledged effect survives a crash (the D of ACID) |

A crash that matters happens *inside* an operation. `laws.Fuse` is a crash
point for an operation made of several device steps: the operation asks
`fuse_step(fuse)` before each step and stops, leaving its work half done,
when the answer is false. `fuse_draw(choices, data, max_steps)` takes the
point from the tape — none, or before any of the first `max_steps` steps; the
exhausted tape draws none, so a shrunk tape crashes less — and `fuse_after(n)`
and `fuse_none()` fix it. With the simulated disk (`110-testing.md`,
"Simulated storage") the scenario is:

```oak
crash[0] = laws.fuse_draw(choices, data, u32(6))
acknowledged: Bool = store_commit(disk, durable, volatile, flags, next, span(&crash), choices, data)
sim_disk_crash(disk, durable, volatile, flags)
sim_disk_restart(disk)
observed: Pair = store_read(disk, durable, volatile, flags, choices, data)
acknowledged ? { laws.law_durable(next, observed, pair_eq, u32(7501)) }
             | { laws.law_atomic(before, next, observed, pair_eq, u32(7500)) }
```

`examples/testing/laws/store.oak` is a shadow-update store that keeps both;
updating in place breaks 7500 and acknowledging before the last sync breaks
7501. The fuse is a seam in the code under test: the simulated disk asserts
that it is running rather than returning an error, so it cannot itself cut an
operation short (section 11).

### 4.3 Convergence

*Strong eventual consistency* (Shapiro et al. 2011): replicas that have
delivered the same set of updates are in equal states.

| Law | Statement |
| --- | --- |
| `law_converges(replicas, commands, choices, data, step, eq, id)` | two replicas that start equal and deliver the same commands — `replicas[1]` in a tape-drawn order with tape-drawn redeliveries — end equal |
| `law_converges_exactly_once(...)` | the same under reordering alone: each command is delivered once |
| `law_inflationary(state, command, step, merge, eq, id)` | the update moves the state upward in the merge order: `merge(before, after) = after` |
| `law_state_convergent(state, b, c, command, step, merge, eq, id)` | `merge` is a join semilattice on `(state, b, c)` and `command` is an inflation of `state` |
| `law_eventually_agree(replicas, eq, id)` | every replica equals the first; a **liveness** failure (`liveness:<id>`) |

`law_converges` is the operation-based statement. It delivers *any* order, so
pass commands that are concurrent: an operation-based type that requires
causal delivery is entitled to it, and a type whose network deduplicates (a
plain counter increment) is held to `law_converges_exactly_once`. The
exhausted tape delivers in order, once.

`law_state_convergent` is the state-based statement: the two conditions of
Shapiro et al. (2011, for state-based objects) — the states
form a join semilattice under merge, and every update is an inflation — are
the three clauses of `law_join_semilattice` and the clause of
`law_inflationary`, checked under one id. It is sufficient for convergence,
not a restatement of it; a type can be checked both ways.

`law_eventually_agree` is *eventual consistency* made operational: after the
scenario has stopped injecting faults and delivered what was in flight, the
replicas agree. It reports through `test_liveness`, because nothing false was
observed if they do not — something true had not yet arrived
(`110-testing.md`, "Failure classes").

**The standard library's replicated types** are the first customers
(`examples/testing/laws/crdt_test.oak`, `crdt_dots_test.oak`,
`crdt_ormap_test.oak`, `crdt_sets_test.oak`, `crdt_seq_test.oak`). Every type of
`105-causal-frontier.md` and `106-crdt.md` is
held to the same statement: its merge is a join semilattice; the empty state
is the bottom; the merge is the least upper bound in the type's own order,
written from that order's definition and not from the merge; every mutator
is an inflation; and replicas that receive the same updates, in any order
and any number of times, converge — for the delta-state types, to exactly
the join of the full states.

| Type | Wrapper (bytes) | Order checked against | Convergence checked |
| --- | --- | --- | --- |
| `causal_frontier` | `[4]u64` (32) | `causal_frontier_le` | dots observed in any order |
| G-Counter, PN-Counter | `[4]u64`, `[8]u64` | `vv_le` | increment deltas in any order |
| LWW register, max/min | the record itself | `lww_less` | writes in any order |
| G-Set, 2P-Set | count and `[8]u64` (72, 144) | inclusion | add and remove deltas in any order |
| LWW-element set | count and `[8]LwwElem` (200) | both timestamps pointwise | adds and removes in any order |
| Bounded counter | `[12]u64` (96) | `vv_le` | single-word deltas in any order |
| Add-wins and remove-wins sets, multi-value register, both flags | counts, `[16]Dotted`, `[3]u64`, `[16]u64` (408) | the dot store order: contexts included, and no removal undone | deltas in any order, equal to the join |
| Observed-remove map: register-valued, set-valued, counter-valued | the dot store's wrapper (408); two map keys, three embedded values | the dot store order | deltas of every mutator and of the key removal in any order, equal to the join |
| Sequence | count, `[12]SeqNode`, `[3]u64` (512) | node sets included, deleted bits ordered | deltas under causal delivery and under delivery with retries, equal to the join |

**Wrappers.** The package's types are spans over caller storage, and the
laws copy values, so each type is wrapped in a record of a count and a fixed
array. The cost is copying: the arrays are taken out of the record before a
mutator runs and put back after it, because one owner cannot lend two
writable spans; the sequence also rebuilds its derived index for every
operation.

**Reachable states.** For the plain lattices (counters, registers, sets)
any well-formed state is an operand. For the dot store and the sequence the
join is a semilattice on states that replicas can *reach*: a dot names one
event, so two states invented independently could give one dot two meanings.
Those properties therefore run a small system — three replicas, each the only
issuer of its actor's dots, mutating, merging full states, and receiving one
another's deltas out of order — and take the three replica states as the
operands.

**Where the plain statement is not what the chapter claims**, the chapter's
claim is checked instead:

- *Bounded counter* (`106-crdt.md` section 3.1). The merge is a plain
  lattice; what the type adds is the invariant `value >= 0`. Checked: every
  operation, accepted or refused, keeps the queries defined at the replica
  that makes it (`law_preserves`); every full-state merge does; an actor
  never overestimates its own rights (what replica `i` believes actor `i`
  holds is at most what it holds in the join of everything); single-word
  deltas in any order end at the join; and in the order they were produced
  every intermediate state is one the queries accept. That a replica may
  pass through refused states under non-causal delivery is claimed by the
  chapter and not contradicted here; it is not asserted.
- *2P-Set*. "A removed element never returns" is monotonicity of "removed"
  on the lattice (`law_monotone_by`), and absence in every state above.
- *Observed-remove map* (section 6). The map is the dot store under a
  packed key, so the lattice statement is the dot store's and holds for
  all three value kinds, with the key removal among the mutators. Checked
  in addition, because the chapter claims them: a key is present exactly
  when its range is not empty and the ranges partition the store; a
  counter-valued key reads the sum of its range; and "at most one entry
  per actor" under a register-valued or counter-valued key. **That last
  claim failed as the chapter states it** (register-valued at case 3,728,
  counter-valued at case 227, seed 1), and reduces to three mutations and
  two deliveries: an actor updates a key, removes the key, and updates it
  again; another replica receives the two updates' deltas and not yet the
  removal's. A key removal consumes no dot, so the second update's delta
  does not cover the first entry — only the removal's delta does — and
  until that arrives the lagging replica holds two entries of the one
  actor under the key. A counter-valued key there reads the sum of both
  (an increment of 5, a removal and an increment of 2 read 7, then 2 once
  the removal arrives). The state is admitted by the chapter: deltas "may
  be delivered in any order" (section 7). Convergence is unaffected — the
  replica equals the join as soon as the removal is delivered, by delta or
  by a full-state merge — but the bound is the one section 11 sizes a
  store by, so a store sized to it can refuse a delta with `Full` in that
  window, and the over-read is visible to a reader of the counter. The
  same history breaks "at most one entry per actor per element" for the
  add-wins set (add, remove, add; found by the same check added to its
  property, case 6,994), where membership is not affected. The bound
  holds, and is what the target checks, in the join of the replicas and at
  each replica for its own actor: wherever every event of the actor has
  been observed. `TestOrMapRemovalInFlight` is the reduced history,
  asserted as it behaves today. Whether the chapter's bound is restated
  for causally delivered deltas or the removal is made to leave a mark is
  open; neither the chapter nor the package is changed here.
- *Sequence* (section 6.1). States are a lattice, but a delta whose parent
  has not arrived is refused, so `law_converges` — any order, no retry — is
  not a property the type has. Checked instead: in the order they were
  produced every delta is accepted; delivered in reverse order with retries
  the same state is reached; both equal the join of the full states; equal
  states read the same document; and the join shows exactly the nodes no
  replica has deleted. Which interleavings Fugue avoids is a property of the
  document order and outside what a lattice law states.

Apart from the map's per-actor bound, no property failed on any of these
types (5,000 cases a target).

**What this adds to the package's own tests, and what it misses.** The
package is tested against Go models of the textbook semantics, state by
state, and `examples/crdt` writes the merge laws out by hand for each type
(`106-crdt.md` section 9). The properties add a uniform statement those
tests do not make: the least-upper-bound clauses against an order written
independently of the merge, the bottom, inflation of every mutator, and
"deltas from nothing, in any order, equal the join" for all five dot store
families and the bounded counter; and they cost a line each once the
wrapper exists. They miss everything that is not lattice structure: what a
set contains after an add and a concurrent remove (the laws hold equally for
a set that got add-wins and remove-wins backward), the sequence's order,
capacity and error paths, forged states, states larger than the wrappers,
the incremental index, and for the observed-remove map which update wins
against a concurrent key removal. The model tests remain
the evidence for semantics.

Where Lean already proves a law (`Oak.CausalFrontier`: join idempotent,
commutative, associative, bottom identity, upper bound, least, monotone,
covers preserved, and `le_iff_join_eq`, that the order is the one the join
induces), the property is the executable counterpart on the compiled Oak
function, not a second claim.

## 5. Histories

A history is a `simulation.History` (`testing/simulation`): at most 64
operations, each with the thread that issued it, a `kind`, an argument, a
result, and invocation and response times. It is recorded with
`simulation.invoke` and `simulation.respond` under the simulator, or
assembled with `simulation.history_add` from timestamps taken elsewhere.

An operation that never responded (`done == simulation.PENDING`) is
**indeterminate**: it timed out, or its client crashed. It may have taken
effect at any time after its invocation, or never; every checker here treats
it so. A thread whose operation is indeterminate should issue nothing more
(the client that timed out is replaced by a new thread id), since its later
operations would otherwise be ordered against one that may never have
happened.

An operation known to have **failed** — it certainly did not take effect — is
recorded with `simulation.respond_failed` (outcome `simulation.FAILED`): it
stays in the history and no checker here places it, requires it, or lets a
read observe it. An operation with outcome `simulation.INDETERMINATE` is
treated as one that never responded, whatever response time it carries
(`110-testing.md`, "Linearizability").

Operation `a` *precedes* `b` in real time when `a.done < b.call`; equal times
are concurrent. `a` precedes `b` in thread order when they have the same
thread and `a.call < b.call`.

## 6. Order checkers

A *sequential model* is `model(state, op) -> Option[u64]`, as for
`simulation.linearizable`: the next state when the operation, with its
recorded result, is allowed in `state`, and `None` otherwise; it must not
constrain the result of a pending operation. The model state is one `u64`.

A history *satisfies* a precedence relation `<` with respect to a model and an
initial state when there is a sequence `S` of distinct operations of the
history such that

1. every operation that responded is in `S`; a pending operation may be;
2. if `a < b` and `b` is in `S`, then `a` is in `S` before `b` (`a` has
   responded, by the definition of each relation, so it is in `S`);
3. the model accepts `S` from the initial state.

| Checker | Precedence | Definition |
| --- | --- | --- |
| `consistency.linearizable(h, init, model, memo, budget)` | real time | Herlihy and Wing 1990 |
| `consistency.sequential(...)` | thread order | sequential consistency, Lamport 1979 |
| `consistency.serializable(...)` | none | each operation is one transaction; Papadimitriou 1979 |
| `consistency.strict_serializable(...)` | real time | serializable in an order that respects real time |
| `consistency.check_order(h, order, init, model, memo, budget, reason)` | `REAL_TIME`, `PER_THREAD`, `UNORDERED` | the general form |

**Algorithm.** One depth-first search decides all of them (Wing and Gong
1993, with Lowe's 2017 memoization, the algorithm of Knossos and Porcupine).
A configuration is the set of operations placed so far, as a 64-bit mask, and
the model state. The precedence relation is precomputed as one mask per
operation — the responded operations that must be placed before it — so the
orders differ only in that table, and an operation is eligible when its mask
is contained in the placed set. Configurations already visited are skipped
through an open-addressed table in the caller's `memo` span, two words a
configuration. The table uses a prefix of the span that starts at 64 slots
and doubles when half full, so a short search does not pay to clear a large
span. It may forget — a full neighborhood is overwritten — and then the
search repeats work; it never reports a configuration it did not record, so
the size of the span changes the cost of a search and never its verdict. An
empty span disables memoization.

**Verdicts.** `Verdict.result` is one of three values, numerically those of
`simulation.LINEARIZABLE`, `VIOLATION`, `UNKNOWN`:

- `HOLDS` — the search placed every responded operation;
- `VIOLATION` — the search exhausted every configuration;
- `UNKNOWN` — `budget` model steps were not enough (`reason` is `BUDGET`).

`UNKNOWN` is never a pass. `consistency.check(v, id)` fails the test on it
exactly as on a violation, and `consistency.holds(v)` is false for it.
Deciding these properties is NP-complete (Gibbons and Korach 1997 for
linearizability; Papadimitriou 1979 for serializability), so the budget is
part of the interface, not a tuning knob.

**Witness.** A violation carries two operation indices. Under real-time order
the property is prefix-closed in time: if the history as it stood at time `t`
violates, it violates at every later time. A binary search over response
times therefore finds the earliest response at which the history stops
satisfying the property; `Verdict.op` is the operation that responded then —
the history cut just before it holds, and cut at it does not — and
`Verdict.other` is the first responded operation that the deepest branch of
the full search could not place. Each probe has its own budget (at most
seven probes for 64 operations); a probe that cannot decide leaves the
witness of the full search. Without real-time order the property is not
prefix-closed (a transaction may read what a later one writes), and both
fields are the operation the deepest branch could not place: where to look,
not a minimal core. A linearization itself, when one is wanted, is
`simulation.linearizable`'s `order`.

**Implications relied on, and no others.** For one history, model and initial
state: linearizable implies sequential (real-time precedence within a thread
contains thread order restricted to responded operations) and sequential
implies serializable (any order satisfies the empty relation). The converses
fail; `examples/testing/consistency` has a witness for each.

## 7. Observation checkers

Session guarantees, consistent prefix and causal consistency are decidable
cheaply when reads say which writes they observed. The **set-observation
workload**: a write is an operation of kind `consistency.ADD` whose `arg` is a
write id in `0 .. 63`, unique in the history; a read is an operation of kind
`consistency.READ` whose `ret` is the set of write ids whose effects it
observed, as a bit mask. A thread is a session. An add-only set, a
list-append register, or any replica that can report which updates it has
applied produces this workload. Other kinds are ignored; a write id out of
range or repeated gives `UNKNOWN` with reason `MALFORMED`. Pending reads are
ignored; a pending write may be observed.

Write `W(r)` for the set a completed read `r` observed, and "before, in its
session" for thread order restricted to completed operations.

| Checker | Holds iff, for every completed read `r` |
| --- | --- |
| `reads_justified(h)` | every write in `W(r)` is in the history and was invoked before `r` responded |
| `read_your_writes(h)` | `W(r)` contains every write its session completed before `r` |
| `monotonic_reads(h)` | `W(r)` contains `W(r')` for every earlier read `r'` of its session |
| `monotonic_writes(h)` | for every write `w` in `W(r)`, `W(r)` contains every write `w`'s session completed before `w` |
| `writes_follow_reads(h)` | for every write `w` in `W(r)`, `W(r)` contains `W(r')` for every read `r'` of `w`'s session before `w` |
| `consistent_prefix(h)` | for every other completed read `r'`, `W(r)` and `W(r')` are comparable by inclusion |
| `causal(h)` | `W(r)` contains the causal past of `r`'s session and of every write in `W(r)`; and no write is in its own causal past |

The four session guarantees are those of Terry et al. (1994), stated on
observed write sets as that paper states them (their order requirements on
writes are not observable in a set and are not checked). *Consistent prefix*
asks for one order of the writes of which every read observes a prefix; such
an order exists iff the observed sets form a chain under inclusion, which is
what is checked, and the witness of a violation is two reads each observing a
write the other lacks. It does not require the order to respect sessions or
real time; combine it with `monotonic_writes` for the former. For `causal`, a
write *depends on* every write its session completed before it and every
write its session had read before it; the causal past is the transitive
closure. The check is causal consistency of *visibility* (Bailis et al. 2013,
"Highly Available Transactions", where causal consistency is discussed as
the combination of the session guarantees; Brzezinski et al. 2004): it does
not examine how concurrent writes are arbitrated, since a set carries no
order.

**Implications relied on.** `causal` implies each of `read_your_writes`,
`monotonic_reads`, `monotonic_writes` and `writes_follow_reads`: each is the
closure condition restricted to one kind of dependency. Nothing is claimed
between `consistent_prefix` and the others (`TestPrefixGap` is causal and not
a prefix; `TestReadYourWrites` is a prefix and not causal), nor between
these checkers and those of section 6, which are over a different workload.

Each check is a scan with no model and no budget.

## 8. Isolation levels

Each operation of the history is one whole transaction; the model executes
it atomically and checks what it read.

- **Serializable** (`consistency.serializable`): some serial order of the
  transactions is accepted. Lost update, write skew and a read of an
  uncommitted value are violations.
- **Strict serializable** (`consistency.strict_serializable`): some serial
  order that respects real time is accepted. Additionally a stale read is a
  violation.

Strict serializable implies serializable. Weaker levels — snapshot isolation,
repeatable read, read committed (Berenson et al. 1995; Adya 1999) — are
defined by which dependency cycles a history may contain, need per-item
read and write sets rather than a sequential model, and are not built
(section 11). The write-skew history is the standard separating example: it
is rejected here and would be admitted under snapshot isolation.

## 9. Use

```oak
// An algebraic law.
laws.law_join_semilattice(a, b, c, crdt.lww_merge, lww_eq, u32(7731))

// An operation law, once per command of a generated history.
laws.law_op_idempotent(state, command, ledger_step, ledger_eq, u32(7601))

// A recorded history against a sequential model.
memo: [8192]u64
consistency.check(consistency.linearizable(h, u64(0), register, span(&memo), u32(200000)), u32(8101))

// A session guarantee.
consistency.check(consistency.monotonic_reads(h), u32(8200))
```

**Before and after.** The G-Counter merge laws in `examples/crdt` are written
out by hand: six scratch arrays, six merge calls with their results
unwrapped, and three comparisons, under ids 9300 to 9302, for commutativity,
associativity and idempotence. With the library, after wrapping the counter in
a record so that a state is a value (one adapter of five lines per type),
the same three laws, the bottom, the induced order with its least-upper-bound
clauses, the inflation of an increment, and convergence under reordered and
repeated deltas are six calls (`PropertyGCounterLaws`), and a failure names
the clause.

## 10. Validation

What is established, and how.

**Proved.** Nothing in these two packages is proved. Laws of the *types*
checked in the examples are proved elsewhere and cited where used:
`Oak.CausalFrontier` (join semilattice laws of the frontier);
`Oak.Linearizability` (the witness check
of `simulation.linearizable`).

**Tested.**

- *Known-good and known-bad histories for every checker*
  (`examples/testing/consistency`, 15 unit tests): stale read (not
  linearizable; sequential and serializable), a thread that loses its own
  write (not sequential; serializable), concurrent and pending operations,
  lost update, write skew, dirty read, serializable-but-not-strict, an
  exhausted budget, and for the observation checkers a history on which all
  hold, read-your-writes, non-monotonic read, monotonic writes, a causality
  violation, a gap in the prefix, and unjustified reads. Each asserts the
  verdict of every relevant checker and the witness.
- *Differential, brute force* (`PropertyOrderCheckersAgreeWithBruteForce`):
  on generated histories of up to six operations by three threads, with
  overlaps and pending operations, each of `linearizable`, `sequential` and
  `serializable` must agree with an oracle that enumerates every arrangement
  of every subset of the operations and applies the definition of section 6
  directly; `linearizable` must agree with `simulation.linearizable`; a
  search without a memo table must give the same verdict; and the real-time
  witness must be the earliest violating response (the oracle holds on the
  history cut before it and fails on the history cut at it). Coverage
  classes require both verdicts of every checker.
- *Differential, definitions* (`PropertyObservationCheckersAgreeWithDefinitions`):
  each session guarantee and consistent prefix against the definition of
  section 7 written as quantifiers over triples of operations; and `causal`
  against an oracle that shares nothing with the checker — direct
  dependencies in an eight-by-eight matrix, reachability by relaxation, and
  the two conditions read off as quantifiers, where the checker folds bit
  masks to a fixpoint. 20,000 generated histories agree, with at least 500
  of each verdict.
- *Differential, Go reference* (`TestConsistencyAgreesWithGoReference`): 240
  generated histories of up to 14 operations, checked by an independent
  recursive Wing-Gong-Lowe implementation in Go and by the Oak checkers
  through a `Table` target; all three orders, all four combinations of
  verdicts the hierarchy allows.
- *Implications*: linearizable implies sequential implies serializable, and
  causal implies each session guarantee, on every generated history (ids
  8300, 8301, 8310); the Go reference is held to the same.
- *Laws, known-good*: `examples/testing/laws` (30 targets) — integers under
  max and min, lexicographic word views, bit sets under union and intersection,
  wrapping arithmetic, a partition of the bytes, a door state machine, a
  recognizer and its reference, a ledger, a crash-safe store, and the
  standard library's replicated types (section 4.3).
- *Replicated types, adapters broken*
  (`TestLawsCatchReplicatedTypeMutations`, 5 mutants): the package cannot be
  mutated from a fixture, so the adapter is — a delta delivered without its
  removed entries, a dot store order that ignores removals, a set order read
  backward, a counter join that keeps one side, sequence deltas delivered
  without retry — and each must fail one of its stated invariants.
- *Laws, known-bad, and mutation of a system under test*
  (`TestLawsCatchMutations`, 35 mutants): each changes one line — subtraction
  for addition, xor for union, a view comparator that omits pairs, equates
  distinct prefixes or cycles on three lengths, a three-way comparator with
  inconsistent ties, a last-writer-wins merge without a total tiebreak, a
  gap and an overlap at a boundary, an unreachable class, a
  missing and an overlapping transition, an unsound and an incomplete
  recognizer, a ledger without deduplication or without its funds check, a
  store that updates in place or acknowledges before its last sync — and must
  be rejected with the stated invariant id and a trace naming the law and
  clause; the enumerated forms must name the offending element (byte 10);
  command histories must shrink to one command (`credit 1`, `transfer 1`);
  every failure must replay. Six of the mutants exercise equal ranges with
  reversed or out-of-view endpoints, omitted matches, an extra row or a
  disjoint match. They check the exact clause and, for row failures, the
  first offending index in an offset view. Another mutant moves the final
  deadline earlier than the cutoff. Binary search still finds the first
  match, and the first-true law reports the misplaced deadline at
  view-relative index 6.

Lean proves the extracted equal-range checker's verdict for every sequence
of comparator outcomes that fits an Oak view. `check_orders_spec` identifies
the first mismatch, and `valid_iff` characterizes success by the endpoints
and the ordering of every row for the supplied key.

**Argued, not tested or proved.** That `law_state_convergent` is sufficient
for convergence (Shapiro et al. 2011); that the chain condition is
equivalent to consistent prefix (a chain of finite sets extends to a total
order of the writes by listing each set's new elements in turn; conversely
prefixes of one order are nested); that real-time properties are
prefix-closed, on which the witness search relies (it is also tested, above);
that `causal` coincides with causal consistency of visibility in the cited
sense.

**Not checked.** No test exercises histories of exactly 64 operations
against a second implementation other than the cost test. The causal
oracle also agrees when its reachability step is removed, on the same
20,000 histories: once every read contains the direct dependencies of
everything it must contain, the transitive ones follow, so the closure in
the checker appears to be redundant for the verdict. That is an observation
from testing, not a proof, and the checker keeps the closure.

## 11. Cost and limits

| Checker | Worst case | Bound | Measured |
| --- | --- | --- | --- |
| Laws | a constant number of calls of the supplied functions | none | — |
| `_all` forms | `domain × cases` predicate calls | `domain` fits `u32` | 256 × 3, instant |
| `law_converges` | `O(n²)` scans, at most `2n` deliveries | 64 commands | — |
| Order checkers | `O(2ⁿ · states)` configurations, `n` candidates each | 64 operations, `budget` steps | see below |
| Observation checkers | `O(n² + 64n)`; `causal` adds `O(64³)` for the closure | 64 operations, 64 write ids | — |

**Order checkers, measured** (`TestConsistencyCostAgainstGoReference`,
2026-11-29, one run on a loaded Apple-silicon laptop; indicative only).
Register histories generated from real executions, eight histories a shape,
300 passes; the Oak checker timed inside one compiled test with the native
monotonic clock, against a recursive Go reference with a hash-map memo on
the same histories. "Steps" are model steps of the deciding search for one
history.

| Operations | Threads | Verdict | Steps | Go reference | Oak |
| --- | --- | --- | --- | --- | --- |
| 16 | 4 | holds | 29 | 3.1 µs | 1.0 µs |
| 32 | 4 | holds | 53 | 14.9 µs | 3.1 µs |
| 64 | 4 | holds | 122 | 81.5 µs | 11.2 µs |
| 64 | 8 | holds | 733 | 301 µs | 80 µs |
| 64 | 16 | holds | 7,099 | 2.53 ms | 0.63 ms |
| 32 | 4 | violation | 114 | 26.5 µs | 29.7 µs |
| 64 | 4 | violation | 324 | 231 µs | 305 µs |
| 64 | 8 | violation | 3,813 | 1.74 ms | 4.89 ms |

The step counts agree with the reference to within a fraction of a percent
(the Oak table occasionally forgets a configuration). A history that holds
costs the Oak checker a quarter to a third of the reference's time. A
violation costs more than the reference because the Oak checker then runs
up to seven further searches to find the earliest violating response; the
reference stops at the verdict.

What decides the cost is the number of operations open at once, not the
length of the history: under real-time order the reachable placed sets are
about `n · 2^c` for `c` concurrent operations, so 64 operations by 16
threads take thousands of steps where 4 threads take about a hundred.
Without real-time order (`serializable`, and `sequential` with many
threads) nothing prunes the placed sets: a violation must visit up to
`2ⁿ · states` configurations, so about 14 operations with a table of
`2^17` words is decided within four million steps
(`TestConsistencyAgreesWithGoReference`), and 20 is the practical edge.
Size `memo` at two words for each configuration a violation must visit;
with too small a table the search still terminates with the same verdict
or `UNKNOWN`, never a wrong one. The first version of the hash used the
low bits of a product and degenerated on exactly these histories — placed
sets differ in their high bits — costing five times the steps at 8 threads
and exhausting the budget at 16; the cost test now asserts every history
is decided.

**Per-case cost of the example targets.** The two differential properties
of `examples/testing/consistency` cost 0.27 ms and 0.15 ms of processor time
a case (the difference in user time between 3,000 cases and one, 2026-11-29),
four orders of magnitude under the runner's default two-second case limit,
and in 20,000 cases each no input reproducibly took 5 ms. A case of these
targets that times out has been starved by the machine, not delayed by the
checker; there is nothing in the target to cut. The runner recognizes the
situation (`110-testing.md`, "Timeouts and starvation"): an execution that
reaches the limit having used less than a sixty-fourth of it in processor time
(at least 500 ms in a sanitized build)
is executed again, alone, and the case is a `timeout` only if that times out
too; a run that needed it says so (`timeout_retries` in the result, `N
timeout retries` in the summary line). A larger `--timeout` remains the
answer on a machine so loaded that the re-executions are not scheduled
either, and is what the Go tests pass.

Limits of this version, each a decision someone may want to revisit:

- **64 operations a history**, from `simulation.History`'s fixed array and
  the 64-bit placed set. Linearizability is local (Herlihy and Wing 1990,
  Theorem 1), so a keyed store is checked key by key with
  `simulation.linearizable_per_key` over `Op.key`; the checkers of this
  package do not partition (sequential consistency and serializability are
  not local and could not).
- **Model state is one `u64`.** Registers, counters, locks, small sets and
  two-account stores fit; a general keyed store does not.
- **No snapshot isolation or weaker levels** (section 8), and no cycle-based
  (Elle-style) checking: a violation's witness is an operation, not a
  dependency cycle.
- **Observation checkers see sets, not orders**: arbitration of concurrent
  writes is not checked, and at most 64 writes are distinguishable.
- **The crash fuse is a seam** in the code under test (section 4.2).
- **Atomics cannot be intercepted under simulation** (`110-testing.md`,
  "Deterministic event simulation"), so histories of code that synchronizes
  with atomics come from real threads through `history_add`, not from the
  simulator.

## References

- A. Adya. *Weak Consistency: A Generalized Theory and Optimistic
  Implementations for Distributed Transactions.* PhD thesis, MIT, 1999.
- P. Bailis, A. Davidson, A. Fekete, A. Ghodsi, J. M. Hellerstein, I. Stoica.
  *Highly Available Transactions: Virtues and Limitations.* VLDB 7(3), 2013.
- H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil.
  *A Critique of ANSI SQL Isolation Levels.* SIGMOD 1995.
- J. Brzezinski, C. Sobaniec, D. Wawrzyniak. *From Session Causality to
  Causal Consistency.* PDP 2004.
- P. B. Gibbons, E. Korach. *Testing Shared Memories.* SIAM Journal on
  Computing 26(4), 1997.
- M. P. Herlihy, J. M. Wing. *Linearizability: A Correctness Condition for
  Concurrent Objects.* TOPLAS 12(3), 1990.
- L. Lamport. *How to Make a Multiprocessor Computer That Correctly Executes
  Multiprocess Programs.* IEEE Transactions on Computers C-28(9), 1979.
- G. Lowe. *Testing for Linearizability.* Concurrency and Computation:
  Practice and Experience 29(4), 2017.
- C. H. Papadimitriou. *The Serializability of Concurrent Database Updates.*
  JACM 26(4), 1979.
- M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski. *Conflict-free Replicated
  Data Types.* SSS 2011; and *A Comprehensive Study of Convergent and
  Commutative Replicated Data Types*, INRIA RR-7506, 2011.
- D. B. Terry, A. J. Demers, K. Petersen, M. J. Spreitzer, M. M. Theimer,
  B. B. Welch. *Session Guarantees for Weakly Consistent Replicated Data.*
  PDIS 1994.
- J. M. Wing, C. Gong. *Testing and Verifying Concurrent Objects.* Journal of
  Parallel and Distributed Computing 17(1-2), 1993.

Shape, not code, was taken from QuickCheck's and Hypothesis's law helpers,
Knossos and Porcupine (three-valued verdicts, memoized search), Elle (the
observed-set workload), Stateright, TigerBeetle's VOPR and FoundationDB's
simulation (crash points drawn from the seed; liveness as its own class).

## Evidence

- `stdlib/testing/laws.oak`, `stdlib/testing/consistency.oak` — the packages.
- `examples/testing/laws/` — `algebra_test.oak` (sections 3.1 to 3.5),
  `ledger.oak` and `ledger_test.oak` (4.1, 4.3), `store.oak` and
  `store_test.oak` (4.2), `crdt_test.oak`, `crdt_dots_test.oak`,
  `crdt_ormap_test.oak`, `crdt_sets_test.oak` and `crdt_seq_test.oak` (4.3, the standard library's
  types), `oak-trace.json`.
- `examples/testing/consistency/consistency_test.oak` — anomalies,
  brute-force and definitional differentials, implications;
  `oak-trace.json`.
- `testrunner/laws_example_test.go` — `TestLawsExample`,
  `TestLawsCatchMutations`, `TestLawsCatchReplicatedTypeMutations`,
  `TestLawsEventualAgreementIsLiveness`.
- `testrunner/consistency_example_test.go` — `TestConsistencyExample`,
  `TestConsistencyAgreesWithGoReference`,
  `TestConsistencyCostAgainstGoReference`.
- `compiler/e2e_stdlib_testing_laws_package_test.go` — both packages load
  through the module system and type-check as library packages.
