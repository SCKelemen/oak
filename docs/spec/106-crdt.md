# 106 — Replicated data types

Status: specified, implemented (`stdlib/crdt.oak`, `stdlib/crdt_dots.oak`,
`stdlib/crdt_seq.oak`, `stdlib/crdt_codec.oak`, `stdlib/crdt_sync.oak`),
tested against independent models, and proved in part: the counters,
registers and clocks over the Lean extraction of the Oak source, the sorted
sets, the dot store and the sequence's state as hand-written models. Section 9 says exactly which
is which; section 14 specifies the canonical binary encoding and section 15
the causal delta anti-entropy layer, and each says the same for itself.

## 1. Purpose

`import("crdt")` provides state-based (convergent) replicated data types:
values that replicas mutate independently and reconcile with a `merge` that
is the join of a semilattice, so replicas that have seen the same updates
hold the same state whatever the order or duplication of deliveries
(Shapiro, Preguiça, Baquero, Zawirski, "A comprehensive study of Convergent
and Commutative Replicated Data Types", 2011, section 2.3). The package is
the first consumer of [bounded causal frontiers](105-causal-frontier.md):
a frontier is its version vector, G-Counter payload, and the contiguous
part of its causal contexts.

The package is a library of pure functions over caller-owned storage. It
does not allocate, read a clock, send a message, or keep global state.
Transport, persistence, membership, and authentication are the caller's.
What to send to whom, and in what order to apply it, is section 15.

## 2. Common contract

- **Replica universe.** `n` actors indexed `0 .. n-1`, fixed for the life of
  a value, as in a causal frontier. Dot-based types additionally require
  `n <= 65536`.
- **Storage.** State lives in arrays the caller owns, passed as views `[]T`
  (read) and spans `[*]T` (write). Sorted types keep a live prefix whose
  length the caller holds and the operations return.
- **Errors.** `Error = ShapeMismatch | ActorOutOfRange | Overflow | Full |
  Invalid | Insufficient`. A call that returns an error has written nothing. A merge into a
  separate destination checks every capacity before its first store.
- **No silent wrap.** A counter word, a sequence number, or a clock that
  would pass its maximum is `Overflow`; a counter *value* saturates
  (section 3).
- **Canonical representation.** Every layout is determined by the abstract
  state: sorted arrays have one order, causal contexts are compact. Equal
  states are equal words, so states can be compared, hashed, and
  deduplicated bytewise, and a merge result does not depend on the history
  of the storage it was written into.
- **Cost.** Every merge is one pass over its inputs. Counter and vector
  joins are one compare-and-select per word with no data-dependent branch.
  Sorted merges are two-pointer walks; no merge searches per element, except
  the cloud lookup of section 6.

## 3. Counters

A **G-Counter** (Shapiro et al. 2011, specification 6) is `[n]u64`, one word
per actor. `gcounter_inc(state, actor, amount)` adds to the actor's word and
is checked: an addition that would pass `2^64 - 1` is `Overflow`. The value
`gcounter_value` is the sum of the words saturated at `2^64 - 1`; saturation
keeps the query monotone. Merge is the pointwise maximum (`gcounter_merge`
in place; `vv_join` into a third vector; `vv_le` is the order).

A **PN-Counter** (specification 7) is `[2n]u64`: increments in the first
half, decrements in the second. `pncounter_value` is `P - N` clamped to the
`i64` range, with `P` and `N` the saturating sums of the halves; it is the
exact difference whenever both sums are below `2^64` and the difference
fits. Merge is the pointwise maximum over all `2n` words.

The delta of an increment is the single-entry state `{actor: word}`, where
`word` is the value `gcounter_inc` returns; `gcounter_apply_delta` and
`pncounter_apply_delta` merge it (Almeida, Shoker, Baquero, "Delta State
Replicated Data Types", 2018, figure 2a).

### 3.1 Bounded counter

A **bounded (escrow) counter** (Balegas et al., "Extending Eventually
Consistent Cloud Services with Numeric Invariants", 2015, section III-B,
figure 2, with the bound `K = 0`) keeps the invariant `value >= 0` without
coordination: the right to decrement is itself replicated state, and an
actor decrements only against rights it holds. The state for `n` actors is
one array `[n*n + n]u64`: the rights matrix `R`, row-major, then the vector
`U`.

| Word | Index | Meaning |
| --- | --- | --- |
| `R[i][i]` | `i*n + i` | rights actor `i` created by increments |
| `R[i][j]`, `i != j` | `i*n + j` | rights actor `i` transferred to actor `j` |
| `U[i]` | `n*n + i` | rights actor `i` consumed by decrements |

Row `i` of `R` and `U[i]` are written by actor `i` only and only grow, so
merge is the pointwise maximum (`bcounter_merge`). The local rights of an
actor and the value are

```
L(i)  = R[i][i] + sum(j != i) R[j][i] - sum(j != i) R[i][j] - U[i]
value = sum(i) R[i][i] - sum(i) U[i]
```

`bcounter_inc(state, actor, amount)` adds to `R[actor][actor]`;
`bcounter_dec(state, actor, amount)` adds to `U[actor]` and is
`Insufficient` when `amount > L(actor)`; `bcounter_transfer(state, from, to,
amount)` adds to `R[from][to]` under the same guard on `L(from)`, and is
`Invalid` when `from == to`. Each returns the new word.
`bcounter_local(state, actor)` and `bcounter_value(state)` are the two
queries, and `bcounter_actors(state)` is the `n` with `n*n + n ==
len(state)` (`ShapeMismatch` when there is none). An actor never
overestimates its own rights: its row is exact, and the rights it has
received from others only grow. A decrement that fails for lack of rights
is not retried by the library; the caller asks another actor for a
transfer.

Arithmetic is checked throughout: a word, the rights an actor holds or has
spent, the rights created, or the rights consumed passing `2^64 - 1` is
`Overflow` — in the queries too, which do not saturate. In particular
`bcounter_value` is `Overflow` when the created rights pass `2^64 - 1` in
total, even if the difference would fit.

The delta of each mutation is its single changed word, at the index of the
table, and `gcounter_apply_delta(state, index, word)` on the same array
applies it; there is no separate entry point. Full-state merges always keep
the invariant. Single-word deltas keep it only if a replica applies an
actor's delta after the deltas that actor had applied before producing it
(causal delivery); otherwise a replica can transiently hold a decrement
without the increment or transfer that paid for it, and the queries report
`Invalid` for that state rather than a negative number. The actor's own
decisions are unaffected.

## 4. Registers and clocks

**LWW-Register** (specification 8). `Lww = { ts, actor, value }`, all `u64`.
`lww_merge` keeps the greater under the strict total order

```
(ts, actor, value)  lexicographic
```

so equal timestamps resolve to the higher actor id. A correct actor never
issues one `(ts, actor)` for two values; if a faulty one does, the higher
value wins, so merge is a semilattice join on every input and replicas
still converge. `lww_set` is the join with the written record: a write
stamped below the current state loses.

**Hybrid logical clock** (Kulkarni, Demirbas, Madappa, Avva, Leone, "Logical
Physical Clocks", 2014, section 3). A timestamp is one `u64`: 48 bits of
physical time (the caller's unit) above a 16-bit logical counter, so it
orders as an integer and is an LWW timestamp directly. `hlc_now(state,
physical)` returns `max(state + 1, physical << 16)`, which is the paper's
send/local rule on the packed word; `hlc_recv(state, remote, physical)` is
`hlc_now(max(state, remote), physical)`. Issued timestamps strictly increase
per actor, are strictly above every timestamp received, and are never behind
the physical time read. One deviation from the paper: a counter that would
pass 65535 within one physical tick carries into the physical field instead
of failing, so the logical time can run one tick ahead per 65536 events in
one tick. The clock is an argument; the package never reads one. The `time`
package's `Instant` is not used: the unit and epoch are the caller's.

**Max and min registers**: `max_merge`, `min_merge` on `u64`.

**Multi-value register**: section 6.

## 5. Sorted sets

**G-Set** (specification 11): strictly increasing `u64` elements.
`gset_add` inserts into the live prefix (`Full` when the element is new and
the storage is full); `gset_merge(dst, a, b)` writes the union and counts it
first only when `len(a) + len(b)` exceeds the capacity. Elements are `u64`;
a set of larger values stores their identifiers or digests and keeps the
values in a table of the caller's.

**2P-Set** (specification 12): a G-Set of added elements and a G-Set of
removed ones. `twopset_contains` is "added and not removed";
`twopset_remove` requires the element to have been added (`Invalid`
otherwise). A removed element never returns. Add and merge are the G-Set
operations on each half.

**LWW-Element-Set** (section 3.3.3): records `{ key, add, rm }` strictly
increasing by key, holding the greatest add and remove timestamps; zero
means "never" and is not a valid timestamp (`Invalid`). An element is
present when `add != 0 && add >= rm`: a tie is biased toward add. Merge is
the union with the pointwise maximum of both timestamps. A removal of an
element never seen is recorded, so an older concurrent add loses.

## 6. The dot store: observed-remove set, multi-value register, flags

A **dot** names one event, `(actor, seq)` with `seq >= 1`, packed in a `u64`
as the actor in the high 16 bits and the sequence in the low 48
(`dot_pack`, `dot_actor`, `dot_seq`). A **causal context** is the set of
dots a replica has observed: a version vector for the contiguous prefix per
actor plus a *cloud*, a strictly increasing array of the dots beyond it. A
context is **compact** when no cloud dot is covered by or adjacent to the
vector; every operation returns a compact context, and compact contexts are
canonical (Almeida et al. 2018, section 7.2).

A **dot store** is entries `(key, dot)` strictly increasing by key then dot,
with a context. An entry is one event that no observed removal has
cancelled; the context remembers every event seen, so no tombstones are
kept (Bieniusa et al., "An optimized conflict-free replicated set", 2012,
section 4). The join `dots_merge` keeps an entry held by both sides, or held
by one side and not in the other side's context, and unites the contexts.
It needs no search while both contexts are vectors; an entry one side lacks
whose dot the other side's vector does not cover is looked up in that
side's cloud by binary search.

- **Add-wins observed-remove set** (`awset_*`; Almeida et al. 2018, section
  7.4 "AWORSet"). `awset_add` replaces the element's observed entries by one
  entry under the actor's next dot; `awset_remove` drops the element's
  observed entries and leaves the context alone. A removal therefore cancels
  exactly the adds it had observed, and an add concurrent with a removal
  survives the merge.
- **Remove-wins observed-remove set** (`rwset_*`; Almeida et al. 2018,
  section 7, figure 16 "RWSet", `Causal<DotMap<E, DotMap<B, DotSet>>>`,
  flattened onto the same dot store as in Baquero's reference
  implementation). An element `e < 2^63` (`Invalid` otherwise) owns two
  adjacent keys: `2e` for its remove events and `2e + 1` for its add
  events. `rwset_add` and `rwset_remove` each replace every entry of the
  element the replica has observed, of either polarity, by one entry under
  the actor's next dot; `rwset_contains` is "an add entry and no remove
  entry". A remove concurrent with an add has not been observed by it, so
  both entries survive the merge and the element is absent at every replica
  that has both; an add that has observed the remove replaces it and
  restores the element; other elements are untouched. The join and the
  delta application are `dots_merge` and `dots_apply_delta`, unchanged. The
  cost is that a remove is an event, not an absence: it consumes a dot, may
  need a free slot, and an element that was ever added or removed keeps at
  least one entry from then on (section 11).
- **Multi-value register** (`mvreg_*`; section 7.4 "MVRegister"). A dot
  store keyed by value: a write replaces every sibling the writer has
  observed, concurrent writes survive as siblings sorted by value. There is
  at most one sibling per actor.
- **Flags** (`ewflag_*`, `dwflag_*`; section 7.4). The one-key instances:
  enable-wins is enabled while an enable event survives; disable-wins is
  enabled while no disable event survives.
- **Observed-remove map** (`ormap_*`; Almeida et al. 2018, section 7,
  figure 17 "ORMap", `Causal<DotMap<K, V>>` with one causal context shared
  by the map and every embedded value, flattened onto the same dot store).
  A map key `k` is a `u32` and occupies the high 32 bits of an entry's
  key; the low 32 bits belong to the embedded value. The entries of `k`
  are one contiguous range `[k << 32, (k + 1) << 32)` of the sorted store
  (`ormap_range`), a key is present while an entry of its range survives
  (`ormap_contains`), and the join and the delta application are
  `dots_merge` and `dots_apply_delta`, unchanged: the `DotMap` join is the
  dot-store join key by key. `ormap_remove` clears the entries of the
  range the replica has observed and leaves the context alone. It is an
  observed-remove: it cancels exactly what it observed, so an update of
  `k` concurrent with the removal survives the merge (update-wins), the
  key then holds only what the remover had not observed, and other keys
  are untouched. The shared context is never reset, so a key that is
  removed and created again is not confused with its earlier incarnation.
  Oak's generics cannot express "a map of any CRDT" (templates are
  first-order: no type class of lattices, no constant parameters), so the
  map ships as the compositions that are sound, over the one store. Only
  values that are themselves dot stores embed soundly, because a removal
  works by covering dots. **One map holds one kind of value**: the caller
  keeps to one family of mutators per store.
  - *Register-valued* (`ormap_put`): a multi-value register per key. A put
    replaces the observed entries of the key's range by one entry with
    key `(k << 32) + value` under the actor's next dot; concurrent puts
    survive as siblings, the entries of the range, at most one per actor.
  - *Set-valued* (`ormap_set_add`, `ormap_set_remove`): an add-wins set
    per key. The mutators are the add-wins set's on the packed key
    `(k << 32) + e`, and membership is `awset_contains` on that key. A key
    whose set is empty is absent.
  - *Counter-valued* (`ormap_counter_inc`, `ormap_counter_value`): the
    causal counter, a `DotFun` (Almeida et al. 2018, section 7.2) from
    dots to counts, as the `ccounter` of the authors' reference
    implementation (Baquero, delta-enabled-crdts). A key holds one entry
    per actor whose low 32 bits are that actor's accumulated count; the
    value is the sum over the range. An increment replaces the actor's own
    observed entry by one with the increased count under a fresh dot; the
    new entry's key differs from the old one's, so the operation removes
    the old entry and inserts the new one at its own place, atomically
    (every check first), and returns one `Delta` (new entry live, old
    entry dead). The 32-bit count is checked: `Overflow`, nothing written.
    The increment has a precondition it does not check: the acting actor
    holds at most one entry under the key. The replica that owns the
    actor meets it as long as it keeps its state (section 9 gives the
    argument, and what the increment does on a state that does not meet
    it); a replica that lost state and kept its actor index need not
    (section 8).
    A G-Counter or PN-Counter under a key is not offered: those have no
    dots, so a key removal cannot cover them; the removal would drop the
    vector and the next merge with a replica that still holds it would
    bring every old count back (the reset anomaly of counters embedded in
    maps, documented in the module comment of riak_dt's `riak_dt_map.erl`).
    Here a removal covers the dots of the contributions it observed and
    they stay removed everywhere. The limit of this design, stated: what
    survives a removal is the entries the remover had not observed, and an
    entry is an actor's accumulated count. If actor A increments
    concurrently with a removal, A's new entry carries A's whole count
    since A last observed a removal, not only the concurrent amount, while
    every other actor's observed contribution is reset. Resetting A's
    earlier part too needs one retained dot per increment (or the
    operation-based counter of Weidner and Almeida 2022, which needs FIFO
    delivery); neither is provided.

  Keys and embedded values are `u32` because an entry is 16 bytes, 64 bits
  of key and 64 of dot. `u64` keys or values need a wider entry, which is
  a language ask: a dot store generic in its record type.

### 6.1 Sequence

A **sequence** (a list; text when the values are characters) is Fugue
(Weidner and Kleppmann, "The Art of the Fugue: Minimizing Interleaving in
Collaborative Text Editing", 2025, arXiv:2305.00583v3, section 4,
Algorithm 1), in `stdlib/crdt_seq.oak`. It is not a dot store; it uses the
dots of this section as element ids.

**Algorithm.** The state is a tree. A node is one inserted element; its
parent is another node or the root, and it is a left or a right child. The
document is the in-order traversal: a node's left children (each with its
subtree, in increasing id order), the node, then its right children the
same way. Ids order as `(actor, sequence number)`, which is the integer
order of the packed dot. An insert between the visible element `left` (or
the root, at position 0) and the node `right` that follows `left` in the
traversal that includes deleted nodes becomes a right child of `left` when
`left` has no right child, and a left child of `right` otherwise. A delete
marks the node; the node stays, because it may be the parent of live nodes
and of nodes that other replicas are inserting.

What the algorithm gives, in the paper's terms: the strong list
specification (an element stays between the neighbors it was inserted
between, at every replica), and forward non-interleaving: a run typed
forward is a chain of right children, so nothing concurrent can come
between two of its characters. For runs typed backward (each character
in front of the previous one) the paper's statement (Definition 4) has
the exception of its Lemma 5, and holds in full only for FugueMax
(section 5.3 of the paper; the unique order that satisfies all three of
the paper's statements, Theorems 9 and 10). Plain Fugue, which this
version is, differs from FugueMax only when elements share a left origin
and have different right origins, where the paper notes that some
interleaving is unavoidable for any algorithm: FugueMax orders such
siblings by their right origins, this version by id. The regression
traces of section 9 include the backward runs that RGA and Yjs
interleave, which do not interleave here, and the one trace (Fugue's
figure 7) on which the two orders differ. The right origin is stored in
every node so that FugueMax can be adopted without a change of format.

**Layout.** `SeqNode = { id, parent, right, value, flags }`, five `u64`,
40 bytes: `id` a dot, `parent` the parent's id (0 for the root), `right`
the right origin (the id of `right` above, 0 at the end; a left child's
right origin is its parent), `value` the element, `flags` bit 0 for a
right child and bit 1 for deleted. The CRDT state is the nodes, strictly
increasing by id in the live prefix of the caller's array, and a version
vector `[n]u64` holding the greatest sequence number per actor. The join
`seq_merge(dst, dst_vv, index, a, a_vv, b, b_vv)` is the two-pointer union
by id with the deleted bits OR-ed and the vectors' pointwise maximum, the
shape of `lwwset_merge`, with the same count-first capacity rule and an
untouched destination on `Full`. A union of more than `2^31 - 1` nodes,
the most a valid state has, is `Full` whatever the destination's length.
`index` is the destination's index, or an empty span when it has none; on
success the merge marks it as describing no state (below).

**Canonical statement.** The node array and the vector are canonical:
two replicas that hold the same nodes and the same deletions hold the same
bytes. The document order is a function of the node set alone, so they
read the same document. The index below is derived: it is not part of the
state, it is never merged or shipped, and equal node arrays have equal
indexes. Runs of consecutive elements are not merged into one record in
memory: where a run is split would depend on the editing history, and
equal states would no longer be equal bytes. Run-length coding belongs in
a wire format, as a function of the id-sorted array (section 14 is that
format; its first version does not run-length code).

**The state is closed.** Every node's parent and right origin are
present. Local operations and merges keep it so. For deltas the decision
is to refuse rather than to store an orphan: `seq_apply_insert` returns
`Invalid`, with nothing written, for a node whose parent or right origin
has not arrived, and `seq_apply_delete` does the same for the id of a node
that has not arrived; the caller delivers the delta again later. Delivery
in causal order never meets the case, and a full-state `seq_merge` always
recovers. Storing orphans would be sound for the join (it is a union) but
every reader of the order would then need a rule for nodes that hang from
nothing; refusing keeps one invariant that `seq_valid` can check.

**Index.** The document order is kept in a `[*]u32` of `4 * capacity + 2`
words (`seq_index_words`) that the caller owns: the node count and the
visible length; per order slot the node's array index with a deleted bit,
and two depths (of the nearest ancestor-or-self that is a right child,
and of the nearest that is a left child); and the number of visible slots
per block of 256. The two depth columns are what makes the index
maintainable without walking the tree: the subtree of a node at depth `d`
ends at the first later slot whose right-child depth is at most `d` and
starts after the last earlier slot whose left-child depth is at most `d`,
and a new leaf changes no other slot's depths. The columns are stored
backward so that an insert closes its tail toward lower addresses, which
the backend compiles to a block move. `seq_index(nodes, index, scratch)`
rebuilds the index from the nodes, in `O(n log n)` comparisons in the
worst case and `O(n)` when parents precede their children in the array
(typed text), with `6n + 2` words of scratch (`seq_scratch_words`) and
neither recursion nor a stack: the child links are threaded. It is
`Invalid`, with the index untouched, when the nodes are not a tree (a
parent is absent, or the parent links form a cycle). The reads and the
mutators check the node count recorded in the index and report
`ShapeMismatch` when it does not match. A merge can change a deleted bit
and no count, so that check alone would accept an index built before the
merge; `seq_merge` therefore stores `2^32 - 1`, which is no node count, in
the first word of the index it is given, and every read and mutator
answers `ShapeMismatch` until `seq_index` has rebuilt it. An index the
caller does not pass to the merge is not marked and must not be used with
the merged nodes.

**Operations.** `seq_insert(nodes, count, vv, index, actor, position,
value)` inserts at a position among the visible elements and returns the
new node, which is the insert's delta; `seq_delete(nodes, count, index,
position)` returns the deleted id, which is the delete's delta;
`seq_len(nodes, index)` and `seq_read(nodes, index, out)` (`Full`, nothing
written, when `out` is short) read the document;
`seq_apply_insert(nodes, count, vv, index, node)` and
`seq_apply_delete(nodes, count, index, id)` apply deltas, in any order
and any number of times subject to the rule above; `seq_valid(nodes, vv)`
checks the shape.

**Complexity, in this version.** The arrays are dense, as for the other
types. Finding a visible position reads `O(n / 256 + 256)` words, from the
nearer end. An insert, local or by delta, moves `O(n)` words: the three
index words of every slot after the new position and, when the new id is
not the greatest of the array, the 40-byte records above it and a
renumbering pass over the order. Typing at the end by the actor whose ids
sort last moves nothing. Applying a delta also scans the order for one
node, and the subtrees of the new node's concurrent siblings when it has
any. A delete moves nothing. `seq_merge` is one pass; `seq_index` as
above.

**Tombstones are permanent.** A node costs 40 bytes from its insertion
on, deleted or not, and nothing reclaims it. Causal stability (section
15.11) is not enough for a sequence: the insert rule names a deleted node
as a parent or a right origin however long ago every replica saw the
delete, so a replica that dropped one could not apply the next insert
beside it. Section 15.11 says what would be needed. `Full` is
back-pressure.

**Tested, model-checked, proved.** The state lattice is proved as a model
(section 9). Over the extracted code, `seq_valid` is proved to decide the
state's invariant and `seq_len` and `seq_read` to return the document
that the traversal above defines, given an index that describes the nodes
(section 9, item 4), and `seq_delete` and `seq_apply_delete` to keep the
state and the index well formed and to remove exactly their element, so
that deletes converge; `seq_index` to build such an index on every valid
state whose nodes are a tree and to refuse the others; and `seq_insert`
and `seq_apply_insert` to keep it. The order — that an element stays between its neighbors, and
non-interleaving — is tested against an independent model and
model-checked on bounded instances (sections 9 and 10); it is **not
proved** here. The paper proves it on paper; no mechanized proof of
Fugue's non-interleaving was found (section 13, rows 12 to 14).

**Not provided** (follow-ups): an order-statistic tree over a slab with
`u32` links, for positions and inserts in `O(log n)`; the FugueMax order;
run-length coding in the encoding (section 14.6); tombstone reclamation
(section 15.11 says why causal stability alone does not give it);
rich-text marks; a move operation; a JSON document type.

## 7. Deltas

Every mutator has a delta: a small state whose join with the pre-state is
the mutator's result, and which another replica can join instead of the
full state (Almeida et al. 2018, sections 3 and 4). For the counters,
registers, and sorted sets the delta is a single entry and its application
is an existing operation (`gcounter_apply_delta`, `lww_merge`, `gset_add`,
`lwwset_add`, `lwwset_remove`). For the dot store the `_delta` mutators
return a `Delta`: the new entry, if any, and the entries the mutator
removed, written to a buffer of the caller's. It denotes the state whose
entries are the new entry and whose context is the dots of the new and the
removed entries. `dots_apply_delta` joins it into a state in place, in
`O((1 + removed) log n)` comparisons plus the element moves. The delta of
a remove of the add-wins set has no new entry; the delta of a remove of
the remove-wins set (`rwset_remove_delta`) has one, the remove event. The
delta of a map key removal (`ormap_remove_delta`) has no new entry and
lists every entry of the key it cleared; the delta of a counter increment
(`ormap_counter_inc_delta`) is the new entry and the actor's one replaced
entry.

The sequence's deltas are the node an insert created
(`seq_apply_insert`) and the id a delete marked (`seq_apply_delete`); both
are idempotent, and a delta whose node, parent or right origin has not
arrived is refused with `Invalid` and delivered again later (section 6.1).

Deltas may be delivered in any order and any number of times. A delta that
arrives before its causal predecessors leaves its dots in the cloud until
the gap closes (for the sequence, it is refused until they arrive). A replica that may have lost deltas recovers with a
full-state `dots_merge` (anti-entropy).

What out-of-order delivery does not preserve is the per-actor entry bound.
A removal consumes no dot, so the delta of an actor's next update of the
same element or key covers only what that actor still held, which is
nothing: only the removal's own delta covers the earlier entry. A replica
that has received an actor's update, not yet the removal that followed
it, and already the update after that, holds two entries of that actor
for the one element or key until the removal's delta arrives (add,
remove, add for the add-wins set; update, remove key, update for a
register-valued or counter-valued map key). Such a state is the join of
the deltas the replica has, and reads as that set of operations does: the
element is present; a register-valued key shows both values; a
counter-valued key reads the sum of both contributions (an increment of
5, a removal and an increment of 2 read 7, then 2 once the removal
arrives). Convergence is unaffected. The bound of one entry per actor
holds wherever every earlier event of that actor has been observed: at a
replica for its own actor, under causal delivery of an actor's deltas,
after a full-state merge with a replica that has observed them, and in
the join of all replicas
(`TestOrMapRemovalInFlight` in `examples/testing/laws` pins the reduced
history; [111-test-properties.md](111-test-properties.md) section 4.3).
Section 11 gives the consequence for sizing. The replica that holds the
two entries is not the one that owns the actor (short of the state loss
of section 8), so the counter's
increment, which replaces one entry of the acting actor, still meets its
precondition there (sections 6 and 9): an increment the replica makes
under its own actor adds its amount, and once the removal arrives the
replica holds what the actor holds. Nothing is lost or counted twice
(`TestE2EStdlibCrdtCounterOwnOnce`: with a further 1 by the actor and 4
by the replica, the replica reads 7, 11, 12 and then 7 with the removal,
as the actor does; a replica that never receives the removal's delta
reads 8 until a full-state merge with the actor).

The anti-entropy layer of section 15 delivers deltas that way: a replica
joins another replica's deltas only as contiguous intervals, from where it
last stopped, and refuses an interval that would skip one. Under it the
bound holds at every replica at every step, and the cloud is always
empty.

## 8. Security

A merge accepts any state of the right shape: convergence is a property of
the lattice, not a statement about who may write. A faulty or malicious
replica that can submit states can therefore

- inflate a counter to any value, including one whose sum saturates;
- write a bounded counter's row for another actor, creating rights from
  nothing or spending that actor's;
- write under another actor's index, or forge dots for another actor, which
  cancels that actor's future events with those dots at replicas that
  merge the forgery;
- claim a context that covers entries it never saw, removing them
  everywhere;
- stamp an LWW write or an element with the maximum timestamp, after which
  no honest write wins, or drag a hybrid logical clock to its maximum, after
  which `hlc_now` reports `Overflow` forever;
- insert sequence nodes under another actor's ids, delete any element, or
  submit nodes whose parent links form a cycle.

What the library checks:

- shapes: vector lengths, sizes against storage, PN parity;
- actor range on every mutation and on every delta dot;
- overflow of words, sequence numbers and clocks;
- on request, structure: `gset_valid`, `lwwset_valid`, `dots_valid`
  (strict order, real dots within the context, a compact context), and
  `seq_valid` (strict order, real dots within the vector, well-formed
  nodes whose parent and right origin are present). `seq_valid` does not
  walk the tree; a cycle of parent links is refused by `seq_index`
  (`Invalid`), which every reader of the order goes through.
  `dots_merge` and `dots_apply_delta` assume valid inputs; on invalid input
  they stay memory-safe — every access is bounds-checked and an
  out-of-range access is a trap, never undefined behavior — but the result
  is unspecified. Validate first.

What the caller must do:

- authenticate the sender of every state and delta, and reject entries
  under an actor index the sender does not own (per-actor signatures or
  MACs over deltas, or a transport that binds a peer to its index);
- bound timestamps against the local clock before merging LWW state
  (`hlc_recv` does not), and treat a clock near its maximum as an incident;
- treat `Full` as back-pressure, not as a reason to truncate a state;
- give an actor index to one replica, and never use it again after that
  replica has lost state (a store restored from an older backup, a
  vector that went backward): rejoin under a new index. The library
  cannot detect the reuse, and the states it leads to pass `dots_valid`.
  Two outcomes are pinned for the counter-valued map by
  `TestE2EStdlibCrdtCounterOwnOnce`, both outside what this chapter
  promises. A restored replica that mutates before it has merged a full
  state gives its next event a dot that already names another event:
  after increments of 5 and 1, a restore to the state after the 5 and an
  increment of 3, the restored replica reads 8 and its neighbor 6 with
  equal vectors, the neighbor ignores the delta, and a full-state merge
  drops both entries and reads 0, where the increments sum to 9. A
  restored replica that instead joins the delta of one of its own later
  increments (`dots_apply_delta`; a full-state merge does not do this)
  keeps its old entry beside the later one, because that delta lists
  only the entry it replaced: after increments of 5, 1 and 1 and a
  restore to the state after the 5, joining the third increment's delta
  leaves the entries 5 and 7, and the counter reads 12, not 7. Both
  entries are in the value from then on (section 9).

None of the operations is constant-time; element values, counts, and
timestamps influence timing.

## 9. Verification

Tests: `compiler/e2e_stdlib_crdt_test.go`, `…_basic_test.go`,
`…_bcounter_test.go`, `…_rwset_test.go`, `…_ormap_test.go`, `…_seq_test.go`, `…_unit_test.go` run every operation of generated traces over 3 to 5
replicas — random merge orders, late, duplicated and reordered deltas,
capacity limits — against Go models with the textbook semantics, comparing
the whole state after each operation; `examples/crdt/crdt_test.oak` holds
the choice-tape properties and a gossip simulation over a lossy network.
`compiler/lean_crdt_faithful_test.go` runs the Lean extraction and the
compiled package on one generated corpus — the sorted merges, the dot
store and the sequence included — and compares the output line for line.

The sequence (`TestE2EStdlibCrdtSeq`) is compared with a Go model of Fugue
written from the paper: a set of nodes, children lists rebuilt and sorted
for every answer, and the recursive traversal. The model keeps no index,
no depths and no sorted array. Ten generated traces (roomy, tight and
delta-only "gossip" traces over 3 to 5 replicas, and one of 3,200
operations whose documents span several index blocks) compare the node
array, the vector, the order and the visible values after every
operation, and the driver asserts after every operation that the
incrementally maintained index equals a rebuild, word for word. The model
also checks, state by state, that every element lies between the
neighbors it was inserted between. Scripted traces with written-out
answers cover the interleaving examples of the papers (forward and
backward runs, the multi-replica backward case, Fugue's figures 6 and 7,
and figures 2 and 4 of Kleppmann et al. 2019), idempotent and commuting
deletes, deltas refused before their origins, and every error path with a
comparison of the whole state before and after. Every merge of the traces
is given the replica's index and is followed by an assertion that
`seq_len` refuses it; the error script merges a replica that shows a node
with one that deleted it, checks that a failed merge leaves the index as
it was, and that after the merge each read and each mutator answers
`ShapeMismatch` until `seq_index` has run. The bound of `2^31 - 1` nodes
is not exercised: it needs sources of `2^30` nodes, 40 GiB each. `PropertyCrdtSeq`
(`examples/crdt`) checks the merge laws, the two delivery routes and the
index on tape-built states.

The tests and proofs of the canonical encoding are listed with it, in
section 14.7; those of the anti-entropy layer in section 15.9.

Proofs (`spec/lean/Oak/Stdlib/Crdt*.lean`):

1. **Abstract, for every type**: `Semilattice.converges` — replicas that
   apply the same set of updates in any order with any duplication are
   equal — for any commutative, associative, idempotent merge.
2. **Over the extraction of the Oak source** (`CrdtExtracted.lean`):
   `vv_merge` (the G-Counter and PN-Counter merge) computes the pointwise
   maximum and refines `Oak.CausalFrontier.join`; `gcounter_inc`,
   `vv_sum`, `gcounter_apply_delta`, `pn_difference`; the LWW order and
   merge; the max and min registers; the hybrid logical clock; and the
   failure frames of `gset_merge`, `lwwset_merge`, `dots_merge`,
   `bcounter_inc`, `bcounter_dec` and `bcounter_transfer`.
   **The sorted merges refine their models**
   (`CrdtMergeRefinement.lean`), for every input, by induction over the
   fuel of each extracted loop. `gset_merge_spec`, `lwwset_merge_spec` and
   `dots_merge_spec` state what the extracted merge returns as an
   equation: `Ok` with the result at the front of the destination exactly
   when it fits (for the dot store: the entry join fits the destination
   and the union of the two clouds fits the destination cloud), and
   `Err(.Full)` with the destinations untouched otherwise. The results
   are list functions that follow the loops (`gsetUnion`, `lwwUnion`, and
   `dotsJoinState`: the entry join `dotsJoin`, the pointwise maximum of
   the vectors, and the cloud union compacted by `compactL`), and each is
   the join of its model through an abstraction of the layout:
   `gsetUnion_refines` (`setLattice`), `lwwUnion_refines`
   (`lwwSetLattice`), `dotsJoinState_refines` (`DotStore.join`: an entry
   is kept when both sides hold it or when the other side's context does
   not contain its dot; the contexts are united). `gset_merge_refines`,
   `lwwset_merge_refines` and `dots_merge_refines` combine the two: valid
   sources and enough capacity give `Ok`, a valid result, and the model's
   join. The join of valid layouts is valid, and valid layouts are
   canonical (`gsetOf_inj`, `lwwOf_inj`, `dotsOf_inj`), so the model's
   lattice laws hold for the extracted code: the merges are commutative,
   associative and idempotent on valid states
   (`gset_merge_comm`/`_assoc`/`_idem`, `lwwset_merge_comm`/`_assoc`/`_idem`,
   `dots_merge_comm`/`_assoc`/`_idem`), and `gsetMergeLattice`,
   `lwwMergeLattice` and `dotsMergeLattice` are `Semilattice`s on valid
   states, so `Semilattice.converges` applies to what the extracted merges
   compute. The hypotheses, in full: every span length is below `2^32`;
   the fuel exceeds the two source lengths (for the dot store: the sum of
   the entry, cloud and vector lengths, plus one); the sources are valid —
   G-Set words strictly increasing; LWW records strictly increasing by key
   with no record of two zero timestamps; dot-store entries strictly
   increasing by key then dot, clouds strictly increasing, at most 65536
   actors, sequence numbers within `DOT_SEQ_MAX`, a compact context — and
   for the dot store the three vectors have one length. The refinement
   to the model's join needs less than validity (sorted entries and
   clouds); canonicity needs all of it. Validity is stated as Lean
   propositions, and **the extracted checkers decide them**
   (`CrdtMutatorRefinement.lean`): for span lengths below `2^32` and fuel
   above the lengths (for the dot store, above the sum of the entry,
   vector and cloud lengths), `gset_valid` returns `true` exactly when
   the words are strictly increasing (`gset_valid_spec`), `lwwset_valid`
   exactly when `LwwValid` holds (`lwwset_valid_spec`), and `dots_valid`
   exactly when `DotsChecked` holds (`dots_valid_spec`): the validity of
   the merge theorems together with the clause they do not need, that
   every entry's dot has a non-zero sequence number, an actor of the
   vector, and is in the context. The join preserves that clause too
   (`dotsJoinState_checked`). So the merge theorems hold with the code's
   own check as the hypothesis (`gset_merge_checked`,
   `lwwset_merge_checked`, `dots_merge_checked`: if the check returns
   `true` on both sources and the result fits, the merge returns `Ok`, the
   result is the model's join, and — for the dot store — the result
   satisfies everything `dots_valid` checks). The
   associativity statements take the intermediate state as a span holding
   the live prefix of the first merge. This covers the merge of the
   add-wins set, the remove-wins set, the multi-value register, the flags
   and the observed-remove map, which is `dots_merge`.
   **The sorted-set mutators refine their models**
   (`CrdtMutatorRefinement.lean`), under the same conventions: a valid set
   of `count` elements in storage of length below `2^32`, fuel above the
   count. `gset_add_spec`: a word already present returns `Ok(count)` and
   changes nothing; a new word with `count` equal to the storage length
   returns `Err(.Full)` and changes nothing; otherwise `Ok(count + 1)`,
   the live prefix is `gsetUnion` of the old set and the one-word delta,
   and the words past it are untouched; a count beyond the storage is
   `Err(.ShapeMismatch)` (`gset_add_shape`). `lwwset_touch_spec`, for
   `lwwset_add` and `lwwset_remove` (`lwwset_add_eq`, `lwwset_remove_eq`)
   with a non-zero timestamp: a key already held gets the later timestamp
   in place (`Ok(count)`), a new key without room is `Err(.Full)` with
   nothing written, otherwise the record is inserted in order
   (`Ok(count + 1)`); in both successful cases the live prefix is
   `lwwUnion` of the old set and the one-record delta `lwwDelta`; a zero
   timestamp is `Err(.Invalid)` (`lwwset_touch_invalid`) and a count
   beyond the storage `Err(.ShapeMismatch)` (`lwwset_touch_shape`), both
   with nothing written. Since the results are the merge functions
   applied to the delta, validity is preserved and the delta-mutator law
   holds: in the model the result is the join of the old state with
   `single key`, `lwwAddDelta` or `lwwRemoveDelta` (`gset_add_refines`,
   `lwwset_add_refines`, `lwwset_remove_refines`), and over the
   extraction a successful `gset_merge` or `lwwset_merge` of the old set
   with the delta leaves the same live storage as the mutator
   (`gset_add_eq_merge_delta`, `lwwset_touch_eq_merge_delta`).
3. **Hand models**: the G-Set, 2P-Set and LWW-Element-Set lattices; the
   canonical sorted and compact layouts; the dot store with add-wins,
   removal of observed dots only, the multi-value register's maximal
   antichain, and the delta laws. The two-pointer loops of
   `gset_merge`, `lwwset_merge` and `dots_merge` and the context
   compaction inside `dots_merge` are related to these models by the
   theorems of item 2, as are `gset_add`, `lwwset_add` and
   `lwwset_remove`. **`ctx_add` adds a dot and compacts**
   (`CrdtDotsMutatorRefinement.lean`, `ctx_add_spec`), for every input
   under these hypotheses: span lengths below `2^32`; the first `count`
   cloud words strictly increasing, the vector's words within
   `DOT_SEQ_MAX`, the context compact; the dot's actor inside the vector;
   `count` below the cloud's length (`ctx_add` does not check for room);
   fuel above `count + 2`. Then the vector and the live cloud it leaves
   are `compactL` of the old vector against `gsetUnion` of the old cloud
   and the dot — the function `dots_merge` applies to a united cloud — so
   the context holds exactly the old dots and the new one
   (`ctx_add_has`) and is valid again (`ctx_add_valid`). The proof covers
   the dot the vector covers, the dot that extends the vector (the absorb
   loop and `words_shift_down`, on its window path and its general path),
   and the dot that is or becomes a cloud dot. About the entry mutators,
   for every input and fuel: a successful `dots_assign` returns a delta
   with a live entry whose dot has a non-zero sequence number
   (`dots_assign_live_seq`), and a successful `dots_clear` a delta
   without a live entry (`dots_clear_no_live`). `dots_assign` advances
   the actor's vector word without compacting:
   `dots_assign_not_compact` is a kernel-checked instance — `vv = [0]`,
   the cloud dot `(0, 2)`, no entries, assign for actor 0 — where the
   state is accepted by `dots_valid` before the call and refused after
   it (the cloud dot is now adjacent to the vector). A replica that
   assigns only under its own actor holds no cloud dot of that actor, so
   it does not reach this state; the precondition is the caller's.
   **`dots_assign` refines the model** (`CrdtDotsAssignRefinement.lean`).
   `dots_assign_spec` states every outcome, for a range
   `lo <= hi <= count` inside the storage, span lengths below `2^32` and
   fuel above `count + 1`: `Err(.ActorOutOfRange)` when the actor is
   outside the vector or not below `DOT_ACTOR_LIMIT`, otherwise
   `Err(.Overflow)` when its vector word is not below `DOT_SEQ_MAX`,
   otherwise `Err(.Full)` when nothing is removed and the store is full or
   `record` is set and `dead` is shorter than the range (`AssignFull`),
   each with the entries, the vector and `dead` unchanged; otherwise `Ok`
   with the delta (the entry `(key, nextDot)`, the count
   `count + 1 - (hi - lo)`), the live entries being the old ones below
   `lo`, the new entry and the old ones from `hi` on, the storage past
   them untouched, the actor's vector word advanced by one, and `dead`
   holding the removed entries at its front when `record` is set and
   unchanged otherwise. The proof covers the recording loop,
   `dots_shift_up` and both paths of `dots_shift_down`.
   `dots_assign_refines` adds, for a state that satisfies everything
   `dots_valid` checks (`DotsChecked`), an actor in the vector with a
   sequence number left, room, a new entry that sorts above the entries
   below `lo` and below those from `hi` on (the callers' guarantee), a
   range `[lo, hi)` holding exactly the live entries whose key satisfies
   a predicate `drop`, and a cloud without a dot of `actor`: the call
   returns `Ok`, the state it leaves satisfies `DotsChecked` again
   (`assignState_checked`), denotes `DotStore.assign` of the state before
   under `drop`, the key and the new dot (`assignState_refines`), and the
   new dot was not in the context before (`nextDot_fresh`, from validity
   alone). `assignState_checked` uses less than the caller's precondition
   about the cloud: only that it does not hold the dot after the new one,
   the situation of `dots_assign_not_compact`. **`dots_clear` refines the
   model**, in the same file and under the same conventions.
   `dots_clear_spec`: `Err(.Full)` with the entries and `dead` unchanged
   exactly when `record` is set and `dead` is shorter than the range;
   otherwise `Ok` with a delta without a live entry and the count
   `count - (hi - lo)`, the live entries being the old ones below `lo`
   and from `hi` on, the storage past them untouched, and `dead` as for
   `dots_assign`. `dots_clear_refines`: for a `DotsChecked` state and a
   range holding exactly the live entries whose key satisfies `drop`, the
   state after satisfies `DotsChecked` (`clearState_checked`) and denotes
   `DotStore.clear` (`clearState_refines`); the vector and the cloud are
   not passed to `dots_clear`. The public wrappers that
   compute `lo` and `hi` and call `dots_assign` or `dots_clear` are not
   covered. **`dots_apply_delta` refines the model's delta join**, in the
   same file. `dots_apply_delta_spec` states every outcome for a state
   that satisfies `DotsChecked`, span lengths below `2^32`, and fuel above the entry, cloud and dead
   lengths plus three: `Err(.ActorOutOfRange)` exactly when the live dot
   or a dead dot names an actor outside the vector; otherwise
   `Err(.Full)` exactly when `DeltaFull` holds — more delta dots take a
   cloud word (the context neither holds them nor is directly extended by
   them, counted against the context before the call, repeats included)
   than the cloud has free, or the live entry is fresh, the store is full
   and it holds none of the dead entries; each with the entries, the
   vector and the cloud unchanged (`Err(.ShapeMismatch)` for a count
   beyond its storage is `dots_apply_delta_shape`). Otherwise `Ok`, and
   the live state is `Applied`: it satisfies `DotsChecked` again, its
   entries are the old ones not listed dead plus the live entry when its
   dot was not in the context, and its context holds the old dots and
   the delta's. `Applied.refines` and `dots_apply_delta_refines`: that
   state denotes `DotStore.join` of the old state with the delta
   (`deltaOf`: the live entry; its dot and the dead dots as context),
   provided the delta's dots name one event each — an entry of the state
   that shares its dot with the live entry or with a dead entry has that
   entry's key, and the live entry is not also listed dead. Outside
   these two conditions `dots_apply_delta` and `dots_merge` differ, on
   kernel-checked inputs: `dots_apply_delta_two_keys` (the state holds
   `(8, d)`, the delta lists `(7, d)` dead: the entry stays, the join
   removes it; the source excludes this case) and
   `dots_apply_delta_live_dead` (the delta lists its live entry as dead:
   the entry is removed and not inserted again, the join keeps it; no
   mutator produces such a delta). The two conditions `ctx_add` relies
   on, at both of its call sites: the dot's actor is in the vector
   (proved), and room in the cloud. `dots_apply_delta` does not establish
   `count < cloud.size`, the hypothesis of `ctx_add_spec`: it calls
   `ctx_add` with a full cloud whenever the dot takes no cloud word
   (`dots_apply_delta_live_dead` runs with an empty cloud span). It
   establishes room for every dot that takes one, which is what `ctx_add`
   uses: `ctx_add_room` is `ctx_add_spec` under that weaker hypothesis,
   and the applying loop keeps the number of such dots still to come
   (`needCount`) within the free cloud words (`apply_loop2`,
   `needCount_after_add`). Sequence 0: a live entry whose dot the vector
   covers — one with sequence number 0 and an actor of the vector in
   particular — is not inserted and the dead dots are still applied, for
   every input and fuel (`dots_apply_delta_seq_zero`,
   `dots_apply_delta_covered`). The storage past the returned counts is
   not described. The count of needed cloud words is 64 bits wide, so it
   cannot wrap for any `dead` span, and the theorem has no bound on the
   number of dead entries beyond the span length. **The delta-mutator law holds over the extraction** for
   `dots_assign` and `dots_clear` (`dots_assign_eq_apply_delta`,
   `dots_clear_eq_apply_delta`): under the hypotheses of
   `dots_assign_refines` or `dots_clear_refines` with `record` set, a
   state in which a dot is attached to one key (`DotsFunctional`, the
   model's `Valid.functional`; `dots_valid` does not check it), a range
   of fewer than `2^32 - 1` entries and fuel above the range, entry and
   cloud lengths plus three, `dots_apply_delta` called on the state the
   mutator started from, with the returned delta's live entry and the
   entries the mutator recorded in `dead`, returns `Ok` and leaves the
   same live entries, the same vector and the same cloud as the mutator.
   The proof goes through the model (`assign_eq_join_delta`,
   `clear_eq_join_delta`) and canonicity (`dotsOf_inj`). **The public
   wrappers**, classified by reading the extraction. Direct compositions
   — a shape check, range searches that do not write, and one call of
   `dots_assign` or `dots_clear`: `mvreg_write_delta`, `mvreg_write`;
   `awset_add_delta`, `awset_add`, `awset_remove_delta`, `awset_remove`;
   the flags (`ewflag_enable` and `dwflag_disable` are `mvreg_write` at
   key 0, `ewflag_disable` and `dwflag_enable` are `awset_remove` at key
   0); `ormap_set_add_delta`, `ormap_set_add`, `ormap_set_remove_delta`,
   `ormap_set_remove` (the `awset` functions at the packed key);
   `rwset_event` with `rwset_add_delta`, `rwset_add`,
   `rwset_remove_delta`, `rwset_remove`; `ormap_put_event` with
   `ormap_put_delta`, `ormap_put`; `ormap_remove_delta`, `ormap_remove`.
   Not a direct composition: `ormap_counter_event` with
   `ormap_counter_inc_delta` and `ormap_counter_inc`, which searches the
   key's range for the actor's entry and then calls `dots_assign` once,
   or `dots_clear` and then `dots_assign` on the intermediate state, and
   assembles the delta itself. Corollaries are proved for the register,
   the add-wins set, the flags, the set-valued map, the remove-wins
   set and the map of registers. `key_range`: on a
   sorted store `dots_lower` and `dots_upper` return the range `[lo, hi)`
   of the entries of a key, with smaller keys below it and greater keys
   from `hi` on, and write nothing. `awset_add_delta_refines` and
   `awset_add_refines`: on a state that satisfies `DotsChecked`, with an
   actor of the vector that has a sequence number left, a cloud without
   a dot of the actor and room (`AssignFull` fails for that range; the
   form without a delta passes a one-entry scratch span and does not
   record), the call returns `Ok` and the state after satisfies
   `DotsChecked` and denotes `DotStore.add`. `awset_remove_delta_refines`
   (when `dead` holds the range) and `awset_remove_refines` (always):
   `Ok` and `DotStore.remove`. `mvreg_write_delta_refines` and
   `mvreg_write_refines`: `Ok` and `DotStore.assign` dropping every
   sibling, the write of `register_write`. The flags and the set-valued
   map are equal to those functions as extracted
   (`ewflag_enable_eq`, `dwflag_disable_eq`, `ewflag_disable_eq`,
   `dwflag_enable_eq`, `ormap_set_add_delta_eq`, `ormap_set_add_eq`,
   `ormap_set_remove_delta_eq`, `ormap_set_remove_eq`), so their
   corollaries are those theorems at key 0 and at `ormapKey k e`.
   **The remove-wins set's wrappers refine the model**
   (`CrdtWrapperRefinement.lean`). The model's keys are pairs
   `(element, polarity)` and the code's are words `2e + polarity`
   (`rwKey`); `rwStore` reads a store of words as a store of pairs, and
   loses no entry (`rwStore_entries`: every word is the key of one pair
   with an element below `2^63`; `rwKey_inj`). `rwset_event_eq`: on a
   sorted store and an element below `2^63` the three searches return,
   without writing, the range `[lo, hi)` of the element's entries of
   either polarity (`RwRange`), and `rwset_event` returns what
   `dots_assign` returns at that range under the packed key, whatever
   the outcome; `rwset_event_invalid`: an element of `2^63` or more is
   `Err(.Invalid)` with nothing written. `rwset_event_refines`, and
   `rwset_add_delta_refines`, `rwset_add_refines`,
   `rwset_remove_delta_refines`, `rwset_remove_refines` for the public
   functions: under the hypotheses of `awset_add_delta_refines` and an
   element below `2^63`, the call returns `Ok`, the state after
   satisfies `DotsChecked`, and `rwStore` of it is `rwAdd` or `rwRemove`
   of `rwStore` of the state before, under the actor's next dot.
   `rwset_event` does not check its `polarity` argument; the theorems
   are about 0 and 1, the only values its callers pass.
   **The map of registers' wrappers refine the model**, in the same
   file. The model's keys are pairs `(map key, value)` and the code's
   are words `k << 32 | value` (`ormapKey`); `mapStore` reads a store of
   words as a store of pairs and loses no entry (`mapStore_entries`,
   `ormapKey_inj`). `ormap_span_spec`: on a sorted store `ormap_span`
   returns, without writing, the range `[lo, hi)` of the entries whose
   high 32 bits are `k` (`MapRange`), by two `dots_lower` calls, or by
   one and `count` for `k = 2^32 - 1`, where `(k + 1) << 32` would
   wrap. `ormap_put_event_eq` and `ormap_remove_delta_eq`:
   `ormap_put_event` returns what `dots_assign` returns at that range
   under the packed key, and `ormap_remove_delta` what `dots_clear`
   returns, whatever the outcome. `ormap_put_event_refines`,
   `ormap_put_delta_refines`, `ormap_put_refines`: under the hypotheses
   of `awset_add_delta_refines` the call returns `Ok`, the state after
   satisfies `DotsChecked`, and `mapStore` of it is `OrMap.put` of
   `mapStore` of the state before, under the actor's next dot.
   `ormap_remove_delta_refines` (when `dead` holds the range) and
   `ormap_remove_refines` (always): `Ok` and `OrMap.remove`.
   **The delta-mutator law, function by function**, in the same file
   (`DeltaLaw`): `awset_add_delta_law`, `awset_remove_delta_law`,
   `mvreg_write_delta_law`, `rwset_add_delta_law`,
   `rwset_remove_delta_law`, `ormap_put_delta_law`,
   `ormap_remove_delta_law`. Under the hypotheses of the function's
   refinement theorem, a state in which a dot is attached to one key
   (`DotsFunctional`), the cloud as a span and a count below `2^32 - 1`
   (so that the range has fewer than `2^32 - 1` entries, the bound of
   `dots_apply_delta_spec`): the function returns `Ok` with its delta,
   and `dots_apply_delta` called on the state the function started
   from, with the delta's live entry and the entries the function
   recorded in `dead`, returns `Ok` and leaves the same live entries,
   vector and cloud. The delta forms of the flags and of the set-valued
   map are these functions at key 0 and at the packed key.
   **The counter-valued map's increment refines the model**
   (`CrdtMapCounterRefinement.lean`). The model keys an entry by
   `(map key, (actor, count))`; `counterStore` reads the actor from the
   entry's dot and the count from the low 32 bits of its key. Two actors
   with equal counts share a key word, so the entry the increment
   removes is identified by its index. `ormap_counter_event_refines`: on
   a state that satisfies `DotsChecked`, with an actor of the vector
   that has a sequence number left, a cloud without a dot of the actor,
   and at most one entry of the actor under the key (`OwnOnce`),
   `ormap_span` returns the key's range and the scan stops at the first
   index of it whose dot is of the actor, or at its end
   (`counter_search_loop`). At the end, with a free slot
   (`counter_event_new`): `Ok`, the count grows by one, and the state
   after is `OrMap.counterInc` with `amount` as the actor's count. At an
   entry, when the sum of `amount` and its count fits 32 bits and `dead`
   is not empty when recording (`counter_event_replace`): `Ok` — the
   inner `dots_clear` and `dots_assign` do not fail, as the source says
   — the count is unchanged, and the state after is `OrMap.counterInc`
   with the sum. In both the state after satisfies `DotsChecked`. The
   code does not check `OwnOnce`: on the kernel-checked state of
   `ormap_counter_event_two_own`, where actor 0 holds the counts 5 and 7
   under one key, an increment by 1 leaves the entries 6 and 7, and the
   model's increment leaves the actor one entry. `OwnOnce` is the
   caller's: the argument, not proved, is that a replica which keeps its
   state holds one entry of its own actor per key. Its own increments
   each replace that entry and a key removal clears it; its context
   covers every dot of its actor, so neither `dots_merge` nor
   `dots_apply_delta` inserts an entry under one; and they remove
   entries, never add a second. A replica that takes another actor's
   entries from deltas delivered out of causal order can hold two of
   that actor (section 7), but does not increment as that actor. Tested,
   in `TestE2EStdlibCrdtCounterOwnOnce`
   (`compiler/e2e_stdlib_crdt_counter_own_test.go`, compiled and
   interpreted): one entry after each of an actor's own increments and
   key removals, after full-state merges, and after its increments are
   delivered in the wrong order. The same test reaches the two-entry
   state of the instance through the public API, by the one route
   found: a replica that lost state and kept its actor index (section 8,
   outside the contract) joins the delta of its own later increment.
   What the code does there, stated because it is not the model's
   increment: the scan stops at the actor's first entry in key order,
   its smallest count; that entry is replaced and is the one entry the
   delta lists; the other stays. The value grows by exactly the amount
   (12, then 13, 14, 15 under increments of 1, where the actor's
   increments sum to 8, 9, 10: the restored 5 stays counted twice, and
   no increment is lost), the actor holds two entries after every later
   increment until the key is removed, and replicas that exchange the
   deltas or their states hold the same two entries. The anti-entropy
   layer of section 15 does not prevent it once its own durability rule
   is broken: a restored replica whose `seen` is ahead of its store
   accepts an interval whose dots each extend its vector by one (after
   an increment of 5, a key removal and an increment of 2, restored to
   the state after the 5, it takes the relayed increment of 2, reads 7,
   and after an increment of 1 reads 8, where it read 2 before the
   loss). The public forms are
   `ormap_counter_event` with and without recording
   (`ormap_counter_inc_delta_eq`, `ormap_counter_inc_eq`). The
   remove-wins set (`CrdtRemoveWinsLaws.lean`) is the dot
   store over keys `(element, polarity)`, an abstract model that does not
   mention the `2e + polarity` packing: add and remove are `assign` and
   so equal the join with their delta (`rwAdd_eq_join_delta`,
   `rwRemove_eq_join_delta`); a concurrent add and remove from one state
   merge, in either order, to a state without the element (`remove_wins`);
   an add that has observed the remove restores the element and keeps it
   after merging with the remover again (`add_after_remove_restores`);
   other elements are untouched (`rwAdd_frame`, `rwRemove_frame`,
   `concurrent_frame`); convergence is `DotStore.lattice`'s
   (`rw_converges`). The observed-remove map (`CrdtMapLaws.lean`), all of
   it at the level of an abstract model that does not mention the 32-bit
   packing or the range searches. Generic composition: a map as a function
   from keys into a semilattice, merged key by key, is a semilattice
   whenever the value type is (`Semilattice.map_lattice`, by
   `Semilattice.pi`). The map itself is the dot store over keys `(map key,
   embedded value)` (namespace `OrMap`): its join seen key by key is the
   join of the per-key stores under the shared context (`slice_join`);
   key removal is `clear` and put is `assign`, each equal to the join with
   its delta (`remove_eq_join_delta`, `put_eq_join_delta`); a put and a
   removal of one key from one valid state merge, in either order, to a
   state where the key is present with exactly the new entry
   (`update_wins`; `update_survives` for any `assign` under the key,
   `set_update_wins` for the set-valued map); a removal cancels exactly
   the entries it observed (`remove_observed_only`); other keys are
   untouched (`put_frame`, `remove_frame`, `concurrent_frame`); for the
   counter-valued map the value after the merge of a concurrent increment
   and removal is the count of the incrementer's new entry
   (`counter_update_wins`) and the value after a removal is zero
   (`counter_remove_value`); convergence is `DotStore.lattice`'s
   (`OrMap.converges`). The bounded counter (`CrdtBoundedLaws.lean`, namespace
   `Bounded`): the pointwise maximum is a semilattice, the mutators are
   inflationary, and the invariant `Valid` (no actor has spent more than
   it holds) holds initially, is preserved by increment, by decrement and
   transfer under their guards, and by the merge of two valid states that
   are row-consistent, and implies `value >= 0` (`valid_value`). That
   replicas' states are row-consistent is the single-writer discipline,
   checked by TLC on bounded instances (section 10), not proved. The
   sequence (`CrdtSeqLaws.lean`, namespace `Seq`), as a set of nodes with
   a set of deletions, a node standing for its whole immutable record:
   the join is a semilattice (`Seq.lattice`, so `Seq.converges`, and
   `Seq.read_converges` for any function of the state); insert and delete
   are joins with their deltas and inflationary (`insert_inflationary`,
   `delete_inflationary`); a delete is idempotent (`delete_idem`),
   commutes with every join (`delete_join`, `delete_join_right`), with
   other deletes and with inserts (`delete_comm`, `delete_insert_comm`),
   and a deleted element is never visible again (`deleted_stays`); the
   mutators keep "deleted nodes are held" (`join_wf`, `insert_wf`,
   `delete_wf`) and closure under the origins a node needs (`join_closed`,
   `insert_closed`, `delete_closed`); and two node arrays strictly
   increasing by id that represent one state are equal
   (`layout_canonical`, by `Sorted.ext`). Over the extraction: a failed
   `seq_merge` leaves the destination nodes, the vector and the index
   unchanged (`seq_merge_failure_frame`).
4. **The sequence's validity check, reads, deletes and inserts, over
   the extraction**
   (`CrdtSeqRefinement.lean`), for every input with span lengths below
   `2^32`. The invariant of the state is `SeqValid`: the clauses of
   `seq_valid` (section 6.1), and `seq_valid` decides it
   (`seq_valid_spec`; `seq_find_spec` for its binary search, which is
   sound on any array and complete on a sorted one). The document order
   is defined from the nodes alone (`order`: the traversal from the root,
   left children with their subtrees in id order, the node, right
   children the same way) and the abstract value is the values of its
   nodes that are not deleted (`doc`). Under `IndexReads` — the index is
   long enough and records the node count, the nodes are a tree under the
   root, order slot `q` names the `q`-th node of `order` with its deleted
   bit, and word 1 is the length of `doc` — `seq_len` returns the length
   of `doc` (`seq_len_spec`) and `seq_read` writes `doc` to the front of
   `out`, leaves the rest and returns that length (`seq_read_spec`), or
   answers `Full` with `out` untouched when `out` is shorter
   (`seq_read_full`). Kernel-checked instances: on four nodes with a
   left child, concurrent right siblings and a deletion, `order` is the
   order `seq_index` writes (`sample_index`); a forged cycle of two nodes
   passes `seq_valid` and is refused by `seq_index`, so `SeqValid` does
   not make the nodes a tree (`seq_valid_cycle`); and the read functions
   test only the node count the index records, so with an index built
   before a deletion arrived `seq_len` answers 1 and `seq_read` writes
   the deleted value where the document is empty
   (`seq_read_stale_index`): `IndexReads` is a precondition the code
   checks only in part, which is why `seq_merge` marks the index it is
   given, also when it changes no count (`seq_merge_marks`, below).
   Remote deletes: the order is a function of ids, parents and sides
   only (`order_map`), so marking a node deleted removes its element
   from `doc` and moves nothing (`doc_markId`) and keeps `SeqValid`
   (`valid_markId`). The mutators' index invariant is `Indexed`:
   `IndexReads`, every node named by exactly one order slot, and each
   block count equal to the number of visible slots of its block (the
   depth columns are not stated yet). On a live prefix that satisfies
   `SeqValid` with an index that satisfies `Indexed`, and node storage no
   longer than the index's capacity, `seq_apply_delete` leaves the live
   nodes with the node of the id marked, valid, with an index that
   satisfies `Indexed` for them, and a document that is the old one
   without that element; it answers `Invalid` for an id that is not held
   and `Ok(false)` for a node already deleted, both with nothing
   changed, and `Ok(true)` otherwise (`seq_apply_delete_spec`,
   `seq_apply_delete_doc`; `seq_find_span_spec`, `seq_slot_of_spec`,
   `seq_bury_eq`, `bury_indexed` for its parts). Local deletes:
   `seq_locate` returns a visible slot with exactly `position` visible
   slots before it, for a position below the visible length, in both
   directions of its block search (`seq_locate_spec`); under the same
   hypotheses and for a position below the length of `doc`, `seq_delete`
   returns the id of a held node, leaves the live nodes with that node
   marked, valid, with an index that satisfies `Indexed`, and a document
   that is the old one with the element at the position erased
   (`seq_delete_spec`); a position at or past the end is refused with
   `Invalid` and nothing changes (`seq_delete_invalid`); and the returned
   id is the delta, which `seq_apply_delete` at a replica with the same
   live nodes answers with `Ok(true)` and the same live nodes
   (`seq_delete_delta`). On the stale index of `seq_read_stale_index`,
   `seq_delete` at position 0 returns the id of the node that is already
   deleted (`seq_delete_stale_index`, kernel-checked). Hence deletes converge
   over the extracted code: two replicas with the same live nodes that
   apply delete deltas of the same set of ids, in any order and any
   number of times, hold the same live nodes and read the same document
   (`applyDeletes_spec`, `applyDeletes_converges`). `seq_merge` has a
   precondition `seq_valid` cannot check: two states that pass
   `seq_valid` and hold different records under one id (a right child of
   the root in one, a left child of node 1 in the other) merge into a
   state `seq_valid` refuses (`seq_merge_disagree`, kernel-checked), so
   that the merge keeps `SeqValid` needs records of one id to agree in
   everything but the deleted bit, which correct replicas guarantee and
   `seq_valid` on each state alone cannot check.
   Remote inserts (`CrdtSeqTreeRefinement.lean`,
   `CrdtSeqPlaceRefinement.lean`, `CrdtSeqInsertRefinement.lean`,
   `CrdtSeqApplyRefinement.lean`): the inserts read the two depth
   columns, so the invariant gains `Depths` — slot `q` of each column
   holds the column of the `q`-th entry of the annotated order (`orderC`:
   the traversal with, for each node, the depth of its nearest
   ancestor-or-self that is a right child and of the nearest that is a
   left child), and the order is complete at depth `len(nodes)`. The
   deletes keep it (`depths_bury`, `seq_apply_delete_depths`,
   `seq_delete_depths`). In the model, the order of the nodes with a new
   leaf is the old one with the leaf at the slot `leafPlace` computes
   (`orderC_insert`): after the subtrees of the siblings on its side that
   sort before it, which is where the column search stops
   (`scan_siblings`; `seq_right_slot_spec` and `seq_left_slot_spec` for
   the two loops). `seq_place_spec` states what `seq_place` writes, word
   by word. On a valid live prefix whose index satisfies `Indexed` and
   `Depths`, with room in the storage, `seq_apply_insert` of a
   well-formed node that is not held and whose parent and right origin
   are held answers `Ok(count + 1)`; the live nodes are the old ones with
   the node at its sorted position; the vector word of its actor is
   raised to its sequence number; the state is valid and the index
   satisfies both invariants; the order is the old one with the node at
   that slot; and the document gains exactly the node's value at the rank
   of the slot among the visible elements, or nothing when the node
   arrives deleted (`seq_apply_insert_new`). A node already held whose
   record agrees with the delta answers `Ok(count)` and gets the delta's
   deleted bit (`seq_apply_insert_held`). An actor outside the vector, a
   node that is not well formed, a held node whose record disagrees, a
   missing parent or right origin and full storage are refused with
   nothing written (`seq_apply_insert_refused`); with the two theorems
   before, these are all the cases.
   Local inserts (`CrdtSeqLocalRefinement.lean`): under the same
   invariants, with room in the storage, an actor of the vector whose
   sequence is not exhausted and a position at most the length of the
   document, `seq_insert` returns `Ok(node)` with the next dot of the
   actor as id; the node is well formed, not held, and its parent and
   right origin are held; the live nodes are the old ones with the node at
   its sorted position; the actor's vector word grows by one; the state is
   valid and the index satisfies both invariants; and the document is the
   old one with the value at the position (`seq_insert_spec`). The two
   cases of the Fugue rule are the two column tests of the code: a left
   neighbor without a right child gets the node as its right child, and
   otherwise the node that follows it, which then has no left child, gets
   it as its left child; in both the node's slot is the one after the
   left neighbor (`local_place_right`, `local_place_left`). The returned
   node is the delta: `seq_apply_insert` of it at a replica with the same
   live nodes answers `Ok(count + 1)` and leaves the same live nodes
   (`seq_insert_delta`). The five refusals, in the order the code tests
   them — the header test of the index, the actor, the actor's exhausted
   sequence, a position above the visible length the index records, full
   storage — each return their error with the nodes, the vector and the
   index unchanged, on any input (`seq_insert_refused`).
   The index (`CrdtSeqShapeRefinement.lean`, `CrdtSeqLinkRefinement.lean`,
   `CrdtSeqWalkRefinement.lean`, `CrdtSeqIndexRefinement.lean`): on a
   state that satisfies `SeqValid`, with an index that has a header and
   fits the nodes and a scratch of `seq_scratch_words(len(nodes))` words,
   `seq_index` terminates; when the document order holds every node it
   answers `Ok` with the length of `doc` and the index it writes
   satisfies `Indexed` and `Depths` (so `IndexReads`), and otherwise it
   answers `Invalid` and leaves the index untouched (`seq_index_spec`).
   The condition is tree shape: `Rooted`, every node has a chain of
   parents that ends at a child of the root, holds exactly when the order
   has `len(nodes)` nodes (`rooted_iff`), so a valid tree is indexed
   (`seq_index_tree`) and a valid state with a cycle is refused
   (`seq_index_not_tree`; the forged cycle of `seq_valid_cycle` is one,
   `forgedCycle_not_rooted`). With no header, an index that describes
   fewer records than the nodes or too little scratch the answer is
   `Full` and nothing is written, for any nodes (`seq_index_full`). Two
   clauses of the invariants that the insert and delete theorems carry
   are consequences of `SeqValid` and are no longer assumptions of their
   own: the traversal from the root is complete at depth `len(nodes)` on
   every valid state, a tree or not, because a node has one parent and a
   chain of parents has no duplicates (`order_deep`, the `deep` clause of
   `Depths`; `Depths.of_cols`), and no node occurs twice in the order
   (`order_nodup`), so under `IndexReads` every array position is named
   by exactly one slot (`once_of_reads`, the `once` clause of `Indexed`;
   `Indexed.of_reads`). The code side: the two linking loops leave, for
   every node and the root, the list of its children on each side in id
   order, threaded through the scratch (`seq_index_links`; a valid state
   is closed, so the loop never meets an absent parent); the walk, a
   machine with four states, emits the subtree of a node in document
   order with its two depth columns and returns to the node with the
   column it had overwritten restored, in three iterations per node
   (`walk_node`, `walk_list`, `walk_root`); the last loop copies the
   three columns and counts the visible slots of each block
   (`seq_index_loop4`). The walk overwrites the first-child word of each
   node it passes, so its proof needs the subtrees of two siblings to
   share no node, which is `order_nodup`.
   The merge (`CrdtSeqMergeRefinement.lean`): for vectors of the
   destination vector's length, `seq_merge` answers `Ok` with the length
   of the two-pointer union of the nodes (`seqUnion`), stores the union at
   the front of the destination and the pointwise maximum in the vector,
   exactly when the union fits the destination and has at most
   `SEQ_SLOT` nodes, and otherwise answers `Full` with the destinations
   and the index untouched (`seq_merge_spec`); on `Ok` the index is the
   one given with `SEQ_NONE` in its first word (`marked`). On sorted nodes the union
   holds, under each id, the node of the side that holds it, or
   `seq_join` of the two (`seqUnion_refines`); it is commutative,
   associative and idempotent with no hypothesis on the records
   (`seqUnion_comm`, `seqUnion_assoc`, `seqUnion_idem`). When the records
   of one id in the two states agree in everything but the deleted bit
   (`Agree`), `seq_join` of them is the first with the deleted bits OR-ed
   (`seqJoin_agree`), and the merge of two states that satisfy `SeqValid`
   satisfies it for the joined vector; it is a tree when both sources are
   (`seq_merge_valid`, `rooted_union`). Such a merge of two trees followed
   by `seq_index` leaves a state that satisfies `SeqValid`, `Indexed` and
   `Depths`, with the visible length of the document of the union
   (`seq_merge_index`). The merges in the two orders leave the same live
   nodes and the same vector, hence the same document, so replicas that
   have exchanged their states read the same sequence (`seq_merge_comm`);
   a state merged with itself is unchanged (`seq_merge_idem`). The
   index: no node count and no capacity pass the header test of the
   reads or of the mutators on a marked index, for any index and any
   nodes (`marked_reads`, `marked_fits`), so `seq_len`, `seq_read`,
   `seq_insert`, `seq_delete`, `seq_apply_delete` and `seq_apply_insert`
   answer `ShapeMismatch` and write nothing (`seq_len_marked` and its
   five siblings), and the index a successful merge returns is refused
   by the reads for every node array (`seq_merge_marks`). The merge of a
   replica that holds a node visible with one that holds it deleted,
   which answers the same count and used to leave an index that showed
   the deleted element, is the kernel-checked `seq_merge_marks_instance`:
   the reads refuse the index, and after `seq_index` they read the empty
   document. The node count: a union of more than `SEQ_SLOT` nodes is
   `Full` with nothing written (`seq_merge_oversize`), and an `Ok` counts
   at most `SEQ_SLOT` nodes (`seq_merge_ok_slots`). One precondition the
   code does not check: agreement (`seq_merge_disagree`).

Not proved: the error outcomes
of `ormap_counter_event`, the entry it records in `dead` and the
delta-mutator law for `ormap_counter_inc_delta`; that an actor's own
replica holds at most one entry of the actor per key (`OwnOnce`; tested,
with the state loss that breaks it);
that the states a replica
reaches attach each dot to one key; the
remove-wins set's `rwset_contains` against its model (tested, not proved); the map's `ormap_range`, `ormap_contains` and `ormap_counter_value` against its model, an increment's effect on
the counter value at one replica, and that the model's value relation
`CounterValue` is functional (tested, not proved); `pncounter_value` as the composition of its two
sums; the bounded counter's sums and guards (`bcounter_local`,
`bcounter_value`, the success paths of its mutators) against its model; **anything about the sequence's document order** — that the Fugue traversal satisfies the strong list specification (intention preservation), forward non-interleaving, or the backward statement with its exceptions is tested and model-checked on bounded instances, not proved, and no mechanized proof of it is known to us — `seq_index` on a state that `seq_valid` refuses (an absent parent, a left child of the root; the source says `Invalid`), beyond `seq_index_full`, and associativity stated over three calls of `seq_merge` (it is `seqUnion_assoc` on the live nodes `seq_merge_spec` gives); anything about the generated C (the backend is tested, as for causal
frontiers).

## 10. The replication protocols, model-checked

The Lean laws are about the algebra. They do not exercise a protocol:
replicas, a network that loses, duplicates, reorders and delays, delta
buffers and acknowledgements. Those are specified in TLA+ under
`spec/tla/crdt/` and checked with TLC and Apalache. The Oak protocol
declarations of [112-protocols.md](112-protocols.md) were not used: a
protocol's data is a flat record of scalars, and these machines need
per-replica vectors, sets of messages, and fairness, so the modules are
hand-written and there is no projection to conform against.

Division of labor, and its limits:

- **Lean** proves the lattice laws for every input (section 9).
- **TLC** checks, on bounded instances, that the protocols built on those
  joins are safe and converge: every reachable state of the instance, and
  the liveness property under the stated fairness.
- **Apalache** checks inductive invariants (`Init => IndInv`,
  `IndInv /\ Next => IndInv'`, `IndInv => Safety`), which covers every
  reachable state of the instance without bounding the run length. Only
  `CausalContext` and `Hlc` carry type annotations and inductive
  invariants; the anti-entropy and delta modules are generic over operator
  constants and were checked with TLC only. That includes `CausalSync`
  (section 15): no inductive invariant is claimed for it. One would have
  to say, of every message in the network, which interval of its sender's
  history it carries; the module says that with a ghost history, and
  stating and discharging it without the ghost was not attempted.
- **The Go and Oak tests** tie the compiled package to the same
  definitions. Nothing in TLA+ is a statement about the compiled code.

| Module | What it specifies | Safety | Liveness |
| --- | --- | --- | --- |
| `AntiEntropy` (generic over a join) | local delta-mutators, full-state messages in a set (free duplication and reordering), loss | `NoInvention` (a state is exactly the join of the mutations delivered), `SEC` (equal delivered sets, equal states), `TypeProperty`, `Monotone` | `Converges` under weak fairness of delivery |
| `AEGCounter`, `AEPNCounter` | counters | value equals increments (minus decrements) delivered | as above |
| `AEBCounter` | bounded counter: increment, guarded decrement and transfer | value equals increments minus decrements delivered, `value >= 0`, and every local right `>= 0`, at every replica | as above (3 replicas with 3 operations: safety only) |
| `AELww` | LWW register, Lamport stamps | the register is the maximum `(ts, actor, value)` delivered | as above |
| `AEOrSet` (`TOrSet`) | add-wins set over dots and a context | an element is present exactly when a delivered add of it was not observed by any delivered event: add-wins and no resurrection | as above |
| `AERwSet` | remove-wins set over the same dots and context; add and remove are both dotted events | an element is present exactly when a delivered add of it is unobserved by every delivered event and no delivered remove of it is: remove-wins, and a later add restores | as above (3 replicas with 3 operations: safety only) |
| `AEMvReg` | multi-value register | the siblings are exactly the delivered writes no delivered write observed | as above |
| `AESeq` | sequence (Fugue): nodes `[id, parent, side]` and deleted ids; inserts at every visible position, deletes of every visible element; the document order as the recursive traversal | every delivered element is in the order exactly once; the document is exactly the delivered elements no delivered delete names; every element lies after the neighbor it was inserted after and before the one it was inserted before (intention preservation); `NonInterleaving` (forward: the earliest element with a given left origin directly follows it) | as above (2 replicas with 4 operations and 3 replicas with 3: safety only) |
| `AEOrMap` | observed-remove map with register values over the same dots and context; a put is a dotted event, a key removal is not | a key is present exactly when a delivered put of it is unobserved by every delivered put and removal, and its siblings are exactly those puts: observed-remove, update-wins, other keys untouched | as above (3 replicas with 3 operations: safety only) |
| `DeltaReplication` (`DRGCounter`, `DROrSet`) | Almeida et al. 2018, Algorithm 2: buffer, sequence numbers, acks, garbage collection, crash of volatile state, full-state fallback | the three above, and `AckSound` (what was buffered below an acknowledged number has reached the acknowledger) | `Converges` under weak fairness of sending and strong fairness of receipt, G-Counter with one operation only |
| `CausalSync` (`CSOrSet`, `CSGCounter`) | the layer of section 15, action for action: `sync_record`; `sync_send` (the interval or the full state; with `Echo = TRUE` the echo message and the interval that stops at the echo, section 15.12) and a sender that sends ahead of the acknowledgements; `sync_receive` with its refusal, its duplicate rule, the log cut after a full state and, with `Echo = TRUE`, the echo it keeps and the echo message it takes or refuses; `sync_ack` with the send that follows a refusal; `sync_collect`; a full log dropping its oldest record; a crash that loses the log, the acknowledged counters, the echoes and, optionally, `seen`. The network is a set (duplication, reordering) with loss | the three above, and `CausalMerging` (every join so far met the causal delta-merging condition), `SeenSound` (a replica holds everything the sender held at the change it has `seen`), `LogCovers` (the log is exactly the deltas of the changes `base .. next - 1`), `Numbered`, `QuiescentEqual` (replicas that have applied each other's every change are equal), `EchoSound` (what a replica held at the end of a neighbor's echo is what it held at its start joined with things that neighbor holds); for the set, `Bound` (**at most one entry per actor per element, at every replica, in every reachable state**) and `VectorContext` (the context is a version vector) | `Converges` under weak fairness of sending and strong fairness of receipt and acknowledgement, G-Counter: one operation with loss and any number of crashes; two operations with one crash that loses `seen`, without loss |
| `CausalContext` | vector plus cloud, compaction | `Exact` (covered dots are the observed dots), `CompactPreserves` | — |
| `Hlc` | Kulkarni et al. 2014, figure 5, clocks within a skew | `BoundedDrift` (`l - pt <= Skew`), `CounterBounded`, `Dominates`, `Increases` | — |

Correspondence of the three layers (the TLA+ joins are written clause for
clause after the Lean definitions):

| Oak | Lean | TLA+ |
| --- | --- | --- |
| `vv_merge`, `gcounter_merge` | `vvJoin`, `CausalFrontier.join` | `TGCounter!Join` |
| `gcounter_inc` and its delta, `gcounter_apply_delta` | `singleton`, `gcounter_apply_delta_spec` | `TGCounter!Deltas` |
| `pncounter_merge` | `pnLattice` | `AEPNCounter!Join` |
| `bcounter_merge`, `bcounter_inc`, `bcounter_dec`, `bcounter_transfer` | `Bounded.lattice`, `inc`, `dec`, `transfer` | `AEBCounter!Join`, `Deltas` |
| `bcounter_local`, `bcounter_value` | `Bounded.localRights`, `value`, `Valid` | `AEBCounter!Local`, `Value`, `Agrees` |
| `lww_less`, `lww_merge` | `lwwLess`, `lwwJoin` | `AELww!Less`, `Join` |
| `dots_merge` | `DotStore.join` | `TOrSet!Join` |
| `awset_add_delta`, `awset_remove_delta` | `assignDelta`, `clearDelta` | `TOrSet!AddDelta`, `RemoveDelta` |
| `rwset_add_delta`, `rwset_remove_delta` | `assignDelta` dropping both keys of the element (`rwAdd`, `rwRemove`) | `AERwSet!AddDelta`, `RemoveDelta` |
| `rwset_contains` | `rwHas` | `AERwSet!Elements`, `Agrees` |
| `ormap_put_delta`, `ormap_remove_delta` | `assignDelta`, `clearDelta` dropping the entries of the map key (`OrMap.put`, `OrMap.remove`) | `AEOrMap!PutDelta`, `RemoveDelta` |
| `ormap_contains`, `ormap_range` | `OrMap.has`, `OrMap.slice` | `AEOrMap!Present`, `Agrees` |
| `ormap_set_add_delta`, `ormap_counter_inc_delta`, `ormap_counter_value` | `OrMap.setAdd`, `OrMap.counterInc`, `OrMap.CounterValue` | — (not modeled) |
| `mvreg_write_delta` | `assignDelta` dropping everything, `register_write` | `AEMvReg!Deltas` |
| `seq_merge` | `Seq.lattice` | `AESeq!Join` |
| `seq_insert`, `seq_delete` and their deltas | `Seq.insert`, `Seq.delete` | `AESeq!InsertDelta`, `DeleteDelta` |
| `seq_index`, `seq_read` (the document order) | — (not modeled) | `AESeq!Order`, `Visible`, `Agrees`, `NonInterleaving` |
| `ctx_add`, `ctx_compact` | `Context`, `compact_ext` | `CausalContext!Observe`, `Compact` |
| `sync_record`, `sync_collect`, the log and its overflow | — (tested, not modeled) | `CausalSync!Record`, `GC`, `Trim`, `LogCovers` |
| `sync_send` | — | `CausalSync!Send`, `SendAhead`, `Message`, `EchoMsg`, `IntervalTo` |
| `sync_receive` | `Semilattice.apply_interval`, `Sync.Inv.interval`, `Sync.Inv.join` | `CausalSync!Deliver`, `DeliverEcho`, `Refuses`, `CausalMerging`, `SeenSound` |
| `sync_echo`, the echo per neighbor (section 15.12) | — | `CausalSync!Echoed`, `InEcho`, `BelowEcho`, `EchoSound` |
| `sync_ack_encode`, `sync_ack` | — | `CausalSync!Ack`, `Acked` |
| the per-actor entry bound (sections 7, 11, 15.1) | `Sync.Bounded`, `Sync.Inv.bounded`, `interval_bounded` | `CSOrSet!Bound`, `VectorContext` |
| `hlc_now`, `hlc_recv` (packed word) | `hlc_now_spec`, `hlc_recv_dominates` | `Hlc!Send`, `Recv` (the pair) |

TLC 1.8.0 (the jar pinned in `experiments/verification-poc/tools.lock.json`),
`spec/tla/crdt/check.sh`, on the machine of the benchmark section, under
load:

| Module | Constants | Checked | Result | Distinct states | Time |
| --- | --- | --- | --- | --- | --- |
| AEGCounter | Replicas = {1, 2},MaxOps = 3 | NoInvention SEC TypeProperty Monotone Converges | ok | 2002 | 2s |
| AEPNCounter | Replicas = {1, 2},MaxOps = 3 | NoInvention SEC TypeProperty Monotone Converges | ok | 15266 | 5s |
| AEBCounter | Replicas = {1, 2},MaxOps = 3 | NoInvention SEC TypeProperty Monotone Converges | ok | 6130 | 3s |
| AELww | Replicas = {1, 2},MaxOps = 3,Values = {1, 2} | NoInvention SEC TypeProperty Monotone Converges | ok | 20770 | 4s |
| AEOrSet | Replicas = {1, 2},MaxOps = 3,Elems = {1} | NoInvention SEC TypeProperty Monotone Converges | ok | 16798 | 5s |
| AERwSet | Replicas = {1, 2},MaxOps = 3,Elems = {1} | NoInvention SEC TypeProperty Monotone Converges | ok | 23330 | 4s |
| AEOrMap | Replicas = {1, 2},MaxOps = 3,Keys = {1},Values = {1, 2} | NoInvention SEC TypeProperty Monotone Converges | ok | 63134 | 22s |
| AEMvReg | Replicas = {1, 2},MaxOps = 3,Values = {1, 2} | NoInvention SEC TypeProperty Monotone Converges | ok | 23330 | 5s |
| AESeq | Replicas = {1, 2},MaxOps = 3 | NoInvention SEC TypeProperty NonInterleaving Monotone Converges | ok | 13218 | 6s |
| CausalContext | Actors = {1, 2},MaxSeq = 4 | TypeOK Exact Disjoint CompactPreserves | ok | 961 | 1s |
| Hlc | Nodes = {1, 2},MaxPt = 3,Skew = 1,MaxEvents = 5 | TypeOK Bounded BoundedDrift CounterBounded Dominates LastSane Increases | ok | 61588 | 4s |
| DRGCounter | Replicas = {1, 2},MaxOps = 1 | NoInvention SEC TypeProperty AckSound Monotone Converges | ok | 521 | 4s |
| AEGCounter | Replicas = {1, 2, 3},MaxOps = 3 | NoInvention SEC TypeProperty Monotone Converges | ok | 87482 | 31s |
| AEPNCounter | Replicas = {1, 2, 3},MaxOps = 2 | NoInvention SEC TypeProperty Monotone Converges | ok | 6530 | 6s |
| AEBCounter | Replicas = {1, 2, 3},MaxOps = 2 | NoInvention SEC TypeProperty Monotone Converges | ok | 2306 | 1s |
| AEBCounter | Replicas = {1, 2, 3},MaxOps = 3 | NoInvention SEC TypeProperty Monotone | ok | 193538 | 27s |
| AELww | Replicas = {1, 2, 3},MaxOps = 2,Values = {1, 2} | NoInvention SEC TypeProperty Monotone Converges | ok | 7682 | 8s |
| AEOrSet | Replicas = {1, 2, 3},MaxOps = 3,Elems = {1} | NoInvention SEC TypeProperty Monotone Converges | ok | 638918 | 335s |
| AEOrSet | Replicas = {1, 2},MaxOps = 3,Elems = {1, 2} | NoInvention SEC TypeProperty Monotone Converges | ok | 115962 | 23s |
| AERwSet | Replicas = {1, 2, 3},MaxOps = 2,Elems = {1} | NoInvention SEC TypeProperty Monotone Converges | ok | 7682 | 2s |
| AERwSet | Replicas = {1, 2, 3},MaxOps = 3,Elems = {1} | NoInvention SEC TypeProperty Monotone | ok | 1032194 | 68s |
| AEOrMap | Replicas = {1, 2},MaxOps = 3,Keys = {1, 2},Values = {1} | NoInvention SEC TypeProperty Monotone Converges | ok | 115962 | 56s |
| AEOrMap | Replicas = {1, 2, 3},MaxOps = 2,Keys = {1, 2},Values = {1} | NoInvention SEC TypeProperty Monotone Converges | ok | 19034 | 9s |
| AEOrMap | Replicas = {1, 2, 3},MaxOps = 3,Keys = {1},Values = {1} | NoInvention SEC TypeProperty Monotone | ok | 638918 | 92s |
| AEMvReg | Replicas = {1, 2, 3},MaxOps = 2,Values = {1, 2} | NoInvention SEC TypeProperty Monotone Converges | ok | 7682 | 3s |
| AESeq | Replicas = {1, 2},MaxOps = 4 | NoInvention SEC TypeProperty NonInterleaving Monotone | ok | 724098 | 77s |
| AESeq | Replicas = {1, 2, 3},MaxOps = 2 | NoInvention SEC TypeProperty NonInterleaving Monotone Converges | ok | 2786 | 3s |
| AESeq | Replicas = {1, 2, 3},MaxOps = 3 | NoInvention SEC TypeProperty NonInterleaving Monotone | ok | 327650 | 31s |
| Hlc | Nodes = {1, 2, 3},MaxPt = 2,Skew = 1,MaxEvents = 4 | TypeOK Bounded BoundedDrift CounterBounded Dominates LastSane Increases | ok | 35564 | 2s |
| DRGCounter | Replicas = {1, 2},MaxOps = 2 | NoInvention SEC TypeProperty AckSound Monotone | ok | 670017 | 33s |
| DROrSet | Replicas = {1, 2},MaxOps = 2,Elems = {1} | NoInvention SEC TypeProperty AckSound Monotone | ok | 1016273 | 65s |
| CSOrSet | Replicas = {1, 2},Writers = {1, 2},MaxOps = 2,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = FALSE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Bound VectorContext | ok | 206656 | 7s |
| CSGCounter | Replicas = {1, 2},Writers = {1, 2},MaxOps = 1,SeenDurable = FALSE,Loss = TRUE,MaxFaults = 0,Echo = FALSE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Monotone Converges | ok | 3373 | 39s |
| CSOrSet | Replicas = {1, 2},Writers = {1, 2},MaxOps = 2,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = TRUE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Bound VectorContext | ok | 115606 | 5s |
| CSGCounter | Replicas = {1, 2},Writers = {1, 2},MaxOps = 1,SeenDurable = FALSE,Loss = TRUE,MaxFaults = 0,Echo = TRUE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Monotone Converges | ok | 4045 | 34s |
| CSOrSet | Replicas = {1, 2},Writers = {1},MaxOps = 3,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = FALSE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual Bound VectorContext Monotone | ok | 18819926 | 687s |
| CSOrSet | Replicas = {1, 2},Writers = {1, 2},MaxOps = 2,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 0,Echo = FALSE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Bound VectorContext Monotone | ok | 1508845 | 86s |
| CSOrSet | Replicas = {1, 2, 3},Writers = {1},MaxOps = 1,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = FALSE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Bound VectorContext Monotone | ok | 163707 | 15s |
| CSGCounter | Replicas = {1, 2},Writers = {1},MaxOps = 2,SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = FALSE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Monotone Converges | ok | 22974 | 404s |
| CSOrSet | Replicas = {1, 2},Writers = {1, 2},MaxOps = 2,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 0,Echo = TRUE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Bound VectorContext Monotone | ok | 1684347 | 92s |
| CSOrSet | Replicas = {1, 2, 3},Writers = {1},MaxOps = 1,Elems = {1},SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = TRUE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Bound VectorContext Monotone | ok | 256217 | 17s |
| CSGCounter | Replicas = {1, 2},Writers = {1},MaxOps = 2,SeenDurable = FALSE,Loss = FALSE,MaxFaults = 1,Echo = TRUE | NoInvention SEC TypeProperty CausalMerging SeenSound LogCovers Numbered QuiescentEqual EchoSound Monotone Converges | ok | 21811 | 334s |

The `CausalSync` rows (the first four are in the quick run, the others
in the full one) were run again for section 15.12 on a loaded machine,
which is where their times come from, except the three-operation row:
it is the earlier run, made before `Echo` and `EchoSound` existed, and
was not repeated (with `Echo = FALSE` the echoes stay empty, and the five
rows that were repeated have the state counts they had). That instance
was not run with `Echo = TRUE`. The `CausalSync` rows have five more constants. `Echo = TRUE` is the
layer with the echoes of section 15.12; `Echo = FALSE` keeps every echo
empty and is the layer without them, with the state counts it had before
the constant existed. `Writers` are the replicas that
mutate; the others only relay. `SeenDurable = FALSE` lets a crash lose
`seen`. `Loss = TRUE` lets the network drop messages: the safety runs
leave it out, because a message that is never received is lost already
and nothing in the state changes when it is also removed; the liveness
runs differ in it. `MaxFaults` is a budget for crashes, dropped log
records and sends ahead of the acknowledgements together (0: no budget),
which is what keeps the three-operation instance, the smallest in which
an out-of-order delta could leave two entries of one actor, at 19
million states. Abstractions, stated in the module: an interval travels
as the join of its deltas and is applied and logged in one step, where
the Oak code sends, applies and logs the deltas one by one; and a
message always reaches up to the sender's current counter, where the Oak
code may send a prefix. Liveness is stated with strong fairness of every
receipt and, separately, of the receipts that are applied: the network
is a set that never forgets, so without the second condition a network
that delivered one refused message forever, and never the one the
receiver is waiting for, would count as fair; an echo message is a
message like the others in both conditions. With two operations and
loss the liveness check did not finish in the time available (914,536
distinct states, eight fairness conditions) and is not claimed.

Apalache 0.47.2 (`check_apalache.sh`): for `CausalContext` (2 actors and 4
sequence numbers; 3 actors and 3) and `Hlc` (2 nodes, physical time to 4,
skew 1, 6 events; 3 nodes, time to 3, skew 2, 5 events), all three
obligations hold in each configuration.

Mutation test (`check_mutations.sh`): TLC finds a violation for a counter
merged by sum, a bounded counter decremented without checking the local
rights, a remove that kills concurrent adds (remove-wins tombstone),
an OR-Set delta without its context, a remove-wins add that does not
cover the removes it observed, a remove-wins membership that ignores
remove entries, a map key removal that covers updates it has not observed
(remove-wins on keys), an LWW join without the tie-break, a
register write that forgets what it observed, a sequence insert that is
always a right child of its left neighbor (a naive RGA-style rule: the
element is no longer between its neighbors), a sequence ordered by dense
identifiers compared by sequence number before actor, without the tree
(two concurrent runs interleave; caught by `NonInterleaving` alone), a delta-interval sent without
the contiguity check, and a full-state fallback taken only on an empty
buffer. One seeded bug survives, and is reported rather than hidden:
collecting an unacknowledged delta does not break safety in Algorithm 2,
because the fallback then sends the full state; it costs bandwidth, not
correctness, and is caught as soon as the fallback is weakened too.

For `CausalSync`, nine more, each checked against the statement it
breaks rather than against the whole list. A receiver that applies an
interval wherever it starts violates `Bound` — TLC's trace is the history
of section 7: an add, its removal and a second add at one replica, the
third change delivered to a replica that has only the first — and
`CausalMerging`. An interval sent although the log starts after the
acknowledged counter (no full-state fallback), a log collected one record
ahead of the acknowledgements, an interval acknowledged without being
applied, and a full state that changes its receiver without cutting the
receiver's log (three replicas: the third never gets the change) each
violate `SeenSound` and `QuiescentEqual`. A crash that loses the sequence
number violates `QuiescentEqual`: the neighbors take the renumbered
changes for duplicates, which is the paper's reason for keeping the
counter durable. With `Echo = TRUE` and two writers, an echo extended
over the changes a replica numbered between two receives from its
neighbor violates `EchoSound` (the neighbor is told that a change of the
replica's own is one it sent), and an echo message taken although it
starts after what its receiver has applied violates `SeenSound`. None
survives. In particular the early collection that
Algorithm 2's fallback masks is caught here, because this module keeps
the log's base explicitly, as the Oak code does, instead of reading it
off the buffer.

A note on the delta format: the package's deltas carry their context as an
exact set of dots (a cloud), not as a version vector, so joining a
non-contiguous delta is safe at the level of the lattice. The contiguity
condition of Algorithm 2 protects the acknowledgement protocol (`AckSound`),
which is what the mutation shows.

## 11. Memory

| Type | State | Grows with | Never reclaimed |
| --- | --- | --- | --- |
| G-Counter, version vector | 8 bytes per actor | actors | — |
| PN-Counter | 16 bytes per actor | actors | — |
| Bounded counter | `8 * (n*n + n)` bytes for `n` actors | actors, quadratically | — |
| LWW-Register | 24 bytes | — | — |
| G-Set | 8 bytes per element | elements ever added | everything (grow-only) |
| 2P-Set | 8 bytes per element added plus 8 per element removed | elements ever added | tombstones |
| LWW-Element-Set | 24 bytes per element ever touched | elements ever touched | removed elements keep their record |
| OR-Set | 16 bytes per entry, 8 per actor, 8 per cloud dot | live elements; at most one entry per actor per element once that actor's earlier deltas have arrived (section 7), and at every step under the anti-entropy layer (section 15) | nothing: a removal frees its entries |
| Remove-wins set | 16 bytes per entry, 8 per actor, 8 per cloud dot | elements ever added or removed; at most one entry per actor per element once that actor's earlier deltas have arrived (section 7), and at every step under section 15 | one entry per element ever touched: a removal is an entry, until it is causally stable and `rwset_forget_delta` removes it (section 15.11) |
| MV-Register | 16 bytes per sibling (at most one per actor), 8 per actor | concurrent writers | nothing |
| OR-Map | 16 bytes per entry, 8 per actor, 8 per cloud dot, for the whole map (one shared context) | live keys times: concurrent writers (register), live elements times concurrent adders (set), contributing actors (counter); at most one entry per actor per key, or per key and element, once that actor's earlier deltas have arrived (section 7), and at every step under section 15 | nothing: a key removal frees the key's entries |
| Sequence | 40 bytes per node, 8 per actor; derived, not state: an index of 16 bytes per node of capacity plus 8, and 24 bytes per node of scratch during a rebuild | elements ever inserted | every node: a deleted element keeps its 40 bytes (tombstone) |
| Anti-entropy log (section 15), per dot store | 24 bytes per entry a logged delta names (its new entry and each entry it removed); 16 bytes per neighbor of counters | changes not yet acknowledged by every neighbor | nothing: acknowledged records are collected, and a full log drops its oldest (their receivers get a full state) |

The observed-remove set keeps no tombstones: a removed element costs
nothing, where a tombstone OR-Set (Shapiro et al. 2011, specification 15)
keeps every removed dot forever. Its metadata over a `u64` payload is one
dot, 8 bytes per entry (1:1), plus the vector. The context does not grow
with operations: contiguous dots are folded into the vector, and the cloud
holds only dots that arrived out of order, emptying when the gap closes.
The roomy traces of `TestE2EStdlibCrdtDots` churn adds and removes over 7
elements for 500 operations in a store of `elements * actors + 2` entries
and assert that no operation reports `Full`; that is the bounded-growth
check. A delta is one entry plus the entries it replaced (16 bytes each),
against the whole state for a full merge.

The remove-wins set pays for its policy: a remove is recorded as an entry
under its own dot, so that it can defeat adds it has not observed. A
removed element therefore holds 16 bytes, where it holds nothing in the
add-wins set, until a later add replaces the remove; an element is never
below one entry once touched, and the store is bounded by `elements ever
touched * actors`, not by the live elements (the roomy traces of
`TestE2EStdlibCrdtRWSet` assert that bound the same way). There is no
operation that forgets an element.

The observed-remove map keeps no per-key context and no per-key tombstone:
a removed key holds nothing, and the one context is the map's. Its
metadata is the dot of each entry, as for the add-wins set; the map key
costs no extra word because it shares the entry's key with the embedded
value, which is why both are 32 bits. A register-valued or counter-valued
key holds at most one entry per actor, a set-valued key at most one per
actor and element (the roomy traces of `TestE2EStdlibCrdtORMap`, over
three keys and three elements, run in `9 * actors + 2` entries without a
`Full`).

Those bounds are for states in which each actor's deltas have been applied
in that actor's order (section 7). A replica fed deltas out of order can
hold one more entry per actor and element, or per actor and key, for each
of that actor's removals whose delta is still in flight. A store sized
exactly to the bound can therefore refuse a delta with `Full` in that
window; the refused call leaves the state unchanged and the delta is
delivered again once the removal has arrived, when it fits. A deployment
that does not deliver an actor's deltas in order sizes its stores with
that headroom, or falls back to a full-state merge on `Full`.

Under the anti-entropy layer of section 15 the deltas are applied in that
order by construction: the bounds hold at every step, the cloud needs no
storage, and a store sized exactly to the bound never reports `Full`.
`TestE2EStdlibCrdtSync` and `SimCrdtSyncCausal` run with such stores,
under loss, duplication, reordering and crashes, and fail on the first
`Full`.

The sequence pays 32 bytes of metadata per 8-byte element (the id, the
parent, the right origin and the flags), 4:1, for every element ever
inserted: a document that was typed and then deleted still holds all of
its nodes. That is the price of keeping one fixed-size record per element
in canonical order with no reclamation; the encoding (section 14: about
one byte of structure per node of typed text, about three per node
inserted at a random position of a 2,500-node document) addresses it at
rest and on the wire, and tombstone
reclamation is the follow-up that would address it in memory (section
6.1). The index adds 16 bytes per node of capacity and is derived: it can
be dropped and rebuilt.

A merge reads each source once, in order, and writes the destination once,
in order: three sequential streams, 16 bytes per entry, so eight entries
per 128-byte cache line on the benchmark machine (40 bytes per node and
three nodes per line for the sequence).

## 12. Threads

Replication concurrency — updates at different replicas — is the subject of
this chapter. Thread concurrency within one process is not: the package has
no atomics and no locks. The contract for every type: a state has one
writer at a time; readers may share it only while nobody writes; a merge
reads its sources and writes its destination, which must be distinct
storage. The lock-free pattern the types make possible — one replica per
thread, each thread mutating only its own state, a reader merging
periodically — follows from that contract and is not packaged or
stress-tested here.

## 13. Design sources and what we took

| # | Source (exact citation) | The idea | Status | One-line reason |
|---|---|---|---|---|
| 1 | Balegas, Serra, Duarte, Ferreira, Rodrigues, Preguiça, Shapiro, Najafzadeh. "Extending Eventually Consistent Cloud Databases for Enforcing Numeric Invariants." arXiv:1503.09052 (2015), §III, Fig. 2. (Lead cites SRDS 2015; venue not confirmed at source, and the arXiv title differs from the lead's wording.) | Bounded Counter: rights matrix R[n][n], used vector U[n], constant K; pointwise-max merge; local-rights precondition | **Adopted** | Fixed-size dense state, trivially canonical, lattice is pointwise max (reuses G-Counter proofs) |
| 2 | O'Neil. "The Escrow Transactional Method." ACM TODS 11(4):405–430, 1986. (Abstract read in full text PDF; body not studied.) | Escrow: reserve a share of an aggregate so updates commit without blocking | Not adopted (background) | Transactional/locking setting; Balegas et al. is the CRDT form of it |
| 3 | Almeida, Baquero. "Scalable Eventually Consistent Counters over Unreliable Networks." arXiv:1307.3207 (2013), abstract. | Handoff Counters: avoid per-actor identity growth by handing counts between tiers | Not adopted | Solves identity explosion, not numeric invariants; protocol state is not a fixed-size array |
| 4 | Weidner, Almeida. "An Oblivious Observed-Reset Embeddable Replicated Counter." PaPoC '22, doi:10.1145/3517209.3524084, abstract and §1. | Embedded counters: state-based designs give reset-wins and lose increments; op-based ones need causal stability; this one is op-based with FIFO delivery | Follow-up | Op-based with FIFO delivery; our library is state/delta-based. Documents why an embedded counter is hard |
| 5 | Almeida, Shoker, Baquero. "Delta State Replicated Data Types." arXiv:1603.01529 (JPDC, doi:10.1016/j.jpdc.2017.08.003), §7.2, Fig. 11–12. | Dot stores (DotSet, DotFun, DotMap) and the Causal⟨T⟩ join | **Adopted** (already the library's basis) | Exact join used for additions 2 and 3 |
| 6 | Same paper, Fig. 16. | Remove-wins set: Causal⟨DotMap⟨E, DotMap⟨B, DotSet⟩⟩⟩ (named "RWSet" in the paper, not "RWORSet") | **Adopted** | Same join as add-wins; only a polarity bit is added |
| 7 | Same paper, Fig. 17 and surrounding text. | ORMap⟨K, Causal⟨V⟩⟩ = Causal⟨DotMap⟨K, V⟩⟩ with one shared causal context that is never reset | **Adopted** | Only sound way to get remove + re-create without per-key tombstones |
| 8 | Baquero. delta-enabled-crdts, file `delta-crdts.cc`, branch `master` (classes `rworset`, `bcounter`, `ccounter`, `ormap`). github.com/CBaquero/delta-enabled-crdts | `rworset` is one flat `dotkernel<pair<E,bool>,K>` (dot → (element, polarity)); `bcounter` = `pncounter` + grow-only map (from,to)→amount; `ccounter` = dot → accumulated value | **Adopted** (flat layout for RW set); noted (sparse bcounter) | Shows the nested DotMap flattens onto the existing sorted (key, dot) store |
| 9 | Basho. riak_dt, `src/riak_dt_map.erl`, branch `develop`, module doc comment. | "Observed-Remove-Reset-Remove": concurrent field remove + update keeps the field with only the concurrent update; embedded counter anomaly | **Adopted** (rule and documented anomaly) | Matches the DotMap join; tells us what to document for counters |
| 10 | Bieniusa, Zawirski, Preguiça, Shapiro, Baquero, Balegas, Duarte. "An Optimized Conflict-free Replicated Set." INRIA RR-8083, arXiv:1210.3368 (2012), §4, Fig. 3. | OptORSet: triples (e, c, r) plus version vector, no tombstones | Already in library; **not a remove-wins source** | The report is add-wins only; "remove wins" appears only as a named policy option |
| 11 | Baquero, Almeida, Shoker. "Pure Operation-Based Replicated Data Types." arXiv:1710.04469 (2017), §5.2, §8.2.2, Fig. 17–19. | RWSet over a PO-Log; compaction via causal stability | Not adopted | Requires Tagged Causal Stable Broadcast and a stability oracle; removes stay in the log until stable |
| 12 | Weidner, Kleppmann. "The Art of the Fugue: Minimizing Interleaving in Collaborative Text Editing." IEEE TPDS 36(11):2425–2437, 2025, doi:10.1109/TPDS.2025.3611880; arXiv:2305.00583v3, §4, Algorithm 1, Theorem 1. | Fugue: tree with left/right children; insert as right child of left origin, else left child of right origin | **Adopted** | Fixed-size node (id, parent, side); order is a function of the node set; strong list spec proven on paper |
| 13 | Same paper, §5.2–5.5, Definition 4, Lemma 5, Definition 6, Theorems 9–10. | FugueMax: right-side siblings ordered by reverse order of right origins, then ID; maximal non-interleaving, unique order | Follow-up | Needs a list-order comparison of right origins at integrate time; paper itself judges Fugue's simplicity to outweigh it |
| 14 | Kleppmann, Gomes, Mulligan, Beresford. "Interleaving anomalies in collaborative text editors." PaPoC 2019, §2–3, Fig. 2–5. | Concrete interleaving traces for Logoot/LSEQ and the lesser RGA anomaly | **Adopted as regression traces only** | Fugue §3.2 and Appendix A.3 show its definition is unsatisfiable and its RGA fix does not converge |
| 15 | Gentle, Kleppmann. "Collaborative Text Editing with Eg-walker: Better, Faster, Smaller." EuroSys '25, doi:10.1145/3689031.3696076; arXiv:2409.14252, §3.1–3.8. | Keep only text in steady state; replay the event graph through a transient CRDT; critical versions; order-statistic B-trees; columnar event storage | Not adopted (core); ideas noted | Needs the full event graph and transient B-trees of unbounded size; worst case replays everything |
| 16 | Yjs. `INTERNALS.md`, branch `main`. github.com/yjs/yjs | One `Item` per run of consecutive same-client inserts, split on interruption; `origin` + `originRight`; struct store per client; 80-entry position cache; deletes as a state-based set | Follow-up (runs, position cache) | Run splitting makes in-memory layout history-dependent; see Decision 4 |
| 17 | Nicolaescu, Jahns, Derntl, Klamma. "Near Real-Time Peer-to-Peer Shared Editing on Extensible Data Types." GROUP '16, pp. 39–49, doi:10.1145/2957276.2957310. (**Abstract only.**) | YATA | Not adopted | Yjs shows multi-replica backward interleaving (Fugue A.1.9); the paper's pseudocode is reported incorrect (row 31) |
| 18 | Roh, Jeon, Kim, Lee. "Replicated abstract data types: Building blocks for collaborative applications." JPDC 71(3):354–368, 2011. (**Not accessed**; behavior taken from Fugue A.1.8 and row 14.) | RGA | Not adopted | Backward interleaving (trace in Decision 4) |
| 19 | Briot, Urso, Shapiro. "High Responsiveness for Group Editing CRDTs." GROUP '16, doi:10.1145/2957276.2957300, HAL hal-01343941, §3. | Weighted (subtree-size) identifier tree for index↔id lookup; block-wise variants | Follow-up | A derived, non-canonical position index is the right place for this |
| 20 | Weiss, Urso, Molli. "Logoot." ICDCS 2009 (inria-00432368); Nédelec, Molli, Mostefaoui, Desmontils. "LSEQ." DocEng 2013 (hal-00921633); Preguiça, Marquès, Shapiro, Leția. "A commutative replicated data type for cooperative editing" (Treedoc). ICDCS 2009 (inria-00445975). (Titles and venues verified; behavior per Fugue §2.2 and row 14.) | Dense, totally ordered position identifiers; no tombstones | Not adopted | Character-level interleaving; identifiers are variable-length, which breaks fixed-size slab records |
| 21 | Mechaoui, Imine. "ESBT: A Scalable and Deterministic Sequence CRDT for Distributed Collaborative Editing." arXiv:2607.28101 (2026), abstract. | Stern–Brocot identifiers with bounded growth plus a red-black tree | Not adopted | Dense-identifier family, evaluated against Logoot/LSEQ; text does not discuss non-interleaving (the word occurs only as "interleaved insertions" workload) |
| 22 | Gentle. diamond-types, `README.md` and `INTERNALS.md`, branch `master`; and "5000x faster CRDTs: An Adventure in Optimization," josephg.com, 31 Jul 2021. | RLE spans; local u32 "order" per (agent, seq); count-indexed B-tree ("range tree") with 32-entry leaves; content kept separately; frontier | Follow-up (index); **adopted** (u32 local numbering, content separate from structure) | Fits u32 slab links; the tree itself is a derived cache |
| 23 | Gentle. jumprope-rs, `README.md`, branch `master`. | Skip list whose leaves are gap buffers | Not adopted | Text storage belongs to the caller; structure only in our library |
| 24 | Loro. `README.md` (branch `main`) and blog source `pages/blog/v1.0.mdx` in loro-dev/loro-docs. | Text/list CRDT "based on the Fugue algorithm"; architecture "inspired by Eg-walker" but "differs from the Eg-walker described in the paper" | Not adopted (corroborates row 12) | Production evidence for Fugue; no details usable for a bounded slab |
| 25 | Litt, Lim, Kleppmann, van Hardenberg. "Peritext: A CRDT for Collaborative Rich Text Editing." PACMHCI (CSCW 2022); web version at inkandswitch.com/peritext. | Marks anchored before/after characters, op-based, built on RGA/Causal Trees | Not adopted | Rich text is out of scope; anchor idea only needs stable element ids, which Fugue provides |
| 26 | Automerge contributors. "Automerge binary format specification," automerge.org/automerge-binary-format-spec (sections Chunks, Column Specification, Run Length Encoding, Delta/Boolean Column, Ordering of operations). | Columnar chunks: uLEB/LEB128, RLE, delta+RLE, alternating-run booleans, sorted actor table, sorted column specs | **Adopted** (encodings, sorted tables) | Streamable over a caller buffer; see section 3 for what to change |
| 27 | Automerge. "Introducing Automerge 2.0," automerge.org/blog/automerge-2 (Jan 2023). | Rust core; binary format gives ~30% overhead on the paper trace | Noted | Figures in section 4 |
| 28 | Automerge. "Automerge 3.0," automerge.org/blog/automerge-3 (Jul 2025); `rust/hexane/README.md` and `rust/automerge/src/op_set2/op_set.rs`, branch `main` (crate version 0.12.0). | Use the compressed columnar form at runtime; hexane: splice into compressed columns in O(log n + affected bytes), per-slab sums in a B-tree | Follow-up | Same-format-at-rest-and-in-memory matches our "canonical bytes" goal; the editable-column machinery is heavy |
| 29 | Kleppmann, Howard. "Byzantine Eventual Consistency and the Fundamental Limits of Peer-to-Peer Databases." arXiv:2012.00472 (2020), §5.2–5.3, Algorithms 1–2; Automerge `rust/automerge/src/sync.rs`, `sync/bloom.rs`, branch `main`. | Exchange heads; Bloom filter of changes since last shared heads; 10 bits/entry, 7 probes (~1% false positives) | Follow-up | Designed for hash DAGs of changes; our state is a version vector + dot cloud (section 3) |
| 30 | Kleppmann, Beresford. "A Conflict-Free Replicated JSON Datatype." IEEE TPDS 28(10):2733–2746, 2017; arXiv:1608.03960. (Abstract and citation verified.) | JSON CRDT; source of the editing trace | Not adopted | Op-based nested document model; out of scope |
| 31 | Kleppmann, Mulligan, Gomes, Beresford. "A highly-available move operation for replicated trees." (author PDF, martin.kleppmann.com/papers/move-op.pdf; the lead dates it 2021, venue not confirmed at source), §3, Fig. 4. Da, Kleppmann. "Extending JSON CRDTs with Move Operations." arXiv:2311.14007 (PaPoC 2024). | Move via timestamp-ordered log with undo/redo; cycle check; Isabelle/HOL proof | Not adopted | Needs an unbounded operation log; no move in the four additions |
| 32 | Meyer. "Range-Based Set Reconciliation." arXiv:2212.13567v2 (2023), §1–2. | Recursively compare fingerprints of ranges of a sorted set | Follow-up | Works directly on a sorted array of (key, dot) with a monoid fingerprint; no extra structure |
| 33 | Auvolat, Taïani. "Merkle Search Trees: Efficient State-Based CRDTs in Open Networks." SRDS 2019, doi:10.1109/SRDS.2019.00032, hal-02303490, §III. | Deterministic, probabilistically balanced Merkle tree with unique shape per item set | Not adopted | Needs content-addressed node storage |
| 34 | DoltHub. "Prolly Trees," docs.dolthub.com/architecture/storage-engine/prolly-tree. | History-independent probabilistic B-tree with structural sharing | Not adopted | Same reason as row 33 |
| 35 | Eppstein, Goodrich, Uyeda, Varghese. "What's the Difference? Efficient Set Reconciliation without Prior Context." SIGCOMM 2011, abstract. | Difference Digest (IBLT): one round, size proportional to the difference | Not adopted | Probabilistic decode failure; version-vector diff already gives exact deltas |
| 36 | Gomes, Kleppmann, Mulligan, Beresford. "Verifying Strong Eventual Consistency in Distributed Systems." PACMPL 1(OOPSLA), article 109, 2017; arXiv:1707.01747, abstract. | Isabelle/HOL framework with network model; abstract convergence theorem; RGA, OR-Set, counter proofs | Follow-up (proof structure) | Model for an op-level proof of the sequence type |
| 37 | Nair, Petri, Shapiro. "Proving the Safety of Highly-Available Distributed Objects." ESOP 2020, doi:10.1007/978-3-030-44914-8_20 (PMC7702238; **abstract and references read**). | Proof rules for invariants of state-based objects, per-operation; Boogie tool Soteria | Follow-up | Right shape for the bounded-counter invariant proof |
| 38 | Liu, Parker, Redmond, Kuper, Hicks, Vazou. "Verifying Replicated Data Types with Typeclass Refinements in Liquid Haskell." OOPSLA 2020, doi:10.1145/3428284. (**Abstract only.**) | A typeclass whose laws imply convergence; instances proven | Follow-up | Same pattern as a Lean structure of lattice laws |
| 39 | iasakura. lean-yjs, `README.md`, branch `main`; Yjs forum thread "Lean-yjs: formally proving the Yjs conflict resolution algorithms." | Lean 4 proof that Yjs integration converges under causal delivery (`YjsOperationNetwork_converge'`); found the YATA paper's pseudocode wrong (confirmed in the thread by the Yjs author) | Follow-up | Closest existing Lean 4 template for a sequence CRDT (order is total → convergence) |
| 40 | Ramesh, Soundarapandian, Sivaramakrishnan. "Sal: Multi-modal Verification of Replicated Data Types." arXiv:2603.27202 (2026), abstract and §1. | Lean workflow for RA-linearizability of state-based CRDTs/MRDTs; 13 types; counterexamples via property testing | Follow-up | Uses SMT and other dependencies; we stay mathlib-free |
| 41 | Städing Dominguez, Zakhour, Weisenburger, Salvaneschi. "Composing CRDTs: Convergent by Construction." OOPSLA 2026, doi:10.1145/3839478. (**Conference abstract only.**) | Five combinators for op-based CRDTs with convergence by construction, all in Lean 4 (Crdtlib) | Follow-up | Relevant to OR-Map composition proofs; op-based, not read in full |
| 42 | automerge/automerge-perf, `README.md`, branch `master`; josephg/editing-traces, `sequential_traces/README.md`. | Character-level editing trace of a paper | **Adopted** (benchmark input) | CC BY 4.0; 259,778 edits; the common yardstick |
| 43 | Jahns. crdt-benchmarks, `README.md`, branch `main`. github.com/dmonad/crdt-benchmarks | Benchmark B4 and published results | Noted | Figures in section 4 |
| 44 | Almeida, Shoker, Baquero (row 5), §6, Definitions 4–6, Proposition 2, Corollary 1; §6.1, Algorithm 2 and Proposition 3. (Full text, read again for section 15.) | Delta-intervals; the causal delta-merging condition; anti-entropy with a durable sequence number, a volatile delta buffer and acknowledgement map, garbage collection, and the full state when the buffer does not reach back | **Adopted** (section 15) | Makes every reachable state one that full-state merges produce, which is what the per-actor entry bound needs; the receiver checks the condition itself, intervals travel record by record, and a received full state cuts the log instead of entering it |
| 45 | Enes, Almeida, Baquero, Leitão. "Efficient Synchronization of State-based CRDTs." ICDE 2019, arXiv:1803.02750. (Section IV's paragraph on back-propagation read for section 15.12; **the rest not read**, and cited for the two optimizations it is known for.) | Avoiding back-propagation of a delta to the neighbor it came from; removing redundant state from received delta-groups | Follow-up | Back-propagation is avoided with one interval per neighbor instead of the paper's origin per buffer entry (section 15.12); redundant state is removed by the record, not within one (section 15.8) |

---

The full survey — the design decision for each planned addition, what
Automerge's encoding and sync do today, the benchmark figures other
projects publish (not measured here), and the access log saying which
sources were read in full, in abstract only, or could not be fetched — is
[docs/notes/crdt-research-2026-11.md](../notes/crdt-research-2026-11.md).
The remove-wins set and the OR-Map it decides on are implemented (section
6), the map with the embedded causal counter and its documented limit;
the sequence type is implemented (section 6.1) as plain Fugue over dense
arrays, with the slab, the order-statistic index, FugueMax and tombstone
reclamation of Decision 4 left as follow-ups.

## 14. Canonical binary encoding

`stdlib/crdt_codec.oak` gives every state type one byte encoding, for
storage and for full-state transport. The messages that carry deltas, and
the full-state message that embeds the dot-store encoding of this section,
are those of the anti-entropy layer (section 15.4). A frontier protocol is
not provided.

### 14.1 Contract

1. **Canonical.** The bytes are a function of the abstract state. Replicas
   that hold equal states produce equal bytes, whatever operations, merges
   and delta deliveries led there, so encodings can be compared, hashed and
   deduplicated. For the counters, the registers, the sorted sets and the
   dot store the in-memory layout is already canonical (section 2) and the
   encoding is its direct image. For the sequence the encoding is defined
   on the nodes in increasing id order and names nodes by their position in
   that order; it does not mention where a node is stored, so it stays the
   same if the node storage stops being sorted (the canonical state is then
   the id-ordered traversal, which is all the encoder reads).
2. **Total, validating decode.** A decoder accepts exactly the byte strings
   an encoder produces: `decode(encode(s)) = s` for every valid state and
   `encode(decode(b)) = b` for every accepted `b`. It checks everything
   before its first store — the version and type bytes, every integer,
   every count against the input, order, ranges, references, and that no
   byte follows — and never traps, on any input. A decoded state satisfies
   the type's `*_valid` function, so the caller need not run it. The bytes
   are untrusted input: see section 8 for what validity does and does not
   mean (a well-formed state can still be a lie).
3. **Compact.** One format, no options, no compression.

### 14.2 API

| Type | Size | Encode | Decode |
| --- | --- | --- | --- |
| G-Counter, version vector | `gcounter_encoded_size(state): u64` | `gcounter_encode(dst, state)` | `gcounter_decode(state, src)` |
| PN-Counter | `pncounter_encoded_size(state)` | `pncounter_encode(dst, state)` | `pncounter_decode(state, src)` |
| Bounded counter | `bcounter_encoded_size(state)` | `bcounter_encode(dst, state)` | `bcounter_decode(state, src)` |
| LWW register | `lww_encoded_size(state): u64` | `lww_encode(dst, state)` | `lww_decode(src): Result[Lww, Error]` |
| Max or min register, a clock | `reg_encoded_size(value): u64` | `reg_encode(dst, value)` | `reg_decode(src): Result[u64, Error]` |
| G-Set (a 2P-Set is two) | `gset_encoded_size(items)` | `gset_encode(dst, items)` | `gset_decode(items, src)` |
| LWW-Element-Set | `lwwset_encoded_size(items)` | `lwwset_encode(dst, items)` | `lwwset_decode(items, src)` |
| Dot store (add-wins and remove-wins sets, multi-value register, flags, observed-remove map) | `dots_encoded_size(entries, vv, cloud)` | `dots_encode(dst, entries, vv, cloud)` | `dots_decode(entries, vv, cloud, src): Result[DotSize, Error]` |
| Sequence | `seq_encoded_size(nodes, vv)` | `seq_encode(dst, nodes, vv)` | `seq_decode(nodes, vv, src)` |

`dst` is `[*]u8`, `src` is `[]u8`; states are passed to the size and encode
functions as views of their live prefixes and to the decoders as spans of
storage. Where no type is shown a size is `Result[u64, Error]`, an encode
and a decode `Result[u32, Error]`: the bytes written, and the word or
record count decoded (the sorted types' new live length).

- `*_encoded_size` is the exact length, in `u64`. It is `Err(.Invalid)`
  when the state is not valid (`gset_valid`, `lwwset_valid`, `dots_valid`,
  `seq_valid`), `Err(.ShapeMismatch)` for a PN-Counter of odd length or a
  bounded counter whose length is not `n*n + n`.
- `*_encode` writes at `dst[0]`. Errors as the size function, then
  `Err(.Full)` when `dst` is shorter than the encoding. The encoder never
  writes bytes a decoder would refuse.
- `*_decode` reads all of `src`. `Err(.Invalid)` when `src` is not an
  encoding of this type — a property of the bytes alone, decided first —
  then `Err(.ShapeMismatch)` when it encodes a state for another replica
  count than the vector offered (another word count, for the counters),
  then `Err(.Full)` when the records or the cloud do not fit the storage.
  The sequence's index is not written; rebuild it with `seq_index`.
- A call that returns an error has written nothing.

A 2P-Set is two G-Sets (section 5) and is encoded as the two of them. The
index of a sequence is derived and is not encoded.

### 14.3 Conventions

- **Header.** Every encoding starts with two bytes: the format version,
  `01`, and the type: `01` G-Counter, `02` PN-Counter, `03` bounded
  counter, `04` LWW register, `05` single-word register, `06` G-Set, `07`
  LWW-Element-Set, `08` dot store, `09` sequence. A decoder refuses any
  other version and any type but its own.
- **Integer.** An unsigned LEB128 `u64`, as package `varint` and Protocol
  Buffers write it (protobuf.dev/programming-guides/encoding, "Base 128
  Varints"): seven bits per byte, least significant group first, the high
  bit set on every byte but the last; one to ten bytes. Only the minimal
  form is an integer: a decoder refuses an integer that ends in a zero
  group after a continuation byte (`80 00`), one of more than ten bytes,
  and a tenth byte above `01`.
- **Word.** A `u64` in eight bytes, least significant first. Used only for
  the context of a dot store.
- **Gaps.** A strictly increasing run `x0 < x1 < …` is written as the
  integers `x0, x1 - x0 - 1, x2 - x1 - 1, …`. Every list of integers is
  the gaps of exactly one strictly increasing run, unless a sum would pass
  `2^64 - 1`, which a decoder refuses.

Below, `[a b …]` are the fields of one encoding in order; an unmarked field
is an integer.

### 14.4 Layouts

**Counters** (`01`, `02`, `03`): `[version type n word0 … word(n-1)]`,
with `n` the array length: the replica count of a G-Counter, twice it for
a PN-Counter (increments, then decrements), `r*r + r` for a bounded
counter of `r` actors (the rights matrix, row-major, then the consumed
vector). A decoder refuses an odd `n` under type `02` and an `n` that is
no `r*r + r` under type `03`. A G-Counter of three actors holding 5, 300
and 0:

```
01 01 03 05 AC 02 00
```

**LWW register** (`04`): `[version type ts actor value]`. The register
(ts 7, actor 2, value 300) is `01 04 07 02 AC 02`. **Single-word
register** (`05`): `[version type value]`.

**G-Set** (`06`): `[version type count gaps…]`. The set {1, 2, 9, 1000}:

```
01 06 04 01 00 06 DE 07        1, then the gaps 0, 6 and 990
```

**LWW-Element-Set** (`07`): `[version type count]`, then per element, in
increasing key order, `[key-gap add rm]`: the key as a gap, the two
timestamps whole. A decoder refuses an element whose timestamps are both
zero.

**Dot store** (`08`):

```
[version type n cloud-count entry-count]
n words            the vector
cloud-count words  the cloud dots, increasing (actor in the high 16 bits)
per entry:         [key-delta actor seq]
```

`key-delta` is the key minus the previous entry's key (the key itself for
the first entry); `actor` and `seq` are the entry's dot. A decoder refuses:
`n` above 65536; a vector word above `2^48 - 1`; a cloud that is not
strictly increasing, names an actor at or above `n`, or holds a dot at or
below its actor's vector word plus one (covered or adjacent: the context
would not be compact); an entry whose key sum passes `2^64 - 1`, whose
actor is at or above `n`, whose `seq` is 0 or above `2^48 - 1`, whose dot
is neither covered by the vector nor listed in the cloud, or which is not
above its predecessor in (key, dot) order.

The vector and the cloud are fixed-width where everything else is an
integer because the decoder must find an entry's dot in the context before
it has stored anything, and entries are sorted by key, not by actor. With
eight-byte words it reads `vector[actor]` in place and binary-searches the
cloud in place, in the source bytes, with no scratch. It costs up to seven
bytes per actor; the entries, which dominate, stay variable-length.

An add-wins set of two actors that holds 7 under the dots (0, 1) and
(1, 3) and 9 under (1, 2), with the vector (1, 3) and an empty cloud:

```
01 08 02 00 03                    n = 2, no cloud, 3 entries
01 00 00 00 00 00 00 00           vector[0] = 1
03 00 00 00 00 00 00 00           vector[1] = 3
07 00 01                          key 7, dot (0, 1)
00 01 03                          key 7, dot (1, 3)
02 01 02                          key 9, dot (1, 2)
```

**Sequence** (`09`). The rank of a node is its position among the nodes
in increasing id order, from 0.

```
[version type n count]
for each actor 0 … n-1, in order:
  [vector-word block-count]
  per node of the actor, in increasing sequence number:
    [link gap? origin? value]
```

- `link` is `16 * ref(parent) + 8 * O + 4 * G + flags`. `flags` is the
  node's: bit 0 set for a right child, bit 1 for a deleted node. `G` is 1
  when the `gap` field follows, `O` when the `origin` field follows.
- `gap` is written when the node's sequence number is not one above the
  previous node's of the same actor (above 0, for the actor's first node):
  it is the difference minus two. So an actor whose nodes are all present,
  1, 2, 3, …, writes no gap at all.
- `origin` is written when the node is a right child that has a right
  origin: it is `ref(right origin) - 1`. A left child's right origin is its
  parent (section 6.1) and is never written.
- `ref(x)`, for the node of rank `i`, is 0 when there is no `x` (the root
  as a parent, no right origin), `2d - 1` when `x` is the node of rank
  `i - d`, and `2d` when it is the node of rank `i + d`, `d >= 1`.

Ids are not written: the actor is the block and the sequence number the
running sum, so the ids are increasing by construction. A decoder refuses:
`n` above 65536 or `count` above `2^31 - 1`; a vector word above
`2^48 - 1`; blocks whose sizes do not sum to `count`; a sequence number
above its actor's vector word; a written gap or origin of `2^64 - 1`; a
parent or right origin whose rank is outside the nodes, or is a later
node of the same actor (a rank above the node's own inside its block); a
left child of the root; an origin under a left child; a right origin
equal to the parent. Those are the rules of `seq_valid`. As there, the
tree is not walked: a forged encoding whose parent links form a cycle
decodes, and `seq_index` refuses the state (`Invalid`).

Naming a parent by rank rather than by id is what lets the decoder check
"the parent is present" as a range comparison on one integer, before
anything is stored and without a table of ids; it is also shorter. The
price is on the encoder, which finds each parent's rank by a binary
search over the id-sorted nodes (skipped when the parent is the previous
node, as it is in typed text).

"ab" typed by actor 0, "X" then inserted between them by actor 1, and "a"
deleted, with the vector (2, 1):

```
01 09 02 03          two actors, three nodes
02 02                actor 0: vector word 2, two nodes
03 61                a: child of the root, right child, deleted; value 97
11 62                b: right child of the node one rank before; value 98
01 01                actor 1: vector word 1, one node
10 58                X: left child of the node one rank before; value 88
```

Typed text is the link byte `11` and the value for every node after the
first of its run.

### 14.5 Decoding

A decoder makes two passes over `src`. The scan reads the whole input and
decides; it has no access to the destination. Only when it accepts, and
the destination has the right shape and room, does the fill run, which
re-reads the same bytes and stores. The sequence's fill stores each node
with its parent and right origin as ranks, then replaces the ranks by the
ids at those ranks once every id is stored. Both passes are linear in the
input; the dot store's scan adds a binary search of the cloud for an entry
whose dot the vector does not cover.

Every loop of the scan is bounded by the input length, not by a count read
from it: an integer costs at least one byte, so a declared count larger
than the remaining input fails when the input runs out, and the two
fixed-width columns of a dot store are checked against the input length,
in 64-bit arithmetic, before the first word is read. No count is used to
size anything.

### 14.6 Size and speed

Measured with the benchmark harness (`benchmarks/stdlib`, the
`crdt/encode_*` and `crdt/decode_*` rows; `RESULTS.md` has the conditions
— a loaded machine, minimum of nine samples). Encode includes the
validity check and the size pass; decode includes the scan.

| State | In memory | Encoded | Encode | Decode |
| --- | ---: | ---: | ---: | ---: |
| G-Set, 100,000 elements 1 to 4 apart | 8 bytes/element | 1.00 | 2.2 ns/element | 2.4 |
| Add-wins set, 100,000 entries with keys 1 to 16 apart, six actors | 16 bytes/entry | 4.01 | 6.0 ns/entry | 11.1 |
| Sequence, 100,000 nodes typed in runs of 64 by two actors | 40 bytes/node | 3.88 (1.03 structure, 2.85 value) | 19.8 ns/node | 17.2 |
| Sequence, 1,000 nodes typed and then 2,000 random edits: 2,531 nodes, 469 deleted | 40 bytes/node | 8.51 (2.27 structure, 6.23 value: the edits' values are 63-bit) | 73.5 ns/node | 28.7 |

The encoder's cost on the edited document is its binary searches: a
parent or right origin that is not the previous node is looked up by id,
once in `seq_valid`, once in the size pass and once in the write pass.

What was tried and measured for the sequence, the one type with structure
to compress:

- The two "follows" bits. A first version wrote `gap` and `origin` for
  every node, two bytes more on each node of typed text: 3.03 structure
  bytes per node (everything but the value) on the typed document, where
  there are now 1.03, and the document is 3.88 bytes per node against 40
  in memory. Adopted: two bits in an integer that is written anyway.
- Run-length coding of the link column (the columnar encoding of
  `docs/notes/crdt-research-2026-11.md`, section 3). Counted on the same
  corpora, not built: the typed document's 100,000 links form 3,126 runs,
  so it would save about 0.95 bytes per node there, a quarter of the
  encoding; the edited document's 2,531 links form 1,926 runs, so it would
  save nearly nothing. Not adopted: it needs a column layout with one
  cursor per column in the validating scan and a rule that runs are
  maximal (or equal states stop being equal bytes), for a gain on one
  shape of document. It is the first candidate for a version `02`.
- Values are plain integers. A `u64` that holds a character is one to
  three bytes; one that holds a hash is nine or ten. The package does not
  know which.

### 14.7 Verification

Tests. `compiler/e2e_stdlib_crdt_codec_test.go`
(`TestE2EStdlibCrdtCodec`, compiled and interpreted) compares the package
with a Go codec written from this section, in both directions, on states
taken from the models' traces (dot stores with clouds, sequences with
tombstones and concurrent siblings) and on boundary values: Oak must
produce Go's bytes; decode Go's bytes into the state; report `Full` and
`ShapeMismatch` for storage one too short and for another replica count;
agree with the Go decoder's verdict on mutated encodings (bit flips,
truncations, extensions, replaced, inserted and deleted bytes, and
encodings with exactly one integer changed) and on the bytes of states
that are not valid; refuse to encode exactly the states the Go rules call
invalid; and after every accepted decode re-encode to the input, after
every refusal leave the destination untouched. The Go decoder is not a
transcription: it materializes whatever the bytes spell and accepts when
that state is valid and encodes back to the input.
`TestE2EStdlibCrdtCodecMutations` checks that definition on its own;
`TestE2EStdlibCrdtCodecLimits` the replica-count limit, on encodings of
65536 and 65537 actors. `examples/crdt/codec_test.oak` holds the vectors
of this section (`TestCrdtCodecVectors`), properties on tape-built states
(`PropertyCrdtCodecCounters`, `…Sets`, `…Dots`, `…Seq`: states reached by
other operation orders, other merge orders, and deltas delivered late,
twice and out of order encode to the same bytes and decode back), and one
`Fuzz` target per decoder (`FuzzCrdtDecodeGCounter`, `…PNCounter`,
`…BCounter`, `…Registers`, `…GSet`, `…LwwSet`, `…Dots`, `…Seq`):
arbitrary bytes, alone and under the type's header, never trap, a refusal
writes nothing, and an accepted input is a valid state that encodes back
to the input. `TestLeanCrdtFaithful` runs every decoder and encoder in the
Lean extraction and in the compiled package on 208 generated inputs and
compares the output. The benchmark's Go twin (`goref/crdt_codec.go`) is a
third implementation whose bytes must equal Oak's on every run.

Proofs (`spec/lean/Oak/Stdlib/CrdtCodecLaws.lean`). Over the extraction
of the Oak source: a decoder or an encoder that reports an error returns
every destination unchanged, for every input and every fuel
(`words_decode_failure_frame` and the three counter decoders,
`gset_decode_failure_frame`, `lwwset_decode_failure_frame`,
`dots_decode_failure_frame`, `seq_decode_failure_frame`, and the
`*_encode_failure_frame` theorems, which also name the errors). On a
hand-written model in which bytes are naturals below 256 and integers are
unbounded: LEB128 and its minimal-form reader are inverse in both
directions (`unleb_leb`, `leb_unleb`: one accepted spelling per value);
the word vectors, the registers and the G-Set decode what they encode and
encode back what they accept (`decodeWords_encodeWords`,
`encodeWords_decodeWords`, `decodeFixed_encodeFixed`,
`encodeFixed_decodeFixed`, `decodeSet_encodeSet`, `encodeSet_decodeSet`);
gaps and strictly increasing lists are in bijection (`ungaps_gaps`,
`gaps_ungaps`, `asc_ungaps`); and two strictly sorted lists with the same
members have the same G-Set bytes (`encodeSet_canonical`).

The integers themselves are proved over the extraction, at any offset and
for every `u64` (`spec/lean/Oak/Stdlib/CrdtVarintRefinement.lean`; the
lengths and bytes are `nbytes` and `byteOf` of `VarintLaws.lean`).
`enc_get_eq`: `enc_get` is total and, above 11, independent of the fuel.
`enc_put_spec`: where the encoding fits the destination from `o` on,
`enc_put` writes the LEB128 encoding of the value there, returns the
position after it, and leaves every other byte as it was.
`enc_get_encoded`: over bytes that are an encoding of `v` at a position
that is not zero, `enc_get` returns `v` and the position after it.
`enc_get_canonical`: **a read that succeeds consumed exactly the
canonical (shortest) encoding of the value it returns**, inside the
source. `enc_get_congr`: a read depends only on the bytes it consumes.
`enc_round_trip`: what `enc_put` writes at `o`, `enc_get` reads back at
`o` as the same value and the same end, which is `o` plus the length
`enc_size` reports, and the bytes outside are untouched. The two
hypotheses of the round trip are needed: `enc_get` refuses position zero
(`enc_get_zero`; zero is how it reports a failed read, and every caller
writes after the two-byte header), and `enc_put` does not check that the
encoding fits (`enc_put_short`, kernel-checked: 300 written at position 1
of a two-byte destination is not read back; every encoder compares
`enc_size` with the destination first). The proof moves `enc_get`'s
multi-byte path, the crdt extraction's copy of `varint_decode`, to the
`varint` package's decoder at offset zero on the bytes from `o` on
(`varint_decode_shift`) and reuses that module's theorems.

The dot store is proved over the extraction, end to end
(`spec/lean/Oak/Stdlib/CrdtCodecEncodeRefinement.lean`,
`CrdtCodecDecodeRefinement.lean`), for every input whose lengths fit
`u32`. The bytes are one definition, `encDots es vv cloud`: the header
(`01 08` and the three counts), the vector and the cloud as little-endian
words, then each entry as its key difference, its dot's actor and its
dot's sequence number; `encDots_example` is the example above,
kernel-checked. `enc_word_eq`, `wordN_canon` and `enc_put_word_spec` are
the fixed-width words: `enc_word` reads the little-endian word at its
position, the eight bytes there are the encoding of the word read, and
`enc_put_word` writes those eight bytes and nothing else.
`dots_put_spec`: **where the canonical bytes fit, `dots_put` writes
exactly them from position 0, returns their length, and leaves every
later byte as it was**; `dots_size_spec`: `dots_size` is that length.
`dots_encode_spec` is every outcome of `dots_encode`: `Err(.Invalid)` for
a state `dots_valid` refuses, `Err(.Full)` for a destination shorter than
the canonical bytes, both with the destination returned as it was,
otherwise the canonical bytes and their length. On the reading side the
first two loops of `dots_scan` return what the first two loops of
`dots_valid` return on the vector and the cloud the encoding holds
(`scan_loop1_of`, `scan_loop2_of`), `dots_seen` decides the context on
them (`dots_seen_spec`: the binary search over the encoded cloud), and
the entry loop accepts exactly when every read succeeds, no key
difference carries the key past `2^64 - 1`, every actor is one of the
encoding's, every sequence number is within `1 … 2^48 - 1`, the entries
increase strictly and every dot is in the encoded context (`scan_loop3`,
`Scan3`). `dots_scan_spec`: **the scan returns for every input, and what
it accepts is byte for byte the canonical encoding of the state it
holds, which is a state `dots_valid` accepts** (`Accepted`).
`dots_scan_encoded`: **it accepts every canonical encoding of a state
`dots_valid` accepts**, so a refused input is not one
(`dots_scan_reject`). `dots_fill_spec`: `dots_fill` stores that state at
the front of each array and leaves the rest. `dots_decode_spec` is every
outcome of `dots_decode`, the errors in the order of this section
(`Invalid`, then `ShapeMismatch`, then `Full`), each returning the three
arrays as they were. `dots_encode_decode`: **`decode(encode(s)) = s`
through the two extracted functions**, for every state `dots_valid`
accepts, a destination that holds its encoding and storage of the same
replica count that holds the state. `dots_decode_encode`:
**`encode(decode(b)) = b`** for every accepted `b`. No hypothesis beyond
the `u32` lengths and the fuel was needed, and no accepted input that is
not canonical or that decodes to an invalid state exists.

The registers, the three counters and the G-Set are proved over the
extraction the same way (`CrdtCodecWordsRefinement.lean`,
`CrdtCodecSetRefinement.lean`), with one byte model each: `encReg`,
`encLww`, `encWords tag ws` and `encGSet items`. Their encodings are runs
of integers after the header; `vals_at` and `vals_canon` are the run: one
that is in place reads as itself, and one that reads is in place as the
shortest encodings of the values read. For each type: every outcome of
the encoder (`reg_encode_spec`, `lww_encode_spec`, `words_encode_spec`,
`gset_encode_spec`: the documented error with the destination as it was,
or the canonical bytes from position 0 and nothing after them; with
`words_size_spec`, `gset_size_spec`); **the decoder returns for every
input and what it accepts is byte for byte the canonical encoding of
what it holds** (`reg_decode_spec`, `lww_decode_spec`,
`words_scan_spec`, `gset_scan_spec`; an accepted G-Set is strictly
increasing, the 64-bit width included: `gapFits` is the check that the
next element does not pass `2^64 - 1`); it accepts every canonical
encoding (`reg_decode_encoded`, `lww_decode_encoded`,
`words_scan_encoded`, `gset_scan_encoded`); every outcome of the array
decoders (`words_decode_spec`, `gset_decode_spec`, with
`words_fill_spec`, `gset_fill_spec`); and **`decode(encode(s)) = s`
through the extracted functions** (`reg_encode_decode`,
`lww_encode_decode`, `words_encode_decode`, `gset_encode_decode`). The
three counters are the word vector under their type byte
(`gcounter_encode_eq`, `gcounter_decode_eq`, `pncounter_decode_eq`,
`bcounter_decode_eq`), the PN-Counter and the bounded counter behind
`words_shaped` (`pncounter_encode_eq`, `bcounter_encode_eq`;
`shaped_gcounter`: every length; `shaped_pncounter`: an even length;
`words_shaped_total`: it returns for every type and count from fuel
65538 on). `bcounter_shape_spec`
(`spec/lean/Oak/Stdlib/CrdtCodecShapeRefinement.lean`): **`bcounter_shape`
returns `Ok(n)` with `words = n * n + n` when the length has that form
and `Err(.ShapeMismatch)` when it has it for no `n`**, for every fuel
from 65538 on (the loop returns the least `n` with
`words ≤ n * (n + 1)`, `shape_loop_spec`); `shaped_bcounter`: so
`words_shaped` accepts a bounded-counter length exactly when it is
`n * n + n`.

The LWW-Element-Set is proved the same way
(`spec/lean/Oak/Stdlib/CrdtCodecLwwSetRefinement.lean`), against
`encLwwSet items`: the header, the count, then per element the key gap,
`add` and `rm` (`lflat`). `lwwset_size_spec`, `lwwset_put_spec`,
`lwwset_encode_spec`: every outcome of the encoder — `Invalid` for an
array `lwwset_valid` refuses, `Full` for a short destination, both with
the destination as it was, otherwise the canonical bytes from position 0
and nothing after them. `lwwset_scan_spec`: **the scan returns for every
input, and what it accepts is byte for byte the canonical encoding of
the set it holds, which `lwwset_valid` accepts** — keys strictly
increasing with the 64-bit width included, and no element with both
timestamps zero (`lscan_loop`, `LScan`). `lwwset_scan_encoded`: it
accepts every canonical encoding of a valid set. `lwwset_fill_spec`,
`lwwset_decode_spec`: every outcome of the decoder.
`lwwset_encode_decode`: **`decode(encode(s)) = s` through the extracted
functions.** No hypothesis beyond the `u32` lengths and the fuel was
needed.

Not proved: that the Oak loops of the sequence compute a model's
functions (its scan, fill, size and put loops are related to this
section by the tests above, not by a theorem; the integers they read and
write are, above), and so its round trip and canonicity and that a
decoded sequence satisfies `seq_valid` (tested on every accepted decode,
compiled and under the fuzz targets); the 64-bit width in the
hand model of `CrdtCodecLaws.lean` (the extraction theorems above have
it); that a decoder never traps (tested, and fuzzed; the success paths read
`src` and write the destination through bounds-checked accesses, so a
missed check would be a trap, not undefined behavior; the extraction
models an out-of-range access as a default value, so the dot-store
theorems place every position read inside `src` but are not a statement
about traps).

## 15. Causal delta anti-entropy

`stdlib/crdt_sync.oak` is a small, transport-agnostic layer that ships the
deltas of a dot store (section 6: the add-wins and remove-wins sets, the
multi-value register, the flags, the observed-remove map) between replicas
in causal order. It is Almeida, Shoker, Baquero, "Delta State Replicated
Data Types" (2018, arXiv:1603.01529), section 6.1, Algorithm 2, with the
receiver checking the causal delta-merging condition itself. It lives in
package `crdt`, not in a package of its own: it applies deltas with the
dot store's unexported searches and shifts, writes its messages with the
codec's integer primitives, and embeds the dot-store encoding of section
14 unchanged; a separate package would have to export all three.

### 15.1 What it guarantees

A replica numbers every change of its state 0, 1, 2, …. Write `X_i^k` for
the state of replica `i` before its change `k`. The **delta-interval**
`[lo, hi)` of `i` is the deltas of its changes `lo .. hi - 1` (the paper's
Definition 4). The layer keeps the **causal delta-merging condition**
(Definition 6):

> a replica `j` joins the interval `[lo, hi)` of `i` only into a state
> that is above `X_i^lo`.

By the paper's Proposition 2 the result of such a join is `X_j ⊔ X_i^hi`:
what a full-state merge with `i` would have given. So every state a
replica passes through under this layer is one that full-state merges
could have produced, and everything section 7 says of full-state merges
holds at every replica at every step:

- **The context is a version vector.** The cloud is empty, always; the
  state under this layer is entries, their count and the vector, and its
  encoding has no cloud.
- **At most one entry per actor per element or key** (per element of a
  set, per key of a register-valued or counter-valued map, per key and
  element of a set-valued map; one sibling per actor of a register). A
  store sized to that bound never reports `Full`, with no headroom for
  deltas in flight (section 11).
- **Convergence**, as before: replicas that have applied each other's
  every change are equal.

Messages may be lost, duplicated, delayed and reordered, and replicas may
crash and restart with their durable state (15.2). The state must be
changed only by the `_delta` mutators, each followed by `sync_record`, and
by `sync_receive`; a `dots_apply_delta` or `dots_merge` beside the layer
is a change the layer has not numbered.

The sequence (section 6.1) travels under the same algorithm with its own
records and messages (15.10): its deltas are not dot-store deltas. The
counters, registers and sorted sets have no per-actor bound to protect and
need no layer; their deltas may arrive in any order.

### 15.2 State, and what must be durable

All of it is the caller's storage.

| Field | Paper | Kept across a crash | Notes |
| --- | --- | --- | --- |
| the dot store: entries, count, vector | `X` | **must** | — |
| `SyncLog.next`, the number of the next change | `c` | **must** | stored no later than the state it numbers: a stored `next` may be ahead of the stored state, never behind; both are stored before any message that reflects them is sent, an acknowledgement included: it is sent only once the state it acknowledges is stored |
| the log: the slots, `SyncLog.base`, `SyncLog.slots` | `D` | no | after a restart `sync_open(next)`: empty, starting at `next` |
| `acked[j]`, per neighbor: what `j` has acknowledged | `A` | no | zero after a restart, which makes the next send to `j` a full state |
| `echo[j]`, per neighbor: the latest run of this replica's changes that are what `j` sent it (15.12) | — | no | empty after a restart |
| `seen[i]`, per neighbor: the changes of `i` applied here | — | may | kept, it must not be ahead of the stored state (store the state first); lost, it restarts at zero: the replica refuses intervals until a full state arrives, and its refusal asks for one |

`next` must be durable for the reason the paper gives: a replica that
restarted its numbering would reuse numbers its neighbors have already
acknowledged, and they would skip the changes that carry them. A `next`
ahead of the state is harmless: the numbers it skips look like changes
without a record, and the neighbors are sent a full state. `seen` is not
in the paper, whose receiver joins whatever it is sent; here the receiver
refuses an interval that starts after `seen`, so the sender's counters are
hints and a sender may be wrong about them, or send ahead of the
acknowledgements, without harm.

Loss of the durable state itself (a store restored from an older backup)
is outside the protocol: the neighbors have acknowledged changes the
replica no longer has. Such a replica must rejoin under a new actor index.

### 15.3 API

| Function | What it does |
| --- | --- |
| `sync_open(next): SyncLog` | the log of a replica that starts (`next` 0) or restarts with its durable sequence number |
| `sync_record(slots, log, delta, dead): Result[SyncLog, Error]` | numbers the change a `_delta` mutator made and logs its delta; `delta` is the mutator's result, `dead` the buffer it wrote the replaced entries to |
| `sync_send(dst, slots, log, to, acked, echo, entries, vv): Result[SyncSent, Error]` | writes the message for the neighbor named `to`: nothing, the deltas from `acked` on (up to that neighbor's echo), the echo message, or the full state |
| `sync_receive(entries, count, vv, slots, log, actor, seen, src, scratch, scratch_vv): Result[SyncReceipt, Error]` | applies a deltas, state or echo message from one neighbor, or refuses it; `actor` is this replica's own name |
| `sync_echo(echo, before, after): SyncEcho` | a neighbor's echo after a receive from it: `before` is the log passed to `sync_receive`, `after` the log in its receipt (15.12) |
| `sync_ack_encode(dst, seen, refused): Result[u32, Error]` | writes the acknowledgement of a receipt |
| `sync_ack(log, acked, src): Result[SyncAcked, Error]` | reads a neighbor's acknowledgement: the neighbor's new counter, and whether it refused |
| `sync_collect(slots, log, acked): Result[SyncLog, Error]` | drops the records every neighbor has acknowledged; `acked` is one counter per neighbor |

`SyncSlot = { seq, key, dot }` is one entry of one logged delta (24 bytes);
`SyncLog = { next, base, slots }`; `SyncSent = { bytes, hi, full }`;
`SyncReceipt = { count, log, seen, refused }`; `SyncAcked = { acked,
refused }`; `SyncEcho = { lo, hi }`. The neighbors, their order in `acked`
and the transport are the caller's. The layer names a replica in one
place: an echo message carries the name of its addressee (15.12), which is
what `to` and `actor` are — the replica's actor index, or any number the
replicas agree on. One exchange:

```
sender    sync_send(dst, slots[0:log.slots], log, j, acked[j], echo[j], entries[0:count], vv)
receiver  receipt = sync_receive(entries, count, vv, slots, log, own name, seen[i], bytes, scratch, scratch_vv)
          echo[i] = sync_echo(echo[i], log, receipt.log)
          count, log, seen[i] = receipt.count, receipt.log, receipt.seen
          sync_ack_encode(dst, receipt.seen, receipt.refused)
sender    a = sync_ack(log, acked[j], bytes);  acked[j] = a.acked
          when a.refused: sync_send again now, from a.acked
          log = sync_collect(slots, log, acked)
```

The errors are the package's: a call that returns one has changed neither
the state nor the log nor the destination buffer (the scratch of
`sync_receive` excepted: it may hold a decoded state).

### 15.4 Messages

Four encodings in the conventions of section 14.3 (a version byte `01`, a
type byte, canonical LEB128 integers). A decoder accepts exactly what an
encoder writes for the same replica count, checks everything before its
first store and never traps.

**Deltas** (`0A`): `[version type lo hi]`, then `hi - lo` records, one per
change, in order. A record is `[head new? removed…]`: `head` is twice the
number of removed entries, plus one when the delta has a new entry, and is
never zero; an entry is `[key actor seq]`; the removed entries are
strictly increasing by (key, dot). A decoder refuses `lo >= hi`, `hi`
above `2^63 - 1`, an actor above 65535, a `seq` of 0 or above `2^48 - 1`,
removed entries out of order, a missing record, and a trailing byte
(`Invalid`); then a dot whose actor is at or above the receiver's replica
count (`ActorOutOfRange`).

**State** (`0B`): `[version type hi]`, then the dot-store encoding of the
sender's state (section 14.4, type `08`) to the end of the message. A
decoder refuses `hi` of 0 or above `2^63 - 1`, whatever `dots_decode`
refuses, and a state with a cloud. A full state is the interval `[0, hi)`.

**Acknowledgement** (`0C`): `[version type n flag]`, `flag` one byte, 0 or
1: the receiver has applied the sender's changes below `n`; 1 when it
refused a message that started after `n`.

**Echo** (`10`): `[version type to lo hi]`: the sender's changes
`lo .. hi - 1` are what the replica named `to` sent it (15.12). A decoder
refuses a replica other than `to`, `lo >= hi`, `hi` above `2^63 - 1`, a
missing integer and a trailing byte (`Invalid`).

Replica 0 of two adds 7, removes it, and adds it again: three changes,
under the dots (0, 1), none, and (0, 2).

```
01 0A 00 03                 the interval [0, 3)
01 07 00 01                 change 0: one new entry, 7 under (0, 1)
02 07 00 01                 change 1: one removed entry, 7 under (0, 1)
01 07 00 02                 change 2: one new entry, 7 under (0, 2)

01 0A 01 03  02 07 00 01  01 07 00 02        the interval [1, 3)

01 0B 03                    the full state, numbered 3
01 08 02 00 01              a dot store: n = 2, no cloud, 1 entry
02 00 00 00 00 00 00 00     vector[0] = 2
00 00 00 00 00 00 00 00     vector[1] = 0
07 00 02                    7 under (0, 2)

01 0C 03 00                 acknowledged below 3
01 0C 01 01                 refused: this replica is at 1

01 10 00 01 02              to replica 0: my change 1 is what you sent
```

A deltas message carries the interval record by record, not joined into
one delta-group as in the paper's line 27. Applying the records in order
is their join (Proposition 2 again, one delta at a time), each record is
applied in place with a binary search, as `dots_apply_delta` applies one
delta, instead of with a pass over the receiver's state, and the receiver
logs each one for its own neighbors as it is. The cost is that an entry
added and removed within one interval travels twice.

### 15.5 Rules

**Recording** (`sync_record`). A delta with no new entry and no removed
entry changed nothing and is not numbered. Any other delta takes the
number `next`, is appended to the log as one record (its new entry in a
slot marked by bit 63 of `seq`, then its removed entries), and `next`
grows by one. A log without room drops its oldest whole records first and
moves `base` to the first record kept; a delta larger than the whole log
empties it and sets `base` to the new `next`. Recording therefore never
fails for lack of room: what a small log costs is full-state sends.
`ShapeMismatch` when `log.slots` exceeds the storage or `delta.dead` the
buffer; `Overflow` when `next` is `2^63 - 1`; `Invalid` for a delta no
mutator produces (a zero dot, removed entries out of order).

**Sending** (`sync_send`), for a neighbor whose counter is `acked` and
whose echo is `[echo.lo, echo.hi)`. An echo that is empty or ends after
`next` is ignored. In this order:

- `echo.lo <= acked < echo.hi`: the **echo message** for
  `[acked, echo.hi)`, addressed to `to`; `hi` is `echo.hi`. Neither the
  log nor the state is read, so this holds also when `acked < base`.
  `Full` when `dst` is shorter than the message.
- `base <= acked < echo.lo`: the records from `acked` on, as below, but
  none at or after `echo.lo`.
- `acked >= next`: nothing; `bytes` is 0.
- `acked < base`: the log does not reach back that far (after a restart,
  after the log dropped records): the **full state**, numbered `next`.
  `Invalid` when the state is not a valid dot store with an empty cloud,
  `Full` when `dst` is shorter than the message.
- otherwise the records from `acked` on, as many whole records as fit:
  record after record is taken while the header (sized as if `hi` were
  `next`) and the records so far fit `dst`. `hi` is `acked` plus the
  number of records taken; `Full` when not one fits. The dots are not
  checked against a replica count here: that is the receiver's check
  (`ActorOutOfRange`).

`acked` is whatever the caller passes. The acknowledged counter is the
safe choice; a sender may pass a later one to send ahead of the
acknowledgements, and then learns from a refusal where the neighbor is.

**Receiving** (`sync_receive`), with `seen` the changes of this neighbor
already applied. An **echo message** is handled apart: `Invalid` when it
is malformed, empty, or addressed to another replica than `actor`; then
`ShapeMismatch` as in step 1; then it is refused when `lo > seen`, and
otherwise `seen` becomes the greater of itself and `hi`. The state and the
log are not touched. For the other two messages:

1. The bytes are checked (`Invalid`, `ActorOutOfRange`), then the sizes
   (`ShapeMismatch` when `count` or `log.slots` exceeds its storage).
2. `lo > seen`: **refused**. The interval would skip the changes
   `seen .. lo - 1`. Nothing changes; the receipt has `refused` set and
   `seen` as it was. A full state has `lo = 0` and is never refused.
3. `hi <= seen`: a duplicate. Nothing changes.
4. `Overflow` when this replica's `next` is `2^63 - 1`, or a deltas
   message could push it there.
5. A **full state**: `ShapeMismatch` when it is for another replica count
   than `len(vv)` or `len(scratch_vv)`; `Full` when it has more entries
   than the scratch, or its join with the state more than the store. It is
   decoded into the scratch and joined in place (the join of section 6,
   for two states without clouds). `seen` becomes `hi`. If the join
   changed the state, the change is numbered and **the log is cut**:
   emptied, with `base` at the new `next`. A full state is as large as the
   store, so it is not logged; the neighbors that had not acknowledged
   everything are sent a full state in turn.
6. **Deltas**: the records below `seen` are skipped; the others are
   applied in order. A record *fits* when each of its removed entries'
   dots is in the vector, its new entry's dot is in the vector or extends
   it by one, and, if the new entry is to be inserted into a full store,
   one of its removed entries is there to leave. Applying it removes the
   removed entries the state still holds and inserts the new entry unless
   its dot is already in the vector, which then advances. A record that
   changed the state is numbered and logged in this replica's own log,
   under the rule of `sync_record`, so that it reaches this replica's
   other neighbors (the paper's line 12). `seen` grows by one per record.
   If the first record to apply does not fit, the call is `Full` and
   nothing has changed; if a later one does not, the call succeeds with
   `seen` at that record, which is sent again. Between replicas that
   follow this protocol with stores sized to the bound, every record fits.

**Keeping the echo.** After every successful `sync_receive` from neighbor
`i` the receiver sets `echo[i] = sync_echo(echo[i], log, receipt.log)`: a
receive that numbered nothing leaves the echo; the run it numbered,
`[log.next, receipt.log.next)`, extends a non-empty echo that ends at
`log.next` and replaces any other.

**Acknowledging.** The receiver sends `sync_ack_encode(dst, receipt.seen,
receipt.refused)` after every successful `sync_receive`, duplicates,
refusals and echo messages included. `sync_ack` returns the neighbor's new counter: the
greater of the old one and `n` (old and duplicated acknowledgements do
nothing), or, for a refusal, `n` itself with `refused` set. A neighbor
that refused is waiting at `n`: the sender sends again at once, from `n`,
rather than at its next period. `Invalid` for bytes that are no
acknowledgement and for an `n` above `next`.

**Collecting** (`sync_collect`). With `low` the least of `next` and the
neighbors' counters: when `low > base` the records below `low` are dropped
and `base` becomes `low`; otherwise nothing. With no neighbors the whole
log goes.

### 15.6 Faults

| Fault | Effect |
| --- | --- |
| a message lost | the sender's counter does not move; the next send repeats the interval |
| a message duplicated or delayed past a later one | `hi <= seen`: nothing; or `lo <= seen < hi`: the part above `seen` is applied |
| messages reordered | a later interval arriving first is refused, or, if it starts at or below `seen`, applied; the earlier one is then a duplicate |
| an acknowledgement lost, duplicated or late | the counter is a maximum; a lost one costs a repeated interval |
| a sender with a wrong counter, or sending ahead | refused; the refusal carries the receiver's `seen` |
| a crash and restart, with the store and `next` | the log, the counters and the echoes are gone: full states to each neighbor, once |
| the same, with `seen` lost | the replica refuses intervals until each neighbor's full state arrives |
| a log too small | records are dropped early; the neighbors behind them get full states |
| a deltas or state message for another replica than its addressee | applied or refused by the same rule: an interval of `i` is valid at any replica that has `i`'s earlier changes |
| an echo message for another replica than its addressee | `Invalid`: it is true of its addressee only, and names it |
| an echo message lost, duplicated, late or out of order | as for an interval: lost, it is sent again; below `seen`, nothing; after `seen`, refused |

Not tolerated: a replica that loses its store or its `next` and keeps its
actor index; a faulty or malicious sender (section 8: a forged interval
can claim any `lo` and remove any entry it names, and a forged echo can
claim that any interval is the receiver's own; authenticate the sender);
and a receiver that attributes a message to another sender than the one
that wrote it, which was already so for intervals.

One cost to know: a full state that changes its receiver cuts the
receiver's log, so in a group where full states are frequent (many
restarts, logs too small for the traffic) full states beget full states
until the replicas agree. The paper's algorithm sends the same bytes, as
one large delta inside the next intervals.

### 15.7 Cost

Recording a delta is a copy of its entries. Sending is one pass over the
records sent, twice (their size, then their bytes); a full state costs
`dots_encode`. Receiving a deltas message is one validating pass over the
bytes, then per record a binary search and the element moves of
`dots_apply_delta`, and the copy into the log; a full state is one pass
over the store and the scratch. Garbage collection moves the records
kept.

Memory: 24 bytes per entry a logged delta names, one record per change
not yet acknowledged by every neighbor; 8 bytes per neighbor for `acked`,
8 for `seen` and 16 for the echo; the scratch for a full state, as many entries as the
largest neighbor's store.

Measured (`benchmarks/stdlib`, `crdt/sync_ship_*`; `RESULTS.md` has the
conditions: a loaded machine, the minimum of nine samples): a replica's
log of about 750 changes shipped to a replica holding the state before
them, in messages of at most 1400 bytes — sent, validated, applied,
logged at the receiver and acknowledged.

| Store | Per change | Go twin | Message bytes per change | Log bytes per change |
| --- | ---: | ---: | ---: | ---: |
| 1,000 entries | 387 ns | 269 ns | 7.0 | 31.8 |
| 100,000 entries | 26.2 µs | 24.0 µs | 9.1 | 32.9 |

At 100,000 entries the time is the element moves of a dense array
(section 11; `crdt/orset_delta_100k` applies the same deltas without the
protocol at 19.2 µs per delta, of which three in four change the store);
at 1,000 the protocol's share shows.

### 15.8 What it leaves out

- **Delta-groups.** An interval is its records; the join of an interval
  into one delta-group (smaller when entries come and go within it) is
  not computed.
- **The rest of the optimizations of later work** (Enes, Almeida,
  Baquero, Leitão, "Efficient Synchronization of State-based CRDTs",
  2019). Back-propagation is avoided for the latest run a neighbor sent
  (15.12), not for every record: there is no origin per record. Redundant
  state is removed by the record: a received record that changes nothing
  is not logged, but one that changes something is logged whole, and in a
  full mesh a delta still reaches a replica once from each neighbor that
  held it first.
- **Membership.** The neighbors are whatever counters the caller passes
  to `sync_collect`; a neighbor that never acknowledges holds the log
  until it overflows. Adding or removing replicas is the caller's, as it
  is for the vector.
- **One store per log.** A replica with several dot stores keeps a log
  for each.

### 15.9 Verification

Tests. `compiler/e2e_stdlib_crdt_sync_test.go` (`TestE2EStdlibCrdtSync`,
compiled and interpreted) compares the package with a Go model written
from this section — a state as a set of entries and a vector, joined by
definition; the log as a list of records — over twelve generated traces of
3 to 5 replicas (add-wins sets, maps of registers, maps of counters, and
remove-wins sets with the reports and the forgetting of 15.11; logs
of 5 to 512 slots): mutations, sends from the acknowledged counter, from
other counters and into short buffers, deliveries late, twice, out of
order and to another replica than the addressee, acknowledgements,
garbage collection, crashes with and without `seen`, in two traces forged
messages (mutations of real ones), and two calm traces without crashes,
wrong counters or misdelivered messages and with logs that never
overflow, where intervals carry the traffic. After every
operation the result code, the message bytes and the replica's whole
protocol state (entries, vector, log, counters, echoes) must equal the
model's. Every trace runs with the echoes of 15.12.
In the seven traces without forged messages the stores are sized exactly
to the bound,
and the model checks at every step that every store holds at most one
entry per actor per element or key and, at quiescence, that the replicas
are equal. `examples/crdt/sync_test.oak`: `TestCrdtSyncVectors` (the
bytes of 15.4), `TestCrdtSyncErrors` (every error path, with the state it
must leave), `TestCrdtSyncRefusesGap` (the history of section 7),
`PropertyCrdtSyncIntervals` (two replicas on a choice tape: a message that
starts after `seen` is refused and changes nothing, every other one
advances `seen`; the bound and validity after every step; equality after
a closing exchange) and `SimCrdtSyncCausal`: three replicas over the
simulated network of `testing/simulation` under a swarm-drawn mix of
loss, duplication, reordering, partitions and crashes, senders that send
ahead of the acknowledgements, stores sized exactly to the bound; no call
may fail, the bound and validity are checked at every step at every
replica, and the replicas must be equal after the network quiesces
(liveness). `testrunner/crdt_sync_planted_test.go` plants a receiver that
applies an interval wherever it starts (`examples/crdt/plant.oak`) and
requires the simulation to find it: found at case 8 of 400, as a delta
that no longer fits; the correct receiver passes 400 cases, 251 of them
with refusals, 191 with full-state fallbacks, 155 with crashes and 390
with echo messages.
`compiler/lean_crdt_sync_faithful_test.go` (`TestLeanCrdtSyncFaithful`)
runs the Lean extraction and the compiled package on the operations of
one generated trace, forged messages included, each from the state the
model held before it — `sync_record` after a mutator, `sync_send`,
`sync_receive` with `sync_echo`, `sync_ack_encode` with `sync_ack`,
`sync_collect`: 371 cases — and compares result, state, log and message
bytes line for line;
it is what ties the theorems about the extraction, below, to the compiled
code. The benchmark's Go twin (`goref/crdt_sync.go`) is a third
implementation of the messages whose bytes must equal Oak's on every run.

Model checking: `spec/tla/crdt/CausalSync.tla` (section 10).

Proofs (`spec/lean/Oak/Stdlib/CrdtSyncLaws.lean`). The theorems below
are about `sync_send_changes` and `sync_receive_changes`, the functions
inside `sync_send` and `sync_receive` that write and apply the deltas and
state messages; 15.12 says what the public functions add around them, and
proves that they add nothing where no echo is in play. On the models:
`Semilattice.apply_interval` (Proposition 2 in the receiver's form: for
any join-semilattice, joining the deltas of an interval one by one into a
state above the interval's start gives the join with the interval's end);
`Sync.Inv`, the invariant of a dot store that has only seen full-state
merges — every entry's dot observed, a dot attached to one key, the
context a version vector, and no entry of an actor followed in the
context by a later event of that actor in the same group — with
`Inv.bounded` (at most one entry per actor per group), `inv_bottom`,
`Inv.join`, `Inv.assign` (an update under the actor's next dot that drops
the actor's entries of the group: the set's add, the register's write, a
flag's enable, a map's put), `Inv.clear` (any removal), `Inv.interval`
and `interval_bounded` (**a contiguous interval keeps the invariant and
the bound**, at every delta of it: `interval_prefix_bounded`), and
`out_of_order_unbounded` (without the condition the bound fails: the
second add of section 7 applied to a store that has the invariant). Over
the extraction of the Oak source, for every input and every fuel:
`sync_record_failure_frame`, `sync_collect_failure_frame`,
`sync_send_failure_frame`, `sync_ack_encode_failure_frame` and
`sync_receive_failure_frame` (a call that reports an error returns the
entries, the vector, the log's slots and the destination buffer it was
given).

The log (`spec/lean/Oak/Stdlib/CrdtSyncRefinement.lean`), over the
extraction, for every input that meets the stated hypotheses and every
sufficient fuel. The model (`Model`) is the log of `CausalSync.tla` — the
number of the next change (`c`), the number of the oldest logged change
(`base`) and the logged deltas in order (`D`) — with its steps `start`,
`record` and `trim`. `Refines slots log m` is the invariant of a log and
its abstraction: the storage has fewer than 2^32 slots and holds
`log.slots` of them; `log.next` and `log.base` are the model's numbers;
the records are numbered `base .. next - 1` without a gap (`LogCovers`);
`next <= 2^63 - 1`; every record has an entry and is one `sync_delta_ok`
accepts; and the slots in use are the records in order, each as its new
entry (bit 63 of `seq` set) followed by its removed entries, all under the
record's number. `sync_open_refines`: `sync_open` establishes it, for a
`next` within `2^63 - 1` (a precondition the code does not check).
`sync_delta_ok_spec`: the check decides the model's `Rec.ok`.
`sync_room_spec`: making room is `k` `trim` steps, `k` the least number
that makes the record fit. `sync_record_shape`, `sync_record_noop`,
`sync_record_overflow`, `sync_record_invalid`, `sync_record_ok`: on a log
with the invariant `sync_record` is total; a short buffer, an exhausted
number and a delta no mutator produces are refused with the documented
error and the slots as given; a delta that changed nothing returns the
log; **every other delta is logged as the change `next`: the result
refines `record` followed by `k` `trim` steps and so has the invariant,
and `k` is the least number of oldest records whose removal makes the log
fit the storage** (all of them and the new record, when the delta alone
is larger than the storage: the log is cut).
`sync_collect_spec`: on a log with the invariant `sync_collect` succeeds
and **drops exactly the records numbered below the least of `next` and
the acknowledged counters** (`lowOf`; counters above `next` are harmless,
and with none the whole log goes), returning the log and the slots as
given when that number is not above `base`; the result has the invariant.

Acknowledgements and the guard
(`spec/lean/Oak/Stdlib/CrdtSyncReceiveRefinement.lean`), for every input
and every fuel. `sync_ack_spec`: an accepted acknowledgement carries a
number within `log.next`; the new counter is that number when the
neighbor refused and the greater of the old counter and the number
otherwise. `sync_ack_advances`: an acknowledgement that is not a refusal
only advances the counter; `sync_ack_bounded`: a counter within `next`
stays within it; `sync_ack_refusal_lowers`: a refusal can lower it (the
counter 5 and the bytes `01 0C 03 01` give 3, kernel-checked), as 15.5
says it must. In terms of the header `sync_scan` returns:
`sync_receive_malformed` (a message the scan rejects is rejected with
that error and nothing is written), `sync_receive_refuses` (**an interval
that starts after `seen` is refused**: the receipt carries the count, the
log and `seen` as given, and nothing is written),
`sync_receive_duplicate` (a message at or below `seen` changes nothing),
`sync_receive_refused_iff` (a successful call says `refused` exactly when
the message starts after `seen`: `Refuses` of `CausalSync.tla`),
`sync_receive_seen` (`seen` only advances, and never past the message's
`hi`), and `sync_receive_state_refines` (a full-state message returns the
slots as given and a log with the invariant: unchanged, or cut at
`next + 1`).

Received deltas and the log
(`spec/lean/Oak/Stdlib/CrdtSyncRelogRefinement.lean`). The record at a
position of a message is read into the model (`recAt`, and `recEnd` for
the position after it) through what the extracted `enc_get` returns.
`sync_relog_ok`: on a log with the invariant and a sequence number left,
`sync_relog` of a record that holds an entry and is one `sync_delta_ok`
accepts is the model's `record` followed by the least number of `trim`
steps that makes the log fit the storage — the statement of
`sync_record_ok`, for a record read from a message. `sync_relog` does not
check the two conditions on the record; `sync_scan` did: `scan_cases`
shows that a message it accepts is a state message, or a deltas message
with a non-empty interval that ends within `2^63 - 1` and, from the
position in the header, `hi - lo` records that each hold an entry and are
ones `sync_delta_ok` accepts. `sync_skip_some` and `sync_apply_next`:
`sync_skip` and `sync_apply` return the position after the record.
`sync_receive_refines`: **every outcome of `sync_receive_changes` keeps the
invariant of the log** — the slot storage keeps its size; an error
returns the slots as given; and a receipt's log has the invariant over
the returned slots, for a model whose `next` moved forward by at most
`seen' - seen`, the number of the sender's changes applied. The theorem
is for every fuel that covers the storage and the records of the message
(`len(slots) + (hi - seen) + 14`; `sync_receive_keeps` states it for
every fuel from `len(slots) + 2^63 + 14` on, which covers every message),
with `sync_fits` and `sync_apply` opaque except for the position
`sync_apply` returns.

The acknowledgement round trip
(`spec/lean/Oak/Stdlib/CrdtSyncAckRefinement.lean`).
`sync_ack_round_trip`: in a destination with room, `sync_ack_encode`
writes 3 bytes plus the LEB128 length of `seen` and nothing after them,
and **`sync_ack` on exactly those bytes reads what was written**: an
error when `seen` is above the sender's `next`, the counter `seen` with
`refused` set when the receipt was a refusal, and the greater of the old
counter and `seen` otherwise (`ackOf`). `sync_ack_encode_full`: a
destination without that room is refused with `Full` and returned as
given.

The deltas message, sent and scanned
(`spec/lean/Oak/Stdlib/CrdtSyncWireRefinement.lean`,
`spec/lean/Oak/Stdlib/CrdtSyncSendRefinement.lean`). The wire format of
section 15.3 is written down as lists of bytes: `encV` (canonical LEB128),
`encEntry`, `encRec`, and `msgOf lo hi records` (`01 0A lo hi`, then the
records). `sync_scan_msg`: on bytes that are exactly `msgOf lo hi records`,
with `hi - lo` records that each hold an entry and are ones
`sync_delta_ok` accepts, `lo < hi` and `hi <= 2^63 - 1`, `sync_scan`
returns the header `(deltas, lo, hi)` when every dot names an actor below
the receiver's replica count and `ActorOutOfRange` otherwise, and the
records at the header's position read back as `records` (`recsAt`): the
converse of `scan_cases`. On the sender, for a log with the invariant:
`sync_lower_spec` (the binary search returns the first slot of the record
numbered `acked`), `sync_record_end_spec`, `sync_record_size_spec` (the
size is the length of the record's bytes), `sync_record_put_spec` and
`sync_send_deltas_spec` (the bytes written are `msgOf acked hi` of the
records taken). `sync_send_scan`: **for a log with the invariant whose
slots are exactly the storage and a counter inside the log
(`base <= acked < next`), `sync_send_changes` either returns `Full` with the
destination as given — and then the header, counted with the length of
`next`, and the record numbered `acked` do not fit — or sends `n >= 1`
records: `hi = acked + n`, the destination keeps its size and every byte
from `bytes` on, its first `bytes` bytes are exactly `msgOf acked hi` of
the `n` records of the log from the one numbered `acked` on, the record
after them (if the log holds one) did not fit, and `sync_scan` of exactly
those bytes at a receiver returns the header `(deltas, acked, hi)` with
those records, or `ActorOutOfRange` when one of their dots names an actor
at or above the receiver's replica count.** `sync_send_receive` restates
the guard for the sender: the message is refused exactly when `acked` is
above the receiver's `seen`, and `seen` advances at most to the `hi` the
sender reported. `sync_send_shape`, `sync_send_nothing` and
`sync_send_eq_state` are the other branches (a log that is not the storage,
a neighbor that has acknowledged everything, a counter below the log).
Two kernel-checked instances mark what the theorem does not promise.
`sync_send_actor_out_of_range`: the sender does not check actors — a log
holding a change by actor 5 is sent, and a receiver with two actors
answers `ActorOutOfRange`; replicas that exchange deltas must agree on the
replica count, or the larger one's changes are undeliverable to the
smaller. `sync_send_full_counts_next`: with the changes 126 and 127 logged
and `acked = 126`, the message for the first change alone is 8 bytes
(`01 0A 7E 7F 01 07 00 01`), and a destination of 8 bytes is refused with
`Full`, because the room is counted with the two bytes of `next = 128`; 9
bytes are accepted and 8 written. `Full` therefore means "does not fit
with the header sized for `next`", at most 9 bytes more than the message.

Applying a sent record
(`spec/lean/Oak/Stdlib/CrdtSyncApplyRefinement.lean`), for a record whose
bytes are in place — the encoding `sync_send_changes` writes — and a state
`dots_valid` accepts, held without a cloud. `sync_fits_spec`: `sync_fits`
returns, with the entries and the vector as given, and when it answers
`true` the record fits the state (`Fits`): the removed dots are in the
vector, the new dot is in the vector or the one after it, and a new entry
has a slot, free or freed by a removed entry the store holds.
`sync_apply_spec`: **on a record that fits, `sync_apply` returns the
position after the record and leaves a state that meets the specification
of `dots_apply_delta` for the record's delta** (`Applied`, section 9: the
entries not listed removed, plus the new entry when its dot is new; the
context enlarged by exactly the delta's dots; everything `dots_valid`
checks), in storage of the same size; and a step that reports no change
left the state as it was. `sync_apply_join`: with the conditions of
`Applied.refines` (a dot names one event), the state after is the model's
join of the state before with the delta. These two theorems rest on the
dot-store lemmas of section 9 and inherit their `bv_decide` axioms
(`dotSeq_le`, `dot_inj`, `dot_lt_seq`); the loops of `sync_apply` and
`sync_fits` themselves are proved without them.

Receiving a deltas message
(`spec/lean/Oak/Stdlib/CrdtSyncDeltasRefinement.lean`), forward, for a
message that is the encoding of records — `msgOf lo hi rs`, what
`sync_send_changes` writes. `sync_fits_iff`: on a state whose entries are sorted,
`sync_fits` answers `true` exactly when the record fits (`Fits`).
`Run cap s rs k q` is the model of the loop: the records `rs` applied to
`s` in order, each one that fits by `Applied`, until one does not fit or
the records end; `k` were applied and the state is `q`. `Run.stopped`:
when `k` is not all of them, the record numbered `k` does not fit `q`.
`Run.join`: when a dot names one event — every entry of the state and of
the records has the key one function gives its dot, and no record lists
its new entry as removed — `q` denotes the model's join of `s` with the
deltas of the first `k` records, in order.
`sync_receive_deltas_msg`: **the receiver's state is one `dots_valid`
accepts, held without a cloud, with `count` inside the storage; its log
has the invariant; every dot of the message names an actor of its vector;
`lo ≤ seen < hi`; and the log has sequence numbers left for the records
from `seen` on. Then `sync_receive_changes` returns, for every fuel from
`slen rs + len(entries) + len(slots) + 17` on, and the outcome is
`Received` for the records from `seen` on**; the `seen - lo` records
below `seen` are skipped. `Received` is one of two things. When the first
record from `seen` on does not fit, the answer is `Full` and the state,
the vector, the slots and the scratch are as given. Otherwise the answer
is a receipt, not `refused`: `k ≥ 1` records were applied, `seen`
advanced by `k`, the storage kept its sizes, the state is a `Run` of the
records from `seen` on, and the log has the invariant with `next` moved
by at most `k`. `sync_send_receive_deltas` is the same statement for the
bytes `sync_send_changes` wrote from a log with the invariant, for
`acked ≤ seen < sent.hi`. `Received.join`: under the conditions of
`Run.join` the state after is again one `dots_valid` accepts and denotes
the join of the state before with the deltas of the `k` records applied;
and when the call stopped early, the record at the `seen` it returns does
not fit the state it left, so that record is the one sent again. These
theorems inherit the same three `bv_decide` axioms through
`sync_apply_spec` and `Applied.refines`; `sync_fits_iff` and the skip loop
do not.

Five kernel-checked instances bound these statements. The message
`01 0A 00 02 01 07 00 01 01 08 00 02` (two changes, each a new entry) at a
store with room for one entry is a success with `seen = 1`
(`sync_receive_later_full`); at a store with no room it is `Full`
(`sync_receive_first_full`). Outside the conditions of `Received.join` the
result is not the join: a record that adds and removes the same entry
(`03 07 00 01 07 00 01`) at a state that holds it leaves no entry, where
the join keeps it (`sync_receive_live_dead`); a record that removes
`(8, dot 1)` at a state holding `(7, dot 1)` keeps the entry, where the
join drops it (`sync_receive_two_keys`). And `sync_receive_changes` does not check
the state it is given: at a store that holds `(7, dot 1)` under a vector
that has not seen dot 1, receiving that entry stores it twice
(`sync_receive_unchecked_state`).

An accepted deltas message is canonical
(`spec/lean/Oak/Stdlib/CrdtSyncCanonRefinement.lean`).
`sync_scan_canonical`: **the bytes of a deltas message `sync_scan`
accepts are exactly `msgOf lo hi rs`** for the header's interval and the
`hi - lo` records read from the header's position — the version, the
type, the shortest encodings of `lo` and `hi`, then each record as its
head and its entries, and nothing else; the interval is not empty and
ends within `2^63 - 1`, and every record holds an entry and is one
`sync_delta_ok` accepts. It follows from `enc_get` accepting only the
shortest encoding and from the two bounds the scan checks on every item
(`item_canon`: an actor below `DOT_ACTOR_LIMIT` and a sequence number
within `DOT_SEQ_MAX` make the item the encoding of the entry it
denotes). An interval of records therefore has one accepted encoding.
`scan_records_at`: each record of an accepted message is in place, so
`sync_fits_iff`, `sync_apply_spec` and `sync_apply_join` hold at every
record of every accepted message. `sync_receive_deltas_accepted`: **for
any bytes `sync_scan` accepts as a deltas message, under the receiver
conditions above, `sync_receive_changes` returns for every fuel from
`len(src) + len(entries) + len(slots) + 17` on, and the outcome is
`Received` for the records the message reads as, from `seen` on** —
nothing is assumed about who wrote the bytes.

The full-state message is refined the same way
(`spec/lean/Oak/Stdlib/CrdtSyncStateRefinement.lean`), against one byte
model: `stateMsg hi es vv` is `01 0B`, the shortest encoding of `hi`,
then `encDots es vv []` of section 14. `sync_send_state_spec` and
`sync_send_state_outcomes`: **for a counter below the log's base,
`sync_send_changes` has three outcomes** — `Invalid` when `dots_valid` refuses
the state with an empty cloud, `Full` when `dst` is shorter than
`stateMsg log.next` of the state, both with `dst` as given; otherwise
exactly those bytes from position 0, every later byte as it was, and the
result `(length, log.next, full)`. `sync_scan_state_spec`: **on an input
whose type byte is not `0A`, `sync_scan` returns for every fuel from
`2 * len(src) + 32` on, and a header it accepts is a `StateMsg`** —
`lo = 0`, `0 < hi ≤ 2^63 - 1`, the embedded dot store `Accepted`
(section 14) with no cloud, and the input byte for byte `stateMsg hi` of
the state it holds; `sync_scan_state_of` gives the same for any accepted
header of kind state. `sync_scan_state_encoded` is the converse: every
`stateMsg hi` of a state `dots_valid` accepts without a cloud, with
`0 < hi ≤ 2^63 - 1`, is accepted, whatever `actors` is (the replica
count of a state message is checked by `sync_receive_changes`, not by the scan),
and holds that state. `sync_send_state_scan` composes them: **the bytes
`sync_send_changes` wrote for a counter below the base of a log with
`next ≤ 2^63 - 1` are accepted by `sync_scan` with the state header for
`log.next`, holding the sender's entries and vector.** The bound on
`next` is the precondition of `sync_open` and part of the log's
invariant; a state message numbered above it is refused by the scan.
These theorems depend on the three standard axioms only.

The join of a received state is refined in
`spec/lean/Oak/Stdlib/CrdtSyncJoinRefinement.lean`. `sync_join` does not
build the join in a third array: it compacts the receiver's entries in
place, collects at the front of the scratch the other side's entries the
receiver has not seen, merges the two runs from the back, and joins the
vectors. Each of its five loops is characterized on lists (`keepL` and
`addL`, the two runs; `bmerge`, the merge from the back), with the
aliasing argument explicit: a write is never above the read position, so
the unread entries are as they were (`join_loop1`, `join_loop2`,
`join_loop4`, `join_loop5`). `merge_eq_join`: for sorted entry lists the
merge of the two runs is the entry join of `dots_merge` (`dotsJoin`),
because both are strictly increasing lists with the same members.
`sync_join_spec` and `sync_join_live`: **on two prefixes with sorted
entries, vectors of one length and a join that fits the receiver's array,
`sync_join` returns the join's count, leaves the join's entries in the
first `count` positions and the join's vector, keeps the array sizes, and
reports `changed = false` exactly when the join is the receiver's
state** — the join being `dotsJoinState`, the one `dots_merge` is proved
to compute. `sync_join_checked`: on two states `dots_valid` accepts the
result is again one and denotes `DotStore.join` of the two.
`sync_join_count_spec`: `sync_join_count` returns the number of entries of
that join and the four arrays as given, so the `Full` decided on it
leaves the store and the vector as they were. `sync_join_checked` inherits the
three `bv_decide` axioms of `CrdtMergeRefinement.lean` through
`dotsJoinState_checked` and `dotsJoinState_refines`; the other theorems
depend on the three standard axioms only.

Receiving a state message composes the three
(`spec/lean/Oak/Stdlib/CrdtSyncReceiveStateRefinement.lean`).
`StateOutcome` states what receiving the state `B` numbered `hi` does, in
the order the code decides: `ShapeMismatch`, nothing written, when `B` is
for another replica count than `len(vv)` or the scratch vector has
another length; `Full`, nothing written, when `B` has more entries than
the scratch holds; `Full` with the entries and the vector as given when
the join has more entries than the store holds (the scratch then holds
the decoded state); otherwise a receipt, not `refused`, with
`seen = hi`, the receiver's state equal to `dotsJoinState` of its state
and `B`, and the log as given when that join is the receiver's state and
cut at `next + 1` otherwise. `sync_receive_state_spec`:
**`sync_receive_state` returns and its outcome is `StateOutcome`**, for
the header of an accepted state message and a receiver whose entries are
sorted. `StateOutcome.checked`: when the receiver's state is one
`dots_valid` accepts, the state after is again one and denotes
`DotStore.join` of the two (the received state is one by
`StateMsg.checked`). `sync_receive_state_accepted`: **for any bytes
`sync_scan` accepts as a state message, with `seen < hi`,
`log.next < 2^63 - 1`, the count inside the entries and the log inside
its storage, `sync_receive_changes` returns for every fuel from
`2 * len(src) + len(entries) + len(scratch) + len(vv) + 32` on, returns
the slots as given, and its outcome is `StateOutcome` for the state the
message holds** — nothing is assumed about who wrote the bytes. With
`sync_receive_state_refines` above, the log keeps its invariant.
`sync_send_receive_state`: **the bytes `sync_send_changes` wrote for a counter
below its log's base, received, give `StateOutcome` for the sender's
entries and vector, numbered with the sender's `next`.** The entry
statements depend on the three standard axioms; `StateOutcome.checked`
inherits the three `bv_decide` axioms of `CrdtMergeRefinement.lean`.

Four kernel-checked instances bound these statements. The state
`(7, dot (0, 1))` under the vector `(1, 0)`, numbered 3, at a receiver
holding `(5, dot (1, 1))` under `(0, 1)` leaves both entries, the vector
`(1, 1)`, `seen = 3` and the log cut at 1 (`sync_receive_state_joins`);
at a store with room for one entry it is `Full` with the entry and the
vector as they were (`sync_receive_state_full`). And the receiver's
entries must be sorted, which `sync_receive_changes` does not check: a store
holding `(9, dot 1)` then `(7, dot 2)`, out of order, under the vector
`(2)`, receiving the state `(7, dot 2)` under `(2)`, ends with no entry,
where the join keeps `(7, dot 2)` (`sync_receive_state_unsorted`; with
the two entries in order the call keeps it,
`sync_receive_state_sorted`).

Not proved: the protocol — that `seen` and the acknowledgements make the
hypothesis of `Inv.interval` true in every execution and every reachable
state has `Inv` (model-checked on bounded instances and tested, not
proved: the Lean theorems are the inductive steps, not the induction over
executions); the counter-valued map's increment against `Inv` (its drop
is by actor, not by key; it is in the differential traces); liveness
beyond the model checker's instances.

### 15.10 Sequences

The same algorithm for the sequence of section 6.1, in the same file. What
the causal condition buys a sequence is not a bound but closure:
`seq_apply_insert` refuses a node whose parent or right origin has not
arrived and `seq_apply_delete` a delete whose node has not arrived, and
both leave the retry to the caller. A replica that applies the interval
`[lo, hi)` of a neighbor only when it holds everything the neighbor held
at `lo` never meets either case: the neighbor held the parent, the right
origin or the node when it numbered the change, so each is in its state at
`lo` or in an earlier change of the interval. No retry queue is needed,
and a replica that has fallen behind the log is sent the state.

A sequence has its own log, its own counters and its own echo per
neighbor. The log type, the durability rules of 15.2, the acknowledgement,
the echo and garbage collection are those of the dot store: `sync_open`,
`sync_echo`, `sync_ack_encode`, `sync_ack` and `sync_collect` serve both. The state must be changed only
by `seq_insert` and `seq_delete`, each followed by its record call, and by
`seq_sync_receive`.

| Function | What it does |
| --- | --- |
| `seq_sync_record_insert(slots, log, node): Result[SyncLog, Error]` | numbers and logs a local insert; `node` is what `seq_insert` returned |
| `seq_sync_record_delete(slots, log, id): Result[SyncLog, Error]` | numbers and logs a local delete; `id` is what `seq_delete` returned |
| `seq_sync_send(dst, slots, log, to, acked, echo, nodes, vv): Result[SyncSent, Error]` | writes the message for the neighbor named `to`: nothing, the operations from `acked` on (up to that neighbor's echo), the echo message, or the full state |
| `seq_sync_receive(nodes, count, vv, index, slots, log, actor, seen, src, scratch, scratch_vv, words): Result[SyncReceipt, Error]` | applies a sequence deltas, state or echo message from one neighbor, or refuses it; the index is current afterwards |

**The log.** A change is one operation. An insert takes two slots,
`{ seq | live, key: value, dot: id }` then `{ seq, key: parent, dot: right
origin }`; a delete one, `{ seq, key: 0, dot: id }`. Which side a node is
on is not stored: by the rules of a well-formed node (`seq_node_ok`) it is
a left child exactly when its right origin is its parent and that parent
is not the root. A full log drops its oldest operations and an operation
larger than the whole log empties it, as in 15.5.

**Messages.** A dot is two integers, its actor and its sequence number;
the root is `00 00`.

**Deltas** (`0D`): `[version type lo hi]`, then `hi - lo` operations in
order. An operation starts with a head:

| Head | Operation | Fields after the head |
| --- | --- | --- |
| `00` | delete | id |
| `01` | insert, a left child | id, parent, value |
| `02` | insert, a right child without a right origin | id, parent (the root allowed), value |
| `03` | insert, a right child with a right origin | id, parent (the root allowed), right origin, value |

One operation has one encoding. A decoder refuses `lo >= hi`, `hi` above
`2^63 - 1`, a head above 3, an actor above 65535, a sequence number above
`2^48 - 1`, a sequence number of 0 except in the root `00 00` where the
root is allowed, a node that is not well formed (its own parent or right
origin; a parent or right origin by its actor that is not earlier; under
head `03` a right origin equal to the parent), a missing operation and a
trailing byte (`Invalid`); then a dot whose actor is at or above the
receiver's replica count (`ActorOutOfRange`).

**State** (`0E`): `[version type hi]`, then the sequence encoding of the
sender's state (section 14, type `09`) to the end of the message. A
decoder refuses `hi` of 0 or above `2^63 - 1` and whatever `seq_decode`
refuses.

Replica 0 of two types "ab", inserts "c" between them, "d" after "c", and
deletes "a": five changes, and the document "cdb".

```
01 0D 00 05                 the interval [0, 5)
02 00 01 00 00 61           change 0: (0, 1), right child of the root, "a"
02 00 02 00 01 62           change 1: (0, 2), right child of (0, 1), "b"
01 00 03 00 02 63           change 2: (0, 3), left child of (0, 2), "c"
03 00 04 00 03 00 02 64     change 3: (0, 4), right child of (0, 3),
                            right origin (0, 2), "d"
00 00 01                    change 4: delete (0, 1)

01 0E 05                    the full state, numbered 5
01 09 02 04                 a sequence: n = 2, 4 nodes
04 04                       actor 0: vector word 4, 4 nodes
03 61  11 62  10 63  19 02 64
00 00                       actor 1: vector word 0, no node
```

**Receiving** follows 15.5: a message that starts after `seen` is refused
and changes nothing; one wholly below `seen` is a duplicate; otherwise the
operations from `seen` on are applied in order with `seq_apply_insert` and
`seq_apply_delete`, and each one that changed the state is logged for this
replica's other neighbors. The first operation to apply is the call's
error if it is refused, with nothing changed; a later one that is refused
ends the call successfully with `seen` at that operation, and it is sent
again. Between replicas that follow the protocol the only refusal is
`Full`, storage with no room for a new node.

A full state is decoded into the scratch and joined into the nodes in
place, from the back, and the index is rebuilt. Everything that can
refuse it is decided before the first store to the state:

- it disagrees with the state on a node both hold, in any field but the
  deleted bit (`Invalid`): the join would not be a union;
- the join does not fit the nodes, or `words` is shorter than
  `seq_scratch_words` of the join (`Full`);
- its nodes are not a tree (`Invalid`). The decoder accepts an encoding
  whose parent links form a cycle (section 14); `seq_index` refuses it,
  and is run on the decoded nodes first, with the state's own index as its
  output, which the rebuild then overwrites.

A state that adds something cuts the log (15.5). So a full state costs two
index builds and one pass over both node arrays; an operation costs what
`seq_apply_insert` or `seq_apply_delete` costs, plus the copy into the
log.

A call that returns an error has not changed the nodes, the vector, the
index or the log. As for a dot store, the state is the caller's to keep
valid, and a replica that does not follow the protocol can make two
replicas disagree for good: an insert under an id that the id's actor
later uses for another node is accepted where it arrives first and
refused elsewhere.

Left out, beyond 15.8: run-length coding of typed runs in a deltas
message (an insert is about six bytes); tombstone reclamation (15.11).

**Echo** (`11`): `[version type to lo hi]`, as for the dot store (15.4,
15.12), with its own type, so that an echo of one log is refused by the
other. Sending and receiving follow 15.5 and 15.12 with `seq_sync_send`
and `seq_sync_receive`.

**Verification.** Tests, and facts about the log and about what the echo
adds; the protocol for sequences is not proved and not model-checked.
`compiler/e2e_stdlib_crdt_seq_sync_test.go` (`TestE2EStdlibCrdtSeqSync`,
compiled and interpreted) compares the package with a Go model written
from this section — the Fugue model of `TestE2EStdlibCrdtSeq` with a
vector, joined by definition; the log as a list of operations — over
seven generated traces of 2 to 4 replicas (logs of 1 to 512 slots):
inserts and deletes, sends from the acknowledged counter, from other
counters and into short buffers, deliveries late, twice, out of order and
to another replica than the addressee, acknowledgements, garbage
collection, crashes with and without `seen`, and in two traces forged
messages: mutations of real ones, and well-formed messages no correct
sender writes (an absent parent, an absent right origin, a held node with
another value, a delete of an absent node after an insert that applies, a
state whose nodes are each other's parent, a state that disagrees with
the receiver's). After every operation the result code, the message
bytes and the replica's whole protocol state (nodes, vector, the document
read through the index, log, counters, echoes) must equal the model's, and
the kept index must equal one rebuilt from the nodes. Every trace runs
with the echoes of 15.12. In the five traces without forged messages the
model requires that no delivery of a message is answered with an error —
an echo message delivered to another replica than its addressee excepted,
which must be `Invalid` — and that the replicas hold the same nodes and
read the same document at quiescence. `TestE2EStdlibCrdtSeqSyncRelay` is
the count of 15.12 for sequences.
`examples/crdt/seq_sync_test.oak`: `TestCrdtSeqSyncVectors` (the bytes
above, a prefix into a short buffer, a duplicate, a refused gap, the state
after a restart and the log cut it causes), `TestCrdtSeqSyncErrors` (every
refusal, with the state it must leave) and `TestCrdtSeqSyncConverges`
(three replicas typing and deleting, each exchanging with both others
with echoes, half of the exchanges lost and every message delivered
twice, equal after closing exchanges, with echo messages sent).

Proved over the extraction
(`spec/lean/Oak/Stdlib/CrdtSeqSyncRefinement.lean`), about the slot layout
only: `side_of_ok` (for a well-formed node that is not deleted the flags
are a function of the parent and the right origin, which is why the log
does not store the side), `seq_sync_op_insert` (**the two slots written
for an insert read back as exactly the node that was logged**, for any
node `seq_sync_record_insert` accepts) and `seq_sync_op_delete` (the one
slot of a delete reads back as its id). They use `bv_decide` for three
facts about one 64-bit word.

Not proved: any statement about `seq_sync_send_changes` and
`seq_sync_receive_changes`, the functions inside `seq_sync_send` and
`seq_sync_receive` that write and apply the deltas and state messages
(they are extracted, and the existing theorems about `seq_apply_insert`,
`seq_apply_delete`, `seq_index` and the log functions they call still
hold, but no theorem composes them; what the public functions add around
them is proved, 15.12); the round trip of an operation's
encoding; that the in-place join equals `seq_merge`; the frame of a
refused call; the closure argument above for every execution; and
`TestLeanCrdtSyncFaithful` does not run these functions, so nothing but
the shared compiler ties their extraction to the compiled code.
`CausalSync.tla` models the dot-store layer only.

### 15.11 Causal stability, and what can be reclaimed

**What is kept for something that is gone.** Of the types that travel
under this layer, two keep state for what was removed:

| Type | Kept | Reclaimed |
| --- | --- | --- |
| Add-wins set, MV-register, flags, OR-Map | nothing: a removal frees its entries | — |
| Remove-wins set | the remove entry of a removed element, and the add entries that remove did not observe | `rwset_forget_delta`, once every entry of the element is causally stable |
| Sequence | every deleted node | not provided; see the end of this section |

The 2P-Set and the LWW-Element-Set (section 5) are not dot stores and do
not travel under this layer; nothing here applies to them.

**Causal stability.** An event is causally stable at a replica when every
event that replica has yet to receive is causally after it (Baquero,
Almeida, Shoker, "Making Operation-Based CRDTs Operation-Based", DAIS
2014). A remove entry is needed only so that an add concurrent with the
remove loses; once the remove is stable no such add can arrive.

The counters of this layer do not show stability. `acked[j]` says that
neighbor `j` holds what this replica held at one of its changes; it does
not say what else `j` had created by then, and an add `j` made before it
saw the remove may still be on its way. Stability needs each member's
vector. So each member reports its vector, and a replica keeps the latest
vector it has of every member in a matrix of `n * n` words, row `k` for
actor `k`. The membership is the `n` actors of the vector: fixed, one
replica per actor. A dot `(a, s)` is stable at the replica with vector
`vv` when, for every member `k`,

```
matrix[k][a] >= s          k has seen the event
matrix[k][k] <= vv[k]      this replica holds every event k created before its report
```

The second line is the half that is easy to leave out. Without it a
replica would forget a remove that every member has seen while an add
that one of them made first is still in flight, and that add would win.

| Function | What it does |
| --- | --- |
| `stable_encode(dst, actor, vv): Result[u32, Error]` | writes the report of `actor`, whose vector is `vv`; `ActorOutOfRange`, or `Full` with nothing written |
| `stable_receive(matrix, vv, src): Result[u32, Error]` | reads a report and raises its actor's row to it, word by word; returns the actor; `vv` is the receiver's vector and gives `n`; `ShapeMismatch` when the matrix is not `n * n` words, `Invalid` when `src` is not exactly one report for `n` members from one of them; nothing written on error |
| `stable_dot(matrix, vv, dot): Bool` | the rule above; false for a matrix of the wrong size, a dot that is none, or an actor outside the vector |
| `rwset_forget_delta(entries, count, vv, matrix, elem, dead): Result[Delta, Error]` | removes every entry of `elem` when the element holds a remove entry and each of its entries, add or remove, is stable; otherwise changes nothing and returns an empty delta; `ShapeMismatch`, `Invalid` for an element of 2^63 or more, `Full` when `dead` is short; nothing written on error |

```
report   01 0F actor n word[0] .. word[n-1]
```

The report of actor 1 of three, whose vector is `[3, 300, 0]`, is
`01 0F 01 03 03 AC 02 00`. Reports may be lost, duplicated, delayed,
reordered and relayed by anyone: a member's vectors only grow, so the
word-by-word maximum of the reports received is the latest one. A replica
reports to itself the same way.

**Forgetting is a change.** `rwset_forget_delta` is a mutator like the
others: its delta names the entries it removed, goes to `sync_record`, and
reaches the other replicas as a numbered change. One replica can therefore
forget alone, whenever it sees stability, and the others follow; two
replicas that forget the same entries produce deltas that are duplicates
of each other. The vectors do not move: forgetting is not an event of the
set.

**Why reads do not change.** Let `E` be the entries of an absent element
at a replica, all stable there.

1. An event the replica lacks was created by some member `k` under a
   sequence number above the replica's vector word for `k` (the context
   is a vector, 15.1), so above row `k`'s own word, so after `k`'s report,
   when `k` had seen every dot of `E`.
2. So every event on the element that the replica lacks is causally after
   all of `E`. In the history without forgetting, the earliest of them
   were created by replicas that still held `E` and replace all of it;
   the later ones arrive after those (15.1). Until one arrives the
   element is absent with `E` or without it; from then on `E` is gone
   either way.
3. A replica that still holds `E` receives the forgetting before any
   later change of the replica that forgot, by the causal condition.
   Forgetting without logging the delta would break exactly this: a later
   add from the forgetting replica names only the entries its author
   held, and a replica that still held the remove entry would keep the
   element absent.

A present element is never forgotten: it holds no remove entry.

**Rules for the caller.** The matrix is volatile; lost, it restarts at
zero and nothing is stable until the members report again. A report must
not be ahead of the stored state it reflects (15.2). A member that never
reports, or an actor index no replica uses, blocks all forgetting. A
report is trusted as its member's word: one that claims more than the
member has seen makes an entry look stable that is not, as a forged
message can already make replicas disagree (15.6). Adding or removing
members is out of scope: the matrix has no notion of a member that left.
The state must be under this layer (a vector context, no cloud).

**Cost.** The matrix is `8 * n * n` bytes; a report at most `4 + 10 n`
bytes; `stable_dot` reads `2 n` words; forgetting an element costs that
per entry it holds, two binary-search probes, and the move that closes
the gap. Not measured.

**Why a sequence keeps its tombstones.** Three facts; both cases of the
first are pinned by `TestCrdtSeqTombstoneIsStillNamed` in
`examples/crdt/reclaim_test.oak`.

1. The insert rule (section 6) names deleted nodes for as long as they
   exist. An insert after a visible node that has a right child becomes a
   left child of the first node of that subtree, deleted or not; an insert
   after a visible node without one records the next node of the
   traversal, deleted or not, as its right origin. Both happen however
   long ago every replica saw the delete. A replica that had dropped the
   node would refuse the insert (`Invalid`: an absent parent or right
   origin), and replicas that had not would accept it.
2. Deletes have no dots, so no vector says when a replica saw one. The
   reports above can show that every member has seen an insert; they
   cannot show that every member has seen a delete.
3. A deleted node that has a live descendant cannot be dropped without
   giving that descendant another parent. Text typed left to right is a
   chain of right children, so a delete in the middle of it keeps the
   rest of the text below it.

What would be sound without changing the tree, worked out on paper for
this section and neither implemented nor checked by a machine: a subtree
may be dropped when all its nodes are deleted, no node outside it names
one inside as its right origin, and the node just before it in the
traversal is deleted too, all of this in a state that every member holds
and since which this replica has received everything the members created
before they held it. No later insert can then name a node of the subtree.
That needs a second counter in the acknowledgement (the acknowledging
replica's own, which is a change of the message format of 15.4) and a
record of when each candidate became eligible, and it reclaims only
deleted runs at the end of a branch, less their first node. It was not
built: the cost is a protocol change and the gain excludes the common
case.

Reclaiming the common case needs re-parenting, and re-parenting moves the
place a concurrent insert lands in, so every member must switch at the
same cut. That is a membership-wide agreement: an epoch that every member
confirms (consensus, or a stable cut acknowledged by all), messages that
carry the epoch, and operations of an older epoch refused or rebased. It
is the larger change that tombstone reclamation for sequences waits for.

**Verification.** Tests; nothing here is proved or model-checked.
`TestE2EStdlibCrdtSync` (15.9) runs three more traces of remove-wins sets
(3 and 4 replicas; one calm, one with a log of 16 slots), with reports
written, read late, twice and out of order, catch-up points after which
entries are stable while the replicas go on changing, and two ambushes:
a remove that one member has not been shown to have seen, and a remove
that every member has seen but that one member answered first with an add
still in flight. As for the other traces, the result code, the message
bytes and the whole protocol state, with the matrix, must equal the
model's after every operation, compiled and interpreted. In addition,
after every operation and at every replica, what the set reads for each
element must equal what the history of adds and removes says (an element
is present when an add that no later event observed survives and no such
remove does), computed from the events the replica's vector covers and
knowing nothing of entries, messages or forgetting. Each trace must
forget while the replicas are still changing, be refused for a missing
row, and be refused for the second line of the rule alone; at the end,
with every replica level and one round of reports, every remove entry
must go, everywhere.

`TestE2EStdlibCrdtSyncForgetGuards` runs the model with one guard removed
at a time (the second line of the rule; one row allowed not to cover the
dot; forgetting without logging the delta) and requires the same checks
to fail: the first two as a wrong read, the third as replicas that differ
at quiescence. `examples/crdt/reclaim_test.oak` has the report bytes and
every refusal of `stable_receive` (`TestCrdtStableReport`) and a
three-replica run of both blocked cases and of forgetting
(`TestCrdtForgetWaitsForStability`).

Not proved: the argument above; any statement about the four functions
(they are extracted, with no theorem about them); that
`rwset_forget_delta` leaves the store valid (it removes one contiguous
range with `dots_clear`, whose specification is proved for its other
callers). `TestLeanCrdtSyncFaithful` does not run these functions.

### 15.12 Echoes: what a neighbor sent is not sent back

A replica that receives a change from neighbor `j` and is changed by it
numbers it and logs it for its other neighbors (15.5, rule 6). Before
this section it also sent it back to `j`, where it changed nothing: on a
line A - B - C every change of A that B relays to C returned to A, and
every change of C to C. This is the back-propagation of Enes, Almeida,
Baquero, Leitão, "Efficient Synchronization of State-based CRDTs" (ICDE
2019, <https://arxiv.org/abs/1803.02750>), section IV, whose remedy
(Algorithm 1, lines 5, 11 and 20) tags every entry of the buffer with its
origin and leaves the entries tagged `j` out of what goes to `j`.

**The rule here.** The tag is one interval per neighbor, not one word per
log slot. `echo[j] = [lo, hi)` is the latest run of this replica's own
change numbers that are what `j` sent it. It is kept by `sync_echo` after
each receive from `j`: the numbers one receive assigned are one run,
`[log.next, receipt.log.next)`; it extends a non-empty echo that ends
where it starts, and replaces any other. A send to `j` (15.5) then stops
at the echo, replaces the echo by an **echo message** of three integers,
`[to lo hi]`, and continues after it. The receiver of an echo message
that has applied the sender's changes below `lo` sets `seen` to `hi`
without having been sent a byte of them, and acknowledges; so the
sender's counter, and with it garbage collection, advance as if the
changes had been sent.

**Why it is safe.** A change this replica numbered while it received a
message from `j` is the join into its state of something `j` sent: a
delta of `j`'s log, or `j`'s full state. `j` held it when it sent it —
both are stored before a message that reflects them is sent (15.2) — and
a state only grows, so its join into `j`'s state is `j`'s state. Hence,
writing `X(n)` for this replica's state when its counter was `n`: if
every change in `[lo, hi)` is what `j` sent, `X(hi)` is `X(lo)` joined
with things `j` holds, and a `j` that holds `X(lo)` holds `X(hi)`. That
is what `seen = hi` asserts (`SeenSound`, section 10), and it is the
causal delta-merging condition for the next interval. The receiver's
test `lo <= seen` is the same one that guards an interval. A full state
received from `j` that changed this replica is one numbered change
without a record (15.5, rule 5), and is echoed like the others.

**What it covers, and what it does not.**

- One run per neighbor. A change that `j` sent and that is not in `j`'s
  latest run is sent back to `j` as before: correct, and wasted. That
  happens when this replica numbers a change of its own, or one from
  another neighbor, between two receives from `j`, and `j` has not
  acknowledged the earlier run when the later one arrives. A tag per slot
  would cover it; it would cost a word in every slot of every log (24 to
  32 bytes), a marker per record on the wire, and the slot layout and
  deltas format the proofs of 15.9 are about. The echo costs 16 bytes per
  neighbor and one message of about five bytes per run, and leaves both
  as they were.
- A full state too: where the log no longer reaches back to `acked` but
  `acked` is inside the echo, the echo message goes out instead of the
  full state.
- One message per call, as before. A neighbor that is behind an echo
  takes up to three: the changes before it, the echo, the changes after
  it. A caller that wants them in one period calls `sync_send` again with
  `acked` set to the `hi` of what it just sent (sending ahead, 15.5).
- Not a neighbor that holds a change from elsewhere. In a full mesh a
  delta still reaches a replica once from each neighbor that got it
  first; only the neighbor it came from is spared.

**What it asks of the caller.** An echo message is true of its addressee
only, where a deltas or state message is good for any replica that holds
what precedes it. So it names the addressee and `sync_receive` refuses it
at any other replica; the replicas need names they agree on (their actor
indexes). The sender's echo must be right, as its numbering must: it is,
when `sync_echo` is called with the log before and after each successful
receive from that neighbor, nothing else writes it, and it is emptied
with the log after a restart. And, as before, a receiver must know who
sent a message: an echo attributed to another sender advances the wrong
`seen`, as an interval would.

**Verification.** Model checking: `CausalSync.tla` with `Echo = TRUE`
(section 10) is the rule action for action — `Echoed` (`sync_echo`), the
three cases of `Message`, `RecvEcho` — and adds `EchoSound`: what a
replica held at the end of a neighbor's echo is what it held at its start
joined with things that neighbor holds. It holds with the statements of
15.9 on every instance checked, liveness included; with `Echo = FALSE`
the module has the state graph it had before. Two seeded bugs are found:
an echo extended over changes numbered in between violates `EchoSound`,
and an echo message taken although it starts after `seen` violates
`SeenSound`.

Tests. Every trace of `TestE2EStdlibCrdtSync` and
`TestE2EStdlibCrdtSeqSync` (15.9, 15.10) runs with echoes, byte for byte
against the models, including echo messages refused, received twice, sent
where the log no longer reached back, and delivered to a replica they do
not name; the replicas of the unforged traces are equal at quiescence.
`TestE2EStdlibCrdtSyncEchoGuards` runs two histories on the line
0 - 1 - 2 through the model with one guard removed — an echo message
taken by another replica; an echo extended over a change numbered in
between — and requires a replica to end without a change; the model as
specified ends equal, and the package runs both histories against it.
`SimCrdtSyncCausal` (15.9) keeps echoes under loss, duplication,
reordering, partitions and crashes; `testrunner/crdt_sync_planted_test.go`
plants the second fault in it (`PLANT` 2) and requires the simulation to
find it: found at case 9 of 400, as replicas that never agree.
`TestCrdtSyncEcho` (`examples/crdt/sync_test.oak`) has the bytes and
every case of the rule.

`TestE2EStdlibCrdtSyncRelay` and `TestE2EStdlibCrdtSeqSyncRelay` count
what the package writes, with and without echoes, for the same changes at
the two ends of a line whose replicas exchange with their neighbors until
all have acknowledged everything (acknowledgements not counted; both
runs are executed by the package and must match the model byte for
byte):

| Line | Changes | With echoes | Without |
| --- | --- | --- | --- |
| 3 dot stores | 144 | 2,114 bytes, 263 records, 96 messages (48 echo) | 3,625 bytes, 511 records, 84 messages |
| 5 dot stores | 144 | 4,198 bytes, 519 records, 192 messages (96 echo) | 7,309 bytes, 1,023 records, 180 messages |
| 3 sequences | 96 | 1,410 bytes, 190 operations, 64 messages (32 echo) | 2,456 bytes, 376 operations, 56 messages |
| 5 sequences | 96 | 2,814 bytes, 378 operations, 128 messages (64 echo) | 4,944 bytes, 752 operations, 120 messages |

These are counts, not timings. With echoes a record that changes its
receiver crosses each link once; without, it also returns across each
link it crossed. The price is the echo messages and their
acknowledgements.

Proved over the extraction
(`spec/lean/Oak/Stdlib/CrdtSyncEchoRefinement.lean`; `propext`,
`Classical.choice` and `Quot.sound` only): the three cases of `sync_echo`
(`sync_echo_same`, `sync_echo_extends`, `sync_echo_replaces`);
`sync_send_in_echo` (**with the counter inside the echo, `sync_send` is
the echo message for `[acked, echo.hi)`** and reads neither the log nor
the state), `sync_send_below_echo` (below the echo and inside the log, it
is `sync_send_changes` on the log cut at the echo's start) and
`sync_send_plain` (**in every other case `sync_send` is
`sync_send_changes`**; `sync_send_no_echo` for an empty echo,
`sync_send_past_echo` for a neighbor that has acknowledged it);
`sync_receive_not_echo` and `sync_receive_changes_type` (**on a deltas or
state message `sync_receive` is `sync_receive_changes`**), so every
theorem of 15.9 is a theorem about the public functions wherever no echo
is in play; `sync_receive_echo` (**an echo message changes neither the
state nor the log**: every array is returned as given, and a receipt has
the count and the log as given, `seen` not lowered, and `seen` as given
when refused); `sync_echo_get_addressee` (an accepted echo message names
the replica that accepted it); and the send and not-an-echo statements
for `seq_sync_send` and `seq_sync_receive`.

Not proved: that the bytes of an echo message read back as the interval
written (the tests have the bytes); the argument under "Why it is safe"
for every execution (model-checked on bounded instances with the dot
store's protocol, tested for both; sequences are not model-checked,
15.10); and `sync_send_below_echo` is not composed with the log invariant
of 15.9 (that the cut log has it is not shown, so the theorems about
`sync_send_changes` are not carried to that case).
