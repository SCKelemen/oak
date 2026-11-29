# CRDT data-structure survey for four additions

Scope: bounded/escrow counter, remove-wins set, OR-Map with embedded CRDT values, sequence CRDT over a bounded slab. Constraints: no allocation, caller-owned bounded storage with u32 links, canonical bytes where possible, Lean 4 proofs without mathlib, cache-friendly layout.

All sources were opened on 2026-11-29. Method: PDFs were downloaded and text-extracted locally, then read by section; repository files were read raw. "Verified" means I read the statement in the source text. "Derived" means my own consequence of verified definitions, not a statement in the source. Section 5 (access log) says what was full text, abstract only, or failed.

Known limits of the verification:
- PDF text extraction garbled some tables and figures. Fugue Table 1 (per-algorithm interleaving matrix) could not be read cell by cell; I rely on the prose and Appendix A instead.
- Roh et al. (RGA), the YATA paper body, and the loro.dev documentation site could not be opened (see section 5).

---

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

---

## Decisions

### Decision 1 — Bounded (escrow) counter

**Recommended design: the Bounded Counter of Balegas et al., Fig. 2, dense.** Verified at source.

State for n replicas, maintaining `value ≥ K`:
- `R`: n×n matrix of non-negative integers. `R[i][i]` = increments executed at replica i. `R[i][j]`, i≠j = rights transferred from i to j.
- `U`: vector of n non-negative integers. `U[i]` = successful decrements executed at i.
- `min = K` (constant). Initial state: all zeros.

Formulas (exact, from Fig. 2):
- `value() = K + Σ_i R[i][i] − Σ_i U[i]`
- `localRights() at id = R[id][id] + Σ_{i≠id} R[i][id] − Σ_{i≠id} R[id][i] − U[id]`
- `increment(n)`: `R[id][id] += n`
- `decrement(n)`: precondition `localRights() ≥ n`; `U[id] += n`
- `transfer(n, to)`: precondition `localRights() ≥ n`; `R[id][to] += n`
- `merge(S)`: `R[i][j] = max(R[i][j], S.R[i][j])`, `U[i] = max(U[i], S.U[i])` for all i, j

Invariant argument (paper, "Correctness"): row i of R and entry i of U are written only at replica i, so replica i always holds their latest values; everything that consumes i's rights is in that row and in U[i]; what it may be missing is incoming transfers (column i), which only add. Hence the locally computed rights never exceed the true rights, and a locally permitted decrement cannot break the bound. The authors report a TLA specification, checked. Derived restatement for the Lean proof: `Σ_i rights_i = value − K` on any merged state, and `localRights` is monotone in every entry not owned by the caller.

Layout and canonical form: one contiguous array of `n*n + n` fixed-width unsigned integers, row-major, fixed endianness; K stored once. Every state has exactly one byte image. Delta mutators return the touched row entry (or `U[id]`).

Variants in the paper: "≤ K" by symmetry (rights permit increments); two-sided bounds by pairing two counters. Space can drop from O(n²) to 4n per replica by storing only row i, column i, the diagonal, and U; that form is not a join-closed state.

Reference alternative (row 8): `bcounter` = PN-Counter plus a grow-only map `(from, to) → amount`. This is the same state with the diagonal and U factored into the existing PN-Counter and a sparse off-diagonal. Use it only if n is large and transfers are rare; the sparse map needs sorted entries and a capacity.

Conflicts with constraints:
- Safety depends on single-writer rows. A replica that reuses an id after losing state can overspend. This is a deployment precondition, not something the type can enforce.
- `decrement` and `transfer` are partial: return failure, never block. How rights are requested and redistributed is a protocol outside the library.
- Fixed-width overflow must be a checked failure.

### Decision 2 — Remove-wins set

**Recommended design: the delta-CRDT paper's RWSet (Fig. 16), flattened onto the existing dot store.** Verified at source.

State: `RWSet⟨E⟩ = Causal⟨DotMap⟨E, DotMap⟨B, DotSet⟩⟩⟩`, with B = {True, False}.
- `add_i(e, (m, c)) = ({e ↦ {True ↦ d}}, d ∪ dots(m(e)))` where `d = {next_i(c)}`
- `remove_i(e, (m, c)) = ({e ↦ {False ↦ d}}, d ∪ dots(m(e)))` where `d = {next_i(c)}`
- `clear_i((m, c)) = ({}, dots(m))`
- `elements((m, c)) = {e ∈ dom m | False ∉ dom m(e)}`

Join: the DotMap join (Decision 3) applied twice, bottoming out in the DotSet join `(s, c) ⊔ (s′, c′) = ((s ∩ s′) ∪ (s \ c′) ∪ (s′ \ c), c ∪ c′)`. Empty inner sets and empty inner maps are dropped.

Can it share the add-wins store? Yes. The reference implementation (row 8) stores it as one flat dot kernel `dot → (element, bool)` and reads by AND-folding the bool per element. In our layout this is the existing sorted entry `(key, dot)` with one polarity bit, sorted by `(key, polarity, dot)`. The join is the same per-entry rule as for the add-wins set: keep an entry if both sides have it, or if the other side's context does not cover its dot. No new join code and no new lattice proof beyond the read function.

Metadata cost (derived from Fig. 16): both add and remove write a fresh dot after covering the element's observed dots, so an element that was ever added or removed keeps at least one entry until `clear`. Concurrent operations on the same element leave one entry per concurrent writer. Storage is therefore proportional to elements ever touched, not to live elements. In the add-wins set a remove leaves nothing. A remove also consumes a dot, so the causal context advances on removes.

Type-specific property: if an add and a remove of e are concurrent, e is absent after the join. A remove that causally follows an add removes it; an add that causally follows all removes restores it.

What is canonical: sorted entries plus the canonical causal context (version vector, then sorted dot cloud with contiguous dots folded into the vector).

Not chosen: the pure op-based RWSet (row 11) keeps remove operations in a partially ordered log until causal stability and needs a stability oracle. Bieniusa et al. (row 10) is add-wins only and gives no remove-wins state.

### Decision 3 — OR-Map embedding a CRDT value

**Recommended design: `ORMap⟨K, Causal⟨V⟩⟩ = Causal⟨DotMap⟨K, V⟩⟩` with one shared causal context (Fig. 17).** Verified at source.

DotMap join (Fig. 12):
`(m, c) ⊔ (m′, c′) = ({k ↦ v(k) | k ∈ dom m ∪ dom m′ ∧ v(k) ≠ ⊥}, c ∪ c′)` where `v(k) = fst((m(k), c) ⊔ (m′(k), c′))`.
An unmapped key is ⊥ of V. `dots(m) = ⋃ dots(v)` over values.

Operations:
- `apply_i(o, k, (m, c)) = ({k ↦ v}, c′)` where `(v, c′) = o((m(k), c))` — run the embedded delta mutator against the shared context.
- `remove_i(k, (m, c)) = ({}, dots(m(k)))`
- `clear_i((m, c)) = ({}, dots(m))`

The paper's reason for the shared context: with per-key contexts, re-creating a removed key restarts its context at bottom, and stale replicas can then look newer. The context is never reset.

Concurrent remove/update rule: a remove covers only the dots it observed. A concurrent update creates a dot the remover's context does not contain, so it survives the join. The key is present afterward, holding only what the concurrent update contributed. Riak states the same rule: a field holding a five-element set, removed at A while B adds one element, merges to a field containing only B's element.

Which values can be embedded: only dot-store types (DotSet, DotFun, DotMap), because removal works by covering dots. Flags, MV-register, add-wins set, remove-wins set, and nested maps qualify. The library's G/PN counters and LWW register have no dots and must not be embedded as is.

Embedded counter: the reference `ccounter` (row 8) is a DotFun `dot → accumulated value`, one live dot per replica, replaced on each increment. This has the anomaly Riak documents: if B removes the key while A increments, A's new dot carries A's whole accumulated value, so the old count is not reset. Full reset would need one retained dot per increment. Recommendation: ship the map without an embedded counter, or ship `ccounter` with this behavior stated in the documentation. Row 4 is the known fix and is op-based.

Layout: flatten into the existing sorted store with entries `(map key, inner key or tag, dot, payload)`. One sorted array, one context. Nesting depth is fixed at compile time by the key tuple. Canonical form is the sorted array plus canonical context.

Conflicts with constraints: DotFun payloads need fixed-size values. Riak notes that its own representation keeps one embedded value per concurrent dot and a per-field tombstone, and calls the resulting size a serious issue; the flattened shared-context form avoids both.

### Decision 4 — Sequence CRDT over a bounded slab

**Recommended design: Fugue (Algorithm 1) as a state-based set of fixed-size nodes; FugueMax ordering as a follow-up with the format prepared for it.**

State (paper): a tree of nodes `(id, value, parent, side)`, `id = (replica, counter)`, `side ∈ {L, R}`, root `(null, ⊥, null, null)`. A parent may have several left and several right children.

Insert rule for `insert(i, x)` (verified, lines 21–29):
1. `leftOrigin` = the node of the (i−1)-th visible value, or root if i = 0.
2. `rightOrigin` = the next node after `leftOrigin` in the traversal that includes tombstones.
3. If `leftOrigin` has no right child, the new node is a **right child of `leftOrigin`**. Otherwise it is a **left child of `rightOrigin`**.

Traversal order: depth-first in-order — left children, the node itself (skipped if deleted), right children.

Sibling tie-break (Fugue): same-side siblings in lexicographic order of their IDs.

FugueMax differences (verified, §5.3): a right child also stores its right origin; right-side siblings are ordered by the **reverse order of their right origins** in the existing list order, ties by ID. Insert position among right siblings: the least index i with `node.rightOrigin ≻ rightSibs[i].rightOrigin`, or equal right origins and `node.id < rightSibs[i]`.

Delete: replace the value with ⊥. The node stays; it may be an ancestor of live nodes and may be used as a parent later.

Non-interleaving statements (verified, Definitions 2 and 4, Lemma 5). The algorithm satisfies the strong list specification of Attiya et al., and for all elements A, B in all list states:
1. **Forward:** if A is the left origin of B, and B appears earlier in the list than any other element that has A as left origin, then A and B are consecutive.
2. **Backward, with exceptions:** if B is the right origin of A, and A appears later in the list than any other element that has B as right origin, then A and B are consecutive, unless Lemma 5 applies: A and B have different left origins, and some C in the list has `A.leftOrigin ≺ C ≺ B` and is not a descendant of `A.leftOrigin` in the left-origin tree (then `A ≺ C ≺ B`).
3. If A and B have the same left origin and the same right origin, the lower ID comes first.

FugueMax satisfies 1–3 (Theorem 9) and is the only order that does (Theorem 10). The paper states that Fugue is forward non-interleaving and differs from FugueMax only when elements share a left origin but have different right origins, where some interleaving is unavoidable for any algorithm.

Slab layout (recommendation):
- Node record, fixed size: `id.replica: u32`, `id.counter: u32`, `parent: u32` slab index, `side` and `deleted` bits, right-origin slab index (stored for right children so FugueMax can be enabled without a format change), value or content offset.
- Derived links, not part of canonical bytes: `first_left`, `first_right`, `next_sibling` as u32 indices, siblings kept sorted.
- State-based join (derived): union of node sets by id, OR of `deleted`. The list order is a function of the node set, so the join is commutative, associative, and idempotent as long as every state is parent-closed. Deltas must be applied in an order that keeps parents present; the existing causal context can gate this.
- Canonical form: nodes sorted by id, with parent and right origin written as ids, not slab indices.

Conflicts with the state of the art:
- **Eg-walker vs bounded storage.** Eg-walker keeps only text in steady state but must retain the event graph and rebuild a transient CRDT with two B-trees for concurrent merges, replaying from the last critical version and, in the worst case, the whole graph. That is unbounded working memory. Not adopted.
- **Run-length merging vs canonical bytes.** Yjs and Diamond Types store runs and split them when interrupted, so the in-memory shape depends on edit history. Recommendation: one node per element in memory; apply run-length compression only in the encoding, where it is a pure function of the id-sorted table.
- **Tombstone reclamation needs causal stability.** A deleted node cannot be dropped while a concurrent insert may still name it as parent. Without a stability oracle over a known membership, tombstones are permanent. A full slab is a reported error.
- **Index lookup.** Mapping a visible index to a node is O(n) by traversal. An order-statistic tree (Eg-walker §3.4; Diamond Types' count-indexed B-tree; the weighted tree of row 19) or a small position cache (Yjs, 80 markers) makes it logarithmic or amortized. Any such index should be a caller-owned derived structure outside the canonical state.
- **Mechanized proof.** I found no proof-assistant treatment of Fugue's non-interleaving. The paper proofs are on paper. A search summary reported a Lean file on Fugue in the Sal repository with the forward statement unproved; both files returned 404 and are **not verified**.

Regression traces (from the sources; "must" refers to the adopted design):
1. Forward (Fugue A.1): replica A inserts `a` then `b`; replica B concurrently inserts `x` into the empty document. `axb` must not occur.
2. Backward, one replica (Fugue A.1.8, RGA): A inserts `b`, then prepends `a`; B concurrently inserts `x`. RGA yields `axb` when A < B. Must not occur.
3. Backward, multi-replica (Fugue A.1.9, Yjs 13.6.8): replica 3 inserts `b`; replica 1 receives it and inserts `a` before `b`; replica 2 concurrently inserts `x`. Yjs prints `axb`. Must not occur.
4. Fugue Fig. 6: three replicas concurrently insert A, B, C into an empty list, ordered A ≺ B ≺ C. Replica 1, holding only A and C, inserts X between them. Result must be `AXBC`.
5. Fugue Fig. 7: as in 4, and replica 2, holding only A and B, concurrently inserts Y between them. FugueMax must give `AXYBC`. Plain Fugue orders X and Y by ID and may give `AYXBC`; this is the test that separates the two.
6. PaPoC 2019 Fig. 2: document `Hello!`; user 1 inserts ` Alice` and user 2 concurrently inserts ` Charlie` between `Hello` and `!`. Logoot/LSEQ-style identifiers can give `Hello Al Ciharcliee!`. Must give one word after the other.
7. PaPoC 2019 Fig. 4: user 1 types ` reader` after `Hello`, moves back, and types ` dear` after `Hello`; user 2 concurrently inserts ` Alice` after `Hello`. RGA allows `Hello dear reader Alice!`, `Hello dear Alice reader!`, `Hello Alice dear reader!`. The middle outcome is the anomaly. Derived: Fugue cannot produce it, because ` dear` attaches as a left child under ` reader`.
8. Negative results to keep as documentation, not tests: four concurrent single inserts into an empty list show the PaPoC 2019 non-interleaving definition cannot be met by any algorithm (Fugue §3.2); Fugue Fig. 10 gives the execution on which that paper's RGA variant fails to converge.

---

## 3. Automerge: what it does today and what is generic

Verified at source unless marked.

**Encoding (binary format spec).**
- A file is a sequence of chunks: magic bytes, a checksum, a chunk type, a length, contents. The checksum is the first four bytes of the SHA-256 of type, length, and contents; a mismatch must abort.
- Chunk types: document, change, and compressed change (a change chunk under DEFLATE).
- A document chunk holds the actor ids in lexicographic order (readers should reject misordered tables), the heads (hashes) in sorted order, change metadata columns, and operation columns.
- Column specifications are uLEB bitfields with a DEFLATE bit, allowed only in document chunks; they must be unique and sorted.
- Column types: group (0), actor index (1), uLEB (2), delta (3), boolean (4), string (5), plus value metadata and value columns.
- RLE: pairs `(length, value)` with signed LEB length; positive = repeat, 0 = run of nulls, negative = literal run.
- Delta: differences from zero start, then RLE. Boolean: alternating run lengths starting with false.
- Operation ids are Lamport timestamps `(counter, actor)`, compared by counter, then actor bytes.
- Operations are sorted by object, then key or target element, then op id. The spec itself carries a warning asking whether this order is required, and notes that the JavaScript implementation sorts map keys incorrectly beyond the basic multilingual plane.
- A change's hash is the SHA-256 of its chunk; dependencies are hashes; heads are the changes with no successors.

**In memory.**
- Automerge 3.0 moved from an uncompressed runtime form to the compressed columnar form at runtime. The blog states over 10x lower memory, with one example of 700 MB falling to 1.3 MB, and the same file format as Automerge 2.
- On branch `main` (crate 0.12.0), `rust/automerge/src/op_tree.rs` no longer exists (404). The op set is `op_set2::OpSet` over `Columns`, backed by the `hexane` crate, which edits compressed columns in place and keeps per-slab sums in a B-tree. The "OpTree B-tree" in the leads describes earlier versions; I did not read that older code.

**Sync.**
- `sync.rs` cites Kleppmann and Howard and assumes a reliable in-order stream. A message carries `heads`, `need`, `have` (last shared heads plus a Bloom filter), and `changes`. Each peer keeps per-peer state including shared heads.
- Bloom parameters: 10 bits per entry, 7 probes, stated as a 1% false-positive rate; parameters travel in the wire format.
- In the paper, the filter covers changes added since the heads stored from the previous reconciliation. The receiver sends the changes that test negative, plus all their successors.

**Recommendations (not measured, not implemented).**
1. Adopt the column primitives: LEB128, RLE, delta+RLE, alternating-run booleans, and an interned, sorted replica table. They decode and encode as a stream over a caller buffer with no allocation.
2. Add what the spec does not give us for canonical bytes: a fixed column set and order per type, rows in the type's canonical sort order, and one normative run rule (always the maximal run; literal runs only where no repeat exists). I did not find a canonical-run requirement in the sections I read, so byte equality of two Automerge encoders is not something to assume.
3. Leave out DEFLATE. Its output is not unique and it needs working memory.
4. Keep a short integrity check (the 4-byte hash prefix idea) only if a hash function is already in the library; it is independent of the CRDT state.
5. Heads/frontier: Automerge heads are hashes in a change DAG. Our state-based types have no change graph. The equivalent summary is the causal context, which the library already has. Add a frontier only if an op-log type is introduced.
6. Bloom-assisted sync: defer. Version-vector difference already yields exact deltas for contiguous dots. For the non-contiguous remainder, range-based reconciliation over the sorted entry array (row 32) needs no extra structure and is exact, where a Bloom filter has false positives and needs a second round.

---

## 4. Published benchmark figures (published by others; nothing here was measured by us)

Trace: `automerge-perf` — the keystroke history of the LaTeX source of Kleppmann and Beresford's JSON CRDT paper. Location: github.com/automerge/automerge-perf (`edit-by-index/editing-trace.js`, 4.5 MB; `edit-history/paper.json.gz`). Size: 182,315 single-character insertions and 77,463 single-character deletions, 259,778 edits in total (flattened to a linear history); 102,049 cursor movements in the full history; 332,702 changes in `paper.json.gz`; final text 104,852 ASCII characters. License: CC BY 4.0 (repository README and LICENSE). The same trace is redistributed as `automerge-paper` in josephg/editing-traces, also CC BY 4.0.

| Project (version) | Workload | Figure | Where published |
|---|---|---|---|
| Automerge 0.14 | Insert ~260k ops | ~500,000 ms; ~1,100,000,000 bytes peak memory | Automerge 2.0 blog (Ryzen 9 7900X) |
| Automerge 1.0.1 | Insert ~260k ops | 13,052 ms; 184,721,408 bytes | Automerge 2.0 blog |
| Automerge 2.0.1 | Insert ~260k ops | 1,816 ms; 44,523,520 bytes | Automerge 2.0 blog |
| Automerge 2.0.2-unstable | Insert ~260k ops | 661 ms; 22,953,984 bytes | Automerge 2.0 blog |
| Yjs | Insert ~260k ops | 1,074 ms; 10,141,696 bytes | Automerge 2.0 blog |
| Automerge 2.0 | Size on disk | 129,062 bytes (plain text 107,121; Automerge 0.14: 146,406,415) | Automerge 2.0 blog |
| Automerge 1.0.1 / 2.0.1 / 2.0.2-unstable | Load ~260k ops | 590 / 593 / 438 ms | Automerge 2.0 blog |
| Automerge 3 vs 2 | "Pasting Moby Dick" (not the trace) | 1.3 MB vs 700 MB memory | Automerge 3.0 blog |
| Yjs 13.6.11 | B4 time / docSize / parseTime / memUsed | 5,714 ms / 159,929 bytes / 39 ms / 3.2 MB | crdt-benchmarks README (i5-8400, Node 20.5.0) |
| Ywasm 0.9.3 | B4 time / docSize / parseTime | 28,675 ms / 159,929 bytes / 16 ms | crdt-benchmarks README |
| Loro 0.10.1 | B4 time / docSize / parseTime | 3,089 ms / 258,228 bytes / 13 ms | crdt-benchmarks README |
| Automerge 2.1.10 | B4 time / docSize / parseTime | 14,326 ms / 129,116 bytes / 1,805 ms | crdt-benchmarks README |
| Yjs / Ywasm / Loro | B4×100 time | 608,908 / 2,829,633 / 309,689 ms (Automerge skipped) | crdt-benchmarks README |
| Yjs / Loro | B4×100 docSize | 15,989,244 / 25,805,795 bytes | crdt-benchmarks README |
| Yjs 13.3.0 / Automerge 0.14.1 / delta-crdts 0.10.3 | B4 time (older table) | 6,342 / 489,104 / 20,134,540 ms | crdt-benchmarks README |
| Automerge (2021, JS) | Trace replay | "a little under 5 minutes"; 880 MB RAM at end, 2.6 GB peak | Gentle, "5000x faster CRDTs" |
| Diamond Types (2021) | Trace replay, native Rust | 56 ms; 23 ms with text storage disabled | Gentle, "5000x faster CRDTs" |
| Diamond Types (2021) | Trace replay, WASM from JS | 193 ms | Gentle, "5000x faster CRDTs" |
| Fugue (optimized, Collabs 0.6.1) | Trace: save size / save / load | 168 kB / 20 ms / 13 ms | Fugue paper, Table 2 (Node 18.15.0, i7 1.90 GHz) |
| Fugue Simple / FugueMax Simple | Trace: save size | 1,021 kB / 1,237 kB | Fugue paper, Table 2 |
| Automerge-Wasm 0.5.0 / Yjs 13.6.8 / Y-Wasm 0.16.10 | Trace: save size; load time | 129 / 160 / 160 kB; 2,746 / 63 / 15 ms | Fugue paper, Table 2 |
| Fugue | Trace: memory per character | "about 23 bytes per character"; Fugue Simple 618, FugueMax Simple 685 bytes/char; 94,000 ops/sec | Fugue paper, §6.1 text |
| Fugue / Yjs | Trace ×100: save size; memory | 17,845 / 15,989 kB; 223 / 294 MB | Fugue paper, Table 4 |
| Eg-walker and others | Traces S1–C2–A2, each 608k–2,339k events | Eg-walker 7–10× faster than the paper's reference CRDT on sequential traces; per-trace bars in Figures 8–12 | Eg-walker paper, §4.3–4.5. S1 is the same paper trace repeated 3 times, so its numbers are not comparable with the rows above |
| Loro 1.0 | Import of "a document with millions of operations" (not this trace) | 16 ms → 1 ms; 0.37 ms with shallow snapshot | Loro 1.0 blog source |

Not verified: Table 3 of the Fugue paper (memory MB, bytes/op, ops/sec per implementation) lost its column alignment in extraction and is omitted. Eg-walker per-trace figures are chart labels and were not transcribed. Loro's own performance page could not be opened.

---

## 5. Access log (all accessed 2026-11-29)

| Source | URL | Result |
|---|---|---|
| Balegas et al., bounded counter | https://arxiv.org/pdf/1503.09052 ; https://arxiv.org/abs/1503.09052 | Full text |
| O'Neil, escrow | https://www.cs.umb.edu/~poneil/EscrowTM.pdf | Full text downloaded; abstract read. https://dl.acm.org/doi/10.1145/7239.7265 returned 403 |
| Almeida, Baquero, handoff counters | https://arxiv.org/pdf/1307.3207 | Full text downloaded; abstract read |
| Weidner, Almeida, observed-reset counter | https://repositorium.uminho.pt/bitstreams/c946f896-55f4-4a67-8505-6203ed0f2979/download | Full text downloaded; abstract and §1 read. The handle URL redirected to a localhost address and was not followed |
| Almeida, Shoker, Baquero, delta CRDTs | https://arxiv.org/pdf/1603.01529 ; https://arxiv.org/abs/1603.01529 | Full text |
| delta-enabled-crdts | https://raw.githubusercontent.com/CBaquero/delta-enabled-crdts/master/delta-crdts.cc ; .../README.md | Full file; commit not recorded |
| riak_dt map | https://raw.githubusercontent.com/basho/riak_dt/develop/src/riak_dt_map.erl | Full file; module doc read |
| Bieniusa et al., optimized OR-set | https://arxiv.org/pdf/1210.3368 | Full text |
| Baquero et al., pure op-based | https://arxiv.org/pdf/1710.04469 | Full text; §5, §8.2.2 read |
| Weidner, Kleppmann, Fugue | https://arxiv.org/pdf/2305.00583 (v3) ; https://arxiv.org/abs/2305.00583 ; https://martin.kleppmann.com/2025/11/01/fugue-minimizing-interleaving.html | Full text; Table 1 and Table 3 garbled |
| Kleppmann et al., interleaving anomalies | https://martin.kleppmann.com/papers/interleaving-papoc19.pdf | Full text |
| Gentle, Kleppmann, Eg-walker | https://arxiv.org/pdf/2409.14252 ; https://arxiv.org/abs/2409.14252 | Full text; chart values not transcribed |
| Yjs internals | https://raw.githubusercontent.com/yjs/yjs/main/INTERNALS.md | Full file |
| YATA paper | https://dl.eusset.eu/items/b52fa5b8-306d-4727-9769-4057262152a7/full | **Abstract and metadata only.** ResearchGate returned 403 |
| Roh et al., RGA | http://csl.skku.edu/papers/jpdc11.pdf (404) ; ScienceDirect (403) | **Failed.** Citation from search metadata only |
| Briot, Urso, Shapiro | https://inria.hal.science/hal-01343941/document | Full text downloaded; §2–3 skimmed |
| Logoot / LSEQ / Treedoc | https://inria.hal.science/inria-00432368/document ; https://hal.science/hal-00921633/document ; https://inria.hal.science/inria-00445975/document | Full text downloaded; title pages only read |
| ESBT | https://arxiv.org/pdf/2607.28101 | Full text downloaded; abstract and keyword search |
| Diamond Types | https://raw.githubusercontent.com/josephg/diamond-types/master/README.md ; .../INTERNALS.md | Full files |
| "5000x faster CRDTs" | https://josephg.com/blog/crdts-go-brrr/ | Full text |
| jumprope | https://raw.githubusercontent.com/josephg/jumprope-rs/master/README.md | Full file |
| reference-crdts | https://raw.githubusercontent.com/josephg/reference-crdts/main/README.md | Full file |
| Loro | https://raw.githubusercontent.com/loro-dev/loro/main/README.md ; https://raw.githubusercontent.com/loro-dev/loro-docs/main/pages/blog/v1.0.mdx | Full files. **loro.dev/docs pages (performance, event graph) returned 403; docs-repo paths tried returned 404** |
| Peritext | https://www.inkandswitch.com/peritext/ | Full text; core sections skimmed |
| Automerge binary format spec | https://automerge.org/automerge-binary-format-spec/ | Full text; magic byte values and value-column details not transcribed |
| Automerge 2.0 / 3.0 blogs | https://automerge.org/blog/automerge-2/ ; https://automerge.org/blog/automerge-3/ | Full text |
| Automerge source | https://raw.githubusercontent.com/automerge/automerge/main/rust/automerge/src/sync.rs ; .../sync/bloom.rs ; .../op_set2/op_set.rs ; .../Cargo.toml ; .../rust/hexane/README.md | Full files. `.../src/op_tree.rs` returned 404. Sync documentation pages on automerge.org returned 404 |
| Kleppmann, Howard, BEC | https://arxiv.org/pdf/2012.00472 | Full text; §5 read |
| Kleppmann, Beresford, JSON CRDT | https://arxiv.org/pdf/1608.03960 | Full text downloaded; abstract read |
| Kleppmann et al., move operation | https://martin.kleppmann.com/papers/move-op.pdf | Full text; abstract and §3 skimmed |
| Da, Kleppmann, JSON move | https://arxiv.org/pdf/2311.14007 | Full text; skimmed |
| Meyer, RBSR | https://arxiv.org/pdf/2212.13567 | Full text; §1–2 read |
| Auvolat, Taïani, MST | https://inria.hal.science/hal-02303490/document | Full text; §I–III skimmed |
| Prolly trees | https://docs.dolthub.com/architecture/storage-engine/prolly-tree | Full text |
| Eppstein et al., IBLT | https://www.ics.uci.edu/~eppstein/pubs/EppGooUye-SIGCOMM-11.pdf | Full text downloaded; abstract read |
| Gomes et al., OOPSLA 2017 | https://arxiv.org/pdf/1707.01747 | Full text downloaded; abstract read |
| Nair, Petri, Shapiro | https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7702238/ ; https://arxiv.org/pdf/1903.02759 (earlier PaPoC paper) | Abstract and references read |
| Liu et al. | https://www.cs.umd.edu/~mwh/papers/liu20typeclasses.html | **Abstract only** |
| Lean-Yjs | https://raw.githubusercontent.com/iasakura/lean-yjs/main/README.md ; https://discuss.yjs.dev/t/lean-yjs-formally-proving-the-yjs-conflict-resolution-algorithms/3875 | Full README and thread; proofs not checked |
| Sal | https://arxiv.org/pdf/2603.27202 | Full text; abstract and §1 read. **Repository files `whiteboard/fugue-maximal-noninterleaving.md` and `.../SidedRGA_Fugue.lean` returned 404** |
| Composing CRDTs | https://2026.splashcon.org/details/oopsla-2026/104/Composing-CRDTs-Convergent-by-Construction | **Abstract only** |
| automerge-perf | https://raw.githubusercontent.com/automerge/automerge-perf/master/README.md ; .../LICENSE ; .../columnar/README.md ; https://api.github.com/repos/automerge/automerge-perf/contents/edit-by-index | Full README and license; directory listing; trace file itself not downloaded |
| editing-traces | https://raw.githubusercontent.com/josephg/editing-traces/master/README.md ; .../sequential_traces/README.md | Full files |
| crdt-benchmarks | https://raw.githubusercontent.com/dmonad/crdt-benchmarks/main/README.md | Full file |
