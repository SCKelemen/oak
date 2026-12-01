import Oak.Stdlib.CrdtExtracted
import Oak.Stdlib.CrdtLattice
import Oak.Stdlib.CrdtRegisterLaws
import Oak.Stdlib.CrdtCounterLaws
import Oak.Stdlib.CrdtSetLaws
import Oak.Stdlib.CrdtDotsLaws
import Oak.Stdlib.CrdtRemoveWinsLaws
import Oak.Stdlib.CrdtMapLaws
import Oak.Stdlib.CrdtBoundedLaws
import Oak.Stdlib.CrdtSeqLaws

/-!
# Oak.Stdlib.CrdtLaws — strong eventual consistency for the `crdt` package

The top of the proof structure for `stdlib/crdt.oak`,
`stdlib/crdt_dots.oak` and `stdlib/crdt_seq.oak`. Each type's merge is shown to be a join-semilattice
in its own file; here each becomes a `Semilattice`, and
`Semilattice.converges` (`Oak/Stdlib/CrdtLattice.lean`) is then the strong
eventual consistency statement for it: replicas that have applied the same
set of updates, in any order and with any duplication, hold equal states.

Two levels, kept apart:

* **over the extraction** — the merges the compiled code computes:
  `vvLattice` (`vv_merge`: version vectors, G-Counter, PN-Counter),
  `lwwLattice` (`lww_merge`), `maxLattice` and `minLattice`; and the failure
  frames of the sorted merges (`gset_merge_failure_frame`,
  `lwwset_merge_failure_frame`, `dots_merge_failure_frame`,
  `seq_merge_failure_frame`): a merge that
  reports an error returns its destination unchanged, for every input and
  every fuel;
* **hand models** — `setLattice`, `twoPhaseLattice`, `lwwSetLattice` and
  `DotStore.lattice`, whose relation to the Oak loops is the differential
  tests named in those files, not a theorem. The remove-wins set
  (`CrdtRemoveWinsLaws.lean`) is the dot store over keys
  `(element, polarity)` and converges by `DotStore.lattice`. The
  observed-remove map (`CrdtMapLaws.lean`) is the dot store over keys
  `(map key, embedded value)` and converges the same way; the generic
  statement that a map into a lattice is a lattice is
  `Semilattice.map_lattice` there. The sequence (`CrdtSeqLaws.lean`) is a
  set of nodes with a set of deletions and converges by `Seq.lattice`;
  nothing is proved about the document order Fugue defines on it.
-/

namespace Oak.Stdlib.Crdt

/-! ## Semilattices of the extracted merges -/

/-- Version vectors of `n` words under the merge `vv_merge` computes. -/
def vvLattice (n : Nat) : Semilattice { a : Array UInt64 // a.size = n } where
  join := fun a b => ⟨vvJoin a.1 b.1, by rw [vvJoin_size]; exact a.2⟩
  comm := fun a b => Subtype.ext (vvJoin_comm a.1 b.1 (by rw [a.2, b.2]))
  assoc := fun a b c => Subtype.ext (vvJoin_assoc a.1 b.1 c.1 (by rw [a.2, b.2]))
  idem := fun a => Subtype.ext (vvJoin_idem a.1)

/-- LWW registers under `lww_merge`. -/
def lwwLattice : Semilattice Lww where
  join := lwwJoin
  comm := lwwJoin_comm
  assoc := lwwJoin_assoc
  idem := lwwJoin_idem

/-- Max and min registers. -/
def maxLattice : Semilattice UInt64 where
  join := maxJoin
  comm := maxJoin_comm
  assoc := maxJoin_assoc
  idem := maxJoin_idem

def minLattice : Semilattice UInt64 where
  join := minJoin
  comm := minJoin_comm
  assoc := minJoin_assoc
  idem := minJoin_idem

/-! ## Strong eventual consistency, per type -/

/-- G-Counters, PN-Counters (as `2n` words) and version vectors converge. -/
theorem counter_converges (n : Nat) (s : { a : Array UInt64 // a.size = n })
    (first second : List { a : Array UInt64 // a.size = n }) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (vvLattice n).apply s first = (vvLattice n).apply s second :=
  (vvLattice n).converges s first second same

/-- LWW registers converge. -/
theorem lww_converges (s : Lww) (first second : List Lww) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    lwwLattice.apply s first = lwwLattice.apply s second :=
  lwwLattice.converges s first second same

/-- **The LWW register holds the maximum.** After any sequence of merges
the register is one of the values merged, and no merged value is above it
in the `(ts, actor, value)` order. -/
theorem lww_apply_mem (s : Lww) (updates : List Lww) : lwwLattice.apply s updates ∈ s :: updates := by
  induction updates generalizing s with
  | nil => exact List.mem_cons_self
  | cons x rest ih =>
    have h := ih (lwwJoin s x)
    rcases List.mem_cons.mp h with h | h
    · rcases lwwJoin_mem s x with hj | hj
      · exact List.mem_cons.mpr (Or.inl (h.trans hj))
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (h.trans hj))))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons_of_mem x h))

theorem lww_apply_max (s : Lww) (updates : List Lww) (x : Lww) (hx : x ∈ s :: updates) :
    lwwLe x (lwwLattice.apply s updates) := by
  have hle : lwwLattice.le x (lwwLattice.apply s updates) := by
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact lwwLattice.apply_ge_init s updates
    · exact lwwLattice.apply_ge_mem h
  have := lwwJoin_ge_left x (lwwLattice.apply s updates)
  rw [show lwwJoin x (lwwLattice.apply s updates) = lwwLattice.apply s updates from hle] at this
  exact this

/-- Max and min registers converge. -/
theorem max_converges (s : UInt64) (first second : List UInt64) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    maxLattice.apply s first = maxLattice.apply s second :=
  maxLattice.converges s first second same

theorem min_converges (s : UInt64) (first second : List UInt64) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    minLattice.apply s first = minLattice.apply s second :=
  minLattice.converges s first second same

/-- The set models converge: G-Set, 2P-Set, LWW-Element-Set. -/
theorem gset_converges {α : Type} (s : α → Prop) (first second : List (α → Prop))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (setLattice α).apply s first = (setLattice α).apply s second :=
  (setLattice α).converges s first second same

theorem twoPhase_converges {α : Type} (s : (α → Prop) × (α → Prop))
    (first second : List ((α → Prop) × (α → Prop))) (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (twoPhaseLattice α).apply s first = (twoPhaseLattice α).apply s second :=
  (twoPhaseLattice α).converges s first second same

theorem lwwSet_converges {α : Type} (s : α → Nat × Nat) (first second : List (α → Nat × Nat))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (lwwSetLattice α).apply s first = (lwwSetLattice α).apply s second :=
  (lwwSetLattice α).converges s first second same

/-- The dot-store model converges: the observed-remove set, the multi-value
register and the flags, under full states and deltas alike (a delta is a
state). -/
theorem dotStore_converges {κ : Type} (s : DotStore κ) (first second : List (DotStore κ))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (DotStore.lattice κ).apply s first = (DotStore.lattice κ).apply s second :=
  (DotStore.lattice κ).converges s first second same

/-- The sequence model converges: the nodes and the deletions, under full
states and deltas alike. The document order is a function of the state
(`Seq.read_converges`). -/
theorem seq_converges {ν : Type} (s : Seq.State ν) (first second : List (Seq.State ν))
    (same : ∀ x, x ∈ first ↔ x ∈ second) :
    (Seq.lattice ν).apply s first = (Seq.lattice ν).apply s second :=
  Seq.converges s first second same

/-! ## Failure frames of the extracted sorted merges -/

/-- **A failed `gset_merge` leaves the destination unchanged**, and the only
failure is `Full`: for every input and every fuel. -/
theorem gset_merge_failure_frame (dst a b out : Array UInt64) (fuel : Nat) (e : Error)
    (h : gset_merge dst a b fuel = some (.Err e, out)) : out = dst ∧ e = .Full := by
  unfold gset_merge at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨fits, _, h2⟩
  cases fits
  · simp at h2
    exact ⟨h2.2.symm, h2.1.symm⟩
  · cases hu : gset_union_into dst a b fuel with
    | none => simp [hu] at h2
    | some p => simp [hu] at h2

/-- **A failed `lwwset_merge` leaves the destination unchanged.** -/
theorem lwwset_merge_failure_frame (dst a b out : Array LwwElem) (fuel : Nat) (e : Error)
    (h : lwwset_merge dst a b fuel = some (.Err e, out)) : out = dst ∧ e = .Full := by
  unfold lwwset_merge at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨fits, _, h2⟩
  cases fits
  · simp at h2
    exact ⟨h2.2.symm, h2.1.symm⟩
  · cases hu : lwwset_union_into dst a b fuel with
    | none => simp [hu] at h2
    | some p => simp [hu] at h2

/-- **A failed `dots_merge` leaves the destination entries, vector and
cloud unchanged**: every check precedes the first store. -/
theorem dots_merge_failure_frame (dst a b out : Array Dotted)
    (dst_vv dst_cloud a_vv a_cloud b_vv b_cloud out_vv out_cloud : Array UInt64) (fuel : Nat) (e : Error)
    (h : dots_merge dst dst_vv dst_cloud a a_vv a_cloud b b_vv b_cloud fuel =
      some (.Err e, out, out_vv, out_cloud)) :
    out = dst ∧ out_vv = dst_vv ∧ out_cloud = dst_cloud ∧ (e = .ShapeMismatch ∨ e = .Full) := by
  unfold dots_merge at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h
    exact ⟨h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm, Or.inl h.1.symm⟩
  · rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, hfin⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨r2, _, hp⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨r4, _, hp⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨q, hq, hp⟩
    cases hb : (r2 && r4)
    · simp [hb] at hq
      subst hq
      simp at hp
      subst hp
      simp at hfin
      exact ⟨hfin.2.1.symm, hfin.2.2.1.symm, hfin.2.2.2.symm, Or.inr hfin.1.symm⟩
    · simp only [hb, ↓reduceIte] at hq
      rcases Option.bind_eq_some_iff.mp hq with ⟨x1, _, hq⟩
      rcases Option.bind_eq_some_iff.mp hq with ⟨x2, _, hq⟩
      rcases Option.bind_eq_some_iff.mp hq with ⟨x3, _, hq⟩
      rcases Option.bind_eq_some_iff.mp hq with ⟨x4, _, hq⟩
      simp at hq
      subst hq
      simp at hp
      subst hp
      simp at hfin

/-- **A failed `seq_merge_nodes` leaves the destination nodes and vector
unchanged**: both checks precede the first store. -/
theorem seq_merge_nodes_failure_frame (dst a b out : Array SeqNode)
    (dst_vv a_vv b_vv out_vv : Array UInt64) (fuel : Nat) (e : Error)
    (h : seq_merge_nodes dst dst_vv a a_vv b b_vv fuel = some (.Err e, out, out_vv)) :
    out = dst ∧ out_vv = dst_vv ∧ (e = .ShapeMismatch ∨ e = .Full) := by
  unfold seq_merge_nodes at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · simp at h
    exact ⟨h.2.1.symm, h.2.2.symm, Or.inl h.1.symm⟩
  · rcases Option.bind_eq_some_iff.mp h with ⟨p, hp, hfin⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨fits, _, hp⟩
    rcases Option.bind_eq_some_iff.mp hp with ⟨q, hq, hp⟩
    cases fits
    · simp at hq
      subst hq
      simp at hp
      subst hp
      simp at hfin
      exact ⟨hfin.2.1.symm, hfin.2.2.symm, Or.inr hfin.1.symm⟩
    · simp only [↓reduceIte] at hq
      rcases Option.bind_eq_some_iff.mp hq with ⟨x1, _, hq⟩
      rcases Option.bind_eq_some_iff.mp hq with ⟨x2, _, hq⟩
      simp at hq
      subst hq
      simp at hp
      subst hp
      simp at hfin

/-- **A failed `seq_merge` leaves the destination nodes, the vector and the
index unchanged**: the index is written only after the merge of the nodes
has succeeded. -/
theorem seq_merge_failure_frame (dst a b out : Array SeqNode) (dst_vv a_vv b_vv out_vv : Array UInt64)
    (index out_index : Array UInt32) (fuel : Nat) (e : Error)
    (h : seq_merge dst dst_vv index a a_vv b b_vv fuel = some (.Err e, out, out_vv, out_index)) :
    out = dst ∧ out_vv = dst_vv ∧ out_index = index ∧ (e = .ShapeMismatch ∨ e = .Full) := by
  unfold seq_merge at h
  simp only [Option.bind_eq_bind] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, d, v⟩, hn, hfin⟩
  cases r with
  | Err e' =>
    simp at hfin
    obtain ⟨he, hd, hv, hx⟩ := hfin
    subst he hd hv hx
    obtain ⟨h1, h2, h3⟩ := seq_merge_nodes_failure_frame dst a b _ dst_vv a_vv b_vv _ fuel _ hn
    exact ⟨h1, h2, rfl, h3⟩
  | Ok k =>
    exfalso
    simp only [Option.pure_def, Option.bind_some] at hfin
    split at hfin <;> simp at hfin

end Oak.Stdlib.Crdt
