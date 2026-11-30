import Oak.Stdlib.CrdtSyncSendRefinement
import Oak.Stdlib.CrdtDotsAssignRefinement

/-!
# Oak.Stdlib.CrdtSyncApplyRefinement — applying a sent record

Over the extracted `sync_fits` and `sync_apply` of `stdlib/crdt_sync.oak`,
for a record whose bytes are in place (`At src start (encRec r)`: what
`sync_send` writes, `CrdtSyncSendRefinement.lean`), against the
specification of `dots_apply_delta` (`Applied`,
`CrdtDotsAssignRefinement.lean`) on a state without a cloud.

* `Fits s cap r`: what `sync_fits` checks — the removed dots are in the
  vector, the new dot is in the vector or the one after it, and a new entry
  has a slot, free or freed by a removed entry.
* `sync_fits_spec`: `sync_fits` returns, with the entries and the vector
  as given, and when it answers `true` the record fits (`Fits`). The
  converse is `sync_fits_iff` (`CrdtSyncDeltasRefinement.lean`).
* `sync_apply_spec`: on a state `dots_valid` accepts (`DotsChecked`,
  empty cloud) and a record that fits, `sync_apply` returns the position
  after the record and a state that is `Applied` — the relation
  `dots_apply_delta_spec` proves of `dots_apply_delta` for the same delta:
  the entries not listed removed, plus the new entry when its dot is new,
  the context enlarged by exactly the delta's dots. A step that reports no
  change left the state as it was.
* `sync_apply_join`: with it (`Applied.refines`), the state after is the
  model's join of the state before with the record's delta (`deltaOf`).

Not here: the loop of `sync_receive_deltas` over the records of a message
(`CrdtSyncDeltasRefinement.lean`), `sync_join`, and a record of a message
that `sync_scan` accepted but that is not known to be the canonical
encoding of the record it reads as.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.DotsMutatorRefinement
open Oak.Stdlib.Crdt.DotsAssignRefinement
open Oak.Stdlib.Crdt.VarintRefinement

/-! ## Removing the dead entries -/

/-- The entries of `l` with those of `ds` removed, one after another. -/
def removeAll (l : List Dotted) (ds : List Dotted) : List Dotted :=
  ds.foldl (fun l x => l.filter (· ≠ x)) l

theorem removeAll_cons (l : List Dotted) (x : Dotted) (ds : List Dotted) :
    removeAll l (x :: ds) = removeAll (l.filter (· ≠ x)) ds := rfl

theorem removeAll_sublist : ∀ (ds l : List Dotted), (removeAll l ds).Sublist l := by
  intro ds
  induction ds with
  | nil => intro l; exact List.Sublist.refl l
  | cons x ds ih => intro l; exact (ih _).trans List.filter_sublist

theorem removeAll_not_mem : ∀ (ds l : List Dotted) (x : Dotted), x ∈ ds → ¬ x ∈ removeAll l ds := by
  intro ds
  induction ds with
  | nil => intro l x h; cases h
  | cons y ds ih =>
    intro l x hx hmem
    rw [removeAll_cons] at hmem
    rcases List.mem_cons.mp hx with rfl | hx
    · have := (removeAll_sublist ds _).subset hmem
      simp at this
    · exact ih _ x hx hmem

/-- When the count did not drop, nothing was removed. -/
theorem unchanged_of_count (entries o1 : Array Dotted) (count c1 : UInt32) (ds : List Dotted)
    (hcount : count.toNat ≤ entries.size) (hsz1 : o1.size = entries.size) (hc1 : c1.toNat ≤ count.toNat)
    (htake : o1.toList.take c1.toNat = removeAll (entries.toList.take count.toNat) ds)
    (heq : ¬ c1.toNat < count.toNat) : o1.toList.take c1.toNat = entries.toList.take count.toNat := by
  rw [htake]
  apply (removeAll_sublist ds _).eq_of_length
  rw [← htake, List.length_take, List.length_take, Array.length_toList, Array.length_toList]
  omega

theorem dseq_eq (d : UInt64) : dseq d = dotSeq d := rfl

theorem actorOf_toUInt32 (e : Dotted) : (actorOf e).toUInt32 = dotActor e.dot := by
  apply UInt32.toNat.inj
  unfold actorOf dotActor
  rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)

/-- Applying a dead entry whose dot the vector covers, to a state without
a cloud, removes the entry and leaves the context. -/
theorem applyDead_covered (l : List Dotted) (vv : Array UInt64) (x : Dotted)
    (ha : (dotActor x.dot).toNat < vv.size) (hs : dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0) :
    applyDead ⟨l, vv, []⟩ x = ⟨l.filter (· ≠ x), vv, []⟩ := by
  simp only [applyDead, addDot, gsetUnion, compactL, ha, hs, ↓reduceIte]

theorem foldl_applyDead_covered (vv : Array UInt64) : ∀ (ds l : List Dotted),
    (∀ x, x ∈ ds → (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0) →
    ds.foldl applyDead ⟨l, vv, []⟩ = ⟨removeAll l ds, vv, []⟩ := by
  intro ds
  induction ds with
  | nil => intro l _; rfl
  | cons x ds ih =>
    intro l h
    have hx := h x List.mem_cons_self
    rw [List.foldl_cons, applyDead_covered l vv x hx.1 hx.2,
      ih _ (fun y hy => h y (List.mem_cons_of_mem x hy)), removeAll_cons]

/-- Adding the dot that follows the vector's, to a state without a cloud,
advances the vector. -/
theorem addDot_next (l : List Dotted) (vv : Array UInt64) (d : UInt64) (ha : (dotActor d).toNat < vv.size)
    (hn : ¬ dotSeq d ≤ vv.getD (dotActor d).toNat 0) (h1 : dotSeq d - vv.getD (dotActor d).toNat 0 = 1) :
    addDot ⟨l, vv, []⟩ d = ⟨l, vv.setIfInBounds (dotActor d).toNat (dotSeq d), []⟩ := by
  simp only [addDot, gsetUnion, compactL, ha, hn, h1, ↓reduceIte]

/-! ## The loop of `sync_apply` -/

/-- The loop of `sync_apply` on removed entries that are in place: each one
the store holds leaves, in order; nothing else moves. -/
theorem apply_loop (src : Array UInt8) (hs : src.size < 2 ^ 32) (removed : UInt64) :
    ∀ (ds : List Dotted) (fuel : Nat) (entries : Array Dotted) (at_ count : UInt32) (changed : Bool) (j : UInt64),
    at_ ≠ 0 → At src at_.toNat (ds.flatMap encEntry) → j.toNat + ds.length = removed.toNat →
    entries.size < 2 ^ 32 → count.toNat ≤ entries.size → EntriesSorted (entries.toList.take count.toNat) →
    ds.length + entries.size + 14 ≤ fuel →
    ∃ out at' count' changed' j', sync_apply.loop1 entries src at_ count changed removed j fuel =
        some (out, at', count', changed', j') ∧ at'.toNat = at_.toNat + (ds.flatMap encEntry).length ∧
      out.size = entries.size ∧ count'.toNat ≤ count.toNat ∧
      out.toList.take count'.toNat = removeAll (entries.toList.take count.toNat) ds ∧
      changed' = (changed || decide (count'.toNat < count.toNat)) := by
  intro ds
  induction ds with
  | nil =>
    intro fuel entries at_ count changed j hat _ hj he hcount _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sync_apply.loop1
    have hcd : decide (j < removed) = false :=
      decide_eq_false (by rw [UInt64.lt_iff_toNat_lt]; simp at hj; omega)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨entries, at_, count, changed, j, rfl, by simp, rfl, Nat.le_refl _, rfl, by simp⟩
  | cons x ds ih =>
    intro fuel entries at_ count changed j hat h hj he hcount hsorted hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_cons, At_append] at h
    obtain ⟨nx, hit, hnx⟩ := itemAt_at src hs at_ hat x h.1
    have hpe := encEntry_pos x
    have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
    have h2 := h.2
    rw [← hnx] at h2
    simp only [List.length_cons] at hj hf
    have hrlt := removed.toNat_lt
    have hj1 := toNat_succ64 j (by omega)
    have hcd : decide (j < removed) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
    have hlen : (List.flatMap encEntry (x :: ds)).length = (encEntry x).length + (ds.flatMap encEntry).length := by
      rw [List.flatMap_cons, List.length_append]
    obtain ⟨a, hfind, _, hfiff, hget⟩ := dots_find_spec entries count he hcount hsorted x f (by omega)
    by_cases hin : a.toNat < count.toNat
    · have ha1 := toNat_succ a (by omega)
      have h1 : (1 : UInt32).toNat = 1 := rfl
      obtain ⟨o1, hshift, hosz, hd1, hd2, _⟩ := dots_shift_down_spec entries (a + 1) count 1 he
        (by rw [ha1, h1]; omega) (by rw [ha1]; omega) hcount f (by omega)
      rw [ha1, h1] at hd1 hd2
      have hc1 := toNat_pred count (by omega)
      have t := take_eq_remove entries o1 default a.toNat (a.toNat + 1) count.toNat (by omega)
        (by omega) hcount hosz (fun p hp => hd1 p (by omega))
        (fun p hp1 hp2 => by
          have := hd2 p (by omega) (by omega)
          rw [this]; congr 1; omega)
      rw [show count.toNat - (a.toNat + 1 - a.toNat) = count.toNat - 1 by omega,
        clear_live_eq _ _ _ _ (by omega) (by omega)] at t
      have hsplit := take_split_at entries count.toNat a.toNat hcount hin
      rw [hget hin] at hsplit
      have hfil := filter_ne_mid _ _ x (by rw [← hsplit]; exact hsorted)
      rw [← hsplit] at hfil
      have t' : o1.toList.take (count - 1).toNat = (entries.toList.take count.toNat).filter (· ≠ x) := by
        rw [hc1, hfil]; exact t
      obtain ⟨out, at', count', changed', j', hl, hat', hsz, hcle, htake, hch⟩ := ih f o1 nx (count - 1) true
        (j + 1) hnx' h2 (by omega) (by omega) (by omega)
        (by rw [t']; exact List.Pairwise.sublist List.filter_sublist hsorted) (by omega)
      refine ⟨out, at', count', changed', j', ?_, by rw [hat', hlen]; omega, by omega, by omega, ?_, ?_⟩
      · unfold sync_apply.loop1
        simp only [hcd, ↓reduceIte, sync_item_eq src at_ f (by omega), hit, sync_entry_eq, entryOf_fields,
          Option.bind_eq_bind, Option.bind_some, hfind, decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hin), hshift,
          Option.pure_def, hl]
      · rw [htake, t', removeAll_cons]
      · rw [hch, Bool.true_or, decide_eq_true (show count'.toNat < count.toNat by omega), Bool.or_true]
    · have hnot : ¬ x ∈ entries.toList.take count.toNat := fun h => hin (hfiff.mpr h)
      have hfil : (entries.toList.take count.toNat).filter (· ≠ x) = entries.toList.take count.toNat := by
        apply List.filter_eq_self.mpr
        intro b hb
        simp only [decide_eq_true_eq]
        exact fun h => hnot (h ▸ hb)
      obtain ⟨out, at', count', changed', j', hl, hat', hsz, hcle, htake, hch⟩ := ih f entries nx count changed
        (j + 1) hnx' h2 (by omega) he hcount hsorted (by omega)
      refine ⟨out, at', count', changed', j', ?_, by rw [hat', hlen]; omega, hsz, hcle, ?_, hch⟩
      · unfold sync_apply.loop1
        simp only [hcd, ↓reduceIte, sync_item_eq src at_ f (by omega), hit, sync_entry_eq, entryOf_fields,
          Option.bind_eq_bind, Option.bind_some, hfind,
          decide_eq_false (fun h => hin (UInt32.lt_iff_toNat_lt.mp h)), Bool.false_eq_true, Option.pure_def, hl]
      · rw [htake, removeAll_cons, hfil]

/-! ## What applying a record leaves, on states -/

/-- What `sync_fits` checks of a record against a state held in storage for
`cap` entries: the removed dots are in the vector; the new dot is in the
vector or the one after it; and a new entry has a slot, free or freed. -/
structure Fits (s : DotsState) (cap : Nat) (r : Rec) : Prop where
  dead : ∀ x, x ∈ r.dead →
    (dotActor x.dot).toNat < s.vv.size ∧ dotSeq x.dot ≤ s.vv.getD (dotActor x.dot).toNat 0
  live : ∀ e, r.live = some e → (dotActor e.dot).toNat < s.vv.size ∧
    (dotSeq e.dot ≤ s.vv.getD (dotActor e.dot).toNat 0 ∨
      dotSeq e.dot - s.vv.getD (dotActor e.dot).toNat 0 = 1)
  room : ∀ e, r.live = some e → ¬ dotSeq e.dot ≤ s.vv.getD (dotActor e.dot).toNat 0 →
    s.entries.length < cap ∨ ∃ x, x ∈ r.dead ∧ x ∈ s.entries

/-- A delta without a new entry to insert: the removed entries leave. -/
theorem applied_no_fresh (l : List Dotted) (vv : Array UInt64) (c : DotsChecked ⟨l, vv, []⟩) (has_live : Bool)
    (live : Dotted) (dead : List Dotted)
    (hdead : ∀ x, x ∈ dead → (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0)
    (hrange : has_live = true → (dotActor live.dot).toNat < vv.size)
    (hnf : ¬ Fresh vv [] has_live live) :
    Applied ⟨l, vv, []⟩ has_live live dead ⟨removeAll l dead, vv, []⟩ := by
  obtain ⟨cS2, hvsz2, hent2, hctx2⟩ := foldl_applyDead dead _ c (fun x hx => (hdead x hx).1)
  rw [foldl_applyDead_covered vv dead l hdead] at cS2 hvsz2 hent2 hctx2
  refine ⟨cS2, hvsz2, fun e => ?_, fun w => ?_⟩
  · constructor
    · intro h
      exact Or.inl ((hent2 e).mp h)
    · rintro (h | h)
      · exact (hent2 e).mpr h
      · exact absurd h.1 hnf
  · have hold := hctx2 w
    constructor
    · intro h
      rcases hold.mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rintro (h | h | ⟨hl, hw⟩)
      · exact hold.mpr (Or.inl h)
      · exact hold.mpr (Or.inr h)
      · apply hold.mpr
        left
        rw [hw]
        apply Classical.byContradiction
        intro hnc
        exact hnf ⟨hl, hrange hl, hnc⟩

/-- A delta whose new dot follows the vector's: the removed entries leave,
the new entry enters at its place, and the vector advances. -/
theorem applied_fresh (l : List Dotted) (vv : Array UInt64) (c : DotsChecked ⟨l, vv, []⟩) (live : Dotted)
    (dead : List Dotted)
    (hdead : ∀ x, x ∈ dead → (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0)
    (ha : (dotActor live.dot).toNat < vv.size) (hn : ¬ dotSeq live.dot ≤ vv.getD (dotActor live.dot).toNat 0)
    (h1 : dotSeq live.dot - vv.getD (dotActor live.dot).toNat 0 = 1) (a : Nat)
    (hbelow : ∀ e, e ∈ (removeAll l dead).take a → dottedLess e live = true)
    (habove : ∀ e, e ∈ (removeAll l dead).drop a → ¬ dottedLess e live = true) :
    Applied ⟨l, vv, []⟩ true live dead
      ⟨(removeAll l dead).take a ++ live :: (removeAll l dead).drop a,
        vv.setIfInBounds (dotActor live.dot).toNat (dotSeq live.dot), []⟩ := by
  obtain ⟨cS2, hvsz2, hent2, hctx2⟩ := foldl_applyDead dead _ c (fun x hx => (hdead x hx).1)
  rw [foldl_applyDead_covered vv dead l hdead] at cS2 hvsz2 hent2 hctx2
  have hnc : ¬ ctxHas vv [] live.dot := by
    intro h
    rcases h with h | h
    · exact hn h.2
    · cases h
  have hF : Fresh vv [] true live := ⟨rfl, ha, hnc⟩
  have hseq : dotSeq live.dot ≠ 0 := by
    intro h0
    apply hn
    rw [h0, UInt64.le_iff_toNat_le]
    exact Nat.zero_le _
  have hLold : ∀ e, e ∈ removeAll l dead → ctxHas vv [] e.dot :=
    fun e he => (c.2 e ((hent2 e).mp he).1).2.2
  rw [← addDot_next _ vv live.dot ha hn h1]
  refine ⟨insert_checked ⟨removeAll l dead, vv, []⟩ cS2 a live hbelow ?_ hseq ha,
    by rw [addDot_vv_size], fun e => ?_, fun w => ?_⟩
  · intro e he
    apply Classical.byContradiction
    intro hnl
    have heq' := dottedLess_total _ _ (habove e he) hnl
    have hold := hLold _ (List.mem_of_mem_drop he)
    rw [heq'] at hold
    exact hnc hold
  · show e ∈ (removeAll l dead).take a ++ live :: (removeAll l dead).drop a ↔ _
    have hsp : e ∈ removeAll l dead ↔ e ∈ (removeAll l dead).take a ∨ e ∈ (removeAll l dead).drop a := by
      rw [← List.mem_append, List.take_append_drop]
    have hold := hent2 e
    simp only [List.mem_append, List.mem_cons]
    grind
  · rw [addDot_has]
    have hold := hctx2 w
    constructor
    · rintro (h | h)
      · rcases hold.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · rintro (h | h | h)
      · exact Or.inl (hold.mpr (Or.inl h))
      · exact Or.inl (hold.mpr (Or.inr h))
      · exact Or.inr h.2

theorem removed_toNat (r : Rec) (h : r.size < 2 ^ 32) : (headOf r >>> (1 : UInt64)).toNat = r.dead.length := by
  have := live_le_one r
  have h1 : (headOf r >>> (1 : UInt64)).toNat = (headOf r).toNat / 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [h1, headOf_toNat r h]; omega

/-! ## `sync_apply` -/

/-- **`sync_apply` meets the specification of `dots_apply_delta`.** For a
record in place that fits a state `dots_valid` accepts, held without a
cloud: `sync_apply` returns; the position it returns is the end of the
record; the storage keeps its size; and the state it leaves is `Applied`
to the state before for the record's delta. A step that says nothing
changed left the state as it was. -/
theorem sync_apply_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (start : UInt32) (hstart : start ≠ 0)
    (r : Rec) (hr : r.size < 2 ^ 32) (hat : At src start.toNat (encRec r)) (entries : Array Dotted)
    (count : UInt32) (vv : Array UInt64) (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv [])) (hfit : Fits (liveOf entries count vv []) entries.size r)
    (fuel : Nat) (hf : r.size + entries.size + 15 ≤ fuel) :
    ∃ step out out_vv, sync_apply entries count vv src start fuel = some (step, out, out_vv) ∧
      out.size = entries.size ∧ step.count.toNat ≤ entries.size ∧
      step.next.toNat = start.toNat + (encRec r).length ∧
      Applied (liveOf entries count vv []) r.live.isSome (r.live.getD default) r.dead
        (liveOf out step.count out_vv []) ∧
      (step.changed = false → liveOf out step.count out_vv [] = liveOf entries count vv []) := by
  have hrl := encRec_length r
  unfold encRec at hat
  rw [At_append] at hat
  obtain ⟨nx, hg, hnx⟩ := getV_at src hs start hstart (headOf r) hat.1
  have hp := encV_pos (headOf r)
  have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
  have h2 := hat.2
  rw [← hnx] at h2
  have hlv := head_live r hr
  have hrem := removed_toNat r hr
  have h00 : (0 : UInt64).toNat = 0 := rfl
  have hsorted : EntriesSorted (entries.toList.take count.toNat) := c.1.entries_sorted
  have hlenE : (entries.toList.take count.toNat).length = count.toNat := by
    rw [List.length_take, Array.length_toList]; omega
  unfold sync_apply
  simp only [enc_get_eq src start fuel (by omega), hg, Option.bind_eq_bind, Option.bind_some, hlv]
  cases hl : r.live with
  | none =>
    have hent : r.entries = r.dead := by simp [Rec.entries, hl]
    have hsize : r.dead.length = r.size := by simp [Rec.size, hl]
    have hbytes : (r.entries.flatMap encEntry).length = (r.dead.flatMap encEntry).length := by rw [hent]
    rw [hent] at h2
    obtain ⟨o1, at', c1, ch1, j1, hloop, hat', hsz1, hc1, htake, hch⟩ := apply_loop src hs
      (headOf r >>> (1 : UInt64)) r.dead fuel entries nx count false 0 hnx' h2 (by rw [h00, hrem]; omega) he
      hcount hsorted (by omega)
    have hz : ((0 : UInt64) != 0 && decide ((0 : UInt64) > vv.getD (UInt64.toUInt32 0).toNat 0)) = false := by
      simp
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some, hloop, hz]
    have hA := applied_no_fresh (entries.toList.take count.toNat) vv c false default r.dead hfit.dead
      (fun h => by cases h) (fun h => by cases h.1)
    refine ⟨_, _, _, rfl, hsz1, by show c1.toNat ≤ _; omega, by show at'.toNat = _; omega, ?_, fun hch' => ?_⟩
    · show Applied _ false default r.dead ⟨o1.toList.take c1.toNat, vv, []⟩
      rw [htake]; exact hA
    · have hch'' : ch1 = false := hch'
      rw [hch'', Bool.false_or] at hch
      have hnlt : ¬ c1.toNat < count.toNat := by
        intro hlt
        rw [decide_eq_true hlt] at hch
        cases hch
      show (⟨o1.toList.take c1.toNat, vv, []⟩ : DotsState) = ⟨entries.toList.take count.toNat, vv, []⟩
      rw [unchanged_of_count entries o1 count c1 r.dead hcount hsz1 hc1 htake hnlt]
  | some e =>
    have hent : r.entries = e :: r.dead := by simp [Rec.entries, hl]
    have hsize : r.dead.length + 1 = r.size := by simp [Rec.size, hl]; omega
    have hbytes : (r.entries.flatMap encEntry).length = (encEntry e).length + (r.dead.flatMap encEntry).length := by
      rw [hent, List.flatMap_cons, List.length_append]
    rw [hent, List.flatMap_cons, At_append] at h2
    obtain ⟨n1, hit, hn1⟩ := itemAt_at src hs nx hnx' e h2.1
    have hpe := encEntry_pos e
    have hn1' : n1 ≠ 0 := ne_zero_of_pos n1 (by omega)
    have h3 := h2.2
    rw [← hn1] at h3
    obtain ⟨o1, at', c1, ch1, j1, hloop, hat', hsz1, hc1, htake, hch⟩ := apply_loop src hs
      (headOf r >>> (1 : UInt64)) r.dead fuel entries n1 count false 0 hn1' h3 (by rw [h00, hrem]; omega) he
      hcount hsorted (by omega)
    obtain ⟨hla, hlv2⟩ := hfit.live e hl
    simp only [Option.isSome_some, ↓reduceIte, sync_item_eq src nx fuel (by omega), hit, Option.pure_def,
      Option.bind_some, hloop, actorOf_toUInt32, dseq_eq]
    by_cases hcov : dotSeq e.dot ≤ vv.getD (dotActor e.dot).toNat 0
    · have hz : (dotSeq e.dot != 0 && decide (dotSeq e.dot > vv.getD (dotActor e.dot).toNat 0)) = false := by
        have : decide (dotSeq e.dot > vv.getD (dotActor e.dot).toNat 0) = false :=
          decide_eq_false (by
            show ¬ _ < _
            rw [UInt64.lt_iff_toNat_lt]
            rw [UInt64.le_iff_toNat_le] at hcov
            omega)
        rw [this, Bool.and_false]
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      have hA := applied_no_fresh (entries.toList.take count.toNat) vv c true e r.dead hfit.dead
        (fun _ => hla) (fun hF => hF.2.2 (Or.inl ⟨hla, hcov⟩))
      refine ⟨_, _, _, rfl, hsz1, by show c1.toNat ≤ _; omega, by show at'.toNat = _; omega, ?_, fun hch' => ?_⟩
      · show Applied _ true e r.dead ⟨o1.toList.take c1.toNat, vv, []⟩
        rw [htake]; exact hA
      · have hch'' : ch1 = false := hch'
        rw [hch'', Bool.false_or] at hch
        have hnlt : ¬ c1.toNat < count.toNat := by
          intro hlt
          rw [decide_eq_true hlt] at hch
          cases hch
        show (⟨o1.toList.take c1.toNat, vv, []⟩ : DotsState) = ⟨entries.toList.take count.toNat, vv, []⟩
        rw [unchanged_of_count entries o1 count c1 r.dead hcount hsz1 hc1 htake hnlt]
    · have h1 : dotSeq e.dot - vv.getD (dotActor e.dot).toNat 0 = 1 := hlv2.resolve_left hcov
      have hnz : (dotSeq e.dot != 0) = true :=
        bne_iff_ne.mpr (fun h0 => hcov (by rw [h0, UInt64.le_iff_toNat_le]; exact Nat.zero_le _))
      have hgt : decide (dotSeq e.dot > vv.getD (dotActor e.dot).toNat 0) = true :=
        decide_eq_true (by
          show _ < _
          rw [UInt64.lt_iff_toNat_lt]
          rw [UInt64.le_iff_toNat_le] at hcov
          omega)
      have hsorted1 : EntriesSorted (o1.toList.take c1.toNat) := by
        rw [htake]; exact List.Pairwise.sublist (removeAll_sublist _ _) hsorted
      have hroom : c1.toNat < entries.size := by
        rcases hfit.room e hl hcov with hlt | ⟨x, hx1, hx2⟩
        · have hlt' : (entries.toList.take count.toNat).length < entries.size := hlt
          omega
        · apply Classical.byContradiction
          intro hge
          have heq := unchanged_of_count entries o1 count c1 r.dead hcount hsz1 hc1 htake (by omega)
          have hx2' : x ∈ entries.toList.take count.toNat := hx2
          rw [← heq, htake] at hx2'
          exact removeAll_not_mem r.dead _ x hx1 hx2'
      obtain ⟨a, hseek, hale, hbelow, habove⟩ := dots_seek_spec o1 c1 (by omega) (by omega) hsorted1 e fuel
        (by omega)
      obtain ⟨o2, hshift, hosz2, hread⟩ := dots_shift_up_spec o1 a c1 (by omega) hale (by omega) fuel (by omega)
      have hcn := toNat_succ c1 (by omega)
      have htk := take_eq_insert o1 (o2.setIfInBounds a.toNat e) default e a.toNat a.toNat c1.toNat
        (c1.toNat + 1) (Nat.le_refl _) hale (by omega) (by rw [Array.size_setIfInBounds, hosz2]) (by omega)
        (by omega) (fun p hp => by rw [getD_set, if_neg (by omega), hread, if_neg (by omega)])
        (by rw [getD_set, if_pos ⟨rfl, by omega⟩])
        (fun p hp1 hp2 => by
          rw [getD_set, if_neg (by omega), hread, if_pos (by omega)]; congr 1; omega)
      rw [assign_live_eq _ _ _ _ _ (Nat.le_refl _) hale, htake] at htk
      have hef : entryOf ⟨e.key, actorOf e, dotSeq e.dot, n1⟩ = e := entryOf_fields e n1
      simp only [hnz, hgt, Bool.and_self, ↓reduceIte, sync_entry_eq, hef, Option.bind_some, hseek, hshift]
      have hA := applied_fresh (entries.toList.take count.toNat) vv c e r.dead hfit.dead hla hcov h1 a.toNat
        (fun e' he' => by
          rw [← htake, List.take_take, Nat.min_eq_left hale] at he'
          obtain ⟨p, hp, rfl⟩ := (mem_take_iff o1 default a.toNat (by omega) e').mp he'
          exact hbelow p hp)
        (fun e' he' => by
          rw [← htake, List.drop_take] at he'
          obtain ⟨p, hp1, hp2, rfl⟩ := (mem_slice_iff o1 default a.toNat c1.toNat (by omega) e').mp he'
          exact habove p hp1 hp2)
      refine ⟨_, _, _, rfl, by rw [Array.size_setIfInBounds, hosz2, hsz1], by show (c1 + 1).toNat ≤ _; omega,
        by show at'.toNat = _; omega, ?_, fun hch' => by cases hch'⟩
      show Applied _ true e r.dead ⟨(o2.setIfInBounds a.toNat e).toList.take (c1 + 1).toNat,
        vv.setIfInBounds (dotActor e.dot).toNat (dotSeq e.dot), []⟩
      rw [hcn, htk]; exact hA

/-- **What `sync_apply` leaves is the model's join with the record's
delta**, under the conditions of `Applied.refines`: a dot names one event. -/
theorem sync_apply_join (src : Array UInt8) (hs : src.size < 2 ^ 32) (start : UInt32) (hstart : start ≠ 0)
    (r : Rec) (hr : r.size < 2 ^ 32) (hat : At src start.toNat (encRec r)) (entries : Array Dotted)
    (count : UInt32) (vv : Array UInt64) (he : entries.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv [])) (hfit : Fits (liveOf entries count vv []) entries.size r)
    (hlive : ∀ x, r.live = some x → ∀ e, e ∈ entries.toList.take count.toNat → e.dot = x.dot → e.key = x.key)
    (hdead : ∀ e, e ∈ entries.toList.take count.toNat → ∀ x, x ∈ r.dead → e.dot = x.dot → e.key = x.key)
    (hld : ∀ x, r.live = some x → ¬ x ∈ r.dead) (fuel : Nat) (hf : r.size + entries.size + 15 ≤ fuel) :
    ∃ step out out_vv, sync_apply entries count vv src start fuel = some (step, out, out_vv) ∧
      out.size = entries.size ∧ out_vv.size = vv.size ∧ step.count.toNat ≤ entries.size ∧
      step.next.toNat = start.toNat + (encRec r).length ∧
      DotsChecked (liveOf out step.count out_vv []) ∧
      dotsOf (liveOf out step.count out_vv []) =
        DotStore.join (dotsOf (liveOf entries count vv []))
          (deltaOf r.live.isSome (r.live.getD default) r.dead) := by
  obtain ⟨step, out, out_vv, heq, h1, h2, h3, hA, _⟩ := sync_apply_spec src hs start hstart r hr hat entries
    count vv he hcount c hfit fuel hf
  refine ⟨step, out, out_vv, heq, h1, hA.vv_size, h2, h3, hA.checked, hA.refines ?_ ?_ hdead ?_⟩
  · intro hsome
    cases hl : r.live with
    | none => rw [hl] at hsome; cases hsome
    | some x => exact (hfit.live x hl).1
  · intro hsome
    cases hl : r.live with
    | none => rw [hl] at hsome; cases hsome
    | some x => exact hlive x hl
  · intro hsome
    cases hl : r.live with
    | none => rw [hl] at hsome; cases hsome
    | some x => exact hld x hl

/-! ## `sync_fits` -/

theorem fits_search (entries : Array Dotted) (entry : Dotted) (fuel : Nat) :
    ∀ lo hi : UInt32, hi.toNat - lo.toNat < fuel →
    ∃ r, sync_fits.loop2 entries entry lo hi fuel = some r := by
  induction fuel with
  | zero => intro _ _ hf; omega
  | succ fuel ih =>
    intro lo hi hf
    unfold sync_fits.loop2
    by_cases hlt : lo.toNat < hi.toNat
    · have hcd : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      have hhl := hi.toNat_lt
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub]
        show (lo.toNat + (hi.toNat - lo.toNat) / 2) % 2 ^ 32 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hm1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
      simp only [hcd, ↓reduceIte, dotted_less_eq, Option.bind_eq_bind, Option.bind_some]
      cases dless (entries.getD (lo + (hi - lo) / 2).toNat default) entry with
      | true =>
        simp only [↓reduceIte, Option.pure_def, Option.bind_some]
        exact ih _ _ (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        exact ih _ _ (by omega)
    · have hcd : decide (lo < hi) = false :=
        decide_eq_false (fun hh => hlt (UInt32.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      exact ⟨_, rfl⟩

/-- The loop of `sync_fits` on removed entries that are in place: it
returns; when it ends `ok`, every removed dot is in the vector; when it
ends with `frees`, the store holds one of the removed entries. -/
theorem fits_loop (src : Array UInt8) (hs : src.size < 2 ^ 32) (entries : Array Dotted) (count : UInt32)
    (vv : Array UInt64) (hv : vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size) (removed : UInt64) :
    ∀ (ds : List Dotted) (fuel : Nat) (at_ : UInt32) (ok frees : Bool) (j : UInt64),
    at_ ≠ 0 → At src at_.toNat (ds.flatMap encEntry) → j.toNat + ds.length = removed.toNat →
    ds.length + count.toNat + 14 ≤ fuel →
    ∃ at' ok' frees' j', sync_fits.loop1 entries count vv src at_ ok frees removed j fuel =
        some (at', ok', frees', j') ∧
      (ok' = true → ok = true ∧ ∀ x, x ∈ ds →
        (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0) ∧
      (frees' = true → frees = true ∨ ∃ x, x ∈ ds ∧ x ∈ entries.toList.take count.toNat) := by
  have hN := size_toUInt32 vv hv
  intro ds
  induction ds with
  | nil =>
    intro fuel at_ ok frees j _ _ hj hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sync_fits.loop1
    have hcd : decide (j < removed) = false :=
      decide_eq_false (by rw [UInt64.lt_iff_toNat_lt]; simp at hj; omega)
    simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨at_, ok, frees, j, rfl, fun h => ⟨h, fun x hx => by cases hx⟩, fun h => Or.inl h⟩
  | cons x ds ih =>
    intro fuel at_ ok frees j hat h hj hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases ok with
    | false =>
      unfold sync_fits.loop1
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨at_, false, frees, j, rfl, fun h => (by cases h), fun h => Or.inl h⟩
    | true =>
      rw [List.flatMap_cons, At_append] at h
      obtain ⟨nx, hit, hnx⟩ := itemAt_at src hs at_ hat x h.1
      have hpe := encEntry_pos x
      have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
      have h2 := h.2
      rw [← hnx] at h2
      simp only [List.length_cons] at hj hf
      have hrlt := removed.toNat_lt
      have hj1 := toNat_succ64 j (by omega)
      have hcd : decide (j < removed) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
      have hef : entryOf ⟨x.key, actorOf x, dotSeq x.dot, nx⟩ = x := entryOf_fields x nx
      have hok2 : (decide (dotActor x.dot < vv.size.toUInt32) &&
          decide (dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0)) = true →
          (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0 := by
        intro hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        refine ⟨?_, hh.2⟩
        have := UInt32.lt_iff_toNat_lt.mp hh.1
        rw [hN] at this
        exact this
      unfold sync_fits.loop1
      simp only [hcd, Bool.and_self, ↓reduceIte, sync_item_eq src at_ f (by omega), hit, Option.bind_eq_bind,
        Option.bind_some, actorOf_toUInt32, dseq_eq, sync_entry_eq, hef]
      cases frees with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        obtain ⟨at', ok', frees', j', hl, h1, h3⟩ := ih f nx _ true (j + 1) hnx' h2 (by omega) (by omega)
        refine ⟨at', ok', frees', j', hl, fun hh => ?_, fun _ => Or.inl (by trivial)⟩
        obtain ⟨ha, hb⟩ := h1 hh
        refine ⟨by trivial, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hok2 ha
        · exact hb y hy
      | false =>
        obtain ⟨⟨lo, hi⟩, hl2⟩ := fits_search entries x f 0 count (by
          show count.toNat - 0 < f; omega)
        simp only [Bool.not_false, ↓reduceIte, hl2, Option.pure_def, Option.bind_some]
        obtain ⟨at', ok', frees', j', hl, h1, h3⟩ := ih f nx _ _ (j + 1) hnx' h2 (by omega) (by omega)
        refine ⟨at', ok', frees', j', hl, fun hh => ?_, fun hh => ?_⟩
        · obtain ⟨ha, hb⟩ := h1 hh
          refine ⟨by trivial, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hok2 ha
          · exact hb y hy
        · right
          rcases h3 hh with hfr | ⟨y, hy1, hy2⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfr
            obtain ⟨⟨hlo, hk⟩, hd⟩ := hfr
            refine ⟨x, List.mem_cons_self, ?_⟩
            apply (mem_take_iff entries default count.toNat hcount x).mpr
            refine ⟨lo.toNat, UInt32.lt_iff_toNat_lt.mp hlo, ?_⟩
            cases hx : entries.getD lo.toNat default
            rw [hx] at hk hd
            cases x
            simp only at hk hd
            rw [hk, hd]
          · exact ⟨y, List.mem_cons_of_mem x hy1, hy2⟩

/-- **`sync_fits` returns, writes nothing, and is sound**: when it answers
`true` for a record that is in place, the record fits the state (`Fits`),
which is what `sync_apply_spec` asks. -/
theorem sync_fits_spec (src : Array UInt8) (hs : src.size < 2 ^ 32) (start : UInt32) (hstart : start ≠ 0)
    (r : Rec) (hr : r.size < 2 ^ 32) (hat : At src start.toNat (encRec r)) (entries : Array Dotted)
    (count : UInt32) (vv : Array UInt64) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (fuel : Nat) (hf : r.size + count.toNat + 15 ≤ fuel) :
    ∃ b, sync_fits entries count vv src start fuel = some (b, entries, vv) ∧
      (b = true → Fits (liveOf entries count vv []) entries.size r) := by
  have hN := size_toUInt32 vv hv
  have hNe := size_toUInt32 entries he
  unfold encRec at hat
  rw [At_append] at hat
  obtain ⟨nx, hg, hnx⟩ := getV_at src hs start hstart (headOf r) hat.1
  have hp := encV_pos (headOf r)
  have hnx' : nx ≠ 0 := ne_zero_of_pos nx (by omega)
  have h2 := hat.2
  rw [← hnx] at h2
  have hlv := head_live r hr
  have hrem := removed_toNat r hr
  have h00 : (0 : UInt64).toNat = 0 := rfl
  have hlenE : (entries.toList.take count.toNat).length = count.toNat := by
    rw [List.length_take, Array.length_toList]; omega
  unfold sync_fits
  simp only [enc_get_eq src start fuel (by omega), hg, Option.bind_eq_bind, Option.bind_some, hlv]
  cases hl : r.live with
  | none =>
    have hent : r.entries = r.dead := by simp [Rec.entries, hl]
    have hsize : r.dead.length = r.size := by simp [Rec.size, hl]
    rw [hent] at h2
    obtain ⟨at', ok', frees', j', hloop, h1, h3⟩ := fits_loop src hs entries count vv hv hcount
      (headOf r >>> (1 : UInt64)) r.dead fuel nx true false 0 hnx' h2 (by rw [h00, hrem]; omega) (by omega)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some, hloop]
    refine ⟨_, rfl, fun hb => ?_⟩
    simp only [Bool.and_eq_true] at hb
    exact ⟨(h1 hb.1).2, fun e he' => (by rw [hl] at he'; cases he'), fun e he' => (by rw [hl] at he'; cases he')⟩
  | some e =>
    have hent : r.entries = e :: r.dead := by simp [Rec.entries, hl]
    have hsize : r.dead.length + 1 = r.size := by simp [Rec.size, hl]; omega
    rw [hent, List.flatMap_cons, At_append] at h2
    obtain ⟨n1, hit, hn1⟩ := itemAt_at src hs nx hnx' e h2.1
    have hpe := encEntry_pos e
    have hn1' : n1 ≠ 0 := ne_zero_of_pos n1 (by omega)
    have h3' := h2.2
    rw [← hn1] at h3'
    obtain ⟨at', ok', frees', j', hloop, h1, h3⟩ := fits_loop src hs entries count vv hv hcount
      (headOf r >>> (1 : UInt64)) r.dead fuel n1
      (decide (dotActor e.dot < vv.size.toUInt32) &&
        (decide (dotSeq e.dot ≤ vv.getD (dotActor e.dot).toNat 0) ||
          dotSeq e.dot - vv.getD (dotActor e.dot).toNat 0 == 1)) false 0 hn1' h3'
      (by rw [h00, hrem]; omega) (by omega)
    simp only [Option.isSome_some, ↓reduceIte, sync_item_eq src nx fuel (by omega), hit, Option.pure_def,
      Option.bind_some, actorOf_toUInt32, dseq_eq, hloop]
    refine ⟨_, rfl, fun hb => ?_⟩
    simp only [Bool.and_eq_true] at hb
    obtain ⟨hok', hrest⟩ := hb
    obtain ⟨hok0, hdead⟩ := h1 hok'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok0
    have hact : (dotActor e.dot).toNat < vv.size := by
      have := UInt32.lt_iff_toNat_lt.mp hok0.1
      rw [hN] at this
      exact this
    refine ⟨hdead, fun x hx => ?_, fun x hx hnc => ?_⟩
    · have hxe : x = e := by rw [hl] at hx; exact (Option.some.inj hx).symm
      subst hxe
      exact ⟨hact, hok0.2⟩
    · have hxe : x = e := by rw [hl] at hx; exact (Option.some.inj hx).symm
      subst hxe
      have hfresh : decide (dotSeq x.dot > vv.getD (dotActor x.dot).toNat 0) = true :=
        decide_eq_true (by
          show _ < _
          have hnc' : ¬ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0 := hnc
          rw [UInt64.lt_iff_toNat_lt]
          rw [UInt64.le_iff_toNat_le] at hnc'
          omega)
      have hok0b : (decide (dotActor x.dot < vv.size.toUInt32) &&
          (decide (dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0) ||
            dotSeq x.dot - vv.getD (dotActor x.dot).toNat 0 == 1)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact hok0
      rw [hok0b, hfresh] at hrest
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hrest
      rcases hrest with hlt | hfr
      · left
        have := UInt32.lt_iff_toNat_lt.mp hlt
        rw [hNe] at this
        show (entries.toList.take count.toNat).length < entries.size
        omega
      · right
        rcases h3 hfr with hfalse | hex
        · cases hfalse
        · exact hex

end Oak.Stdlib.Crdt.SyncRefinement
