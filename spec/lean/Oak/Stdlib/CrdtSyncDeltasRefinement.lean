import Oak.Stdlib.CrdtSyncApplyRefinement

/-!
# Oak.Stdlib.CrdtSyncDeltasRefinement — receiving a deltas message

Over the extracted `sync_fits`, `sync_skip`, `sync_receive_deltas` and
`sync_receive_changes` of `stdlib/crdt_sync.oak`, forward: for a deltas message
whose bytes are the encoding of records (`msgOf lo hi rs`, what
`sync_send_changes` writes), arriving at a state `dots_valid` accepts and a log
with the invariant, `sync_receive_changes` returns, and what it returns is stated.

* `sync_fits_iff`: `sync_fits` answers `true` exactly when the record fits
  the state (`Fits`); with `sync_fits_spec` this is both directions.
* `Run cap s rs k q`: the records `rs` applied to `s` in order, each one
  that fits (`Fits`) by the relation `dots_apply_delta` is proved to meet
  (`Applied`), until one does not fit or the records end: `k` were applied
  and the state is `q`. `Run.stopped`: when `k` is not all of them, the
  record numbered `k` does not fit `q`. `Run.join`: when a dot names one
  event, `q` denotes the model's join of `s` with the deltas of the first
  `k` records, in order.
* `Received`: what `sync_receive_changes` returns for the records `todo` that are
  not below `seen` — `Full` with nothing changed when the first of them
  does not fit; otherwise a receipt, not `refused`, with `seen` advanced by
  the `k ≥ 1` records applied, the state a `Run` of `todo`, and a log with
  the invariant.
* `sync_receive_deltas_msg`: the outcome of `sync_receive_changes` on a deltas
  message in place is `Received` for the records from `seen` on; the
  records below `seen` are skipped.
* `sync_send_receive_deltas`: the same for the bytes `sync_send_changes` wrote.
* `Received.join`: the state after is the join with the deltas applied.
* Five kernel-checked instances: a later record that does not fit, a
  first record that does not fit, and three inputs outside the hypotheses
  (a record that adds and removes one entry, one dot under two keys, a
  state `dots_valid` refuses) on which the result is not the join.

`sync_receive_deltas_msg`, `sync_send_receive_deltas` and `Received.join`
inherit the `bv_decide` certificate axioms of `dotSeq_le`, `dot_inj` and
`dot_lt_seq` (`CrdtMergeRefinement.lean`) through `sync_apply_spec` and
`Applied.refines`; `sync_fits_iff` and the skip loop do not.

Not here: that every message `sync_scan` accepts is such an encoding
(`CrdtSyncCanonRefinement.lean`), the full-state path
(`sync_receive_state`, `sync_join`), and the per-actor bound on reachable
states.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.DotsMutatorRefinement
open Oak.Stdlib.Crdt.DotsAssignRefinement
open Oak.Stdlib.Crdt.VarintRefinement

/-! ## `sync_fits`, both directions -/

/-- The binary search of `sync_fits` is the loop of `dots_seek`. -/
theorem fits_search_eq (entries : Array Dotted) (entry : Dotted) (fuel : Nat) :
    ∀ lo hi : UInt32, sync_fits.loop2 entries entry lo hi fuel = dots_seek.loop1 entries entry lo hi fuel := by
  induction fuel with
  | zero => intro lo hi; rfl
  | succ fuel ih =>
    intro lo hi
    unfold sync_fits.loop2 dots_seek.loop1
    simp only [ih]

/-- The search of `sync_fits` on a sorted store: what it computes as
`frees` says whether the store holds the entry. -/
theorem fits_frees (entries : Array Dotted) (count : UInt32) (he : entries.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hsorted : EntriesSorted (entries.toList.take count.toNat))
    (x : Dotted) (fuel : Nat) (hf : count.toNat < fuel) :
    ∃ lo hi, sync_fits.loop2 entries x 0 count fuel = some (lo, hi) ∧
      (((decide (lo < count) && ((entries.getD lo.toNat default).key == x.key)) &&
          ((entries.getD lo.toNat default).dot == x.dot)) = true ↔ x ∈ entries.toList.take count.toNat) := by
  obtain ⟨a, hfind, _, hiff, _⟩ := dots_find_spec entries count he hcount hsorted x fuel hf
  obtain ⟨⟨lo, hi⟩, hl2⟩ := fits_search entries x fuel 0 count (by show count.toNat - 0 < fuel; omega)
  have hl3 := hl2
  rw [fits_search_eq] at hl3
  unfold dots_find dots_seek at hfind
  simp only [hl3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    and_true] at hfind
  refine ⟨lo, hi, hl2, ?_⟩
  rw [← hiff, ← hfind]
  by_cases hc : ((decide (lo < count) && ((entries.getD lo.toNat default).key == x.key)) &&
      ((entries.getD lo.toNat default).dot == x.dot)) = true
  · rw [if_pos hc]
    refine ⟨fun _ => ?_, fun _ => hc⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact UInt32.lt_iff_toNat_lt.mp hc.1.1
  · rw [if_neg hc]
    exact ⟨fun h => absurd h hc, fun h => absurd h (Nat.lt_irrefl _)⟩

/-- The loop of `sync_fits` on removed entries that are in place, over a
sorted store: it ends `ok` exactly when every removed dot is in the vector,
and then it ends with `frees` exactly when the store holds one of the
removed entries. -/
theorem fits_loop_iff (src : Array UInt8) (hs : src.size < 2 ^ 32) (entries : Array Dotted) (count : UInt32)
    (vv : Array UInt64) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (hsorted : EntriesSorted (entries.toList.take count.toNat)) (removed : UInt64) :
    ∀ (ds : List Dotted) (fuel : Nat) (at_ : UInt32) (ok frees : Bool) (j : UInt64),
    at_ ≠ 0 → At src at_.toNat (ds.flatMap encEntry) → j.toNat + ds.length = removed.toNat →
    ds.length + count.toNat + 14 ≤ fuel →
    ∃ at' ok' frees' j', sync_fits.loop1 entries count vv src at_ ok frees removed j fuel =
        some (at', ok', frees', j') ∧
      (ok' = true ↔ ok = true ∧ ∀ x, x ∈ ds →
        (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0) ∧
      (ok' = true → (frees' = true ↔ frees = true ∨ ∃ x, x ∈ ds ∧ x ∈ entries.toList.take count.toNat)) := by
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
    refine ⟨at_, ok, frees, j, rfl, ⟨fun h => ⟨h, fun x hx => by cases hx⟩, fun h => h.1⟩, fun _ => ?_⟩
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun ⟨x, hx, _⟩ => by cases hx)⟩
  | cons x ds ih =>
    intro fuel at_ ok frees j hat h hj hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases ok with
    | false =>
      unfold sync_fits.loop1
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨at_, false, frees, j, rfl, ⟨fun h => (by cases h), fun h => (by cases h.1)⟩, fun h => (by cases h)⟩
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
          decide (dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0)) = true ↔
          (dotActor x.dot).toNat < vv.size ∧ dotSeq x.dot ≤ vv.getD (dotActor x.dot).toNat 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, hN]
      unfold sync_fits.loop1
      simp only [hcd, Bool.and_self, ↓reduceIte, sync_item_eq src at_ f (by omega), hit, Option.bind_eq_bind,
        Option.bind_some, actorOf_toUInt32, dseq_eq, sync_entry_eq, hef]
      cases frees with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        obtain ⟨at', ok', frees', j', hl, h1, h3⟩ := ih f nx _ true (j + 1) hnx' h2 (by omega) (by omega)
        refine ⟨at', ok', frees', j', hl, ⟨fun hh => ?_, fun hh => ?_⟩, fun hh => ?_⟩
        · obtain ⟨ha, hb⟩ := h1.mp hh
          refine ⟨by trivial, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hok2.mp ha
          · exact hb y hy
        · exact h1.mpr ⟨hok2.mpr (hh.2 x List.mem_cons_self), fun y hy => hh.2 y (List.mem_cons_of_mem x hy)⟩
        · exact ⟨fun _ => Or.inl (by trivial), fun _ => (h3 hh).mpr (Or.inl rfl)⟩
      | false =>
        obtain ⟨lo, hi, hl2, hfr⟩ := fits_frees entries count he hcount hsorted x f (by omega)
        simp only [Bool.not_false, ↓reduceIte, hl2, Option.pure_def, Option.bind_some]
        obtain ⟨at', ok', frees', j', hl, h1, h3⟩ := ih f nx _ _ (j + 1) hnx' h2 (by omega) (by omega)
        refine ⟨at', ok', frees', j', hl, ⟨fun hh => ?_, fun hh => ?_⟩, fun hh => ?_⟩
        · obtain ⟨ha, hb⟩ := h1.mp hh
          refine ⟨by trivial, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hok2.mp ha
          · exact hb y hy
        · exact h1.mpr ⟨hok2.mpr (hh.2 x List.mem_cons_self), fun y hy => hh.2 y (List.mem_cons_of_mem x hy)⟩
        · rw [h3 hh, hfr]
          constructor
          · rintro (hx | ⟨y, hy1, hy2⟩)
            · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
            · exact Or.inr ⟨y, List.mem_cons_of_mem x hy1, hy2⟩
          · rintro (hx | ⟨y, hy1, hy2⟩)
            · cases hx
            · rcases List.mem_cons.mp hy1 with rfl | hy1
              · exact Or.inl hy2
              · exact Or.inr ⟨y, hy1, hy2⟩

/-- **`sync_fits` decides `Fits`.** For a record in place and a state
whose entries are sorted (`dots_valid` checks it), `sync_fits` returns,
writes nothing, and answers `true` exactly when the record fits: its
removed dots are in the vector, its new dot is in the vector or the one
after it, and a new entry has a slot, free or freed. -/
theorem sync_fits_iff (src : Array UInt8) (hs : src.size < 2 ^ 32) (start : UInt32) (hstart : start ≠ 0)
    (r : Rec) (hr : r.size < 2 ^ 32) (hat : At src start.toNat (encRec r)) (entries : Array Dotted)
    (count : UInt32) (vv : Array UInt64) (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32)
    (hcount : count.toNat ≤ entries.size) (hsorted : EntriesSorted (entries.toList.take count.toNat))
    (fuel : Nat) (hf : r.size + count.toNat + 15 ≤ fuel) :
    ∃ b, sync_fits entries count vv src start fuel = some (b, entries, vv) ∧
      (b = true ↔ Fits (liveOf entries count vv []) entries.size r) := by
  obtain ⟨b, hb, hsound⟩ := sync_fits_spec src hs start hstart r hr hat entries count vv he hv hcount fuel hf
  refine ⟨b, hb, hsound, fun hF => ?_⟩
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
  unfold sync_fits at hb
  simp only [enc_get_eq src start fuel (by omega), hg, Option.bind_eq_bind, Option.bind_some, hlv] at hb
  cases hl : r.live with
  | none =>
    have hent : r.entries = r.dead := by simp [Rec.entries, hl]
    have hsize : r.dead.length = r.size := by simp [Rec.size, hl]
    rw [hent] at h2
    obtain ⟨at', ok', frees', j', hloop, h1, _⟩ := fits_loop_iff src hs entries count vv he hv hcount hsorted
      (headOf r >>> (1 : UInt64)) r.dead fuel nx true false 0 hnx' h2 (by rw [h00, hrem]; omega) (by omega)
    simp only [hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some, hloop,
      Option.some.injEq, Prod.mk.injEq, and_true] at hb
    rw [← hb, h1.mpr ⟨rfl, hF.dead⟩]
    rfl
  | some e =>
    have hent : r.entries = e :: r.dead := by simp [Rec.entries, hl]
    have hsize : r.dead.length + 1 = r.size := by simp [Rec.size, hl]; omega
    rw [hent, List.flatMap_cons, At_append] at h2
    obtain ⟨n1, hit, hn1⟩ := itemAt_at src hs nx hnx' e h2.1
    have hpe := encEntry_pos e
    have hn1' : n1 ≠ 0 := ne_zero_of_pos n1 (by omega)
    have h3' := h2.2
    rw [← hn1] at h3'
    obtain ⟨hla, hlv2⟩ := hF.live e hl
    have hok0 : (decide (dotActor e.dot < vv.size.toUInt32) &&
        (decide (dotSeq e.dot ≤ vv.getD (dotActor e.dot).toNat 0) ||
          dotSeq e.dot - vv.getD (dotActor e.dot).toNat 0 == 1)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt32.lt_iff_toNat_lt, hN]
      exact ⟨hla, hlv2⟩
    obtain ⟨at', ok', frees', j', hloop, h1, h3⟩ := fits_loop_iff src hs entries count vv he hv hcount hsorted
      (headOf r >>> (1 : UInt64)) r.dead fuel n1 true false 0 hn1' h3' (by rw [h00, hrem]; omega) (by omega)
    have hok' : ok' = true := h1.mpr ⟨rfl, hF.dead⟩
    simp only [hl, Option.isSome_some, ↓reduceIte, sync_item_eq src nx fuel (by omega), hit, Option.pure_def,
      Option.bind_some, actorOf_toUInt32, dseq_eq, hok0, hloop, Option.some.injEq, Prod.mk.injEq, and_true] at hb
    rw [← hb, hok']
    simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hcov : dotSeq e.dot ≤ vv.getD (dotActor e.dot).toNat 0
    · left; left
      show ¬ _ < _
      rw [UInt64.lt_iff_toNat_lt]
      rw [UInt64.le_iff_toNat_le] at hcov
      omega
    · rcases hF.room e hl hcov with hlt | hex
      · left; right
        have hlt' : (entries.toList.take count.toNat).length < entries.size := hlt
        rw [UInt32.lt_iff_toNat_lt, hNe]
        omega
      · right
        exact ((h3 hok').mpr (Or.inr hex))

/-! ## The records of a message applied in order -/

/-- The delta a record carries, as a state of the model. -/
def Rec.delta (r : Rec) : DotStore UInt64 := deltaOf r.live.isSome (r.live.getD default) r.dead

/-- **The records `rs` applied to `s` in order**, in storage for `cap`
entries: each record that fits is applied (`Applied`, the relation
`dots_apply_delta` meets), until one does not fit or the records end. `k`
records were applied and the state is `q`. -/
inductive Run (cap : Nat) : DotsState → List Rec → Nat → DotsState → Prop where
  | done (s : DotsState) : Run cap s [] 0 s
  | stop (s : DotsState) (r : Rec) (rs : List Rec) : ¬ Fits s cap r → Run cap s (r :: rs) 0 s
  | step (s p q : DotsState) (r : Rec) (rs : List Rec) (k : Nat) : Fits s cap r →
      Applied s r.live.isSome (r.live.getD default) r.dead p → Run cap p rs k q → Run cap s (r :: rs) (k + 1) q

theorem Run.le {cap : Nat} {s q : DotsState} {rs : List Rec} {k : Nat} (h : Run cap s rs k q) :
    k ≤ rs.length := by
  induction h with
  | done => exact Nat.le_refl _
  | stop => exact Nat.zero_le _
  | step _ _ _ _ _ _ _ _ _ ih => simp only [List.length_cons]; omega

/-- A run whose first record fits applied it. -/
theorem Run.pos {cap : Nat} {s q : DotsState} {r : Rec} {rs : List Rec} {k : Nat}
    (h : Run cap s (r :: rs) k q) (hF : Fits s cap r) : 0 < k := by
  cases h with
  | stop _ _ _ hn => exact absurd hF hn
  | step => exact Nat.succ_pos _

/-- A run keeps what `dots_valid` checks, and the vector's length. -/
theorem Run.checked {cap : Nat} {s q : DotsState} {rs : List Rec} {k : Nat} (h : Run cap s rs k q)
    (c : DotsChecked s) : DotsChecked q ∧ q.vv.size = s.vv.size := by
  induction h with
  | done => exact ⟨c, rfl⟩
  | stop => exact ⟨c, rfl⟩
  | step _ _ _ _ _ _ _ hA _ ih =>
    obtain ⟨h1, h2⟩ := ih hA.checked
    exact ⟨h1, by rw [h2, hA.vv_size]⟩

/-- **Where a run stopped.** When not every record was applied, the record
numbered `k` is the first that did not fit, and it does not fit the state
the run left. -/
theorem Run.stopped {cap : Nat} {s q : DotsState} {rs : List Rec} {k : Nat} (h : Run cap s rs k q)
    (hk : k < rs.length) : ∃ r, rs[k]? = some r ∧ ¬ Fits q cap r := by
  induction h with
  | done => simp at hk
  | stop _ r _ hn => exact ⟨r, rfl, hn⟩
  | step _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    obtain ⟨r, hr, hn⟩ := ih hk
    exact ⟨r, by simpa using hr, hn⟩

/-- Every entry of the list has the key `κ` gives its dot: a dot names one
event. -/
def Keyed (κ : UInt64 → UInt64) (l : List Dotted) : Prop := ∀ e, e ∈ l → e.key = κ e.dot

/-- **A run is the model's join with the deltas applied, in order**, when
a dot names one event: every entry of the state and of the records has the
key that one function `κ` gives its dot, and no record lists its new entry
as removed (the conditions of `Applied.refines`, for the whole run). -/
theorem Run.join {cap : Nat} {s q : DotsState} {rs : List Rec} {k : Nat} (h : Run cap s rs k q)
    (κ : UInt64 → UInt64) (hs : Keyed κ s.entries)
    (hrs : ∀ r, r ∈ rs → Keyed κ r.entries ∧ ∀ x, r.live = some x → ¬ x ∈ r.dead) :
    dotsOf q = (rs.take k).foldl (fun d r => DotStore.join d r.delta) (dotsOf s) ∧ Keyed κ q.entries := by
  induction h with
  | done => exact ⟨rfl, hs⟩
  | stop => exact ⟨rfl, hs⟩
  | step s p q r rs k hF hA _ ih =>
    obtain ⟨hkr, hld⟩ := hrs r List.mem_cons_self
    have hlivemem : ∀ x, r.live = some x → x ∈ r.entries := by
      intro x hx; simp [Rec.entries, hx]
    have hdeadmem : ∀ x, x ∈ r.dead → x ∈ r.entries := by
      intro x hx; simp [Rec.entries, hx]
    have hsome : r.live.isSome = true → r.live = some (r.live.getD default) := by
      intro hsm
      cases hl : r.live with
      | none => rw [hl] at hsm; cases hsm
      | some x => rfl
    have hp : Keyed κ p.entries := by
      intro e he
      rcases (hA.entries e).mp he with ⟨h1, _⟩ | ⟨hFr, rfl⟩
      · exact hs e h1
      · exact hkr _ (hlivemem _ (hsome hFr.1))
    have hj : dotsOf p = DotStore.join (dotsOf s) r.delta := by
      refine hA.refines (fun hsm => (hF.live _ (hsome hsm)).1) (fun hsm e he hd => ?_) (fun e he x hx hd => ?_)
        (fun hsm => hld _ (hsome hsm))
      · rw [hs e he, hkr _ (hlivemem _ (hsome hsm)), hd]
      · rw [hs e he, hkr x (hdeadmem x hx), hd]
    obtain ⟨ih1, ih2⟩ := ih hp (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
    exact ⟨by rw [ih1, List.take_succ_cons, List.foldl_cons, hj], ih2⟩

/-! ## Walking the records, forward -/

theorem skip_loop_some (src : Array UInt8) (items : UInt64) (fuel : Nat) :
    ∀ (at_ : UInt32) (j : UInt64), items.toNat - j.toNat + 12 ≤ fuel →
    ∃ res, sync_skip.loop1 src at_ items j fuel = some res := by
  induction fuel with
  | zero => intro _ _ hf; omega
  | succ fuel ih =>
    intro at_ j hf
    unfold sync_skip.loop1
    by_cases hlt : j.toNat < items.toNat
    · have hcd : decide (j < items) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hlt)
      have hilt := items.toNat_lt
      have hj1 := toNat_succ64 j (by omega)
      simp only [hcd, ↓reduceIte, sync_item_eq src at_ fuel (by omega), Option.bind_eq_bind, Option.bind_some]
      exact ih _ _ (by omega)
    · have hcd : decide (j < items) = false :=
        decide_eq_false (fun hh => hlt (UInt64.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      exact ⟨_, rfl⟩

/-- **`sync_skip` returns, at the end of the record.** -/
theorem sync_skip_eq (src : Array UInt8) (start : UInt32) (fuel : Nat)
    (hf : itemsOf (getV src start).value + 13 ≤ fuel) : sync_skip src start fuel = some (recEnd src start) := by
  have hex : ∃ p, sync_skip src start fuel = some p := by
    unfold sync_skip
    simp only [enc_get_eq src start fuel (by omega), Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    obtain ⟨⟨a, b⟩, hl⟩ := skip_loop_some src
      (((getV src start).value >>> (1 : UInt64)) + ((getV src start).value &&& (1 : UInt64))) fuel
      (getV src start).next 0 (by
        have h00 : (0 : UInt64).toNat = 0 := rfl
        have : (((getV src start).value >>> (1 : UInt64)) + ((getV src start).value &&& (1 : UInt64))).toNat =
          itemsOf (getV src start).value := rfl
        omega)
    rw [hl]
    exact ⟨_, rfl⟩
  obtain ⟨p, hp⟩ := hex
  rw [hp, sync_skip_some src start fuel p hp]

theorem encRecs_append (a b : List Rec) : encRecs (a ++ b) = encRecs a ++ encRecs b := by
  unfold encRecs; rw [List.flatMap_append]

/-- The skip loop of `sync_receive_deltas`, forward: the records below
`seen` are passed over, and the position is the one after them. -/
theorem receive_fwd1 (src : Array UInt8) (hs : src.size < 2 ^ 32) (seen : UInt64) :
    ∀ (rs : List Rec) (fuel : Nat) (at_ : UInt32) (seq : UInt64),
    at_ ≠ 0 → At src at_.toNat (encRecs rs) → seq.toNat + rs.length = seen.toNat →
    (∀ r ∈ rs, 0 < r.size ∧ r.size < 2 ^ 32) → slen rs + 14 ≤ fuel →
    ∃ at', sync_receive_deltas.loop1 seen src at_ seq fuel = some (at', seen) ∧
      at'.toNat = at_.toNat + (encRecs rs).length := by
  intro rs
  induction rs with
  | nil =>
    intro fuel at_ seq _ _ hseq _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsn : seq = seen := UInt64.toNat.inj (by simpa using hseq)
    subst hsn
    unfold sync_receive_deltas.loop1
    have hcd : decide (seq < seq) = false := decide_eq_false (UInt64.lt_irrefl _)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    exact ⟨at_, rfl, by simp [encRecs]⟩
  | cons r rs ih =>
    intro fuel at_ seq hat h hseq hall hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hr0, hrs⟩ := hall r (List.mem_cons_self ..)
    rw [encRecs_cons, At_append] at h
    simp only [List.length_cons, slen] at hseq hf
    have hslt := seen.toNat_lt
    have hcd : decide (seq < seen) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
    have hs1 := toNat_succ64 seq (by omega)
    obtain ⟨hra, hend⟩ := recAt_at src hs at_ hat r hrs h.1
    have hitems : itemsOf (getV src at_).value = r.size := by rw [← recAt_size, hra]
    have hpos := encRec_pos r
    have h2 : At src (recEnd src at_).toNat (encRecs rs) := by rw [hend]; exact h.2
    obtain ⟨at', hl, hat'⟩ := ih f (recEnd src at_) (seq + 1) (ne_zero_of_pos _ (by omega)) h2 (by omega)
      (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) (by omega)
    refine ⟨at', ?_, by rw [hat', hend, encRecs_cons, List.length_append]; omega⟩
    unfold sync_receive_deltas.loop1
    simp only [hcd, ↓reduceIte, sync_skip_eq src at_ f (by omega), Option.bind_eq_bind, Option.bind_some, hl]

/-- **The apply loop of `sync_receive_deltas`, forward.** On records in
place, a state `dots_valid` accepts and a log with the invariant and
sequence numbers left: the loop returns; it applied `k` records, a `Run`
of the records from the state it was given; the counter moved by `k`; and
the log has the invariant, its `next` moved by at most `k`. -/
theorem receive_fwd2 (src : Array UInt8) (hs : src.size < 2 ^ 32) (head : SyncHead) :
    ∀ (rs : List Rec) (fuel : Nat) (entries : Array Dotted) (vv : Array UInt64) (slots : Array SyncSlot)
      (at_ : UInt32) (seq : UInt64) (count : UInt32) (grown : SyncLog) (m : Model),
    at_ ≠ 0 → At src at_.toNat (encRecs rs) → seq.toNat + rs.length = head.hi.toNat →
    (∀ r ∈ rs, 0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32) →
    entries.size < 2 ^ 32 → vv.size < 2 ^ 32 → count.toNat ≤ entries.size →
    DotsChecked (liveOf entries count vv []) → Refines slots grown m → m.next + rs.length ≤ 2 ^ 63 - 1 →
    slen rs + entries.size + slots.size + 17 ≤ fuel →
    ∃ (k : Nat) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot) (at' : UInt32)
      (seq' : UInt64) (count' : UInt32) (grown' : SyncLog) (more' : Bool) (m' : Model),
      sync_receive_deltas.loop2 entries vv slots src head at_ seq count grown true fuel =
        some (out, out_vv, out_slots, at', seq', count', grown', more') ∧
      seq'.toNat = seq.toNat + k ∧ out.size = entries.size ∧ out_vv.size = vv.size ∧
      out_slots.size = slots.size ∧ count'.toNat ≤ entries.size ∧
      Run entries.size (liveOf entries count vv []) rs k (liveOf out count' out_vv []) ∧
      Refines out_slots grown' m' ∧ m.next ≤ m'.next ∧ m'.next ≤ m.next + k := by
  intro rs
  induction rs with
  | nil =>
    intro fuel entries vv slots at_ seq count grown m _ _ hseq _ _ _ hcount _ href _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsn : seq = head.hi := UInt64.toNat.inj (by simpa using hseq)
    have hcd : decide (seq < head.hi) = false := decide_eq_false (by rw [hsn]; exact UInt64.lt_irrefl _)
    refine ⟨0, entries, vv, slots, at_, seq, count, grown, true, m, ?_, rfl, rfl, rfl, rfl, hcount, Run.done _,
      href, Nat.le_refl _, Nat.le_refl _⟩
    unfold sync_receive_deltas.loop2
    simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
  | cons r rs ih =>
    intro fuel entries vv slots at_ seq count grown m hat h hseq hall he hv hcount c href hbound hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hr0, hrok, hrs⟩ := hall r (List.mem_cons_self ..)
    rw [encRecs_cons, At_append] at h
    simp only [List.length_cons, slen] at hseq hbound hf
    have hhlt := head.hi.toNat_lt
    have hcd : decide (seq < head.hi) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))
    have hs1 := toNat_succ64 seq (by omega)
    obtain ⟨b, hfits, hb⟩ := sync_fits_iff src hs at_ hat r hrs h.1 entries count vv he hv hcount
      c.1.entries_sorted f (by omega)
    unfold sync_receive_deltas.loop2
    simp only [hcd, Bool.and_self, ↓reduceIte, Option.bind_eq_bind, hfits, Option.bind_some]
    cases b with
    | false =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      refine ⟨0, entries, vv, slots, at_, seq, count, grown, false, m, ?_, rfl, rfl, rfl, rfl, hcount,
        Run.stop _ _ _ (fun hF => by have := hb.mpr hF; cases this), href, Nat.le_refl _, Nat.le_refl _⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some]
      unfold sync_receive_deltas.loop2
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
    | true =>
      have hF := hb.mp rfl
      obtain ⟨step, o1, v1, happ, hsz1, hc1, hnext, hA, _⟩ := sync_apply_spec src hs at_ hat r hrs h.1 entries
        count vv he hcount c hF f (by omega)
      have hv1 : v1.size = vv.size := hA.vv_size
      have hpos := encRec_pos r
      have hnz : step.next ≠ 0 := ne_zero_of_pos _ (by omega)
      have h2 : At src step.next.toNat (encRecs rs) := by rw [hnext]; exact h.2
      have hrest : ∀ r' ∈ rs, 0 < r'.size ∧ r'.ok = true ∧ r'.size < 2 ^ 32 :=
        fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')
      simp only [↓reduceIte, happ, Option.bind_some]
      by_cases hch : step.changed = true
      · obtain ⟨hra, _⟩ := recAt_at src hs at_ hat r hrs h.1
        obtain ⟨kk, log', s1, hrelog, hrefk, _, hszk, _, _⟩ := sync_relog_ok href src at_ (by rw [hra]; exact hr0)
          (by rw [hra]; exact hrok) (by omega) f (by omega)
        have hmn : ((m.record (recAt src at_)).trim kk).next = m.next + 1 := rfl
        obtain ⟨k, out, out_vv, out_slots, at', seq', count', grown', more', m', hl, e1, e2, e3, e4, e5, hrun, e6,
          e7, e8⟩ := ih f o1 v1 s1 step.next (seq + 1) step.count log' _ hnz h2 (by omega) hrest (by omega)
          (by omega) (by omega) hA.checked hrefk (by rw [hmn]; omega) (by rw [hsz1, hszk]; omega)
        rw [hmn] at e7 e8
        rw [hsz1] at hrun
        refine ⟨k + 1, out, out_vv, out_slots, at', seq', count', grown', more', m', ?_, by omega, by omega,
          by omega, by omega, by omega, Run.step _ _ _ _ _ _ hF hA hrun, e6, by omega, by omega⟩
        simp only [hch, ↓reduceIte, hrelog, Option.bind_some, Option.pure_def, hl]
      · have hch' := eq_false_of_ne_true hch
        obtain ⟨k, out, out_vv, out_slots, at', seq', count', grown', more', m', hl, e1, e2, e3, e4, e5, hrun, e6,
          e7, e8⟩ := ih f o1 v1 slots step.next (seq + 1) step.count grown m hnz h2 (by omega) hrest (by omega)
          (by omega) (by omega) hA.checked href (by omega) (by rw [hsz1]; omega)
        rw [hsz1] at hrun
        refine ⟨k + 1, out, out_vv, out_slots, at', seq', count', grown', more', m', ?_, by omega, by omega,
          by omega, by omega, by omega, Run.step _ _ _ _ _ _ hF hA hrun, e6, by omega, by omega⟩
        simp only [hch', Bool.false_eq_true, ↓reduceIte, Option.bind_some, Option.pure_def, hl]

/-! ## `sync_receive_deltas` and `sync_receive_changes`, forward -/

/-- `sync_receive_deltas` on records in place: `pre` are the records below
`seen`, `r :: rest` the ones from `seen` on. -/
theorem receive_deltas_fwd (src : Array UInt8) (hs : src.size < 2 ^ 32) (head : SyncHead) (pre : List Rec)
    (r : Rec) (rest : List Rec) (entries : Array Dotted) (count : UInt32) (vv : Array UInt64)
    (slots : Array SyncSlot) (log : SyncLog) (seen : UInt64) (m : Model) (fuel : Nat) (hat0 : head.at_ ≠ 0)
    (hat : At src head.at_.toNat (encRecs (pre ++ r :: rest))) (hpre : head.lo.toNat + pre.length = seen.toNat)
    (htodo : seen.toNat + (rest.length + 1) = head.hi.toNat)
    (hall : ∀ x ∈ pre ++ r :: rest, 0 < x.size ∧ x.ok = true ∧ x.size < 2 ^ 32)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv [])) (href : Refines slots log m)
    (hbound : m.next + (rest.length + 1) ≤ 2 ^ 63 - 1)
    (hf : slen (pre ++ r :: rest) + entries.size + slots.size + 17 ≤ fuel) :
    (¬ Fits (liveOf entries count vv []) entries.size r ∧
      sync_receive_deltas entries count vv slots log seen src head fuel = some (.Err .Full, entries, vv, slots)) ∨
    ∃ (k : Nat) (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot)
      (m' : Model),
      sync_receive_deltas entries count vv slots log seen src head fuel = some (.Ok rc, out, out_vv, out_slots) ∧
      0 < k ∧ rc.seen.toNat = seen.toNat + k ∧ rc.refused = false ∧ out.size = entries.size ∧
      out_vv.size = vv.size ∧ out_slots.size = slots.size ∧ rc.count.toNat ≤ entries.size ∧
      Run entries.size (liveOf entries count vv []) (r :: rest) k (liveOf out rc.count out_vv []) ∧
      Refines out_slots rc.log m' ∧ m.next ≤ m'.next ∧ m'.next ≤ m.next + k := by
  rw [encRecs_append, At_append] at hat
  have hsl := slen_append pre (r :: rest)
  have hsl2 : slen (r :: rest) = r.size + slen rest := rfl
  obtain ⟨at1, hl1, hat1⟩ := receive_fwd1 src hs seen pre fuel head.at_ head.lo hat0 hat.1 hpre
    (fun x hx => ⟨(hall x (List.mem_append_left _ hx)).1, (hall x (List.mem_append_left _ hx)).2.2⟩) (by omega)
  have hp0 := pos_of_ne_zero _ hat0
  have hat1' : at1 ≠ 0 := ne_zero_of_pos _ (by omega)
  have h2 : At src at1.toNat (encRecs (r :: rest)) := by rw [hat1]; exact hat.2
  have hall2 : ∀ x ∈ r :: rest, 0 < x.size ∧ x.ok = true ∧ x.size < 2 ^ 32 :=
    fun x hx => hall x (List.mem_append_right _ hx)
  obtain ⟨hr0, hrok, hrs⟩ := hall2 r List.mem_cons_self
  have h2' := h2
  rw [encRecs_cons, At_append] at h2'
  obtain ⟨b, hfits, hb⟩ := sync_fits_iff src hs at1 hat1' r hrs h2'.1 entries count vv he hv hcount
    c.1.entries_sorted fuel (by omega)
  unfold sync_receive_deltas
  simp only [hl1, hfits, Option.bind_eq_bind, Option.bind_some]
  cases b with
  | false =>
    left
    exact ⟨fun hF => (by have := hb.mpr hF; cases this), rfl⟩
  | true =>
    right
    obtain ⟨k, out, out_vv, out_slots, at', seq', count', grown', more', m', hl, e1, e2, e3, e4, e5, hrun, e6, e7,
      e8⟩ := receive_fwd2 src hs head (r :: rest) fuel entries vv slots at1 seen count log m hat1' h2 htodo hall2
      he hv hcount c href hbound (by omega)
    refine ⟨k, ⟨count', grown', seq', false⟩, out, out_vv, out_slots, m', ?_, hrun.pos (hb.mp rfl), e1, rfl, e2,
      e3, e4, e5, hrun, e6, e7, e8⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl, Option.bind_some, Option.pure_def]

/-- **What `sync_receive_changes` returns for the records `todo` that are not
below `seen`**, from the state `entries[0:count]`, `vv` and a log that
refines `m`.

* `Full`, with the state, the vector, the slots and the scratch as given,
  when the first of them does not fit (`Fits`).
* Otherwise a receipt, not `refused`: `k ≥ 1` records were applied, `seen`
  advanced by `k`, the storage kept its sizes, the state is a `Run` of
  `todo` — each applied record `Applied` in turn, stopping at the first
  that does not fit — and the log has the invariant, its `next` moved by
  at most `k`. -/
def Received (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot) (m : Model)
    (seen : UInt64) (todo : List Rec) (scratch : Array Dotted) (scratch_vv : Array UInt64)
    (res : Option (Result_SyncReceipt_Error × Array Dotted × Array UInt64 × Array SyncSlot × Array Dotted ×
      Array UInt64)) : Prop :=
  (∃ r rest, todo = r :: rest ∧ ¬ Fits (liveOf entries count vv []) entries.size r ∧
    res = some (.Err .Full, entries, vv, slots, scratch, scratch_vv)) ∨
  ∃ (k : Nat) (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot)
    (m' : Model),
    res = some (.Ok rc, out, out_vv, out_slots, scratch, scratch_vv) ∧ 0 < k ∧
    rc.seen.toNat = seen.toNat + k ∧ rc.refused = false ∧ out.size = entries.size ∧ out_vv.size = vv.size ∧
    out_slots.size = slots.size ∧ rc.count.toNat ≤ entries.size ∧
    Run entries.size (liveOf entries count vv []) todo k (liveOf out rc.count out_vv []) ∧
    Refines out_slots rc.log m' ∧ m.next ≤ m'.next ∧ m'.next ≤ m.next + k

/-- **`sync_receive_changes` on a deltas message that is the encoding of
records.** The bytes are exactly `msgOf lo hi rs`, with `hi - lo` records,
each holding an entry and one `sync_delta_ok` accepts, every dot naming an
actor of the receiver's vector. The receiver's state is one `dots_valid`
accepts, held without a cloud, with `count` inside the storage; its log has
the invariant; `lo ≤ seen < hi`; and the log has sequence numbers left for
the records from `seen` on (otherwise the answer is `Overflow`). Then
`sync_receive_changes` returns, for every fuel from the stated bound on, and what
it returns is `Received` for the records from `seen` on: the `seen - lo`
records below `seen` are skipped. -/
theorem sync_receive_deltas_msg (src : Array UInt8) (lo hi : UInt64) (rs : List Rec)
    (hsz : src.size = (msgOf lo hi rs).length) (hs : src.size < 2 ^ 32) (hat : At src 0 (msgOf lo hi rs))
    (hmax : hi.toNat ≤ 2 ^ 63 - 1) (hn : rs.length = hi.toNat - lo.toNat)
    (hall : ∀ r ∈ rs, 0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32)
    (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot) (log : SyncLog)
    (seen : UInt64) (scratch : Array Dotted) (scratch_vv : Array UInt64) (m : Model)
    (hranged : rs.all (rangedRec vv.size.toUInt32) = true)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv [])) (href : Refines slots log m)
    (hlo : lo.toNat ≤ seen.toNat) (hhi : seen.toNat < hi.toNat)
    (hbound : m.next + (hi.toNat - seen.toNat) ≤ 2 ^ 63 - 1) (fuel : Nat)
    (hf : slen rs + entries.size + slots.size + 17 ≤ fuel) :
    Received entries count vv slots m seen (rs.drop (seen.toNat - lo.toNat)) scratch scratch_vv
      (sync_receive_changes entries count vv slots log seen src scratch scratch_vv fuel) := by
  obtain ⟨at_, hat1, _, hscan⟩ := sync_scan_msg src lo hi rs vv.size.toUInt32 hsz hs hat (by omega) hmax hn hall
    fuel (by omega)
  rw [hranged] at hscan
  simp only [↓reduceIte] at hscan
  have hrecs : At src at_.toNat (encRecs rs) := by
    unfold msgOf at hat
    rw [At_append] at hat
    have h2 := hat.2
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h2
    have : at_.toNat = 2 + (encV lo).length + (encV hi).length := by rw [hat1]; rfl
    rw [this]; exact h2
  have hat0 : at_ ≠ 0 := ne_zero_of_pos _ (by rw [hat1]; unfold msgAt; omega)
  obtain ⟨r, rest, htd⟩ : ∃ r rest, rs.drop (seen.toNat - lo.toNat) = r :: rest := by
    cases hdr : rs.drop (seen.toNat - lo.toNat) with
    | nil =>
      have := congrArg List.length hdr
      rw [List.length_drop] at this
      simp at this
      omega
    | cons r rest => exact ⟨r, rest, rfl⟩
  have hlen : rest.length + 1 = rs.length - (seen.toNat - lo.toNat) := by
    have := congrArg List.length htd
    rw [List.length_drop] at this
    simp only [List.length_cons] at this
    omega
  have hsplit : rs.take (seen.toNat - lo.toNat) ++ r :: rest = rs := by rw [← htd, List.take_append_drop]
  have hN := size_toUInt32 slots href.size
  have hNe := size_toUInt32 entries he
  have hnx := href.next
  have hM : SYNC_SEQ_MAX.toNat = 2 ^ 63 - 1 := rfl
  have hg1 : decide (count > entries.size.toUInt32) = false :=
    decide_eq_false (by show ¬ _ < _; rw [UInt32.lt_iff_toNat_lt, hNe]; omega)
  have hg2 : decide (log.slots > slots.size.toUInt32) = false :=
    decide_eq_false (by show ¬ _ < _; rw [UInt32.lt_iff_toNat_lt, hN]; have := href.fits; omega)
  have hg3 : decide (lo > seen) = false :=
    decide_eq_false (by show ¬ _ < _; rw [UInt64.lt_iff_toNat_lt]; omega)
  have hg4 : decide (hi ≤ seen) = false := decide_eq_false (by rw [UInt64.le_iff_toNat_le]; omega)
  have hg5 : decide (log.next ≥ SYNC_SEQ_MAX) = false :=
    decide_eq_false (by show ¬ _ ≤ _; rw [UInt64.le_iff_toNat_le, hnx, hM]; omega)
  have hsub : (hi - seen).toNat = hi.toNat - seen.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have hsub2 : (SYNC_SEQ_MAX - log.next).toNat = 2 ^ 63 - 1 - m.next := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hnx, hM]; omega), hnx, hM]
  have hg6 : decide (hi - seen > SYNC_SEQ_MAX - log.next) = false :=
    decide_eq_false (by show ¬ _ < _; rw [UInt64.lt_iff_toNat_lt, hsub, hsub2]; omega)
  have hk : (ENC_SYNC_DELTAS == ENC_SYNC_STATE) = false := by decide
  have hres := receive_deltas_fwd src hs ⟨ENC_SYNC_DELTAS, lo, hi, at_, ⟨0, 0, 0, 0⟩⟩
    (rs.take (seen.toNat - lo.toNat)) r rest entries count vv slots log seen m fuel hat0
    (by rw [hsplit]; exact hrecs)
    (by show lo.toNat + _ = _; rw [List.length_take]; omega) (by show _ = hi.toNat; omega)
    (by rw [hsplit]; exact hall) he hv hcount c href (by omega) (by rw [hsplit]; exact hf)
  unfold sync_receive_changes
  rw [htd]
  rcases hres with ⟨hnF, hres⟩ | ⟨k, rc, out, out_vv, out_slots, m', hres, hrest⟩
  · simp only [hscan, hg1, hg2, hg3, hg4, hg5, hg6, hk, hres, Bool.or_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact Or.inl ⟨r, rest, rfl, hnF, rfl⟩
  · simp only [hscan, hg1, hg2, hg3, hg4, hg5, hg6, hk, hres, Bool.or_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact Or.inr ⟨k, rc, out, out_vv, out_slots, m', rfl, hrest⟩

theorem At_of_toList (src : Array UInt8) (L : List UInt8) (h : src.toList = L) : At src 0 L := by
  subst h
  refine ⟨by simp, fun j hj => ?_⟩
  rw [Nat.zero_add]
  exact toList_getElem? src 0 j (by simpa using hj)

/-- **`sync_send_changes` → `sync_receive_changes`: the receiver joins what was logged.**
The sender's log has the invariant and fills its storage, `acked` is inside
it, and `sync_send_changes` wrote a message (`sent`). The receiver's state is one
`dots_valid` accepts, without a cloud, its log has the invariant, every dot
sent names an actor of its vector, `acked ≤ seen < sent.hi`, and its log
has sequence numbers left. Then `sync_receive_changes` of exactly the bytes written
returns, and what it returns is `Received` for the sender's records
numbered `seen` up to `sent.hi`: the ones below `seen` are skipped, the
others applied in order until one does not fit. -/
theorem sync_send_receive_deltas {sslots : Array SyncSlot} {slog : SyncLog} {sm : Model}
    (h : Refines sslots slog sm) (hfull : slog.slots.toNat = sslots.size) (dst : Array UInt8)
    (hd : dst.size < 2 ^ 32) (acked : UInt64) (hlo : slog.base ≤ acked) (hhi : acked < slog.next)
    (sentries : Array Dotted) (svv : Array UInt64) (sfuel : Nat) (hsf : sslots.size + 15 ≤ sfuel)
    (sent : SyncSent) (out : Array UInt8)
    (hsend : sync_send_changes dst sslots slog acked sentries svv sfuel = some (.Ok sent, out))
    (entries : Array Dotted) (count : UInt32) (vv : Array UInt64) (slots : Array SyncSlot) (log : SyncLog)
    (seen : UInt64) (scratch : Array Dotted) (scratch_vv : Array UInt64) (m : Model)
    (hranged : (sentRecs sm acked (sent.hi.toNat - acked.toNat)).all (rangedRec vv.size.toUInt32) = true)
    (he : entries.size < 2 ^ 32) (hv : vv.size < 2 ^ 32) (hcount : count.toNat ≤ entries.size)
    (c : DotsChecked (liveOf entries count vv [])) (href : Refines slots log m)
    (hseen1 : acked.toNat ≤ seen.toNat) (hseen2 : seen.toNat < sent.hi.toNat)
    (hbound : m.next + (sent.hi.toNat - seen.toNat) ≤ 2 ^ 63 - 1) (fuel : Nat)
    (hf : sslots.size + entries.size + slots.size + 17 ≤ fuel) :
    Received entries count vv slots m seen
      ((sentRecs sm acked (sent.hi.toNat - acked.toNat)).drop (seen.toNat - acked.toNat)) scratch scratch_vv
      (sync_receive_changes entries count vv slots log seen (out.extract 0 sent.bytes.toNat) scratch scratch_vv fuel) := by
  rcases sync_send_scan dst acked sentries svv sfuel h hfull hd hlo hhi hsf with
    ⟨hres, _⟩ | ⟨n, sent', out', hres, hn0, _, hhin, hhile, _, _, hbytes, _, _⟩
  · rw [hsend] at hres
    simp at hres
  · rw [hsend] at hres
    simp only [Option.some.injEq, Prod.mk.injEq, Result_SyncSent_Error.Ok.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hn' : sent.hi.toNat - acked.toNat = n := by omega
    rw [hn'] at hranged ⊢
    rw [UInt64.le_iff_toNat_le] at hlo
    rw [UInt64.lt_iff_toNat_lt] at hhi
    have hcov := h.covers
    have hbd := h.bound
    have hnext := h.next
    have hbase := h.base
    have hsz : (out.extract 0 sent.bytes.toNat).size = (msgOf acked sent.hi (sentRecs sm acked n)).length := by
      rw [← hbytes, Array.length_toList]
    have hs : (out.extract 0 sent.bytes.toNat).size < 2 ^ 32 := by
      have := sent.bytes.toNat_lt
      simp only [Array.size_extract]
      omega
    have hall : ∀ r ∈ sentRecs sm acked n, 0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32 := by
      intro r hr
      have hmem : r ∈ sm.recs := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      have := size_le_slen sm.recs r hmem
      have := h.size
      have := h.slots_len
      exact ⟨h.nonempty r hmem, h.ok r hmem, by omega⟩
    have hlen : (sentRecs sm acked n).length = sent.hi.toNat - acked.toNat := by
      unfold sentRecs
      rw [List.length_take, List.length_drop]; omega
    have hslen : slen (sentRecs sm acked n) ≤ sslots.size := by
      have h1 := slen_take_le (sm.recs.drop (acked.toNat - sm.base)) n
      have h2 := slen_split sm.recs (acked.toNat - sm.base)
      have := h.slots_len
      unfold sentRecs; omega
    exact sync_receive_deltas_msg _ acked sent.hi _ hsz hs (At_of_toList _ _ hbytes) (by omega) hlen hall entries
      count vv slots log seen scratch scratch_vv m hranged he hv hcount c href hseen1 hseen2 hbound fuel (by omega)

/-- **The state after is the join with the deltas applied.** When a dot
names one event — every entry of the receiver's state and of the records
has the key one function `κ` gives its dot, and no record lists its new
entry as removed — a receipt says: `k ≥ 1` records were applied and `seen`
advanced by `k`; the state is again one `dots_valid` accepts; it denotes
the model's join of the state before with the deltas of the first `k`
records, in order; and when `k` is not all of them, the record numbered
`k` does not fit the state the call left (`seen` is at that record, and it
is sent again). -/
theorem Received.join {entries : Array Dotted} {count : UInt32} {vv : Array UInt64} {slots : Array SyncSlot}
    {m : Model} {seen : UInt64} {todo : List Rec} {scratch : Array Dotted} {scratch_vv : Array UInt64}
    {res : Option (Result_SyncReceipt_Error × Array Dotted × Array UInt64 × Array SyncSlot × Array Dotted ×
      Array UInt64)}
    (h : Received entries count vv slots m seen todo scratch scratch_vv res)
    (c : DotsChecked (liveOf entries count vv [])) (κ : UInt64 → UInt64)
    (hs : Keyed κ (entries.toList.take count.toNat))
    (hrs : ∀ r, r ∈ todo → Keyed κ r.entries ∧ ∀ x, r.live = some x → ¬ x ∈ r.dead)
    (rc : SyncReceipt) (out : Array Dotted) (out_vv : Array UInt64) (out_slots : Array SyncSlot)
    (osc : Array Dotted) (oscv : Array UInt64) (hres : res = some (.Ok rc, out, out_vv, out_slots, osc, oscv)) :
    ∃ k, 0 < k ∧ k ≤ todo.length ∧ rc.seen.toNat = seen.toNat + k ∧
      DotsChecked (liveOf out rc.count out_vv []) ∧
      dotsOf (liveOf out rc.count out_vv []) =
        (todo.take k).foldl (fun d r => DotStore.join d r.delta) (dotsOf (liveOf entries count vv [])) ∧
      (k < todo.length → ∃ r, todo[k]? = some r ∧ ¬ Fits (liveOf out rc.count out_vv []) entries.size r) := by
  rcases h with ⟨_, _, _, _, hr⟩ | ⟨k, rc', out', out_vv', out_slots', m', hr, hk, hseen, _, _, _, _, _, hrun, _⟩
  · rw [hres] at hr
    simp at hr
  · rw [hres] at hr
    simp only [Option.some.injEq, Prod.mk.injEq, Result_SyncReceipt_Error.Ok.injEq] at hr
    obtain ⟨rfl, rfl, rfl, _⟩ := hr
    exact ⟨k, hk, hrun.le, hseen, (hrun.checked c).1, (hrun.join κ hs hrs).1, hrun.stopped⟩

/-! ## What the theorems do not promise: instances -/

/-- **A later record that does not fit ends the call with what was
applied.** The message `01 0A 00 02 01 07 00 01 01 08 00 02` holds two
changes, each a new entry; the store has room for one. The first is
applied and logged, the second has no slot: the receipt is a success with
`seen = 1`, at the record that did not fit. -/
theorem sync_receive_later_full :
    (sync_receive_changes #[default] 0 #[0] (Array.replicate 4 default) ⟨0, 0, 0⟩ 0
        #[1, 10, 0, 2, 1, 7, 0, 1, 1, 8, 0, 2] #[] #[] 40).map (fun p => (p.1, p.2.1.toList, p.2.2.1.toList)) =
      some (.Ok ⟨1, ⟨1, 0, 1⟩, 1, false⟩, [⟨7, 1⟩], [1]) := by decide +kernel

/-- **The first record that does not fit is `Full`, and nothing is
stored**: the same message at a store with no room. -/
theorem sync_receive_first_full :
    (sync_receive_changes #[] 0 #[0] (Array.replicate 4 default) ⟨0, 0, 0⟩ 0
        #[1, 10, 0, 2, 1, 7, 0, 1, 1, 8, 0, 2] #[] #[] 40).map (fun p => (p.1, p.2.1.toList, p.2.2.1.toList)) =
      some (.Err .Full, [], [0]) := by decide +kernel

/-- **A record that lists its new entry as removed is not the join**
(outside `Received.join`: `hrs`). The state holds `(7, dot 1)`; the record
`03 07 00 01 07 00 01` adds and removes that entry. `sync_receive_changes` leaves
no entry, where the model's join keeps it (both sides hold it). -/
theorem sync_receive_live_dead :
    (sync_receive_changes #[⟨7, 1⟩, default] 1 #[1] (Array.replicate 4 default) ⟨0, 0, 0⟩ 0
        #[1, 10, 0, 1, 3, 7, 0, 1, 7, 0, 1] #[] #[] 40).map (fun p => (p.1, p.2.2.1.toList)) =
      some (.Ok ⟨0, ⟨1, 0, 2⟩, 1, false⟩, [1]) := by decide +kernel

/-- **One dot under two keys is not the join** (outside `Received.join`:
`Keyed`). The state holds `(7, dot 1)`; the record `02 08 00 01` removes
`(8, dot 1)`. `sync_receive_changes` keeps the entry and reports no change, where
the model's join drops it (the delta's context holds its dot). -/
theorem sync_receive_two_keys :
    (sync_receive_changes #[⟨7, 1⟩, default] 1 #[1] (Array.replicate 4 default) ⟨0, 0, 0⟩ 0
        #[1, 10, 0, 1, 2, 8, 0, 1] #[] #[] 40).map (fun p => (p.1, p.2.1.toList.take 1)) =
      some (.Ok ⟨1, ⟨0, 0, 0⟩, 1, false⟩, [⟨7, 1⟩]) := by decide +kernel

/-- **`sync_receive_changes` does not check the state it is given** (outside every
theorem here: `DotsChecked`). The store holds `(7, dot 1)` under a vector
that has not seen dot 1; receiving that entry stores it a second time. -/
theorem sync_receive_unchecked_state :
    (sync_receive_changes #[⟨7, 1⟩, default] 1 #[0] (Array.replicate 4 default) ⟨0, 0, 0⟩ 0
        #[1, 10, 0, 1, 1, 7, 0, 1] #[] #[] 40).map (fun p => (p.1, p.2.1.toList)) =
      some (.Ok ⟨2, ⟨1, 0, 1⟩, 1, false⟩, [⟨7, 1⟩, ⟨7, 1⟩]) := by decide +kernel

end Oak.Stdlib.Crdt.SyncRefinement
