import Oak.Stdlib.CrdtSyncWireRefinement
import Oak.Stdlib.CrdtSyncAckRefinement

/-!
# Oak.Stdlib.CrdtSyncSendRefinement — `sync_send_changes`, and what the receiver scans

Over the extracted sender of `stdlib/crdt_sync.oak` (`sync_lower`,
`sync_record_end`, `sync_record_head`, `sync_record_size`,
`sync_record_put`, `sync_send_deltas`, `sync_send_changes`), with the log model and
invariant of `CrdtSyncRefinement.lean` (`Refines`) and the wire format of
`CrdtSyncWireRefinement.lean`.

* `slot_eq`: on a log with the invariant, slot `q` of the `k`-th record
  holds entry `q` of that record under the number `base + k`.
* `sync_lower_spec`, `sync_record_end_spec`, `recIn`,
  `sync_record_size_spec`, `sync_record_put_spec`: the binary search finds
  the first slot of a record, the end scan its last, the size is the length
  of the record's bytes, and the put writes exactly those bytes.
* `sync_send_deltas_spec`: the bytes written are `msgOf acked hi` of the
  records taken, as many whole records as fit, or `Full` with nothing
  written.
* `sync_send_scan` (the headline): for a counter inside the log,
  `sync_send_changes` returns `Full` and the destination untouched, or writes a
  message that `sync_scan` at the receiver accepts with the header
  `(deltas, acked, hi)` and, read back, exactly the logged records —
  provided every dot names an actor below the receiver's `actors`;
  otherwise the receiver answers `ActorOutOfRange`. The sender does not
  check that. `sync_send_receive` restates the receiver's guard theorems
  for the message that was sent.
* `sync_send_shape`, `sync_send_nothing`, `sync_send_eq_state`: the other
  branches of `sync_send_changes`. What `sync_send_state` writes is not proved here.
* `sync_send_actor_out_of_range`, `sync_send_full_counts_next`: two
  kernel-checked instances of what the theorem does not promise.
-/

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Oak.Stdlib.Crdt.SyncRefinement

open Oak.Stdlib.Crdt.MergeRefinement
open Oak.Stdlib.Crdt.MutatorRefinement
open Oak.Stdlib.Crdt.VarintRefinement
open Oak.Stdlib.Varint (nbytes byteOf)

/-! ## The slots of a record -/

/-- The slots of the `k`-th record start after the slots of the records
before it. -/
theorem flat_at (rs : List Rec) : ∀ (n : UInt64) (k q : Nat) (hk : k < rs.length), q < rs[k].size →
    (flat n rs)[slen (rs.take k) + q]? = (slotsOf (n + UInt64.ofNat k) rs[k])[q]? := by
  induction rs with
  | nil => intro n k q hk; simp at hk
  | cons r rs ih =>
    intro n k q hk hq
    cases k with
    | zero =>
      simp only [List.take_zero, slen, Nat.zero_add, flat, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [slotsOf_length]; exact hq)]
      have : n + UInt64.ofNat 0 = n := by
        apply UInt64.toNat.inj; simp
      rw [this]
    | succ k =>
      have hk' : k < rs.length := by simpa using hk
      have hq' : q < rs[k].size := hq
      have hn : n + 1 + UInt64.ofNat k = n + UInt64.ofNat (k + 1) := by
        apply UInt64.toNat.inj
        simp [UInt64.toNat_add, UInt64.toNat_ofNat']
        omega
      simp only [List.take_succ_cons, slen, flat, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [slotsOf_length]; omega), slotsOf_length,
        show r.size + slen (rs.take k) + q - r.size = slen (rs.take k) + q by omega, ih (n + 1) k q hk' hq', hn]

variable {slots : Array SyncSlot} {log : SyncLog} {m : Model}

/-- **A slot of the log**: slot `q` of the `k`-th record holds entry `q`
of the record under the number `base + k`, marked on the new entry. -/
theorem slot_eq (h : Refines slots log m) (k q : Nat) (hk : k < m.recs.length) (hq : q < m.recs[k].size) :
    slots.getD (slen (m.recs.take k) + q) default =
      ⟨if m.recs[k].live.isSome = true ∧ q = 0 then (log.base + UInt64.ofNat k) ||| SYNC_LIVE
        else log.base + UInt64.ofNat k,
        (m.recs[k].entries.getD q default).key, (m.recs[k].entries.getD q default).dot⟩ := by
  have hi : slen (m.recs.take k) + q < log.slots.toNat := by
    rw [h.slots_len]
    have := slen_take_succ m.recs k hk
    have := slen_take_le m.recs (k + 1)
    omega
  have h1 := h.slot_at _ hi
  rw [flat_at m.recs log.base k q hk hq] at h1
  have h2 := slotsOf_recOfList (log.base + UInt64.ofNat k) m.recs[k].live.isSome m.recs[k].entries q
    (by rw [Rec.entries_length]; exact hq)
  rw [recOfList_entries] at h2
  rw [h2] at h1
  exact (Option.some.inj h1).symm

theorem base_add (h : Refines slots log m) (k : Nat) (hk : k ≤ m.recs.length) :
    (log.base + UInt64.ofNat k).toNat = m.base + k := by
  have := h.covers
  have := h.bound
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', h.base, Nat.mod_eq_of_lt (a := k) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem live_bit_set (n : UInt64) : ((n ||| SYNC_LIVE) &&& SYNC_LIVE != 0) = true := by
  rw [bne_iff_ne]
  intro he
  have := congrArg UInt64.toNat he
  rw [UInt64.toNat_and, UInt64.toNat_or] at this
  have hL : SYNC_LIVE.toNat = 2 ^ 63 := rfl
  rw [hL] at this
  have := congrArg (fun x => Nat.testBit x 63) this
  simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_self] at this
  have hb : Nat.testBit 9223372036854775808 63 = true := by decide
  have := this (Or.inr hb)
  rw [hb] at this
  cases this

theorem live_bit_clear (n : UInt64) (h : n.toNat < 2 ^ 63) : (n &&& SYNC_LIVE != 0) = false := by
  rw [bne_eq_false_iff_eq]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and]
  have hL : SYNC_LIVE.toNat = 2 ^ 63 := rfl
  rw [hL]
  show n.toNat &&& 2 ^ 63 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hi : 63 = i
  · subst hi
    rw [Nat.testBit_lt_two_pow h]; rfl
  · simp [hi]

/-- Below the first slot of record `k` the numbers are below `base + k`;
from it on they are not. -/
theorem sq_lt_iff (h : Refines slots log m) (k : Nat) (acked : UInt64) (ha : acked.toNat = m.base + k)
    (i : Nat) (hi : i < slen m.recs) :
    (sq (slots.getD i default)).toNat < acked.toNat ↔ i < slen (m.recs.take k) := by
  obtain ⟨kk, hkk, h1, h2⟩ := slen_locate m.recs (i + 1) (by omega) (by omega)
  have hs := h.seq_at kk i hkk (by omega) (by omega)
  rw [hs, ha]
  constructor
  · intro hlt
    have := slen_take_mono m.recs (kk + 1) k (by omega)
    omega
  · intro hlt
    apply Classical.byContradiction
    intro hn
    have := slen_take_mono m.recs k kk (by omega)
    omega

/-! ## `sync_lower` -/

theorem lower_loop (h : Refines slots log m) (k : Nat) (acked : UInt64) (ha : acked.toNat = m.base + k)
    (fuel : Nat) :
    ∀ lo hi : UInt32, lo.toNat ≤ slen (m.recs.take k) → slen (m.recs.take k) ≤ hi.toNat →
    hi.toNat ≤ slen m.recs → hi.toNat - lo.toNat < fuel →
    ∃ r, sync_lower.loop1 slots acked lo hi fuel = some r ∧ r.1.toNat = slen (m.recs.take k) := by
  induction fuel with
  | zero => intro _ _ _ _ _ hf; omega
  | succ fuel ih =>
    intro lo hi h1 h2 h3 hf
    unfold sync_lower.loop1
    by_cases hlt : lo.toNat < hi.toNat
    · have hcd : decide (lo < hi) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr hlt)
      have hhl := hi.toNat_lt
      have hsub : (hi - lo).toNat = hi.toNat - lo.toNat :=
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))
      have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
        rw [UInt32.toNat_add, UInt32.toNat_div, hsub]
        show (lo.toNat + (hi.toNat - lo.toNat) / 2) % 2 ^ 32 = _
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hcd, ↓reduceIte, sync_seq_eq, Option.bind_eq_bind, Option.bind_some]
      have hiff := sq_lt_iff h k acked ha (lo + (hi - lo) / 2).toNat (by rw [hmid]; omega)
      by_cases hc : sq (slots.getD (lo + (hi - lo) / 2).toNat default) < acked
      · have := hiff.mp (UInt64.lt_iff_toNat_lt.mp hc)
        simp only [hc, decide_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        have hm1 := toNat_succ (lo + (hi - lo) / 2) (by omega)
        exact ih _ _ (by omega) h2 h3 (by omega)
      · have : ¬ (lo + (hi - lo) / 2).toNat < slen (m.recs.take k) :=
          fun hh => hc (UInt64.lt_iff_toNat_lt.mpr (hiff.mpr hh))
        simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some]
        exact ih _ _ h1 (by omega) (by omega) (by omega)
    · have hcd : decide (lo < hi) = false :=
        decide_eq_false (fun hh => hlt (UInt32.lt_iff_toNat_lt.mp hh))
      simp only [hcd, Bool.false_eq_true, ↓reduceIte, Option.pure_def]
      exact ⟨_, rfl, by show lo.toNat = _; omega⟩

/-- **`sync_lower` finds the record.** On a log with the invariant whose
slots are exactly the storage, for the number `base + k` of a record of the
log (or `next`, with `k` the number of records), it returns the first slot
of that record. -/
theorem sync_lower_spec (h : Refines slots log m) (hfull : log.slots.toNat = slots.size) (k : Nat)
    (acked : UInt64) (ha : acked.toNat = m.base + k) (fuel : Nat)
    (hf : slots.size + 1 ≤ fuel) :
    ∃ r, sync_lower slots acked fuel = some r ∧ r.toNat = slen (m.recs.take k) := by
  have hN := size_toUInt32 slots h.size
  have hS := h.slots_len
  obtain ⟨r, hr, hrn⟩ := lower_loop h k acked ha fuel 0 slots.size.toUInt32 (Nat.zero_le _)
    (by rw [hN]; have := slen_take_le m.recs k; omega) (by rw [hN]; omega)
    (by rw [hN]; show slots.size - 0 < fuel; omega)
  refine ⟨r.1, ?_, hrn⟩
  unfold sync_lower
  simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## One record of the log -/

theorem record_end_loop (h : Refines slots log m) (hfull : log.slots.toNat = slots.size) (k : Nat)
    (hk : k < m.recs.length) (from_ : UInt32) (hfrom : from_.toNat = slen (m.recs.take k)) (fuel : Nat) :
    ∀ d : UInt32, slen (m.recs.take k) < d.toNat → d.toNat ≤ slen (m.recs.take (k + 1)) →
    slen (m.recs.take (k + 1)) - d.toNat < fuel →
    ∃ d', sync_record_end.loop1 slots from_ d fuel = some d' ∧ d'.toNat = slen (m.recs.take (k + 1)) := by
  have hN := size_toUInt32 slots h.size
  have hS := h.slots_len
  have hsz := h.size
  have hle := slen_take_le m.recs (k + 1)
  have hsucc := slen_take_succ m.recs k hk
  have hn0 := h.nonempty _ (List.getElem_mem hk)
  have hprev : (sq (slots.getD from_.toNat default)).toNat = m.base + k := by
    rw [hfrom]; exact h.seq_at k _ hk (Nat.le_refl _) (by omega)
  induction fuel with
  | zero => intro d _ _ hf; omega
  | succ fuel ih =>
    intro d h1 h2 hf
    unfold sync_record_end.loop1
    simp only [sync_seq_eq, Option.bind_eq_bind, Option.bind_some]
    by_cases hin : d.toNat < slen (m.recs.take (k + 1))
    · have hcur : (sq (slots.getD d.toNat default)).toNat = m.base + k := h.seq_at k _ hk (by omega) hin
      have heq : sq (slots.getD d.toNat default) = sq (slots.getD from_.toNat default) :=
        UInt64.toNat.inj (by rw [hcur, hprev])
      have hcd : decide (d < slots.size.toUInt32) = true :=
        decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by rw [hN]; omega))
      rw [heq]
      simp only [hcd, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hd := toNat_succ d (by omega)
      exact ih (d + 1) (by omega) (by omega) (by omega)
    · have hdP : d.toNat = slen (m.recs.take (k + 1)) := by omega
      by_cases hend : d.toNat < slots.size
      · have hk1 : k + 1 < m.recs.length := by
          apply Classical.byContradiction
          intro hn
          rw [slen_take_all m.recs (k + 1) (by omega)] at hdP
          omega
        have hne := h.nonempty _ (List.getElem_mem hk1)
        have hcur : (sq (slots.getD d.toNat default)).toNat = m.base + (k + 1) :=
          h.seq_at (k + 1) _ hk1 (by omega) (by rw [slen_take_succ m.recs (k + 1) hk1]; omega)
        have hne' : (sq (slots.getD d.toNat default) == sq (slots.getD from_.toNat default)) = false := by
          rw [beq_eq_false_iff_ne]
          intro he
          rw [he, hprev] at hcur
          omega
        simp only [hne', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, hdP⟩
      · have hcd : decide (d < slots.size.toUInt32) = false :=
          decide_eq_false (fun hh => hend (by rw [← hN]; exact UInt32.lt_iff_toNat_lt.mp hh))
        simp only [hcd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨d, rfl, hdP⟩

/-- **`sync_record_end` finds the end of the record.** -/
theorem sync_record_end_spec (h : Refines slots log m) (hfull : log.slots.toNat = slots.size) (k : Nat)
    (hk : k < m.recs.length) (from_ : UInt32) (hfrom : from_.toNat = slen (m.recs.take k)) (fuel : Nat)
    (hf : m.recs[k].size + 1 ≤ fuel) :
    ∃ e, sync_record_end slots from_ fuel = some e ∧ e.toNat = slen (m.recs.take (k + 1)) := by
  have hS := h.slots_len
  have hsz := h.size
  have hle := slen_take_le m.recs (k + 1)
  have hsucc := slen_take_succ m.recs k hk
  have hn0 := h.nonempty _ (List.getElem_mem hk)
  have h1 := toNat_succ from_ (by omega)
  obtain ⟨d', hd, hdn⟩ := record_end_loop h hfull k hk from_ hfrom fuel (from_ + 1) (by omega) (by omega)
    (by omega)
  refine ⟨d', ?_, hdn⟩
  unfold sync_record_end
  simp only [hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The slots from `i` on hold the keys and dots of `es`. -/
def EntriesIn (slots : Array SyncSlot) (i : Nat) (es : List Dotted) : Prop :=
  ∀ q, q < es.length → (slots.getD (i + q) default).key = (es.getD q default).key ∧
    (slots.getD (i + q) default).dot = (es.getD q default).dot

theorem EntriesIn.head {slots : Array SyncSlot} {i : Nat} {e : Dotted} {es : List Dotted}
    (h : EntriesIn slots i (e :: es)) :
    (slots.getD i default).key = e.key ∧ (slots.getD i default).dot = e.dot := by
  have := h 0 (by simp)
  simpa using this

theorem EntriesIn.tail {slots : Array SyncSlot} {i : Nat} {e : Dotted} {es : List Dotted}
    (h : EntriesIn slots i (e :: es)) : EntriesIn slots (i + 1) es := by
  intro q hq
  have := h (q + 1) (by simpa using hq)
  rw [List.getD_cons_succ, ← Nat.add_assoc] at this
  rw [Nat.add_assoc, Nat.add_comm 1 q]
  exact this

/-- The slots `from_ .. end_` are the record `r`: what the three readers of
a record (`sync_record_head`, `_size`, `_put`) use. -/
structure RecIn (slots : Array SyncSlot) (from_ end_ : UInt32) (r : Rec) : Prop where
  span : from_.toNat + r.size = end_.toNat
  head : ∀ fuel, sync_record_head slots from_ end_ fuel = some (headOf r)
  entries : EntriesIn slots from_.toNat r.entries

theorem RecIn.small {slots : Array SyncSlot} {from_ end_ : UInt32} {r : Rec} (h : RecIn slots from_ end_ r) :
    r.size < 2 ^ 32 := by
  have := h.span
  have := end_.toNat_lt
  omega

/-- The `k`-th record of a log with the invariant is in its slots. -/
theorem recIn (h : Refines slots log m) (k : Nat) (hk : k < m.recs.length) (from_ end_ : UInt32)
    (hfrom : from_.toNat = slen (m.recs.take k)) (hend : end_.toNat = slen (m.recs.take (k + 1))) :
    RecIn slots from_ end_ m.recs[k] := by
  have hsucc := slen_take_succ m.recs k hk
  have hn0 := h.nonempty _ (List.getElem_mem hk)
  have hlt := end_.toNat_lt
  refine ⟨by omega, fun fuel => ?_, fun q hq => ?_⟩
  · have hsub : (end_ - from_).toNat = m.recs[k].size := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; omega
    have hs := slot_eq h k 0 hk hn0
    rw [Nat.add_zero, ← hfrom] at hs
    have hnk : (log.base + UInt64.ofNat k).toNat < 2 ^ 63 := by
      rw [base_add h k (by omega)]
      have := h.covers
      have := h.bound
      omega
    have hsmall : m.recs[k].size < 2 ^ 32 := by omega
    have hv := headOf_toNat m.recs[k] hsmall
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    unfold sync_record_head
    rw [hs]
    simp only [Option.pure_def, Option.some.injEq, and_true]
    unfold Rec.size at hsub hsmall
    cases hl : m.recs[k].live with
    | none =>
      rw [hl] at hv hsub
      simp only [Option.toList_none, List.length_nil, Nat.add_zero, Nat.zero_add] at hv hsub
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, live_bit_clear _ hnk]
      apply UInt64.toNat.inj
      rw [hv, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, h0]; exact Nat.zero_le _), UInt32.toNat_toUInt64, hsub, h0, h2]
      omega
    | some e =>
      rw [hl] at hv hsub
      simp only [Option.toList_some, List.length_singleton] at hv hsub
      simp only [Option.isSome_some, ↓reduceIte, live_bit_set]
      apply UInt64.toNat.inj
      rw [hv, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, h1, UInt32.toNat_toUInt64, hsub]; omega), UInt32.toNat_toUInt64, hsub, h1, h2]
      omega
  · rw [Rec.entries_length] at hq
    have hs := slot_eq h k q hk hq
    rw [← hfrom] at hs
    rw [hs]
    exact ⟨rfl, rfl⟩

theorem send_dot_actor (d : UInt64) (fuel : Nat) : dot_actor d fuel = some (d >>> (48 : UInt64)).toUInt32 := rfl

theorem send_dot_seq (d : UInt64) (fuel : Nat) : dot_seq d fuel = some (d &&& DOT_SEQ_MAX) := rfl

theorem flatMap_entry_le (es : List Dotted) : (es.flatMap encEntry).length ≤ 30 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := encEntry_le e
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem encRec_length (r : Rec) :
    (encRec r).length = (encV (headOf r)).length + (r.entries.flatMap encEntry).length := by
  unfold encRec; rw [List.length_append]

theorem encRec_le (r : Rec) : (encRec r).length ≤ 10 + 30 * r.size := by
  have := encV_le (headOf r)
  have := flatMap_entry_le r.entries
  rw [Rec.entries_length] at this
  rw [encRec_length]; omega

/-- The loop of `sync_record_size` adds the bytes of the entries. -/
theorem size_loop (slots : Array SyncSlot) (end_ : UInt32) :
    ∀ (es : List Dotted) (fuel : Nat) (size : UInt64) (i : UInt32), i.toNat + es.length = end_.toNat →
    EntriesIn slots i.toNat es → es.length + 11 ≤ fuel → size.toNat + 30 * es.length < 2 ^ 64 →
    ∃ size' i', sync_record_size.loop1 slots end_ size i fuel = some (size', i') ∧
      size'.toNat = size.toNat + (es.flatMap encEntry).length := by
  intro es
  induction es with
  | nil =>
    intro fuel size i hi _ hf _
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sync_record_size.loop1
    have hcd : decide (i < end_) = false :=
      decide_eq_false (by rw [UInt32.lt_iff_toNat_lt]; simp at hi; omega)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨size, i, rfl, by simp⟩
  | cons e es ih =>
    intro fuel size i hi hin hf hb
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_cons] at hi hf hb
    have hel := end_.toNat_lt
    have hi1 := toNat_succ i (by omega)
    have hcd : decide (i < end_) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by omega))
    obtain ⟨hkey, hdot⟩ := hin.head
    obtain ⟨n1, hn1, hv1⟩ := enc_size_spec e.key f (by omega)
    obtain ⟨n2, hn2, hv2⟩ := enc_size_spec (actorOf e) f (by omega)
    obtain ⟨n3, hn3, hv3⟩ := enc_size_spec (dseq e.dot) f (by omega)
    have hn2' : enc_size (e.dot >>> (48 : UInt64)).toUInt32.toUInt64 f = some n2 := hn2
    have hn3' : enc_size (e.dot &&& DOT_SEQ_MAX) f = some n3 := hn3
    have hl1 := encV_le e.key
    have hl2 := encV_le (actorOf e)
    have hl3 := encV_le (dseq e.dot)
    rw [← encV_length] at hv1 hv2 hv3
    have hsum : (size + n1 + n2 + n3).toNat = size.toNat + (encEntry e).length := by
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hv1, hv2, hv3, encEntry_length,
        Nat.mod_eq_of_lt (a := size.toNat + (encV e.key).length) (by omega),
        Nat.mod_eq_of_lt (a := size.toNat + (encV e.key).length + (encV (actorOf e)).length) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hpe := encEntry_le e
    obtain ⟨size', i', hl, hs'⟩ := ih f (size + n1 + n2 + n3) (i + 1) (by omega)
      (by rw [hi1]; exact hin.tail) (by omega) (by omega)
    refine ⟨size', i', ?_, by rw [hs', hsum, List.flatMap_cons, List.length_append]; omega⟩
    unfold sync_record_size.loop1
    simp only [hcd, ↓reduceIte, hkey, hdot, hn1, send_dot_actor, hn2', send_dot_seq, hn3', Option.bind_eq_bind,
      Option.bind_some, hl]

/-- **`sync_record_size` is the length of the record's bytes.** -/
theorem sync_record_size_spec {from_ end_ : UInt32} {r : Rec} (hr : RecIn slots from_ end_ r) (fuel : Nat)
    (hf : r.size + 12 ≤ fuel) :
    ∃ n, sync_record_size slots from_ end_ fuel = some n ∧ n.toNat = (encRec r).length := by
  have hsm := hr.small
  obtain ⟨n0, hn0, hv0⟩ := enc_size_spec (headOf r) fuel (by omega)
  rw [← encV_length] at hv0
  have hl0 := encV_le (headOf r)
  obtain ⟨size', i', hl, hs'⟩ := size_loop slots end_ r.entries fuel n0 from_
    (by rw [Rec.entries_length]; exact hr.span) hr.entries (by rw [Rec.entries_length]; omega)
    (by rw [Rec.entries_length]; omega)
  refine ⟨size', ?_, by rw [hs', hv0, encRec_length]⟩
  unfold sync_record_size
  simp only [hr.head, hn0, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- `enc_put` puts the encoding in place and touches nothing else. -/
theorem put_at (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (o : UInt32) (v : UInt64)
    (hfit : o.toNat + (encV v).length ≤ dst.size) (fuel : Nat) (hf : 10 ≤ fuel) :
    ∃ nx out, enc_put dst o v fuel = some (nx, out) ∧ nx.toNat = o.toNat + (encV v).length ∧
      out.size = dst.size ∧ At out o.toNat (encV v) ∧
      ∀ j, j < o.toNat ∨ nx.toNat ≤ j → out.getD j 0 = dst.getD j 0 := by
  rw [encV_length] at hfit ⊢
  obtain ⟨nx, out, hput, hnx, hsz, hread⟩ := enc_put_spec dst hs o v hfit fuel hf
  refine ⟨nx, out, hput, hnx, hsz, ⟨by rw [encV_length, hsz]; exact hfit, fun j hj => ?_⟩, fun j hj => ?_⟩
  · rw [encV_length] at hj
    rw [encV, List.getElem?_map, List.getElem?_range hj, hread, if_pos (by omega), Nat.add_sub_cancel_left]
    rfl
  · rw [hread, if_neg (by omega)]

/-- Two writes one after the other put the concatenation in place. -/
theorem At_seq {b c : Array UInt8} {o : Nat} {L1 L2 : List UInt8} (h1 : At b o L1)
    (h2 : At c (o + L1.length) L2) (hsz : c.size = b.size)
    (hfr : ∀ j, j < o + L1.length ∨ o + L1.length + L2.length ≤ j → c.getD j 0 = b.getD j 0) :
    At c o (L1 ++ L2) :=
  (At_append c o L1 L2).mpr ⟨At_frame h1 (by omega) (fun j _ hj => hfr j (Or.inl hj)), h2⟩

/-- The loop of `sync_record_put` puts the entries in place. -/
theorem put_loop (slots : Array SyncSlot) (end_ : UInt32) :
    ∀ (es : List Dotted) (fuel : Nat) (dst : Array UInt8) (at_ i : UInt32), i.toNat + es.length = end_.toNat →
    EntriesIn slots i.toNat es → es.length + 11 ≤ fuel → dst.size < 2 ^ 32 →
    at_.toNat + (es.flatMap encEntry).length ≤ dst.size →
    ∃ out at' i', sync_record_put.loop1 dst slots end_ at_ i fuel = some (out, at', i') ∧
      at'.toNat = at_.toNat + (es.flatMap encEntry).length ∧ out.size = dst.size ∧
      At out at_.toNat (es.flatMap encEntry) ∧
      ∀ j, j < at_.toNat ∨ at'.toNat ≤ j → out.getD j 0 = dst.getD j 0 := by
  intro es
  induction es with
  | nil =>
    intro fuel dst at_ i hi _ hf _ hfit
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sync_record_put.loop1
    have hcd : decide (i < end_) = false :=
      decide_eq_false (by rw [UInt32.lt_iff_toNat_lt]; simp at hi; omega)
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨dst, at_, i, rfl, by simp, rfl, At_nil _ _ (by simpa using hfit), fun _ _ => rfl⟩
  | cons e es ih =>
    intro fuel dst at_ i hi hin hf hs hfit
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_cons] at hi hf
    rw [List.flatMap_cons, List.length_append, encEntry_length] at hfit
    have hel := end_.toNat_lt
    have hi1 := toNat_succ i (by omega)
    have hcd : decide (i < end_) = true := decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (by omega))
    obtain ⟨hkey, hdot⟩ := hin.head
    obtain ⟨a1, d1, hp1, ha1, hz1, hat1, hfr1⟩ := put_at dst hs at_ e.key (by omega) f (by omega)
    obtain ⟨a2, d2, hp2, ha2, hz2, hat2, hfr2⟩ := put_at d1 (by omega) a1 (actorOf e) (by omega) f (by omega)
    obtain ⟨a3, d3, hp3, ha3, hz3, hat3, hfr3⟩ := put_at d2 (by omega) a2 (dseq e.dot) (by omega) f (by omega)
    have hp2' : enc_put d1 a1 (e.dot >>> (48 : UInt64)).toUInt32.toUInt64 f = some (a2, d2) := hp2
    have hp3' : enc_put d2 a2 (e.dot &&& DOT_SEQ_MAX) f = some (a3, d3) := hp3
    obtain ⟨out, at', i', hl, hat', hz, hatr, hfr⟩ := ih f d3 a3 (i + 1) (by omega)
      (by rw [hi1]; exact hin.tail) (by omega) (by omega) (by omega)
    rw [ha1] at hat2
    have h12 : At d2 at_.toNat (encV e.key ++ encV (actorOf e)) :=
      At_seq hat1 hat2 hz2 (fun j hj => hfr2 j (by omega))
    rw [ha2, ha1] at hat3
    have h123 : At d3 at_.toNat (encEntry e) :=
      At_seq h12 (by rw [List.length_append, ← Nat.add_assoc]; exact hat3) hz3
        (fun j hj => hfr3 j (by rw [List.length_append] at hj; omega))
    have ha3' : a3.toNat = at_.toNat + (encEntry e).length := by rw [encEntry_length]; omega
    rw [ha3'] at hatr
    refine ⟨out, at', i', ?_, by rw [hat', List.flatMap_cons, List.length_append]; omega, by omega, ?_,
      fun j hj => ?_⟩
    · unfold sync_record_put.loop1
      simp only [hcd, ↓reduceIte, hkey, hdot, hp1, send_dot_actor, hp2', send_dot_seq, hp3', Option.bind_eq_bind,
        Option.bind_some, hl]
    · rw [List.flatMap_cons]
      exact At_seq h123 hatr (by omega) (fun j hj => hfr j (by omega))
    · rw [hfr j (by omega), hfr3 j (by omega), hfr2 j (by omega), hfr1 j (by omega)]

/-- **`sync_record_put` puts the record's bytes in place** and touches
nothing else. -/
theorem sync_record_put_spec {from_ end_ : UInt32} {r : Rec} (hr : RecIn slots from_ end_ r)
    (dst : Array UInt8) (hs : dst.size < 2 ^ 32) (start : UInt32)
    (hfit : start.toNat + (encRec r).length ≤ dst.size) (fuel : Nat) (hf : r.size + 12 ≤ fuel) :
    ∃ nx out, sync_record_put dst start slots from_ end_ fuel = some (nx, out) ∧
      nx.toNat = start.toNat + (encRec r).length ∧ out.size = dst.size ∧ At out start.toNat (encRec r) ∧
      ∀ j, j < start.toNat ∨ nx.toNat ≤ j → out.getD j 0 = dst.getD j 0 := by
  rw [encRec_length] at hfit
  obtain ⟨a1, d1, hp1, ha1, hz1, hat1, hfr1⟩ := put_at dst hs start (headOf r) (by omega) fuel (by omega)
  obtain ⟨out, at', i', hl, hat', hz, hatr, hfr⟩ := put_loop slots end_ r.entries fuel d1 a1 from_
    (by rw [Rec.entries_length]; exact hr.span) hr.entries (by rw [Rec.entries_length]; omega) (by omega)
    (by omega)
  rw [ha1] at hatr
  refine ⟨at', out, ?_, by rw [hat', encRec_length]; omega, by omega,
    At_seq hat1 hatr (by omega) (fun j hj => hfr j (by omega)), fun j hj => ?_⟩
  · unfold sync_record_put
    simp only [hr.head, hp1, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  · rw [hfr j (by omega), hfr1 j (by omega)]

/-! ## The two loops of `sync_send_deltas` -/

theorem cntN_mono (a b : Nat) (h : a ≤ b) : Varint.cntN a ≤ Varint.cntN b := by
  apply (Varint.cntN_le_iff (Varint.cntN b) a).mp
  have hb := (Varint.cntN_le_iff (Varint.cntN b) b).mpr (Nat.le_refl _)
  have := Nat.div_le_div_right (c := 128 ^ Varint.cntN b) h
  rw [hb] at this
  exact Nat.le_zero.mp this

/-- A smaller number has no longer an encoding. -/
theorem encV_mono (a b : UInt64) (h : a.toNat ≤ b.toNat) : (encV a).length ≤ (encV b).length := by
  rw [encV_length, encV_length]
  unfold nbytes
  have := cntN_mono (a.toNat / 128) (b.toNat / 128) (Nat.div_le_div_right h)
  omega

theorem seg_succ (rs : List Rec) (k n : Nat) (hk : k < rs.length) :
    (rs.drop k).take (n + 1) = rs[k] :: (rs.drop (k + 1)).take n := by
  rw [List.drop_eq_getElem_cons hk, List.take_succ_cons]

theorem encRecs_cons (r : Rec) (rs : List Rec) : encRecs (r :: rs) = encRec r ++ encRecs rs := by
  unfold encRecs; rw [List.flatMap_cons]

theorem encRecs_seg_succ (rs : List Rec) (k n : Nat) (hk : k < rs.length) :
    (encRecs ((rs.drop k).take (n + 1))).length =
      (encRec rs[k]).length + (encRecs ((rs.drop (k + 1)).take n)).length := by
  rw [seg_succ rs k n hk]
  unfold encRecs
  rw [List.flatMap_cons, List.length_append]

/-- The counting loop of `sync_send_deltas`: from record `k` it takes the
records that fit, in order, and stops at the first that does not. -/
theorem send_loop1 (h : Refines slots log m) (hfull : log.slots.toNat = slots.size) (dst : Array UInt8)
    (hd : dst.size < 2 ^ 32) :
    ∀ (d k fuel : Nat) (used : UInt64) (end_ : UInt32) (records : UInt64),
    k + d = m.recs.length → end_.toNat = slen (m.recs.take k) → used.toNat < 2 ^ 40 →
    records.toNat + d < 2 ^ 64 → slots.size - slen (m.recs.take k) + 14 ≤ fuel →
    ∃ n used' end' records' more', sync_send_deltas.loop1 dst slots used end_ records true fuel =
        some (used', end', records', more') ∧ n ≤ d ∧ end'.toNat = slen (m.recs.take (k + n)) ∧
      records'.toNat = records.toNat + n ∧
      used'.toNat = used.toNat + (encRecs ((m.recs.drop k).take n)).length ∧
      used'.toNat ≤ max used.toNat dst.size ∧
      ∀ r, m.recs[k + n]? = some r → dst.size < used'.toNat + (encRec r).length := by
  have hN := size_toUInt32 slots h.size
  have hS := h.slots_len
  have hDN : dst.size.toUInt32.toUInt64.toNat = dst.size := by
    rw [UInt32.toNat_toUInt64, size_toUInt32 dst hd]
  intro d
  induction d with
  | zero =>
    intro k fuel used end_ records hk hend hu _ hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hall := slen_take_all m.recs k (by omega)
    have hcd : decide (end_ < slots.size.toUInt32) = false :=
      decide_eq_false (by rw [UInt32.lt_iff_toNat_lt, hN]; omega)
    unfold sync_send_deltas.loop1
    simp only [hcd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨0, used, end_, records, true, rfl, Nat.le_refl _, hend, rfl, by simp [encRecs], by omega,
      fun r hr => ?_⟩
    rw [List.getElem?_eq_none (by omega)] at hr
    cases hr
  | succ d ih =>
    intro k fuel used end_ records hk hend hu hrec hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hkl : k < m.recs.length := by omega
    have hsucc := slen_take_succ m.recs k hkl
    have hn0 := h.nonempty _ (List.getElem_mem hkl)
    have hle := slen_take_le m.recs (k + 1)
    have hcd : decide (end_ < slots.size.toUInt32) = true :=
      decide_eq_true (by rw [UInt32.lt_iff_toNat_lt, hN]; omega)
    obtain ⟨stop, hstop, hstopn⟩ := sync_record_end_spec h hfull k hkl end_ hend f (by omega)
    have hrin := recIn h k hkl end_ stop hend hstopn
    obtain ⟨size, hsize, hsizen⟩ := sync_record_size_spec hrin f (by omega)
    have hrl := encRec_le m.recs[k]
    have hsmall := hrin.small
    have hadd : (used + size).toNat = used.toNat + (encRec m.recs[k]).length := by
      rw [UInt64.toNat_add, hsizen]; exact Nat.mod_eq_of_lt (by omega)
    unfold sync_send_deltas.loop1
    simp only [hcd, Bool.and_self, ↓reduceIte, hstop, hsize, Option.bind_eq_bind, Option.bind_some]
    by_cases hfit : used.toNat + (encRec m.recs[k]).length ≤ dst.size
    · have hc2 : decide (used + size ≤ dst.size.toUInt32.toUInt64) = true :=
        decide_eq_true (by rw [UInt64.le_iff_toNat_le, hadd, hDN]; exact hfit)
      have hr1 := toNat_succ64 records (by omega)
      obtain ⟨n, u', e', r', m', hl, hn, he, hr, hu', hub, hmax⟩ := ih (k + 1) f (used + size) stop
        (records + 1) (by omega) hstopn (by rw [hadd]; omega) (by omega) (by omega)
      have e1 : k + 1 + n = k + (n + 1) := by omega
      rw [e1] at he hmax
      refine ⟨n + 1, u', e', r', m', ?_, by omega, he, by omega, ?_, by omega, hmax⟩
      · simp only [hc2, ↓reduceIte, Option.pure_def, Option.bind_some, hl]
      · rw [hu', hadd, encRecs_seg_succ m.recs k n hkl]; omega
    · have hc2 : decide (used + size ≤ dst.size.toUInt32.toUInt64) = false :=
        decide_eq_false (by rw [UInt64.le_iff_toNat_le, hadd, hDN]; exact hfit)
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_some]
      unfold sync_send_deltas.loop1
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨0, used, end_, records, false, rfl, Nat.zero_le _, hend, rfl, by simp [encRecs], by omega,
        fun r hr => ?_⟩
      rw [Nat.add_zero, List.getElem?_eq_getElem hkl] at hr
      cases hr
      omega

/-- The writing loop of `sync_send_deltas`: it puts the bytes of `n`
records from record `k` on in place and touches nothing else. -/
theorem send_loop2 (h : Refines slots log m) (hfull : log.slots.toNat = slots.size) :
    ∀ (n k fuel : Nat) (dst : Array UInt8) (at_ i end_ : UInt32), k + n ≤ m.recs.length →
    i.toNat = slen (m.recs.take k) → end_.toNat = slen (m.recs.take (k + n)) → dst.size < 2 ^ 32 →
    at_.toNat + (encRecs ((m.recs.drop k).take n)).length ≤ dst.size →
    slots.size - slen (m.recs.take k) + 14 ≤ fuel →
    ∃ out at' i', sync_send_deltas.loop2 dst slots end_ at_ i fuel = some (out, at', i') ∧
      at'.toNat = at_.toNat + (encRecs ((m.recs.drop k).take n)).length ∧ out.size = dst.size ∧
      At out at_.toNat (encRecs ((m.recs.drop k).take n)) ∧
      ∀ j, j < at_.toNat ∨ at'.toNat ≤ j → out.getD j 0 = dst.getD j 0 := by
  have hS := h.slots_len
  intro n
  induction n with
  | zero =>
    intro k fuel dst at_ i end_ hk hi hend hs hfit hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hcd : decide (i < end_) = false :=
      decide_eq_false (by rw [UInt32.lt_iff_toNat_lt, hi, hend]; simp)
    unfold sync_send_deltas.loop2
    simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨dst, at_, i, rfl, by simp [encRecs], rfl, At_nil _ _ (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    intro k fuel dst at_ i end_ hk hi hend hs hfit hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hkl : k < m.recs.length := by omega
    have hlen := encRecs_seg_succ m.recs k n hkl
    rw [hlen] at hfit
    have hsucc := slen_take_succ m.recs k hkl
    have hn0 := h.nonempty _ (List.getElem_mem hkl)
    have hle := slen_take_le m.recs (k + 1)
    have hmono := slen_take_mono m.recs (k + 1) (k + (n + 1)) (by omega)
    have hend' : end_.toNat = slen (m.recs.take (k + 1 + n)) := by
      have e1 : k + 1 + n = k + (n + 1) := by omega
      rw [e1]; exact hend
    have hcd : decide (i < end_) = true :=
      decide_eq_true (by rw [UInt32.lt_iff_toNat_lt, hi, hend]; omega)
    obtain ⟨stop, hstop, hstopn⟩ := sync_record_end_spec h hfull k hkl i hi f (by omega)
    have hrin := recIn h k hkl i stop hi hstopn
    obtain ⟨a1, d1, hp, ha1, hz1, hat1, hfr1⟩ := sync_record_put_spec hrin dst hs at_ (by omega) f (by omega)
    obtain ⟨out, at', i', hl, hat', hz, hatr, hfr⟩ := ih (k + 1) f d1 a1 stop end_ (by omega) hstopn hend'
      (by omega) (by omega) (by omega)
    rw [ha1] at hatr
    refine ⟨out, at', i', ?_, by rw [hat', hlen]; omega, by omega, ?_, fun j hj => ?_⟩
    · unfold sync_send_deltas.loop2
      simp only [hcd, ↓reduceIte, hstop, hp, Option.bind_eq_bind, Option.bind_some, hl]
    · rw [seg_succ m.recs k n hkl, encRecs_cons]
      exact At_seq hat1 hatr (by omega) (fun j hj => hfr j (by omega))
    · rw [hfr j (by omega), hfr1 j (by omega)]

/-! ## `sync_send_deltas` -/

theorem msgOf_length (lo hi : UInt64) (rs : List Rec) :
    (msgOf lo hi rs).length = 2 + (encV lo).length + (encV hi).length + (encRecs rs).length := by
  simp [msgOf]; omega

/-- **`sync_send_deltas` writes the encoding of the logged records.** On a
log with the invariant whose slots are exactly the storage, from the record
`k` (`acked = base + k`): when the header and that record do not fit, the
result is `Full` and the destination is returned as given; otherwise the
first `n ≥ 1` records from `k` on are sent, the destination starts with
`msgOf acked hi` of exactly those records, `hi = acked + n`, nothing after
the message is touched, and the next record, if there is one, did not fit.
The room is counted with the length of `next`, not of `hi`. -/
theorem sync_send_deltas_spec (h : Refines slots log m) (hfull : log.slots.toNat = slots.size)
    (dst : Array UInt8) (hd : dst.size < 2 ^ 32) (acked : UInt64) (k : Nat) (ha : acked.toNat = m.base + k)
    (hk : k < m.recs.length) (fuel : Nat) (hf : slots.size + 15 ≤ fuel) :
    (dst.size < 2 + (encV acked).length + (encV log.next).length + (encRec m.recs[k]).length ∧
      sync_send_deltas dst slots log acked fuel = some (.Err .Full, dst)) ∨
    ∃ (n : Nat) (hi : UInt64) (bytes : UInt32) (out : Array UInt8), 0 < n ∧ k + n ≤ m.recs.length ∧
      sync_send_deltas dst slots log acked fuel = some (.Ok ⟨bytes, hi, false⟩, out) ∧
      hi.toNat = acked.toNat + n ∧
      bytes.toNat = (msgOf acked hi ((m.recs.drop k).take n)).length ∧ out.size = dst.size ∧
      At out 0 (msgOf acked hi ((m.recs.drop k).take n)) ∧
      (∀ j, bytes.toNat ≤ j → out.getD j 0 = dst.getD j 0) ∧
      ∀ r, m.recs[k + n]? = some r → dst.size < 2 + (encV acked).length + (encV log.next).length +
        (encRecs ((m.recs.drop k).take n)).length + (encRec r).length := by
  have hN := size_toUInt32 slots h.size
  have hS := h.slots_len
  have hH : ENC_HEAD.toNat = 2 := rfl
  have hcov := h.covers
  have hbound := h.bound
  have hnext := h.next
  have h00 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨from_, hlower, hfrom⟩ := sync_lower_spec h hfull k acked ha fuel (by omega)
  obtain ⟨r2, hr2, hv2⟩ := enc_size_spec acked fuel (by omega)
  obtain ⟨r3, hr3, hv3⟩ := enc_size_spec log.next fuel (by omega)
  rw [← encV_length] at hv2 hv3
  have hl2 := encV_le acked
  have hl3 := encV_le log.next
  have hused : (ENC_HEAD.toUInt64 + r2 + r3).toNat = 2 + (encV acked).length + (encV log.next).length := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt32.toNat_toUInt64, hH, hv2, hv3,
      Nat.mod_eq_of_lt (a := 2 + (encV acked).length) (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨n, u', e', rc', m', hl1, hn, he, hrc, hu', hub, hmax⟩ := send_loop1 h hfull dst hd
    (m.recs.length - k) k fuel (ENC_HEAD.toUInt64 + r2 + r3) from_ 0 (by omega) hfrom (by rw [hused]; omega)
    (by rw [h00]; omega) (by omega)
  rw [h00, Nat.zero_add] at hrc
  rw [hused] at hu' hub
  unfold sync_send_deltas
  simp only [hlower, hr2, hr3, hl1, Option.bind_eq_bind, Option.bind_some]
  by_cases hn0 : n = 0
  · subst hn0
    have hz : (rc' == 0) = true := by
      rw [beq_iff_eq]; exact UInt64.toNat.inj (by rw [hrc]; rfl)
    simp only [hz, ↓reduceIte, Option.pure_def, Option.bind_some]
    refine Or.inl ⟨?_, trivial⟩
    have := hmax m.recs[k] (by rw [Nat.add_zero, List.getElem?_eq_getElem hk])
    simp [encRecs] at hu'
    omega
  · right
    have hnz : (rc' == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro he0; rw [he0, h00] at hrc; omega
    have hsegpos : 1 ≤ (encRecs ((m.recs.drop k).take n)).length := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [encRecs_seg_succ m.recs k n' hk]
      have := encRec_pos m.recs[k]
      omega
    have hhi : (acked + rc').toNat = acked.toNat + n := by
      rw [UInt64.toNat_add, hrc]; exact Nat.mod_eq_of_lt (by omega)
    have hmono := encV_mono (acked + rc') log.next (by rw [hhi, hnext]; omega)
    generalize hd1 : (dst.setIfInBounds 0 ENC_VERSION.toUInt8).setIfInBounds 1 ENC_SYNC_DELTAS.toUInt8 = d1
    have hopen : enc_open_put dst ENC_SYNC_DELTAS fuel = some (ENC_HEAD, d1) := by rw [← hd1]; rfl
    have hsz1 : d1.size = dst.size := by rw [← hd1]; simp
    have hread1 : ∀ j, d1.getD j 0 = if j = 0 then ENC_VERSION.toUInt8 else if j = 1 then
        ENC_SYNC_DELTAS.toUInt8 else dst.getD j 0 := by
      intro j
      rw [← hd1, getD_set, getD_set, Array.size_setIfInBounds]
      by_cases h1 : j = 1
      · rw [if_pos (show 1 = j ∧ 1 < dst.size by omega), if_neg (show ¬ j = 0 by omega), if_pos h1]
      · rw [if_neg (show ¬ (1 = j ∧ 1 < dst.size) by omega)]
        by_cases h0 : j = 0
        · rw [if_pos (show 0 = j ∧ 0 < dst.size by omega), if_pos h0]
        · rw [if_neg (show ¬ (0 = j ∧ 0 < dst.size) by omega), if_neg h0, if_neg h1]
    have hat0 : At d1 0 [ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] := by
      refine ⟨by simp only [List.length_cons, List.length_nil]; omega, fun j hj => ?_⟩
      simp only [List.length_cons, List.length_nil] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [hread1]; rfl
      · rw [hread1]; rfl
    obtain ⟨a1, d2, hp1, ha1, hz2, hat1, hfr1⟩ := put_at d1 (by omega) ENC_HEAD acked (by rw [hH]; omega) fuel
      (by omega)
    rw [hH] at ha1 hat1 hfr1
    obtain ⟨a2, d3, hp2, ha2, hz3, hat2, hfr2⟩ := put_at d2 (by omega) a1 (acked + rc') (by omega) fuel
      (by omega)
    obtain ⟨out, at', i', hl2, hat', hzo, hatr, hfro⟩ := send_loop2 h hfull n k fuel d3 a2 from_ e' (by omega)
      hfrom he (by omega) (by omega) (by omega)
    have hmlen := msgOf_length acked (acked + rc') ((m.recs.drop k).take n)
    refine ⟨n, acked + rc', at', out, by omega, by omega, ?_, hhi, by rw [hat', hmlen]; omega, by omega, ?_,
      fun j hj => ?_, fun r hr => ?_⟩
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte, hopen, hp1, hp2, hl2, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · unfold msgOf
      have h01 : At d2 0 ([ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] ++ encV acked) :=
        At_seq hat0 hat1 hz2 (fun j hj => hfr1 j (by
          simp only [List.length_cons, List.length_nil] at hj; omega))
      have h012 : At d3 0 ([ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] ++ encV acked ++ encV (acked + rc')) :=
        At_seq h01 (by
          have e : 0 + ([ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] ++ encV acked).length = a1.toNat := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          rw [e]; exact hat2) hz3 (fun j hj => hfr2 j (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega))
      exact At_seq h012 (by
        have e : 0 + ([ENC_VERSION.toUInt8, ENC_SYNC_DELTAS.toUInt8] ++ encV acked ++ encV (acked + rc')).length =
            a2.toNat := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [e]; exact hatr) hzo (fun j hj => hfro j (by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj; omega))
    · rw [hfro j (by omega), hfr2 j (by omega), hfr1 j (by omega), hread1 j, if_neg (by omega), if_neg (by omega)]
    · have := hmax r hr
      omega

/-! ## `sync_send_changes`, and the message at the receiver -/

theorem At_toList (src : Array UInt8) (L : List UInt8) (h : At src 0 L) (hsz : src.size = L.length) :
    src.toList = L := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < L.length
  · rw [h.2 j hj, Nat.zero_add]; exact toList_getElem? src 0 j (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem size_le_slen (rs : List Rec) (r : Rec) (hr : r ∈ rs) : r.size ≤ slen rs := by
  induction rs with
  | nil => cases hr
  | cons x rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [slen]
    · have := ih hr
      simp [slen]; omega

/-- The records `sync_send_changes` sends for the counter `acked`: the `n` records
of the log from the one numbered `acked` on. -/
def sentRecs (m : Model) (acked : UInt64) (n : Nat) : List Rec :=
  (m.recs.drop (acked.toNat - m.base)).take n

section Send

variable (dst : Array UInt8) (acked : UInt64) (entries : Array Dotted) (vv : Array UInt64) (fuel : Nat)

/-- **A log that is not the storage is refused** with `ShapeMismatch`, and
the destination returned as given. -/
theorem sync_send_shape (slots : Array SyncSlot) (log : SyncLog) (hne : log.slots ≠ slots.size.toUInt32) :
    sync_send_changes dst slots log acked entries vv fuel = some (.Err .ShapeMismatch, dst) := by
  unfold sync_send_changes
  simp only [bne_iff_ne.mpr hne, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- **A neighbor that has acknowledged everything is sent nothing**: no
bytes, and the destination returned as given. -/
theorem sync_send_nothing (slots : Array SyncSlot) (log : SyncLog) (heq : log.slots = slots.size.toUInt32)
    (hge : acked ≥ log.next) :
    sync_send_changes dst slots log acked entries vv fuel = some (.Ok ⟨0, log.next, false⟩, dst) := by
  unfold sync_send_changes
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  simp only [hc, hge, decide_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some]

/-- A counter inside the log is answered by `sync_send_deltas`. -/
theorem sync_send_eq_deltas (slots : Array SyncSlot) (log : SyncLog) (heq : log.slots = slots.size.toUInt32)
    (hlo : log.base ≤ acked) (hhi : acked < log.next) :
    sync_send_changes dst slots log acked entries vv fuel = sync_send_deltas dst slots log acked fuel := by
  unfold sync_send_changes
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  have hc2 : decide (acked ≥ log.next) = false :=
    decide_eq_false (by
      rw [UInt64.lt_iff_toNat_lt] at hhi
      show ¬ log.next ≤ acked
      rw [UInt64.le_iff_toNat_le]; omega)
  have hc3 : decide (acked < log.base) = false :=
    decide_eq_false (by
      rw [UInt64.le_iff_toNat_le] at hlo
      rw [UInt64.lt_iff_toNat_lt]; omega)
  simp only [hc, hc2, hc3, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  cases sync_send_deltas dst slots log acked fuel with
  | none => rfl
  | some p => rfl

/-- A counter below the log is answered by `sync_send_state`. -/
theorem sync_send_eq_state (slots : Array SyncSlot) (log : SyncLog) (heq : log.slots = slots.size.toUInt32)
    (hlo : acked < log.base) (hhi : acked < log.next) :
    sync_send_changes dst slots log acked entries vv fuel = sync_send_state dst log entries vv fuel := by
  unfold sync_send_changes
  have hc : (log.slots != slots.size.toUInt32) = false := by rw [heq]; simp
  have hc2 : decide (acked ≥ log.next) = false :=
    decide_eq_false (by
      rw [UInt64.lt_iff_toNat_lt] at hhi
      show ¬ log.next ≤ acked
      rw [UInt64.le_iff_toNat_le]; omega)
  simp only [hc, hc2, hlo, decide_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.bind_eq_bind]
  cases sync_send_state dst log entries vv fuel with
  | none => rfl
  | some p => rfl

/-- **`sync_send_changes` → `sync_scan`: the receiver reads what was logged.** On a
log with the invariant whose slots are exactly the storage (anything else
is `sync_send_shape`), for a counter inside the log
(`base ≤ acked < next`), `sync_send_changes` does one of two things.

* It returns `Full` and the destination as given, and then the header and
  the record numbered `acked` do not fit, counting the header with the
  length of `next`.
* It sends `n ≥ 1` records: `hi = acked + n ≤ next`, not `full`; the
  destination keeps its size and every byte from `bytes` on; the first
  `bytes` bytes are exactly `msgOf acked hi` of the `n` records of the log
  from the one numbered `acked` on (`sentRecs`); the record after them, if
  the log holds one, did not fit; and for a receiver with `actors` actors,
  `sync_scan` of exactly those bytes returns the header
  `(deltas, acked, hi)` when every dot of the sent records names an actor
  below `actors`, and `ActorOutOfRange` otherwise, with the records at the
  header's position reading back as the sent records.

The actor condition is the only thing the sender does not check and the
receiver can refuse: `sync_send_actor_out_of_range` is an instance. -/
theorem sync_send_scan {slots : Array SyncSlot} {log : SyncLog} {m : Model} (h : Refines slots log m)
    (hfull : log.slots.toNat = slots.size) (hd : dst.size < 2 ^ 32) (hlo : log.base ≤ acked)
    (hhi : acked < log.next) (hf : slots.size + 15 ≤ fuel) :
    (sync_send_changes dst slots log acked entries vv fuel = some (.Err .Full, dst) ∧
      ∃ r, m.recs[acked.toNat - m.base]? = some r ∧
        dst.size < 2 + (encV acked).length + (encV log.next).length + (encRec r).length) ∨
    ∃ (n : Nat) (sent : SyncSent) (out : Array UInt8),
      sync_send_changes dst slots log acked entries vv fuel = some (.Ok sent, out) ∧ 0 < n ∧ sent.full = false ∧
      sent.hi.toNat = acked.toNat + n ∧ sent.hi.toNat ≤ log.next.toNat ∧ out.size = dst.size ∧
      (∀ j, sent.bytes.toNat ≤ j → out.getD j 0 = dst.getD j 0) ∧
      (out.extract 0 sent.bytes.toNat).toList = msgOf acked sent.hi (sentRecs m acked n) ∧
      (∀ r, m.recs[acked.toNat - m.base + n]? = some r →
        dst.size < 2 + (encV acked).length + (encV log.next).length +
          (encRecs (sentRecs m acked n)).length + (encRec r).length) ∧
      ∀ (actors : UInt32) (fuel' : Nat), slots.size + 14 ≤ fuel' →
        ∃ at_ : UInt32, at_.toNat = msgAt acked sent.hi ∧
          recsAt (out.extract 0 sent.bytes.toNat) at_ n = sentRecs m acked n ∧
          sync_scan (out.extract 0 sent.bytes.toNat) actors fuel' =
            some (if (sentRecs m acked n).all (rangedRec actors) = true
              then .Ok ⟨ENC_SYNC_DELTAS, acked, sent.hi, at_, ⟨0, 0, 0, 0⟩⟩ else .Err .ActorOutOfRange) := by
  have hN := size_toUInt32 slots h.size
  have hS := h.slots_len
  have hcov := h.covers
  have hbound := h.bound
  have hnext := h.next
  have hbase := h.base
  have heq : log.slots = slots.size.toUInt32 := UInt32.toNat.inj (by rw [hN]; exact hfull)
  rw [sync_send_eq_deltas dst acked entries vv fuel slots log heq hlo hhi]
  rw [UInt64.le_iff_toNat_le] at hlo
  rw [UInt64.lt_iff_toNat_lt] at hhi
  have ha : acked.toNat = m.base + (acked.toNat - m.base) := by omega
  have hk : acked.toNat - m.base < m.recs.length := by omega
  rcases sync_send_deltas_spec h hfull dst hd acked (acked.toNat - m.base) ha hk fuel hf with
    ⟨hshort, hres⟩ | ⟨n, hi, bytes, out, hn0, hkn, hres, hhin, hbytes, hsz, hat, hfr, hmax⟩
  · exact Or.inl ⟨hres, m.recs[acked.toNat - m.base], List.getElem?_eq_getElem hk, hshort⟩
  · right
    have hsr : (m.recs.drop (acked.toNat - m.base)).take n = sentRecs m acked n := rfl
    rw [hsr] at hbytes hat hmax
    have hmlen := msgOf_length acked hi (sentRecs m acked n)
    have hsrcsz : (out.extract 0 bytes.toNat).size = (msgOf acked hi (sentRecs m acked n)).length := by
      rw [prefix_size _ _ (by have := hat.1; omega)]; exact hbytes
    have hsrcat : At (out.extract 0 bytes.toNat) 0 (msgOf acked hi (sentRecs m acked n)) := by
      refine ⟨by rw [hsrcsz]; omega, fun j hj => ?_⟩
      have hj' : j < bytes.toNat := by rw [hbytes]; exact hj
      rw [Nat.zero_add, prefix_getD _ _ _ hj' (by have := hat.1; omega)]
      have := hat.2 j hj
      rw [Nat.zero_add] at this
      exact this
    refine ⟨n, ⟨bytes, hi, false⟩, out, hres, hn0, rfl, hhin, by show hi.toNat ≤ _; omega, hsz, hfr,
      At_toList _ _ hsrcat hsrcsz, hmax, fun actors fuel' hf' => ?_⟩
    have hall : ∀ r ∈ sentRecs m acked n, 0 < r.size ∧ r.ok = true ∧ r.size < 2 ^ 32 := by
      intro r hr
      have hmem : r ∈ m.recs := List.mem_of_mem_drop (List.mem_of_mem_take hr)
      have := size_le_slen m.recs r hmem
      have := h.size
      exact ⟨h.nonempty r hmem, h.ok r hmem, by omega⟩
    have hlen : (sentRecs m acked n).length = hi.toNat - acked.toNat := by
      unfold sentRecs
      rw [List.length_take, List.length_drop]; omega
    have hslen : slen (sentRecs m acked n) ≤ slen m.recs := by
      have h1 := slen_take_le (m.recs.drop (acked.toNat - m.base)) n
      have h2 := slen_split m.recs (acked.toNat - m.base)
      unfold sentRecs; omega
    obtain ⟨at_, h1, h2, h3⟩ := sync_scan_msg (out.extract 0 bytes.toNat) acked hi (sentRecs m acked n) actors
      hsrcsz (by rw [hsrcsz, ← hbytes]; exact bytes.toNat_lt) hsrcat (by omega) (by omega) hlen hall fuel'
      (by omega)
    have hn' : hi.toNat - acked.toNat = n := by omega
    rw [hlen, hn'] at h2
    exact ⟨at_, h1, h2, h3⟩

/-- **The receiver's guard, as a statement about what was sent.** For a
message `sync_send_changes` produced from a counter inside the log, received with
any state, log and `seen`: when a sent record names an actor at or above
the receiver's vector length, `sync_receive_changes` returns `ActorOutOfRange` and
writes nothing; otherwise a successful receipt says `refused` exactly when
the sender's counter `acked` is above the receiver's `seen`, and `seen`
only advances, never past the `hi` the sender reported. -/
theorem sync_send_receive {slots : Array SyncSlot} {log : SyncLog} {m : Model} (h : Refines slots log m)
    (hfull : log.slots.toNat = slots.size) (hd : dst.size < 2 ^ 32) (hlo : log.base ≤ acked)
    (hhi : acked < log.next) (hf : slots.size + 15 ≤ fuel) (sent : SyncSent) (out : Array UInt8)
    (hsend : sync_send_changes dst slots log acked entries vv fuel = some (.Ok sent, out))
    (rentries : Array Dotted) (count : UInt32) (rvv : Array UInt64) (rslots : Array SyncSlot) (rlog : SyncLog)
    (seen : UInt64) (scratch : Array Dotted) (scratch_vv : Array UInt64) (fuel' : Nat)
    (hf' : slots.size + 14 ≤ fuel') :
    ∃ n, 0 < n ∧ sent.hi.toNat = acked.toNat + n ∧
      ((sentRecs m acked n).all (rangedRec rvv.size.toUInt32) = false →
        sync_receive_changes rentries count rvv rslots rlog seen (out.extract 0 sent.bytes.toNat) scratch scratch_vv
          fuel' = some (.Err .ActorOutOfRange, rentries, rvv, rslots, scratch, scratch_vv)) ∧
      ((sentRecs m acked n).all (rangedRec rvv.size.toUInt32) = true →
        ∀ rc o ov os osc oscv,
          sync_receive_changes rentries count rvv rslots rlog seen (out.extract 0 sent.bytes.toNat) scratch scratch_vv
            fuel' = some (.Ok rc, o, ov, os, osc, oscv) →
          (rc.refused = true ↔ acked > seen) ∧ seen ≤ rc.seen ∧ (rc.seen = seen ∨ rc.seen ≤ sent.hi)) := by
  rcases sync_send_scan dst acked entries vv fuel h hfull hd hlo hhi hf with
    ⟨hres, _⟩ | ⟨n, sent', out', hres, hn0, _, hhin, _, _, _, _, _, hscan⟩
  · rw [hsend] at hres
    simp at hres
  · rw [hsend] at hres
    simp only [Option.some.injEq, Prod.mk.injEq, Result_SyncSent_Error.Ok.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    obtain ⟨at_, _, _, hs⟩ := hscan rvv.size.toUInt32 fuel' hf'
    refine ⟨n, hn0, hhin, fun hr => ?_, fun hr rc o ov os osc oscv hrecv => ?_⟩
    · rw [hr] at hs
      exact sync_receive_malformed _ _ _ _ _ _ _ _ _ _ _ hs
    · rw [hr] at hs
      simp only [↓reduceIte] at hs
      exact ⟨sync_receive_refused_iff _ _ _ _ _ _ _ _ _ _ _ hs rc o ov os osc oscv hrecv,
        sync_receive_seen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hrecv⟩

end Send

/-! ## What the theorem does not promise: two instances -/

/-- **The actor range is the receiver's check, not the sender's.** A log
that holds one change by actor 5 is sent as a message of 9 bytes; a
receiver with two actors refuses it with `ActorOutOfRange`. -/
theorem sync_send_actor_out_of_range :
    (sync_send_changes (Array.replicate 16 0) #[⟨SYNC_LIVE, 7, 1407374883553281⟩] ⟨1, 0, 1⟩ 0 #[] #[] 16).bind
        (fun p => match p.1 with
          | .Ok sent => sync_scan (p.2.extract 0 sent.bytes.toNat) 2 16
          | .Err _ => none) =
      some (.Err .ActorOutOfRange) := by decide +kernel

/-- **`Full` is decided with the length of `next`.** The log holds the
changes 126 and 127; the message for the first of them alone is
`01 0A 7E 7F 01 07 00 01`, 8 bytes, but a destination of 8 bytes is refused:
the room is counted with the two bytes of `next = 128`, not the one of
`hi = 127`. -/
theorem sync_send_full_counts_next :
    sync_send_changes (Array.replicate 8 0) #[⟨126 ||| SYNC_LIVE, 7, 1⟩, ⟨127 ||| SYNC_LIVE, 7, 2⟩] ⟨128, 126, 2⟩ 126
        #[] #[] 17 = some (.Err .Full, Array.replicate 8 0) ∧
      (sync_send_changes (Array.replicate 9 0) #[⟨126 ||| SYNC_LIVE, 7, 1⟩, ⟨127 ||| SYNC_LIVE, 7, 2⟩] ⟨128, 126, 2⟩ 126
        #[] #[] 17).map (fun p => (p.1, p.2.toList.take 8)) =
        some (.Ok ⟨8, 127, false⟩, [1, 10, 126, 127, 1, 7, 0, 1]) := by decide +kernel

end Oak.Stdlib.Crdt.SyncRefinement


